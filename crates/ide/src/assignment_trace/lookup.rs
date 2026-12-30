use super::*;
use hir_def::{
    aggregate::EnumId,
    expr::{AssignmentPattern, data_ty::{BuiltinDataTy, DataTy}},
};

fn package_callee(
    db: &dyn WorkspaceSymbolIndexDb,
    file_id: FileId,
    invocation: ast::InvocationExpression<'_>,
) -> Option<OwnerId> {
    let sema = SemanticsImpl::new(db);
    let expression = sema.resolve_expr(file_id.into(), invocation.left())?;
    let callee = sema.expr_to_def(expression).unique()?.primary_origin(db).as_subroutine(db)?;
    if callee.parent(db)?.module_kind(db) != Some(ModuleKind::Package) {
        return None;
    }
    let signature = db.subroutine(callee);
    (signature.has_body && signature.ports.iter().all(|p| p.direction == SubroutinePortDir::Input))
        .then_some(callee)
}

// Only inline a total, read-only enum lookup. Keep the ordinary
// SubroutineEffects stop for calls that can hide other dependencies.
pub(super) fn lower_enum_function(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    invocation: ast::InvocationExpression<'_>,
) -> Option<(AssignmentValue<DefId>, Vec<DefId>)> {
    use AssignmentValue as Value;
    use ast::{Expression, Name};

    let Expression::Name(Name::IdentifierName(actual)) = single_ordered_argument(invocation)? else {
        return None;
    };
    let argument = identifier_def(db, bindings, file_id, actual)?;
    let decl = argument.declaration_origin(db).as_decl(db)?;
    if !decl.cont_id.data(db).declarator(decl.value).dimensions.is_empty() {
        return None;
    }
    let types = TypeSystem::new(db);
    let input = types.enum_definition(&types.type_of_def(argument))?;
    let callee = package_callee(db, file_id, invocation)?;
    if db.subroutine(callee).ports.len() != 1 { return None; }
    let formal = DefId::from_source(db, DefOriginLoc::SubroutinePort(
        OwnerRef::new(callee, SubroutinePortId(0)),
    ));
    if types.enum_definition(&types.type_of_def(formal))? != input {
        return None;
    }
    let hir_file = callee.file(db);
    let file = hir_file.source_file_id(db)?;
    let tree = db.parse(hir_file);
    let node = db.ast_id_map(hir_file).node(callee.ast_id(db), &tree)?;
    let function = ast::FunctionDeclaration::cast(node)?;
    let prototype = function.prototype();
    let port = prototype.port_list()?.ports().children().next()?.as_function_port()?;
    if prototype.lifetime()?.kind() != TokenKind::AUTOMATIC_KEYWORD
        || port.declarator().dimensions().children().next().is_some()
    {
        return None;
    }
    let mut items = function.items().children();
    let body = items.next()?.syntax();
    if items.next().is_some() { return None; }
    let unsigned_int = ast::IntegerType::cast(prototype.return_type().syntax()).is_some_and(|ty| {
        matches!(ty, ast::IntegerType::IntType(_))
            && ty.signing().is_some_and(|sign| sign.kind() == TokenKind::UNSIGNED_KEYWORD)
            && ty.dimensions().children().next().is_none()
    });
    if let Some(ret) = ast::ReturnStatement::cast(body) {
        if !unsigned_int { return None; }
        let data = input.cont_id.data(db);
        let DataTy::Builtin(base) = data.enum_def(input.value).base_ty.as_ref()? else {
            return None;
        };
        if !matches!(base.get(), BuiltinDataTy::Vector { signing: false, .. }) { return None; }
        let mut table = LookupTable { file, formal, argument, used: false };
        let value = table.lower(db, ret.return_value()?, 0, &mut 1024)?;
        // Do not turn an unrelated constant function into a dependency.
        if !table.used { return None; }
        return Some((Value::Cast(Some(32), false, true, Box::new(value)), vec![argument]));
    }
    let output = types.enum_definition(&types.type_of_subroutine_return(callee));
    let case = ast::CaseStatement::cast(body)?;
    if case.case_keyword()?.kind() != TokenKind::CASE_KEYWORD
        || case.matches_or_inside().is_some()
    {
        return None;
    }
    let Expression::Name(Name::IdentifierName(selector)) = case.expr() else { return None };
    if identifier_def(db, &[], file, selector)? != formal {
        return None;
    }

    let result = |node| {
        let expr = ast::ReturnStatement::cast(node)?.return_value()?;
        if !unsigned_int {
            return enum_member(db, file, expr, output?);
        }
        let value = if let Some(literal) = ast::LiteralExpression::cast(expr.syntax()) {
            if literal.literal()?.kind() != TokenKind::INTEGER_LITERAL { return None; }
            lower_value_at_depth(db, &[], file, expr, 0, ValueContext::Index)?
        } else {
            enum_member(db, file, expr, input)?
        };
        Some(Value::Cast(Some(32), false, true, Box::new(value)))
    };
    let mut arms = Vec::new();
    let mut default = None;
    let mut covered = FxHashSet::default();
    let mut count = 0;
    for item in case.items().children() {
        let clause = generate_case_clause(item)?;
        match item {
            ast::CaseItem::StandardCaseItem(item) => {
                let mut labels = Vec::new();
                for expr in item.expressions().children() {
                    count += 1;
                    if count > 64 { return None; }
                    let label = enum_member(db, file, expr, input)?;
                    if let Value::Literal(bits, _) = &label
                        && bits.len() <= 6 && bits.bytes().all(|bit| matches!(bit, b'0' | b'1'))
                    {
                        covered.insert(bits.clone());
                    }
                    labels.push(vec![label]);
                }
                if labels.is_empty() || arms.len() >= 16 { return None; }
                let range = [0, labels.len()];
                let matches = Value::CaseMatch(
                    Box::new(Value::Signal(argument)), labels, range, CaseMatchKind::Equal,
                );
                arms.push((matches, result(clause)?));
            }
            ast::CaseItem::DefaultCaseItem(_) if default.is_none() => default = Some(clause),
            _ => return None,
        }
    }
    if arms.is_empty() { return None; }
    let mut fallback = default?;
    if let Some(block) = ast::BlockStatement::cast(fallback) {
        // All labels have the formal's exact enum width. Only X/Z selectors
        // can reach this default if every binary encoding has a case arm.
        let width = covered.iter().next()?.len();
        if covered.len() != 1usize << width { return None; }
        fallback = guarded_default_return(db, file, block, formal)?;
    }
    let mut value = result(fallback)?;
    for (matches, result) in arms.into_iter().rev() {
        value = Value::Conditional(Box::new(matches), Box::new(result), Box::new(value));
    }
    Some((value, vec![argument]))
}

// Accept exactly `if (!$isunknown(selector)) $fatal(...); return ...;`
// under the exhaustive-case proof above. No other effects can be discarded.
fn guarded_default_return<'a>(
    db: &dyn WorkspaceSymbolIndexDb,
    file: FileId,
    block: ast::BlockStatement<'a>,
    formal: DefId,
) -> Option<SyntaxNode<'a>> {
    use crate::signature_help::system_identifier_of;
    if block.syntax().kind() != SyntaxKind::SEQUENTIAL_BLOCK_STATEMENT { return None; }
    let mut items = block.items().children();
    let guard = ast::ConditionalStatement::cast(items.next()?.syntax())?;
    if guard.else_clause().is_some() || guard.unique_or_priority().is_some() { return None; }
    let mut tests = guard.predicate().conditions().children();
    let test = tests.next()?;
    if test.matches_clause().is_some() || tests.next().is_some() { return None; }
    let negation = ast::PrefixUnaryExpression::cast(test.expr().syntax())?;
    if negation.operator_token()?.kind() != TokenKind::EXCLAMATION { return None; }
    let check = ast::InvocationExpression::cast(negation.operand().syntax())?;
    if system_identifier_of(check.left())? != "$isunknown" { return None; }
    let selector = ast::IdentifierName::cast(single_ordered_argument(check)?.syntax())?;
    if identifier_def(db, &[], file, selector)? != formal { return None; }
    let statement = ast::ExpressionStatement::cast(guard.statement().syntax())?;
    let fatal = ast::InvocationExpression::cast(statement.expr().syntax())?;
    if system_identifier_of(fatal.left())? != "$fatal" { return None; }
    let ret = items.next()?.syntax();
    items.next().is_none().then_some(ret)
}

// For an integral exponent, 2**n is a shift of a signed int 1. A negative
// exponent must produce zero: at int width its unsigned shift count already
// exceeds every supported result width. Preserve narrower expression sizing.
pub(super) fn power_of_two<'a>(
    binary: ast::BinaryExpression<'a>,
    lower: impl FnOnce(ast::Expression<'a>) -> Option<AssignmentValue<DefId>>,
) -> Option<AssignmentValue<DefId>> {
    use AssignmentValue as Value;
    let base = ast::LiteralExpression::cast(binary.left().syntax())?;
    if base.literal()?.raw_text() != "2" { return None; }
    fn int_width(value: &AssignmentValue<DefId>) -> bool {
        match value {
            Value::GenerateIndex(_) | Value::Unary(ValueUnary::Clog2, _) => true,
            Value::Literal(bits, _) => bits.len() >= 32,
            Value::Cast(Some(width), ..) => *width >= 32,
            Value::Binary(ValueBinary::Add | ValueBinary::Subtract | ValueBinary::Multiply, lhs, rhs) =>
                int_width(lhs) || int_width(rhs),
            _ => false,
        }
    }
    let power = lower(binary.right())?;
    let power = match &power {
        Value::Signal(_) => {
            // A parameter's signedness and width can depend on the instance.
            let zero = Value::Literal("0".repeat(32), true);
            Value::Binary(ValueBinary::Add, Box::new(power), Box::new(zero))
        }
        Value::UnsignedLookup(..) | Value::Literal(_, false) => power,
        Value::Binary(ValueBinary::Subtract, lhs, _) if matches!(lhs.as_ref(), Value::UnsignedLookup(..)) => power,
        _ if int_width(&power) => power,
        _ => return None,
    };
    let one = Value::Literal(format!("{:032b}", 1), true);
    Some(Value::Binary(ValueBinary::ShiftLeft, Box::new(one), Box::new(power)))
}

struct LookupTable {
    file: FileId,
    formal: DefId,
    argument: DefId,
    used: bool,
}

impl LookupTable {
    // Only unsigned, statically bounded table members can be read here.
    // Calls, mutable data, casts to other widths and side effects stay opaque.
    fn lower(
        &mut self,
        db: &dyn WorkspaceSymbolIndexDb,
        expr: ast::Expression<'_>,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<AssignmentValue<DefId>> {
        use ast::{Expression, Name, PrimaryExpression};
        use AssignmentValue as Value;
        if depth >= 12 { return None; }
        *remaining = remaining.checked_sub(1)?;
        let mut lower = |expr| self.lower(db, expr, depth + 1, remaining);
        match expr {
            Expression::PrimaryExpression(PrimaryExpression::ParenthesizedExpression(paren)) => {
                lower(paren.expression())
            }
            Expression::PrimaryExpression(PrimaryExpression::LiteralExpression(literal)) => {
                if literal.literal()?.kind() != TokenKind::INTEGER_LITERAL { return None; }
                lower_value_at_depth(db, &[], self.file, expr, 0, ValueContext::Index)
            }
            Expression::SignedCastExpression(cast) if cast.signing()?.kind() == TokenKind::UNSIGNED_KEYWORD => {
                Some(Value::Cast(None, false, false, Box::new(lower(Expression::cast(cast.inner().syntax())?)?)))
            }
            Expression::BinaryExpression(binary) => {
                let op = match binary.operator_token()?.kind() {
                    TokenKind::PLUS => ValueBinary::Add,
                    TokenKind::MINUS => ValueBinary::Subtract,
                    TokenKind::STAR => ValueBinary::Multiply,
                    TokenKind::DOUBLE_STAR => return power_of_two(binary, lower),
                    _ => return None,
                };
                Some(Value::Binary(op, Box::new(lower(binary.left())?), Box::new(lower(binary.right())?)))
            }
            Expression::Name(Name::ScopedName(name)) if name.separator()?.kind() == TokenKind::DOT => {
                let Name::IdentifierSelectName(array) = name.left() else { return None };
                let Name::IdentifierName(field) = name.right() else { return None };
                let token = SyntaxTokenWithParent { parent: array.syntax(), tok: array.identifier()? };
                let table = data_def(db, &[], self.file, token)?;
                let mut selectors = array.selectors().children();
                let ast::Selector::BitSelect(select) = selectors.next()?.selector()? else { return None };
                let Expression::Name(Name::IdentifierName(index)) = select.expr() else { return None };
                if selectors.next().is_some() || identifier_def(db, &[], self.file, index)? != self.formal {
                    return None;
                }
                self.column(db, table, field.identifier()?.raw_text().as_ref(), remaining)
            }
            _ => None,
        }
    }

    fn column(
        &mut self,
        db: &dyn WorkspaceSymbolIndexDb,
        table: DefId,
        field: &str,
        remaining: &mut usize,
    ) -> Option<AssignmentValue<DefId>> {
        let (decl, _) = parameter_declarator(db, table)?;
        if decl.cont_id.module_kind(db) != Some(ModuleKind::Package) { return None; }
        let ([left, right], slot, fields) = TypeSystem::new(db)
            .packed_uint_member_with(table, field, |e| packed_bound(db, e, 32, remaining))?;
        if left.abs_diff(right) >= 64 { return None; }
        let data = decl.cont_id.data(db);
        let initializer = data.declarator(decl.value).initializer?;
        let pattern = |expr| {
            let Expr::AssignmentPattern { ty: None, pattern: AssignmentPattern::Simple(values) } =
                data.expr(expr) else { return None };
            Some(values.as_ref())
        };
        let rows = pattern(initializer)?;
        if rows.len() != left.abs_diff(right) as usize + 1 { return None; }
        let mut values = Vec::with_capacity(rows.len());
        for &row in rows {
            let items = pattern(row)?;
            if items.len() != fields { return None; }
            let bits = enum_arithmetic(db, decl.with_value(items[slot]), 16, remaining)?.bits_at(32)?;
            values.push(u32::try_from(bits).ok()?);
        }
        if left > right { values.reverse(); }
        self.used = true;
        Some(AssignmentValue::UnsignedLookup(self.argument, left.min(right), values))
    }
}

fn enum_member(
    db: &dyn WorkspaceSymbolIndexDb,
    file: FileId,
    expression: ast::Expression<'_>,
    expected: OwnerRef<EnumId>,
) -> Option<AssignmentValue<DefId>> {
    let ast::Expression::Name(ast::Name::IdentifierName(name)) = expression else { return None };
    let def = identifier_def(db, &[], file, name)?;
    let DefOriginLoc::EnumMember { enum_id, .. } = def.declaration_origin(db).loc(db) else {
        return None;
    };
    if *enum_id != expected { return None; }
    let value = trace_enum_value(db, def)?;
    Some(AssignmentValue::Literal(value.bits, value.signed))
}

// A bounded `for (...) if (predicate) return 1; return 0;` can be reduced
// to an OR of the individual predicates. Preserve the actual parameter
// references so only instance values can decide the generate branch.
pub(super) fn lower_generate_reduction(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    invocation: ast::InvocationExpression<'_>,
) -> Option<AssignmentValue<DefId>> {
    use ast::{Expression, Name};
    let callee = package_callee(db, file_id, invocation)?;
    let hir_file = callee.file(db);
    let file = hir_file.source_file_id(db)?;
    let tree = db.parse(hir_file);
    let node = db.ast_id_map(hir_file).node(callee.ast_id(db), &tree)?;
    let function = ast::FunctionDeclaration::cast(node)?;
    let prototype = function.prototype();
    let result = ast::IntegerType::cast(prototype.return_type().syntax())?;
    if prototype.lifetime()?.kind() != TokenKind::AUTOMATIC_KEYWORD
        || !matches!(result, ast::IntegerType::LogicType(_) | ast::IntegerType::BitType(_))
        || result.dimensions().children().next().is_some()
    {
        return None;
    }
    // Exclude recursive calls before lowering any expressions in the body.
    for (count, event) in node.node_preorder().enumerate() {
        if count > 512 || matches!(event, WalkEvent::Enter(n) if ast::InvocationExpression::can_cast(n.kind())) {
            return None;
        }
    }
    let mut items = function.items().children();
    let stmt = ast::ForLoopStatement::cast(items.next()?.syntax())?;
    let condition = ast::ConditionalStatement::cast(stmt.statement().syntax())?;
    let returns = |node| {
        let expr = ast::ReturnStatement::cast(node)?.return_value()?;
        packed_literal_coordinate(&lower_value(db, &[], file, expr)?)
    };
    if condition.else_clause().is_some() || condition.unique_or_priority().is_some()
        || returns(condition.statement().syntax())? != 1
        || returns(items.next()?.syntax())? != 0 || items.next().is_some()
    {
        return None;
    }
    let mut tests = condition.predicate().conditions().children();
    let test = tests.next()?;
    if test.matches_clause().is_some() || tests.next().is_some() { return None; }
    let (index, start, bound) = unit_step_for_header(db, &[], file, stmt, ValueContext::Generate)?;
    let end = packed_literal_coordinate(&bound)?;
    if end <= start || end - start > 16 { return None; }

    let types = TypeSystem::new(db);
    let mut args = invocation.arguments()?.parameters().children();
    let mut inputs = FxHashMap::default();
    for (slot, port) in prototype.port_list()?.ports().children().enumerate() {
        let port = port.as_function_port()?;
        if slot >= 8 || port.declarator().dimensions().children().next().is_some() { return None; }
        let formal = DefId::from_source(db, DefOriginLoc::SubroutinePort(
            OwnerRef::new(callee, SubroutinePortId(slot as u32)),
        ));
        let Expression::Name(Name::IdentifierName(actual)) = ordered_argument(args.next()?)? else {
            return None;
        };
        let actual = identifier_def(db, bindings, file_id, actual)?;
        let (decl, _) = parameter_declarator(db, actual)?;
        let ty = types.type_of_def(actual);
        if !decl.cont_id.data(db).declarator(decl.value).dimensions.is_empty()
            || ty == hir_ty::Type::unknown() || !ty.diagnostics().is_empty()
            || ty != types.type_of_def(formal)
        {
            return None;
        }
        let dimensions = generate_parameter_dimensions(db, actual)?;
        let &[left, right] = dimensions.first()?;
        if start < left.min(right) || end - 1 > left.max(right) { return None; }
        inputs.insert(formal, (actual, dimensions.len()));
    }
    if args.next().is_some() || inputs.len() != db.subroutine(callee).ports.len() {
        return None;
    }
    let lane = |i| reduction_test(db, file, test.expr(), &inputs, index, i, 0);
    (start + 1..end).try_fold(lane(start)?, |acc, i| {
        Some(AssignmentValue::Binary(ValueBinary::Or, Box::new(acc), Box::new(lane(i)?)))
    })
}

fn reduction_test(
    db: &dyn WorkspaceSymbolIndexDb,
    file: FileId,
    expression: ast::Expression<'_>,
    inputs: &FxHashMap<DefId, (DefId, usize)>,
    index: DefId,
    lane: i32,
    depth: usize,
) -> Option<AssignmentValue<DefId>> {
    use AssignmentValue as Value;
    use ast::{Expression, Name, PrimaryExpression};
    if depth >= 12 { return None; }
    let lower = |expr| reduction_test(db, file, expr, inputs, index, lane, depth + 1);
    match expression {
        Expression::PrimaryExpression(PrimaryExpression::ParenthesizedExpression(inner)) => {
            lower(inner.expression())
        }
        Expression::BinaryExpression(binary) => {
            let op = match binary.operator_token()?.kind() {
                TokenKind::DOUBLE_AND => ValueBinary::And,
                TokenKind::DOUBLE_OR => ValueBinary::Or,
                TokenKind::DOUBLE_EQUALS => ValueBinary::Equal,
                TokenKind::EXCLAMATION_EQUALS => ValueBinary::NotEqual,
                _ => return None,
            };
            Some(Value::Binary(op, Box::new(lower(binary.left())?), Box::new(lower(binary.right())?)))
        }
        Expression::Name(Name::IdentifierSelectName(name)) => {
            let token = SyntaxTokenWithParent { parent: name.syntax(), tok: name.identifier()? };
            let &(actual, rank) = inputs.get(&data_def(db, &[], file, token)?)?;
            let mut selectors = name.selectors().children();
            let ast::Selector::BitSelect(select) = selectors.next()?.selector()? else { return None };
            if selectors.next().is_some() || lower_value(db, &[], file, select.expr())? != Value::Signal(index) {
                return None;
            }
            match rank {
                1 => Some(Value::Select(actual, lane, lane)),
                2 => Some(Value::PackedCoordinateSelect(actual, vec![lane])),
                _ => None,
            }
        }
        _ => {
            let value = lower_value_at_depth(db, &[], file, expression, 0, ValueContext::Generate)?;
            matches!(value, Value::Literal(_, _)).then_some(value)
        }
    }
}
