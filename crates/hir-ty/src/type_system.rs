use hir_def::{
    Ident,
    aggregate::{EnumId, StructId, StructKind},
    container::OwnerRef,
    def_id::DefId,
    expr::{
        Expr, ExprId, UnaryOp,
        data_ty::{BuiltinDataTy, BuiltinDataTyId, DataTy, Dimension, IntKind, TypePathRecovery, VecKind},
    },
    literal::Literal,
    module::ModuleKind,
    owner::OwnerId,
    subroutine::SubroutineKind,
    symbol::{DefOriginLoc, Resolution},
    typedef::TypedefId,
};
use syntax::SyntaxKind;
use triomphe::Arc;

use crate::{
    compatibility::{compatibility, is_typed_value, packed_bit_width, packed_bit_width_using},
    db::TyDb,
    display::{HirDisplay, HirDisplayError},
    infer::normalize_data_ty,
    members::members_of_ty,
    ty::{BuiltinTy, Ty, TyResult},
};

/// A diagnostic produced while determining a semantic type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeDiagnostic {
    TypedefCycle(OwnerRef<TypedefId>),
    InvalidTypePath(TypePathRecovery),
    UnsupportedDataType(SyntaxKind),
}

/// Semantic type information returned by the type system.
///
/// The representation and salsa query result stay private so callers do not
/// depend on inference internals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Type(Arc<TyResult>);

impl Type {
    pub fn unknown() -> Self {
        Self(Arc::new(TyResult::new(Ty::Unknown)))
    }

    pub fn diagnostics(&self) -> &[TypeDiagnostic] {
        &self.0.diagnostics
    }

    pub(crate) fn ty(&self) -> &Ty {
        &self.0.ty
    }
}

impl From<TyResult> for Type {
    fn from(result: TyResult) -> Self {
        Self(Arc::new(result))
    }
}

/// A named member and its semantic type.
#[derive(Debug, Clone)]
pub struct Member {
    name: Ident,
    ty: Type,
}

impl Member {
    pub fn name(&self) -> &Ident {
        &self.name
    }

    pub fn ty(&self) -> &Type {
        &self.ty
    }

    pub fn into_name(self) -> Ident {
        self.name
    }
}

/// Result of comparing two known semantic value types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Compatibility {
    Compatible,
    Incompatible,
    Unknown,
}

/// Stable interface to semantic typing.
///
/// Salsa queries, HIR arena access, normalization, and type representation are
/// implementation details behind this interface.
#[derive(Clone, Copy)]
pub struct TypeSystem<'db> {
    db: &'db dyn TyDb,
}

impl<'db> TypeSystem<'db> {
    pub fn new(db: &'db dyn TyDb) -> Self {
        Self { db }
    }

    pub fn type_of_expr(&self, expr: OwnerRef<ExprId>) -> Type {
        self.db.infer_expr(expr)
    }

    pub fn type_of_resolution(&self, resolution: Resolution<DefId>) -> Type {
        self.db.infer_path_resolution(resolution)
    }

    pub fn type_of_def(&self, def: DefId) -> Type {
        self.type_of_resolution(Resolution::Unique(def))
    }

    pub fn packed_integer_width_of_def(&self, def: DefId) -> Option<u64> {
        let ty = self.type_of_def(def);
        packed_bit_width(self.db, ty.ty())
    }

    pub fn literal_packed_range_of_def(&self, def: DefId) -> Option<[i32; 2]> {
        let dimensions = self.literal_packed_dimensions_of_def(def)?;
        match dimensions.as_slice() {
            [] => Some([0, 0]),
            [range] => Some(*range),
            _ => None,
        }
    }

    fn packed_vector_type_of_def(&self, def: DefId) -> Option<(BuiltinDataTyId, OwnerId)> {
        let declaration = def.declaration_origin(self.db).as_decl(self.db)?;
        let declarations = declaration.cont_id.data(self.db);
        if !declarations.declarator(declaration.value).dimensions.is_empty() {
            return None;
        }
        let inferred = self.type_of_def(def);
        let mut ty = inferred.ty();
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let Ty::Builtin(BuiltinTy::Data { id, container }) = ty else {
            return None;
        };
        matches!(id.get(), BuiltinDataTy::Vector { .. }).then(|| (id.clone(), *container))
    }

    pub fn packed_dimension_count_of_def(&self, def: DefId) -> Option<usize> {
        let (id, _) = self.packed_vector_type_of_def(def)?;
        match id.get() {
            BuiltinDataTy::Vector { dimensions, .. } => Some(dimensions.len()),
            _ => None,
        }
    }

    /// Keep the defining owner so parameters in a typedef or port resolve in
    /// the scope of the declaration, even when the query is in another scope.
    pub fn single_packed_bounds(&self, def: DefId) -> Option<[OwnerRef<ExprId>; 2]> {
        let (id, owner) = self.packed_vector_type_of_def(def)?;
        let BuiltinDataTy::Vector { dimensions, .. } = id.get() else { return None };
        let [Some(Dimension::Range(left, right))] = dimensions.as_ref() else { return None };
        Some([OwnerRef::new(owner, *left), OwnerRef::new(owner, *right)])
    }

    pub fn packed_vector_is_two_state(&self, def: DefId) -> Option<bool> {
        let (id, _) = self.packed_vector_type_of_def(def)?;
        Some(matches!(id.get(), BuiltinDataTy::Vector { kind: VecKind::Bit, .. }))
    }

    pub fn literal_packed_dimensions_of_def(&self, def: DefId) -> Option<Vec<[i32; 2]>> {
        let (id, container) = self.packed_vector_type_of_def(def)?;
        let BuiltinDataTy::Vector { dimensions, .. } = id.get() else { return None };
        let data = container.data(self.db);
        let bound = |expr| {
            let (literal, negative) = match data.expr(expr) {
                Expr::Unary { op: UnaryOp::Neg, expr } => (data.expr(*expr), true),
                Expr::Unary { op: UnaryOp::Pos, expr } => (data.expr(*expr), false),
                literal => (literal, false),
            };
            let Expr::Literal(Literal::Int(value)) = literal else {
                return None;
            };
            let value: i64 = value.serialize(10).parse().ok()?;
            let value = if negative { value.checked_neg()? } else { value };
            i32::try_from(value).ok()
        };
        dimensions.iter().map(|dimension| {
            let Some(Dimension::Range(left, right)) = dimension else { return None };
            Some([bound(*left)?, bound(*right)?])
        }).collect()
    }

    pub fn enum_member_packed_shape(&self, def: DefId) -> Option<(u64, bool)> {
        self.enum_member_packed_shape_with(def, |_| None)
    }

    /// Identity of the declared enum, including through a package typedef.
    pub fn enum_definition(&self, ty: &Type) -> Option<OwnerRef<EnumId>> {
        let mut ty = ty.ty();
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let Ty::Enum(def) = ty else { return None };
        let DataTy::Enum(id) = def.data_type(self.db)? else { return None };
        Some(id)
    }

    /// The array bound can depend on an instance override. The enum's
    /// declared bit numbering survives even when the outer range is unknown.
    pub fn packed_enum_array_with(
        &self,
        def: DefId,
        mut bound: impl FnMut(OwnerRef<ExprId>) -> Option<i128>,
    ) -> Option<(Option<[i32; 2]>, [i32; 2])> {
        let decl = def.declaration_origin(self.db).as_decl(self.db)?;
        if !decl.cont_id.data(self.db).declarator(decl.value).dimensions.is_empty() {
            return None;
        }
        // A typedef of a packed enum array owns both the element name and
        // the array bounds. Resolving those in the user module can silently
        // pick an unrelated parameter with the same name.
        let mut owner = decl.cont_id;
        let mut declared = def.data_type(self.db)?;
        if matches!(declared, DataTy::Named(_)) {
            let inferred = self.type_of_def(def);
            let mut ty = inferred.ty();
            while let Ty::Alias { typedef, target } = ty {
                owner = typedef.cont_id;
                declared = owner.data(self.db).typedef(typedef.value).ty.clone()?;
                ty = target;
            }
        }
        let DataTy::PackedNamed(name, dimensions) = declared else { return None };
        let &[Dimension::Range(left, right)] = dimensions.as_ref() else { return None };
        let element = normalize_data_ty(self.db, owner, DataTy::Named(name));
        let mut ty = &element.ty;
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let Ty::Enum(enum_def) = ty else { return None };
        let DataTy::Enum(id) = enum_def.data_type(self.db)? else { return None };
        let data = id.cont_id.data(self.db);
        let enumeration = data.enum_def(id.value);
        if !enumeration.dimensions.is_empty() {
            return None;
        }
        let DataTy::Builtin(base) = enumeration.base_ty.as_ref()? else { return None };
        let BuiltinDataTy::Vector { dimensions, signing: false, .. } = base.get() else { return None };
        let [Some(Dimension::Range(msb, lsb))] = dimensions.as_slice() else { return None };
        let mut range = |owner, first, last| {
            let a = i32::try_from(bound(OwnerRef::new(owner, first))?).ok()?;
            let b = i32::try_from(bound(OwnerRef::new(owner, last))?).ok()?;
            Some([a, b])
        };
        let inner = range(id.cont_id, *msb, *lsb)?;
        Some((range(owner, left, right), inner))
    }

    /// Resolve the positional initializer slot of an unsigned int member of
    /// a packed struct array, and both bounds in the declaring scope.
    pub fn packed_uint_member_with(
        &self,
        def: DefId,
        field: &str,
        mut bound: impl FnMut(OwnerRef<ExprId>) -> Option<i128>,
    ) -> Option<([u32; 2], usize, usize)> {
        let decl = def.declaration_origin(self.db).as_decl(self.db)?;
        if !decl.cont_id.data(self.db).declarator(decl.value).dimensions.is_empty() {
            return None;
        }
        let DataTy::PackedNamed(name, dimensions) = def.data_type(self.db)? else { return None };
        let &[Dimension::Range(left, right)] = dimensions.as_ref() else { return None };
        let element = normalize_data_ty(self.db, decl.cont_id, DataTy::Named(name));
        let mut ty = &element.ty;
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let Ty::Struct(id) = ty else { return None };
        let data = id.cont_id.data(self.db);
        let structure = data.struct_def(id.value);
        if structure.kind != StructKind::Struct || !structure.packed || structure.tagged
            || structure.members.len() > 64
        {
            return None;
        }
        let mut members = structure.members.iter().enumerate()
            .filter(|(_, member)| member.name.as_ref().is_some_and(|name| name.as_str() == field));
        let (slot, member) = members.next()?;
        if members.next().is_some() || !member.dimensions.is_empty() { return None; }
        let DataTy::Builtin(ty) = &member.ty.as_ref()?.value else { return None };
        if !matches!(ty.get(), BuiltinDataTy::Int { kind: IntKind::Int, signing: false }) {
            return None;
        }
        let left = u32::try_from(bound(decl.with_value(left))?).ok()?;
        let right = u32::try_from(bound(decl.with_value(right))?).ok()?;
        Some(([left, right], slot, structure.members.len()))
    }

    pub fn enum_member_packed_shape_with(
        &self,
        def: DefId,
        mut bound: impl FnMut(OwnerRef<ExprId>) -> Option<i128>,
    ) -> Option<(u64, bool)> {
        let DefOriginLoc::EnumMember { enum_id, .. } = def.declaration_origin(self.db).loc(self.db)
        else {
            return None;
        };
        self.enum_shape(*enum_id, &mut bound)
    }

    fn enum_shape(
        &self,
        enum_id: OwnerRef<EnumId>,
        bound: &mut impl FnMut(OwnerRef<ExprId>) -> Option<i128>,
    ) -> Option<(u64, bool)> {
        let data = enum_id.cont_id.data(self.db);
        let enumeration = data.enum_def(enum_id.value);
        if !enumeration.dimensions.is_empty() {
            return None;
        }
        let Some(base) = enumeration.base_ty.clone() else {
            return Some((32, true));
        };
        let resolved = normalize_data_ty(self.db, enum_id.cont_id, base);
        self.integer_shape(&resolved.ty, bound)
    }

    fn integer_shape(
        &self,
        mut ty: &Ty,
        bound: &mut impl FnMut(OwnerRef<ExprId>) -> Option<i128>,
    ) -> Option<(u64, bool)> {
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let Ty::Builtin(BuiltinTy::Data { id, .. }) = ty else {
            return None;
        };
        let signed = match id.get() {
            BuiltinDataTy::Int { signing, .. } | BuiltinDataTy::Vector { signing, .. } => *signing,
            _ => return None,
        };
        let width = packed_bit_width(self.db, ty).or_else(|| {
            packed_bit_width_using(ty, |owner, expr| bound(OwnerRef::new(owner, expr)))
        })?;
        Some((width, signed))
    }

    /// Bit coordinates in the packed receiver. Only flatten an unambiguous
    /// struct of integral fields. In particular, a union has overlapping bits.
    pub fn packed_member_range_with(
        &self,
        receiver: DefId,
        field: DefId,
        bound: impl FnMut(OwnerRef<ExprId>) -> Option<i128>,
    ) -> Option<([i32; 2], bool)> {
        self.packed_struct_selection(receiver, Some(field), bound)
    }

    /// The whole packed object has the same layout as its individual fields,
    /// including when the receiver is a process-local variable with no dump.
    pub fn packed_struct_shape_with(
        &self,
        receiver: DefId,
        bound: impl FnMut(OwnerRef<ExprId>) -> Option<i128>,
    ) -> Option<([i32; 2], bool)> {
        self.packed_struct_selection(receiver, None, bound)
    }

    fn packed_struct_selection(
        &self,
        receiver: DefId,
        field: Option<DefId>,
        mut bound: impl FnMut(OwnerRef<ExprId>) -> Option<i128>,
    ) -> Option<([i32; 2], bool)> {
        let declaration = receiver.declaration_origin(self.db).as_decl(self.db)?;
        if !declaration.cont_id.data(self.db).declarator(declaration.value).dimensions.is_empty() {
            return None;
        }
        let inferred = self.type_of_def(receiver);
        let mut ty = inferred.ty();
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let Ty::Struct(struct_id) = ty else { return None };
        let index = match field.map(|def| def.declaration_origin(self.db).loc(self.db)) {
            Some(DefOriginLoc::StructMember { struct_id: owner, index }) if owner == struct_id =>
                Some(*index as usize),
            Some(_) => return None,
            None => None,
        };
        self.packed_struct_layout(*struct_id, index, &mut bound, 32, &mut 4096)
    }

    fn packed_struct_layout(
        &self,
        struct_id: OwnerRef<StructId>,
        index: Option<usize>,
        bound: &mut impl FnMut(OwnerRef<ExprId>) -> Option<i128>,
        depth: u8,
        remaining: &mut usize,
    ) -> Option<([i32; 2], bool)> {
        // Bound both recursive declarations and repeated nested typedefs.
        let depth = depth.checked_sub(1)?;
        let data = struct_id.cont_id.data(self.db);
        let structure = data.struct_def(struct_id.value);
        if structure.kind != StructKind::Struct || !structure.packed || structure.tagged
            || structure.members.is_empty() || structure.members.len() > 256
        {
            return None;
        }
        *remaining = remaining.checked_sub(structure.members.len())?;
        let mut offset = 0u64;
        let mut selection = None;
        for (position, member) in structure.members.iter().enumerate().rev() {
            if !member.dimensions.is_empty() {
                return None;
            }
            let declared = member.ty.as_ref()?;
            let (element, count) = match &declared.value {
                DataTy::PackedNamed(name, dimensions) => {
                    let mut count = 1u64;
                    for dimension in dimensions {
                        let Dimension::Range(left, right) = dimension else { return None };
                        let left = i32::try_from(bound(declared.with_value(*left))?).ok()?;
                        let right = i32::try_from(bound(declared.with_value(*right))?).ok()?;
                        count = count.checked_mul(u64::from(left.abs_diff(right)) + 1)?;
                    }
                    (DataTy::Named(name.clone()), count)
                }
                element => (element.clone(), 1),
            };
            let resolved = normalize_data_ty(self.db, declared.cont_id, element);
            let mut ty = &resolved.ty;
            while let Ty::Alias { target, .. } = ty {
                ty = target;
            }
            let (width, signed) = match ty {
                Ty::Enum(def) => {
                    let DataTy::Enum(id) = def.data_type(self.db)? else { return None };
                    self.enum_shape(id, bound)?
                }
                Ty::Struct(nested) => {
                    let ([msb, _], signed) =
                        self.packed_struct_layout(*nested, None, bound, depth, remaining)?;
                    (u64::try_from(msb).ok()? + 1, signed)
                }
                _ => self.integer_shape(ty, bound)?,
            };
            let width = width.checked_mul(count)?;
            let end = offset.checked_add(width)?;
            if width == 0 || end > 4096 {
                return None;
            }
            if index == Some(position) {
                selection = Some(([(end - 1) as i32, offset as i32], signed));
            }
            offset = end;
        }
        if index.is_some() {
            selection
        } else {
            Some(([(offset - 1) as i32, 0], structure.signing.unwrap_or(false)))
        }
    }

    pub fn packed_signedness_of_def(&self, def: DefId) -> Option<bool> {
        let declaration = def.declaration_origin(self.db).as_decl(self.db)?;
        let data = declaration.cont_id.data(self.db);
        if !data.declarator(declaration.value).dimensions.is_empty() {
            return None;
        }
        let inferred = self.type_of_def(def);
        let mut ty = inferred.ty();
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        match ty {
            Ty::Builtin(BuiltinTy::Data { id, .. }) => match id.get() {
                BuiltinDataTy::Int { signing, .. } => Some(*signing),
                BuiltinDataTy::Vector { signing, dimensions, .. } if dimensions.len() <= 1 => {
                    Some(*signing)
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub fn package_packed_struct(&self, def: DefId) -> Option<DefId> {
        let declaration = def.declaration_origin(self.db).as_decl(self.db)?;
        if !declaration.cont_id.data(self.db).declarator(declaration.value).dimensions.is_empty() {
            return None;
        }
        let inferred = self.type_of_def(def);
        let mut ty = inferred.ty();
        let mut alias = None;
        while let Ty::Alias { typedef, target } = ty {
            alias = Some(*typedef);
            ty = target;
        }
        let Ty::Struct(structure) = ty else { return None };
        let typedef = alias?;
        if typedef.cont_id != structure.cont_id ||
            typedef.cont_id.module_kind(self.db) != Some(ModuleKind::Package) ||
            !structure.cont_id.data(self.db).struct_def(structure.value).packed
        {
            return None;
        }
        Some(DefId::from_source(self.db, DefOriginLoc::Typedef(typedef)))
    }

    /// For a single word index, indicate whether it leaves a packed vector.
    pub fn word_index_leaves_packed_vector(&self, def: DefId) -> Option<bool> {
        let declaration = def.declaration_origin(self.db).as_decl(self.db)?;
        let data = declaration.cont_id.data(self.db);
        let unpacked = match data.declarator(declaration.value).dimensions.as_slice() {
            [Some(Dimension::Range(_, _) | Dimension::Size(_))] => true,
            [] => false,
            _ => return None,
        };
        let inferred = self.type_of_def(def);
        let mut ty = inferred.ty();
        while let Ty::Alias { target, .. } = ty {
            ty = target;
        }
        let packed_dimensions = match ty {
            Ty::Builtin(BuiltinTy::Data { id, .. }) => match id.get() {
                BuiltinDataTy::Int { .. } => 1,
                BuiltinDataTy::Vector { dimensions, .. } => dimensions.len(),
                _ => 0,
            },
            _ => 0,
        };
        if unpacked {
            Some(packed_dimensions == 1)
        } else {
            (packed_dimensions == 2).then_some(true)
        }
    }

    pub fn type_of_subroutine_return(&self, subroutine: OwnerId) -> Type {
        match &self.db.subroutine(subroutine).kind {
            SubroutineKind::Function { return_ty: Some(return_ty) } => {
                normalize_data_ty(self.db, subroutine, return_ty.clone()).into()
            }
            SubroutineKind::Function { return_ty: None } | SubroutineKind::Task => Type::unknown(),
        }
    }

    pub fn members(&self, ty: &Type) -> Vec<Member> {
        members_of_ty(self.db, ty.ty())
            .into_iter()
            .map(|member| Member { name: member.name, ty: TyResult::new(member.ty).into() })
            .collect()
    }

    pub fn compatibility(&self, expected: &Type, candidate: &Type) -> Compatibility {
        compatibility(self.db, expected.ty(), candidate.ty())
    }

    pub fn is_typed_value(&self, ty: &Type) -> bool {
        is_typed_value(self.db, ty.ty())
    }

    pub fn display_source(&self, ty: &Type) -> Result<String, HirDisplayError> {
        ty.ty().display_source(self.db)
    }

    pub fn display_declaration(&self, ty: &Type) -> Result<Option<String>, HirDisplayError> {
        match ty.ty() {
            Ty::Unknown
            | Ty::Error
            | Ty::Void
            | Ty::Module(_)
            | Ty::GenerateBlock(_)
            | Ty::Block(_) => Ok(None),
            _ => self.display_source(ty).map(Some),
        }
    }
}
