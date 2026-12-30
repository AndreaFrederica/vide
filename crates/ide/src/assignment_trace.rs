use std::collections::VecDeque;

mod lookup;
mod primitive;
pub use primitive::PrimitiveTerminal;

use base_db::salsa;
use hir_def::{
    container::OwnerRef, def_id::DefId, owner::{OwnerId, OwnerKind},
    declaration::Declaration,
    expr::{Arg, BinaryOp, Expr, ExprId, PropertyExpr, SequenceExpr, UnaryOp, declarator::{DeclId, DeclaratorParent}},
    literal::Literal, module::{ModuleKind, modport::ModportSelection, port::{PortDirection, PortHeader, Ports}},
    stmt::{ForInit, StmtKind},
    subroutine::{SubroutineKind, SubroutinePortDir, SubroutinePortId}, symbol::{DefOrigin, DefOriginLoc},
    ty::{DriveStrength, NetKind, Strength, lower_drive_strength},
};
use hir_semantics::semantics::{Semantics, SemanticsImpl};
use hir_ty::TypeSystem;
use preproc_expand::compilation_plan::source_buffer_path;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use syntax::{
    SyntaxElement, SyntaxKind, SyntaxNode, SyntaxNodeExt, SyntaxTokenWithParent, TokenKind, WalkEvent,
    ast::{self, AstNode},
    has_name::HasName,
    has_text_range::HasTextRange,
    preproc::TokenOrigin,
    token::TokenKindExt,
};
use triomphe::Arc;
use utils::get::GetRef;
use vfs::FileId;

use crate::{
    FilePosition, FileRange,
    db::{SourceFileQueryKey, root_db::RootDb, workspace_symbol_index_db::WorkspaceSymbolIndexDb},
    definitions::DefinitionClass,
    references::{ReferenceCategory, access, search::resolve_source_range},
    semantic_index::ReferenceContext,
    semantic_target::{SemanticTarget, TargetIntent, resolve_semantic_target},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssignmentKind {
    Continuous,
    Primitive,
    Blocking,
    Nonblocking,
    Initialization,
    Force,
    Release,
    ProceduralAssign,
    Deassign,
    SubroutineCall,
    TaskInput,
}

impl AssignmentKind {
    fn is_procedural_override(self) -> bool {
        matches!(self, Self::Force | Self::Release | Self::ProceduralAssign | Self::Deassign)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AssignmentInputKind {
    Data,
    Control,
    Trigger(TriggerEdge),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TriggerEdge {
    Rising,
    Falling,
    Either,
    Change,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AssignmentInput {
    pub signal: DefId,
    pub kind: AssignmentInputKind,
    pub loop_index: Option<ProceduralLoopIndex<DefId>>,
    pub read_bit: Option<i32>,
    pub trigger_qualifier: Option<GuardExpression<DefId>>,
    pub location: FileRange,
    pub hierarchical: bool,
    pub hierarchical_path: Option<Vec<String>>,
    pub hierarchical_indices: Vec<(usize, AssignmentValue<DefId>)>,
    pub interface_operand: Option<InterfaceOperand>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(untagged, rename_all_fields = "camelCase")]
pub enum ProceduralLoopIndex<T> {
    Fixed { start: i32, end_exclusive: i32 },
    Parameter { start: i32, end_parameter: T },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct InterfaceOperand {
    formal: DefId,
    member: hir_def::Ident,
    pub path: String,
    index: Option<i32>,
    pub index_expression: Option<AssignmentValue<DefId>>,
    pub selection: ModportSelection,
    pub component: Option<[u32; 2]>,
}

impl InterfaceOperand {
    pub fn requires_range(&self) -> bool {
        self.selection == ModportSelection::Elaborated
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HierarchicalTarget {
    pub signal: DefId,
    pub location: FileRange,
    pub hierarchical_path: Option<Vec<String>>,
    pub hierarchical_indices: Vec<(usize, AssignmentValue<DefId>)>,
    pub interface_operand: Option<InterfaceOperand>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssignmentRelation {
    pub kind: AssignmentKind,
    pub primitive: Option<PrimitiveTerminal>,
    pub location: FileRange,
    pub process: Option<FileRange>,
    /// Immediately preceding conditional in the same sequential block as a memory load.
    pub preceding_runtime_guard: Option<FileRange>,
    pub macro_operator: Option<MacroOperator>,
    pub latch_process: bool,
    pub implicit_sensitivity_process: bool,
    pub targets: Vec<DefId>,
    pub hierarchical_targets: Vec<HierarchicalTarget>,
    pub inputs: Vec<AssignmentInput>,
    pub guards: Vec<AssignmentGuard>,
    pub case_entries: Vec<CaseEntry>,
    pub wait_entries: Vec<FileRange>,
    pub standalone_wait_entries: Vec<FileRange>,
    pub wait_predicates: Vec<(FileRange, GuardExpression<DefId>)>,
    pub generate_branches: Vec<GenerateBranch>,
    pub value: Option<AssignmentValue<DefId>>,
    pub word_read: Option<(DefId, AssignmentValue<DefId>)>,
    pub field_read: Option<(DefId, String)>,
    pub target_field: Option<(DefId, String)>,
    pub target_range: Option<[i32; 2]>,
    pub target_coordinates: Option<Vec<i32>>,
    pub target_index: Option<AssignmentValue<DefId>>,
    pub target_element_index: Option<AssignmentValue<DefId>>,
    pub target_indexed_part: Option<IndexedPartSelect>,
    pub has_unresolved_operands: bool,
    pub trigger_resolved: Option<bool>,
    pub delay_free_continuous: bool,
    pub continuous_drive_strength: Option<[u8; 2]>,
    pub continuous_delay_fs: Option<[u64; 3]>,
    pub continuous_variable_delay: Option<(DefId, u64)>,
    pub continuous_delay_expression: Option<(AssignmentValue<DefId>, u64)>,
    pub continuous_delay_tuple: Option<(Vec<AssignmentValue<DefId>>, u64)>,
    pub delayed_nonblocking_value: Option<(AssignmentValue<DefId>, u64)>,
    pub linear_write_order: Option<u32>,
    /// Nominal time from simulation start, for an unconditional initial prefix.
    pub initial_offset_fs: Option<u64>,
    pub initialization_at_start: bool,
    pub unresolved_control_only: bool,
    unresolved_effects: Vec<TraceLimit>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MacroOperator {
    pub name: String,
    pub source: FileRange,
    pub rewrite: Option<MacroRewrite>,
    pub wrapper_definitions: Vec<FileRange>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MacroRewrite {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub invocation: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub site: Option<MacroRewriteSite>,
    pub prefix: String,
    pub lhs: String,
    pub rhs: String,
    pub suffix: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MacroRewriteSite {
    pub process: usize,
    pub statement: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenerateLabel {
    pub name: String,
    pub source: FileRange,
    pub block_end: Option<utils::line_index::TextSize>,
    pub unique_line: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GenerateBranch {
    pub selected: Option<GenerateLabel>,
    pub alternatives: Vec<GenerateLabel>,
    pub loop_scope: bool,
    pub loop_variable: Option<String>,
    pub loop_test: Option<GenerateLoopTest>,
    pub lone_if_condition: Option<AssignmentValue<usize>>,
    pub selected_if_condition: Option<AssignmentValue<usize>>,
    /// Indices in the condition are local to this list. Elaboration constants
    /// do not consume the waveform dependency budget.
    pub condition_parameters: Vec<GenerateParameter>,
    pub case_without_default: Option<GenerateCaseMatch>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenerateParameter {
    pub name: String,
    pub declaration: FileRange,
    pub packed_dimensions: Option<Vec<[i32; 2]>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenerateLoopTest {
    pub initial: i32,
    pub condition: AssignmentValue<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenerateCaseMatch {
    pub selector: AssignmentValue<usize>,
    pub labels: Vec<AssignmentValue<usize>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "op", content = "args", rename_all = "camelCase")]
pub enum AssignmentValue<T> {
    Signal(T),
    ScopedSignal(T, u32),
    ScopedSelect(T, u32, i32, i32),
    ScopedComponent(T, u32, u32, Option<[i32; 2]>),
    GenerateIndex(String),
    UnsignedBit(bool),
    FillBit(bool),
    FillUnknown(char),
    Literal(String, bool),
    /// Fixed unsigned 32-bit values in increasing subscript order.
    UnsignedLookup(T, u32, Vec<u32>),
    Select(T, i32, i32),
    PackedCoordinateSelect(T, Vec<i32>),
    PackedIndexedSelect(T, Vec<Self>),
    PackedPartSelect(T, Vec<Self>, Option<Vec<[i32; 2]>>, Box<Self>, IndexedPartSelect),
    PackedBoundSelect(T, Vec<Self>, Option<Vec<[i32; 2]>>, Box<Self>, Box<Self>),
    BoundSelect(T, Box<Self>, Box<Self>),
    BitSelect(T, Box<Self>),
    IndexedPartSelect(T, Box<Self>, IndexedPartSelect),
    Concat(Vec<Self>),
    BoundRepeat(Box<Self>, Box<Self>),
    Slice(Box<Self>, i32, i32),
    Cast(Option<u32>, bool, bool, Box<Self>),
    Unary(ValueUnary, Box<Self>),
    Binary(ValueBinary, Box<Self>, Box<Self>),
    Conditional(Box<Self>, Box<Self>, Box<Self>),
    Membership(Box<Self>, Vec<Vec<Self>>, [usize; 2]),
    CaseMatch(Box<Self>, Vec<Vec<Self>>, [usize; 2], CaseMatchKind),
    TypeShape(u32, bool),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CaseMatchKind {
    Equal,
    WildcardZ,
    WildcardX,
    Inside,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct IndexedPartSelect {
    pub width: u32,
    pub ascending_indices: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ValueUnary {
    BitNot,
    Negate,
    Not,
    ReduceAnd,
    ReduceOr,
    ReduceXor,
    Clog2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ValueBinary {
    BitAnd,
    BitOr,
    BitXor,
    And,
    Or,
    Equal,
    NotEqual,
    CaseEqual,
    CaseNotEqual,
    CaseItemEqual,
    CaseItemZ,
    CaseItemX,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Add,
    Subtract,
    Multiply,
    Divide,
    Modulo,
    ShiftLeft,
    ShiftRight,
    ArithmeticShiftRight,
}

impl<T> AssignmentValue<T> {
    pub fn try_map<U>(self, convert: &impl Fn(T) -> Option<U>) -> Option<AssignmentValue<U>> {
        Some(match self {
            Self::Signal(value) => AssignmentValue::Signal(convert(value)?),
            Self::ScopedSignal(value, offset) => {
                AssignmentValue::ScopedSignal(convert(value)?, offset)
            }
            Self::ScopedSelect(value, offset, left, right) => {
                AssignmentValue::ScopedSelect(convert(value)?, offset, left, right)
            }
            Self::ScopedComponent(value, offset, component, range) => {
                AssignmentValue::ScopedComponent(convert(value)?, offset, component, range)
            }
            Self::GenerateIndex(name) => AssignmentValue::GenerateIndex(name),
            Self::UnsignedBit(value) => AssignmentValue::UnsignedBit(value),
            Self::FillBit(value) => AssignmentValue::FillBit(value),
            Self::FillUnknown(value) => AssignmentValue::FillUnknown(value),
            Self::Literal(bits, signed) => AssignmentValue::Literal(bits, signed),
            Self::UnsignedLookup(selector, start, rows) => {
                AssignmentValue::UnsignedLookup(convert(selector)?, start, rows)
            }
            Self::Select(value, left, right) => {
                AssignmentValue::Select(convert(value)?, left, right)
            }
            Self::PackedCoordinateSelect(value, coordinates) => {
                AssignmentValue::PackedCoordinateSelect(convert(value)?, coordinates)
            }
            Self::PackedIndexedSelect(value, coordinates) => AssignmentValue::PackedIndexedSelect(
                convert(value)?, coordinates.into_iter()
                    .map(|coordinate| coordinate.try_map(convert)).collect::<Option<_>>()?,
            ),
            Self::PackedPartSelect(value, prefix, dimensions, index, part) =>
                AssignmentValue::PackedPartSelect(
                    convert(value)?,
                    prefix.into_iter().map(|coordinate| coordinate.try_map(convert)).collect::<Option<_>>()?,
                    dimensions,
                    Box::new(index.try_map(convert)?),
                    part,
                ),
            Self::BoundSelect(value, left, right) => AssignmentValue::BoundSelect(
                convert(value)?, Box::new(left.try_map(convert)?), Box::new(right.try_map(convert)?),
            ),
            Self::PackedBoundSelect(value, prefix, dimensions, left, right) =>
                AssignmentValue::PackedBoundSelect(
                    convert(value)?,
                    prefix.into_iter().map(|coordinate| coordinate.try_map(convert)).collect::<Option<_>>()?,
                    dimensions,
                    Box::new(left.try_map(convert)?),
                    Box::new(right.try_map(convert)?),
                ),
            Self::BitSelect(value, index) => {
                AssignmentValue::BitSelect(convert(value)?, Box::new(index.try_map(convert)?))
            }
            Self::IndexedPartSelect(value, index, part) => {
                AssignmentValue::IndexedPartSelect(convert(value)?, Box::new(index.try_map(convert)?), part)
            }
            Self::Concat(parts) => AssignmentValue::Concat(
                parts.into_iter().map(|part| part.try_map(convert)).collect::<Option<_>>()?,
            ),
            Self::BoundRepeat(count, part) => AssignmentValue::BoundRepeat(
                Box::new(count.try_map(convert)?), Box::new(part.try_map(convert)?),
            ),
            Self::Slice(value, left, right) => {
                AssignmentValue::Slice(Box::new(value.try_map(convert)?), left, right)
            }
            Self::Cast(width, signed, two_state, value) => {
                AssignmentValue::Cast(width, signed, two_state, Box::new(value.try_map(convert)?))
            }
            Self::Unary(op, value) => AssignmentValue::Unary(op, Box::new(value.try_map(convert)?)),
            Self::Binary(op, left, right) => AssignmentValue::Binary(
                op,
                Box::new(left.try_map(convert)?),
                Box::new(right.try_map(convert)?),
            ),
            Self::Conditional(condition, yes, no) => AssignmentValue::Conditional(
                Box::new(condition.try_map(convert)?),
                Box::new(yes.try_map(convert)?),
                Box::new(no.try_map(convert)?),
            ),
            Self::Membership(selector, labels, span) => AssignmentValue::Membership(
                Box::new(selector.try_map(convert)?),
                labels
                    .into_iter()
                    .map(|label| label.into_iter().map(|value| value.try_map(convert)).collect())
                    .collect::<Option<_>>()?,
                span,
            ),
            Self::CaseMatch(selector, labels, span, kind) => AssignmentValue::CaseMatch(
                Box::new(selector.try_map(convert)?),
                labels
                    .into_iter()
                    .map(|label| label.into_iter().map(|value| value.try_map(convert)).collect())
                    .collect::<Option<_>>()?,
                span,
                kind,
            ),
            Self::TypeShape(width, signed) => AssignmentValue::TypeShape(width, signed),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssignmentGuard {
    pub location: FileRange,
    pub case_selector: Option<FileRange>,
    pub taken_when_true: bool,
    pub expression: Option<GuardExpression<DefId>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaseEntry {
    pub selector: FileRange,
    pub body: FileRange,
    pub default_branch: bool,
    pub wrap_block: bool,
    pub module_read: bool,
    pub local_capture_scope: Option<FileRange>,
    pub local_capture_if_predicates: Vec<FileRange>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "op", content = "args", rename_all = "camelCase")]
pub enum GuardExpression<T> {
    Signal(T),
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Value(AssignmentValue<T>),
}

impl<T> GuardExpression<T> {
    pub fn try_map<U>(self, convert: &impl Fn(T) -> Option<U>) -> Option<GuardExpression<U>> {
        Some(match self {
            Self::Signal(value) => GuardExpression::Signal(convert(value)?),
            Self::Value(value) => GuardExpression::Value(value.try_map(convert)?),
            Self::Not(value) => GuardExpression::Not(Box::new(value.try_map(convert)?)),
            Self::And(left, right) => GuardExpression::And(
                Box::new(left.try_map(convert)?),
                Box::new(right.try_map(convert)?),
            ),
            Self::Or(left, right) => GuardExpression::Or(
                Box::new(left.try_map(convert)?),
                Box::new(right.try_map(convert)?),
            ),
        })
    }
}

/// Direct assignment relationships in the file containing the query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileSignalRelations {
    pub signal: DefId,
    pub drivers: Vec<AssignmentRelation>,
    pub loads: Vec<AssignmentRelation>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraceDirection {
    Drivers,
    Loads,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TraceBudget {
    pub max_depth: usize,
    pub max_signals: usize,
    pub max_assignments: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceLimit {
    HierarchicalLoad(FileRange, Option<InterfaceArrayAccess>),
    HierarchicalWrite(FileRange, Option<InterfaceArrayAccess>),
    ProceduralOverride(FileRange),
    SubroutineEffects(FileRange),
    RuntimeInput(FileRange),
    ProceduralLoop(FileRange),
    ProceduralTiming(FileRange),
    VirtualInterfaceBinding(FileRange),
    UpdateEvaluation(FileRange),
    Depth,
    Signals,
    Assignments,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InterfaceArrayAccess {
    pub formal: FileRange,
    pub member_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceFrontier {
    pub signal: DefId,
    pub reason: TraceLimit,
}

/// Reachable assignment relationships within one source file.
///
/// Coverage is limited to the assignment forms collected in this module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileAssignmentTrace {
    pub root: DefId,
    pub direction: TraceDirection,
    pub signals: Vec<TraceSignal>,
    pub assignments: Vec<AssignmentRelation>,
    pub frontier: Vec<TraceFrontier>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceSignal {
    pub def: DefId,
    pub name: String,
    pub declaration: Option<FileRange>,
    pub port_redeclarations: Vec<FileRange>,
    pub signed: Option<bool>,
    pub plain_resolved_net: bool,
    pub packed_range: Option<[i32; 2]>,
    pub packed_dimensions: Option<Vec<[i32; 2]>>,
    pub packed_dimension_count: Option<usize>,
    pub packed_element_range: Option<[i32; 2]>,
    pub named_packed_array: bool,
    pub packed_struct: Option<FileRange>,
    pub lexical_scope: Vec<String>,
    pub procedural_loop_variable: bool,
    pub enum_value: Option<TraceEnumValue>,
    pub enum_value_unavailable: Option<bool>,
    pub package_parameter_value: Option<TraceEnumValue>,
    pub package_parameter_value_unavailable: Option<bool>,
    pub instance_parameter: Option<bool>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct HierarchicalReferenceModule {
    pub name: String,
    pub declaration: FileRange,
}

#[derive(Default)]
pub struct HierarchicalReferenceModules {
    pub modules: Vec<HierarchicalReferenceModule>,
    pub truncated: bool,
}

pub(crate) fn hierarchical_reference_modules(
    db: &RootDb,
    root: DefId,
    signals: &[TraceSignal],
    direction: TraceDirection,
) -> FxHashMap<DefId, HierarchicalReferenceModules> {
    const MAX_MODULES: usize = 64;
    let category = match direction {
        TraceDirection::Drivers => ReferenceCategory::WRITE,
        TraceDirection::Loads => ReferenceCategory::READ,
    };
    let hierarchy = trace_hierarchy(db);
    let mut qualifiers = FxHashMap::<&str, FxHashSet<hir_def::Ident>>::default();
    for signal in signals {
        let names = qualifiers.entry(signal.name.as_str()).or_default();
        let mut owner = signal.def.declaration_origin(db).container_id(db);
        while owner.kind(db) != OwnerKind::Module {
            let Some(parent) = owner.parent(db) else { break };
            owner = parent;
        }
        if let Some(module) = owner.name(db) {
            names.extend(hierarchy.instances.get(&module).into_iter().flatten().cloned());
            names.insert(module);
        }
    }
    let root_name = signals.iter().find(|signal| signal.def == root).map(|signal| signal.name.as_str());
    let mut results: FxHashMap<_, HierarchicalReferenceModules> = signals
        .iter()
        .map(|signal| (signal.def, HierarchicalReferenceModules::default()))
        .collect();
    for &file_id in db.indexed_source_files().iter() {
        db.unwind_if_revision_cancelled();
        let index = trace_file_names(db, SourceFileQueryKey::new(db, file_id));
        // Short references to intermediate signals can come from a sibling
        // module. Exclude ordinary struct fields before resolving AST tokens.
        let relevant = |name: &str, qualifier: Option<&hir_def::Ident>| {
            qualifiers.get(name).is_some_and(|names| {
                root_name == Some(name) || qualifier.is_none_or(|q| names.contains(q))
            })
        };
        if !index.references.iter().any(|(name, qualifier)| relevant(name.as_str(), qualifier.as_ref())) {
            continue;
        }
        let tree = db.parse(file_id.into());
        // Macro-emitted names can share offsets with other syntax tokens.
        // Resolve the actual AST token instead of looking it up by offset.
        for event in tree.root().elem_preorder() {
            let WalkEvent::Enter(SyntaxElement::Node(node)) = event else { continue };
            let Some((name, token, qualifier)) = dotted_reference(node) else { continue };
            db.unwind_if_revision_cancelled();
            if !relevant(name.as_str(), qualifier.as_ref()) {
                continue;
            }
            let Some(DefinitionClass::Definition(def)) = trace_definition(db, &[], file_id, token)
            else { continue };
            let Some(result) = results.get_mut(&def) else { continue };
            if result.truncated
                || !access::classify(db, file_id, def, token, &ReferenceContext::Plain).contains(category)
            {
                continue;
            }
            let Some(module) = syntax::SyntaxAncestors::start_from(token.parent)
                .find_map(ast::ModuleDeclaration::cast)
            else { continue };
            let Some(name) = module.name() else { continue };
            let Some(range) = (SyntaxTokenWithParent {
                parent: module.header().syntax(),
                tok: name,
            }).text_range() else { continue };
            let module = HierarchicalReferenceModule {
                name: name.raw_text().trim().trim_start_matches('\\').to_owned(),
                declaration: FileRange { file_id, range },
            };
            if result.modules.contains(&module) {
                continue;
            }
            if result.modules.len() >= MAX_MODULES {
                result.truncated = true;
                continue;
            }
            result.modules.push(module);
        }
    }
    results.retain(|def, result| *def == root || !result.modules.is_empty());
    for result in results.values_mut() {
        result.modules.sort_by_key(|module| (module.declaration.file_id, module.declaration.range.start()));
    }
    results
}

#[derive(Debug, Default, PartialEq, Eq)]
struct TraceFileNames {
    references: FxHashSet<(hir_def::Ident, Option<hir_def::Ident>)>,
    instances: Vec<(hir_def::Ident, hir_def::Ident, hir_def::Ident)>,
}

#[derive(Debug, Default, PartialEq, Eq)]
struct TraceHierarchy {
    parents: FxHashMap<hir_def::Ident, FxHashSet<hir_def::Ident>>,
    instances: FxHashMap<hir_def::Ident, FxHashSet<hir_def::Ident>>,
}

#[salsa::tracked(returns(clone))]
fn trace_hierarchy(db: &dyn WorkspaceSymbolIndexDb) -> Arc<TraceHierarchy> {
    let mut hierarchy = TraceHierarchy::default();
    for &file in db.indexed_source_files().iter() {
        let index = trace_file_names(db, SourceFileQueryKey::new(db, file));
        for (parent, module, instance) in &index.instances {
            hierarchy.parents.entry(module.clone()).or_default().insert(parent.clone());
            hierarchy.instances.entry(module.clone()).or_default().insert(instance.clone());
        }
    }
    Arc::new(hierarchy)
}

#[salsa::tracked(returns(clone))]
fn trace_file_names(
    db: &dyn WorkspaceSymbolIndexDb,
    key: SourceFileQueryKey,
) -> Arc<TraceFileNames> {
    let tree = db.parse(key.file_id(db).into());
    let mut index = TraceFileNames::default();
    for event in tree.root().elem_preorder() {
        let WalkEvent::Enter(SyntaxElement::Node(node)) = event else { continue };
        if let Some((name, _, qualifier)) = dotted_reference(node) {
            index.references.insert((name, qualifier));
        }
        let Some(instantiation) = ast::HierarchyInstantiation::cast(node) else { continue };
        let Some(module) = hir_def::lower_ident_opt(instantiation.type_()) else { continue };
        let Some(parent) = syntax::SyntaxAncestors::start_from(node)
            .find_map(ast::ModuleDeclaration::cast)
            .and_then(|module| hir_def::lower_ident_opt(module.name()))
        else { continue };
        for instance in instantiation.instances().children() {
            if let Some(name) = hir_def::lower_ident_opt(instance.decl().and_then(|decl| decl.name())) {
                index.instances.push((parent.clone(), module.clone(), name));
            }
        }
    }
    Arc::new(index)
}

fn dotted_reference(
    node: SyntaxNode<'_>,
) -> Option<(hir_def::Ident, SyntaxTokenWithParent<'_>, Option<hir_def::Ident>)> {
    let name = ast::ScopedName::cast(node)?;
    if name.separator()?.kind() != TokenKind::DOT {
        return None;
    }
    let ast::Name::IdentifierName(right) = name.right() else { return None };
    let tok = right.identifier()?;
    let qualifier = match name.left() {
        ast::Name::IdentifierName(left) => hir_def::lower_ident_opt(left.identifier()),
        ast::Name::IdentifierSelectName(left) => hir_def::lower_ident_opt(left.identifier()),
        _ => None,
    };
    let ident = hir_def::lower_ident_opt(Some(tok))?;
    Some((ident, SyntaxTokenWithParent { parent: right.syntax(), tok }, qualifier))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceEnumValue {
    pub bits: String,
    pub signed: bool,
}

#[derive(Debug, Default, PartialEq, Eq)]
struct FileAssignmentIndex {
    assignments: Vec<AssignmentRelation>,
    drivers: FxHashMap<DefId, Vec<usize>>,
    loads: FxHashMap<DefId, Vec<usize>>,
}

type GenericInterfaceTypes = [(DefId, DefId, Option<hir_def::Ident>)];
pub type GenericInterfaceSource = (FilePosition, FilePosition, Option<String>);

fn resolve_interface_members(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    formal: DefId,
    member: &hir_def::Ident,
) -> Option<Vec<(DefId, ModportSelection)>> {
    if let Some((_, interface, modport)) = bindings.iter().find(|(port, _, _)| *port == formal) {
        hir_def::pathres::resolve_generic_interface_operand(db, formal, *interface, modport.as_ref(), member)
    } else {
        hir_def::pathres::resolve_interface_operand(db, formal, member)
    }
}

impl FileAssignmentIndex {
    fn insert(&mut self, relation: AssignmentRelation) {
        let index = self.assignments.len();
        for &signal in &relation.targets {
            self.drivers.entry(signal).or_default().push(index);
        }
        let mut seen = FxHashSet::default();
        for input in &relation.inputs {
            if seen.insert(input.signal) {
                self.loads.entry(input.signal).or_default().push(index);
            }
        }
        self.assignments.push(relation);
    }

    fn lookup(&self, map: &FxHashMap<DefId, Vec<usize>>, signal: DefId) -> Vec<AssignmentRelation> {
        map.get(&signal).into_iter().flatten().map(|&id| self.assignments[id].clone()).collect()
    }
}

pub(crate) fn file_signal_relations(
    db: &RootDb,
    position: FilePosition,
) -> Option<FileSignalRelations> {
    let signal = resolve_signal(db, position)?;
    let index = file_assignment_index(db, SourceFileQueryKey::new(db, position.file_id), Vec::new(), None)?;
    Some(FileSignalRelations {
        signal,
        drivers: index.lookup(&index.drivers, signal),
        loads: index.lookup(&index.loads, signal),
    })
}

pub(crate) fn trace_file_assignments(
    db: &RootDb,
    position: FilePosition,
    direction: TraceDirection,
    budget: TraceBudget,
    interface_member: Option<&str>,
) -> Option<FileAssignmentTrace> {
    trace_bound_assignments(db, position, direction, budget, interface_member.map(|member| (member, None)), &[])
}

pub(crate) fn trace_bound_assignments(
    db: &RootDb,
    position: FilePosition,
    direction: TraceDirection,
    budget: TraceBudget,
    interface_member: Option<(&str, Option<&str>)>,
    interface_types: &[GenericInterfaceSource],
) -> Option<FileAssignmentTrace> {
    let mut bindings = interface_types
        .iter()
        .filter_map(|(formal, interface, actual_modport)| {
            let formal = resolve_definition(db, *formal)?;
            let (_, named, modport) = formal.interface_port(db)?;
            let interface = resolve_definition(db, *interface)?;
            (named.is_none() && modport.is_none() && interface.kind(db) == hir_def::symbol::DefKind::Interface)
                .then(|| (formal, interface, actual_modport.as_deref().map(hir_def::Ident::new)))
        })
        .collect::<Vec<_>>();
    bindings.sort_unstable();
    bindings.dedup();
    if bindings.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return None;
    }
    let selection = if let Some((member, backing)) = interface_member {
        let formal = resolve_definition(db, position)?;
        let (index, member) = if let Some(element) = member.strip_prefix('[') {
            let (index, member) = element.split_once("].")?;
            (Some(index.parse::<i32>().ok()?), member)
        } else {
            (None, member)
        };
        let member = hir_def::Ident::new(member);
        let members = resolve_interface_members(db, &bindings, formal, &member)?;
        let root = if let Some(backing) = backing {
            let mut matches = members.into_iter().filter_map(|(signal, _)| {
                (signal.name(db)?.as_str() == backing).then_some(signal)
            });
            let root = matches.next()?;
            if matches.any(|other| other != root) {
                return None;
            }
            root
        } else {
            let [(root, _)] = members.as_slice() else { return None; };
            *root
        };
        Some((root, formal, member, index))
    } else {
        None
    };
    let root = match &selection {
        Some((root, _, _, _)) => *root,
        None => resolve_signal(db, position)?,
    };
    let index = file_assignment_index(db, SourceFileQueryKey::new(db, position.file_id), bindings, None)?;
    let relations = match direction {
        TraceDirection::Drivers => &index.drivers,
        TraceDirection::Loads => &index.loads,
    };
    let mut trace = FileAssignmentTrace {
        root,
        direction,
        signals: Vec::new(),
        assignments: Vec::new(),
        frontier: Vec::new(),
    };
    let mut queued = FxHashSet::from_iter([root]);
    let mut emitted_signals = FxHashSet::from_iter([root]);
    let mut pending = VecDeque::from([(root, 0)]);
    let mut included = FxHashSet::default();
    let mut omitted = Vec::new();
    while let Some((signal, depth)) = pending.pop_front() {
        db.unwind_if_revision_cancelled();
        let Some(ids) = relations.get(&signal) else {
            continue;
        };
        for &id in ids {
            if included.contains(&id) {
                continue;
            }
            let relation = &index.assignments[id];
            if let Some((_, formal, member, index)) = selection.as_ref().filter(|_| signal == root) {
                let matches = |operand: Option<&InterfaceOperand>| {
                    operand.is_some_and(|operand| {
                        operand.formal == *formal
                            && operand.member == *member
                            && (operand.index == *index && operand.index_expression.is_none()
                                || index.is_some() && operand.index_expression.is_some())
                    })
                };
                let relevant = match direction {
                    TraceDirection::Drivers => relation.hierarchical_targets.iter().any(|target| {
                        target.signal == signal && matches(target.interface_operand.as_ref())
                    }),
                    TraceDirection::Loads => relation.inputs.iter().any(|input| {
                        input.signal == signal && matches(input.interface_operand.as_ref())
                    }),
                };
                if !relevant {
                    continue;
                }
            } else if direction == TraceDirection::Drivers
                && relation.hierarchical_targets.iter().any(|target| target.signal == signal)
                && !relation.hierarchical_targets.iter().any(|target| {
                    target.signal == signal
                        && target.location.file_id == position.file_id
                        && target.location.range.contains(position.offset)
                })
            {
                for target in
                    relation.hierarchical_targets.iter().filter(|target| target.signal == signal)
                {
                    let stop = TraceFrontier {
                        signal,
                        reason: TraceLimit::HierarchicalWrite(
                            target.location,
                            interface_array_access(db, target.interface_operand.as_ref()),
                        ),
                    };
                    if !trace.frontier.contains(&stop) {
                        trace.frontier.push(stop);
                    }
                }
                continue;
            } else if direction == TraceDirection::Loads
                && !relation
                    .inputs
                    .iter()
                    .any(|input| input.signal == signal && !input.hierarchical)
            {
                for input in relation
                    .inputs
                    .iter()
                    .filter(|input| input.signal == signal && input.hierarchical)
                {
                    let stop = TraceFrontier {
                        signal,
                        reason: TraceLimit::HierarchicalLoad(
                            input.location,
                            interface_array_access(db, input.interface_operand.as_ref()),
                        ),
                    };
                    if !trace.frontier.contains(&stop) {
                        trace.frontier.push(stop);
                    }
                }
                continue;
            }
            let new_signals = relation
                .targets
                .iter()
                .copied()
                .chain(relation.inputs.iter().map(|input| input.signal))
                .filter(|signal| !emitted_signals.contains(signal))
                .collect::<FxHashSet<_>>();
            let connected = match direction {
                TraceDirection::Drivers => relation
                    .inputs
                    .iter()
                    .filter(|input| !input.hierarchical)
                    .map(|input| input.signal)
                    .collect::<Vec<_>>(),
                TraceDirection::Loads => relation
                    .targets
                    .iter()
                    .copied()
                    .filter(|target| {
                        !relation
                            .hierarchical_targets
                            .iter()
                            .any(|operand| operand.signal == *target)
                    })
                    .collect(),
            };
            let limit = if depth >= budget.max_depth {
                Some(TraceLimit::Depth)
            } else if trace.assignments.len() >= budget.max_assignments {
                Some(TraceLimit::Assignments)
            } else if emitted_signals.len() + new_signals.len() > budget.max_signals.max(1) {
                Some(TraceLimit::Signals)
            } else {
                None
            };
            if let Some(reason) = limit {
                omitted.push((id, TraceFrontier { signal, reason }));
                continue;
            }
            included.insert(id);
            emitted_signals.extend(new_signals);
            trace.assignments.push(relation.clone());
            if relation.kind.is_procedural_override() {
                trace.frontier.push(TraceFrontier {
                    signal,
                    reason: TraceLimit::ProceduralOverride(relation.location),
                });
            }
            trace.frontier.extend(
                relation.unresolved_effects.iter().cloned().map(|reason| TraceFrontier { signal, reason }),
            );
            for next in connected {
                if queued.insert(next) {
                    pending.push_back((next, depth + 1));
                }
            }
        }
    }
    for (id, frontier) in omitted {
        if !included.contains(&id) && !trace.frontier.contains(&frontier) {
            trace.frontier.push(frontier);
        }
    }
    let mut signals = emitted_signals.into_iter().collect::<Vec<_>>();
    signals.sort_unstable();
    trace.signals = signals.into_iter().map(|def| trace_signal(db, def)).collect();
    Some(trace)
}

pub(crate) fn module_assignments(
    db: &RootDb,
    file_id: FileId,
    module: &str,
    budget: TraceBudget,
    hierarchical_only: bool,
) -> Option<(Vec<TraceSignal>, Vec<AssignmentRelation>, bool)> {
    let index = file_assignment_index(
        db, SourceFileQueryKey::new(db, file_id), Vec::new(), Some(module.to_owned()),
    )?;
    let mut signals = FxHashSet::default();
    let mut assignments = Vec::new();
    let mut truncated = false;
    for relation in &index.assignments {
        db.unwind_if_revision_cancelled();
        if hierarchical_only
            && !relation.inputs.iter().any(|input| input.hierarchical_path.is_some())
            && !relation.hierarchical_targets.iter().any(|target| target.hierarchical_path.is_some())
        {
            continue;
        }
        if assignments.len() >= budget.max_assignments {
            truncated = true;
            break;
        }
        let new_signals = relation.targets.iter().copied()
            .chain(relation.inputs.iter().map(|input| input.signal))
            .filter(|signal| !signals.contains(signal))
            .collect::<FxHashSet<_>>();
        if signals.len() + new_signals.len() > budget.max_signals {
            truncated = true;
            continue;
        }
        signals.extend(new_signals);
        assignments.push(relation.clone());
    }
    let mut signals = signals.into_iter().collect::<Vec<_>>();
    signals.sort_unstable();
    Some((signals.into_iter().map(|def| trace_signal(db, def)).collect(), assignments, truncated))
}

fn packed_enum_array(
    db: &dyn WorkspaceSymbolIndexDb,
    def: DefId,
) -> Option<(Option<[i32; 2]>, [i32; 2])> {
    let mut remaining = 1024;
    TypeSystem::new(db).packed_enum_array_with(def, |expr| packed_bound(db, expr, 32, &mut remaining))
}

// A named element such as `T [0:Stages]` can acquire additional axes from
// the type argument at each instance. Preserve the subscript for elaboration.
fn named_packed_array(db: &dyn WorkspaceSymbolIndexDb, def: DefId) -> bool {
    use hir_def::expr::data_ty::{DataTy, Dimension};
    let Some(DataTy::PackedNamed(_, dimensions)) = def.data_type(db) else {
        return false;
    };
    if dimensions.is_empty() || !dimensions.iter().all(|dim| matches!(dim, Dimension::Range(..))) {
        return false;
    }
    let Some(decl) = def.declaration_origin(db).as_decl(db) else { return false };
    decl.cont_id.data(db).declarator(decl.value).dimensions.is_empty()
        && parameter_declarator(db, def).is_none()
}

fn trace_signal(db: &dyn WorkspaceSymbolIndexDb, def: DefId) -> TraceSignal {
    let types = TypeSystem::new(db);
    let origin = def.declaration_origin(db);
    let source_location = |declaration: DefOrigin| {
        let source = declaration.name_range(db)?;
        let (file_id, range) = resolve_source_range(db, source.file_id, source.value)?;
        Some(FileRange { file_id, range })
    };
    // A non-ANSI port can have a separate wire/reg declaration. A simulator
    // may use that declaration as the source location for the very same net.
    let port_redeclarations = if def.is_non_ansi_port(db) {
        def.declaration_origins(db)
            .into_iter()
            .filter(|&other| other != origin)
            .filter_map(source_location)
            .collect()
    } else {
        Vec::new()
    };
    let (packed_dimensions, packed_dimension_count, packed_element_range) = match packed_enum_array(db, def) {
        Some((Some(outer), inner)) => (Some(vec![outer, inner]), None, None),
        Some((None, inner)) => (None, Some(2), Some(inner)),
        None => {
            let dimensions = types.literal_packed_dimensions_of_def(def)
                .filter(|dimensions| dimensions.len() > 1);
            let count = dimensions.is_none()
                .then(|| types.packed_dimension_count_of_def(def).filter(|count| *count > 1)).flatten();
            (dimensions, count, None)
        }
    };
    let enum_value = trace_enum_value(db, def);
    let enum_value_unavailable = (enum_value.is_none()
        && matches!(def.declaration_origin(db).loc(db), DefOriginLoc::EnumMember { .. }))
        .then_some(true);
    let parameter = parameter_declarator(db, def).is_some();
    let in_package = def.declaration_origin(db).container_id(db).module_kind(db) == Some(ModuleKind::Package);
    let package_parameter = parameter && in_package;
    let package_parameter_value = package_parameter.then(|| {
        let value = package_parameter_value(db, def, 32, &mut 1024)?;
        let width = value.width;
        let bits = value.bits_at(width)?;
        Some(TraceEnumValue { bits: format!("{bits:0width$b}"), signed: value.signed })
    }).flatten();
    let package_parameter_value_unavailable =
        (package_parameter && package_parameter_value.is_none()).then_some(true);
    let mut remaining = 1024;
    let structure = types.packed_struct_shape_with(def, |expr| {
        packed_bound(db, expr, 32, &mut remaining)
    });
    TraceSignal {
        def,
        signed: structure.map(|(_, signed)| signed).or_else(|| types.packed_signedness_of_def(def)),
        plain_resolved_net: undelayed_continuous_target(db, def, true),
        packed_range: structure.map(|(range, _)| range).or_else(|| types.literal_packed_range_of_def(def)),
        named_packed_array: packed_dimensions.is_none() && packed_dimension_count.is_none()
            && named_packed_array(db, def),
        packed_dimensions,
        packed_dimension_count,
        packed_element_range,
        enum_value,
        enum_value_unavailable,
        package_parameter_value,
        package_parameter_value_unavailable,
        instance_parameter: (parameter && !in_package).then_some(true),
        lexical_scope: trace_lexical_scope(db, def),
        procedural_loop_variable: origin.as_decl(db).is_some_and(|decl| {
            let body = decl.cont_id.data(db);
            let DeclaratorParent::StmtId(stmt) = body.declarator(decl.value).parent else {
                return false;
            };
            matches!(&body.stmt(stmt).kind, StmtKind::For { inits: ForInit::Init(inits), .. }
                if inits.iter().any(|(_, id)| *id == decl.value))
        }),
        packed_struct: types.package_packed_struct(def).and_then(|typedef| {
            let source = typedef.declaration_origin(db).name_range(db)?;
            let (file_id, range) = resolve_source_range(db, source.file_id, source.value)?;
            Some(FileRange { file_id, range })
        }),
        name: def.name(db).map(|name| name.to_string()).unwrap_or_default(),
        declaration: source_location(origin),
        port_redeclarations,
    }
}

fn trace_enum_value(db: &dyn WorkspaceSymbolIndexDb, def: DefId) -> Option<TraceEnumValue> {
    trace_enum_value_at(db, def, 32, &mut 1024)
}

fn trace_enum_value_at(
    db: &dyn WorkspaceSymbolIndexDb,
    def: DefId,
    depth: usize,
    remaining: &mut usize,
) -> Option<TraceEnumValue> {
    let depth = depth.checked_sub(1)?;
    let DefOriginLoc::EnumMember { enum_id, index } = def.declaration_origin(db).loc(db) else {
        return None;
    };
    let data = enum_id.cont_id.data(db);
    let members = data.enum_def(enum_id.value).members.get(..=*index as usize)?;
    // The range may itself refer to another enum or a typed package
    // constant. Share the initializer's recursion and expression budgets.
    let (width, signed) = TypeSystem::new(db).enum_member_packed_shape_with(def, |expr| {
        packed_bound(db, expr, depth, remaining)
    })?;
    if !(1..=4096).contains(&width) {
        return None;
    }
    let width = width as usize;
    for (offset, member) in members.iter().rev().enumerate() {
        if offset % 128 == 0 {
            db.unwind_if_revision_cancelled();
        }
        if !member.dimensions.is_empty() {
            return None;
        }
        let Some(initializer) = member.initializer else { continue };
        let bits = match data.expr(initializer) {
            Expr::Literal(Literal::Int(integer))
                if integer.get_bit_width() == width
                    || matches!(
                        integer_sizing(db, enum_id.with_value(initializer))?,
                        IntegerSizing::Explicit
                    ) =>
            {
                enum_literal_bits(integer, width)?
            }
            _ => {
                if width > u128::BITS as usize {
                    return None;
                }
                let value = enum_arithmetic(db, enum_id.with_value(initializer), depth, remaining)?;
                let evaluated_width = value.width.max(width);
                let bits = value.bits_at(evaluated_width)?;
                let narrowed = bits & enum_mask(width);
                // An enum may discard only redundant bits after evaluating its initializer.
                let widened = extend_enum_bits(narrowed, width, signed) & enum_mask(evaluated_width);
                if widened != bits {
                    return None;
                }
                format!("{narrowed:0width$b}")
            }
        };
        return increment_enum_value(bits, signed, offset);
    }
    increment_enum_value("0".repeat(width), signed, members.len() - 1)
}

fn packed_bound(
    db: &dyn WorkspaceSymbolIndexDb,
    expr: OwnerRef<ExprId>,
    depth: usize,
    remaining: &mut usize,
) -> Option<i128> {
    let value = enum_arithmetic(db, expr, depth, remaining)?;
    let bits = value.bits_at(value.width)?;
    if value.signed {
        Some(extend_enum_bits(bits, value.width, true) as i128)
    } else {
        i128::try_from(bits).ok()
    }
}

fn enum_literal_bits(integer: &syntax::value::SVInt, width: usize) -> Option<String> {
    if integer.get_bit_width() != width || integer.has_unknown() {
        return None;
    }
    let AssignmentValue::Literal(bits, _) = integer_value(integer)? else {
        return None;
    };
    Some(bits)
}

enum IntegerSizing {
    Explicit,
    UnsizedBased,
    Decimal,
}

// The lowered integer alone cannot distinguish `'d4` from `32'd4`, and
// Slang stores plain decimal tokens at their minimum magnitude width.
fn integer_sizing(
    db: &dyn WorkspaceSymbolIndexDb,
    expr: OwnerRef<ExprId>,
) -> Option<IntegerSizing> {
    let file = expr.cont_id.file(db);
    let source = db.body_with_source_map(expr.cont_id).source_map().expr_srcs.hir_to_src(expr.value)?;
    let tree = db.parse(file);
    let mut node = db.ast_id_map(file).node(source, &tree)?;
    while let Some(paren) = ast::ParenthesizedExpression::cast(node) {
        node = paren.expression().syntax();
    }
    if node.kind() == SyntaxKind::INTEGER_LITERAL_EXPRESSION {
        return Some(IntegerSizing::Decimal);
    }
    let vector = ast::IntegerVectorExpression::cast(node)?;
    Some(if vector.size().is_none() { IntegerSizing::UnsizedBased } else { IntegerSizing::Explicit })
}

// Every supported operator propagates the result's width and signedness to
// all operands. For these operators, computing at 128 bits and masking at the
// end preserves the low bits at every effective width. Keep both extension
// paths until the outer expression determines which one applies.
struct EnumArithmetic {
    signed_bits: u128,
    unsigned_bits: u128,
    width: usize,
    signed: bool,
    has_operator: bool,
    unsigned_width_limit: usize,
}

fn enum_mask(width: usize) -> u128 {
    u128::MAX >> (u128::BITS as usize - width)
}

fn extend_enum_bits(bits: u128, width: usize, signed: bool) -> u128 {
    if signed && (bits >> (width - 1)) & 1 != 0 {
        bits | !enum_mask(width)
    } else {
        bits
    }
}

impl EnumArithmetic {
    fn from_bits(bits: &str, signed: bool) -> Option<Self> {
        let width = bits.len();
        if !(1..=u128::BITS as usize).contains(&width) {
            return None;
        }
        let bits = u128::from_str_radix(bits, 2).ok()?;
        Some(Self::literal(bits, width, signed))
    }

    fn literal(bits: u128, width: usize, signed: bool) -> Self {
        Self {
            signed_bits: extend_enum_bits(bits, width, signed),
            unsigned_bits: bits,
            width,
            signed,
            has_operator: false,
            unsigned_width_limit: u128::BITS as usize,
        }
    }

    fn bits_at(&self, width: usize) -> Option<u128> {
        if !self.signed && width > self.unsigned_width_limit {
            return None;
        }
        let bits = if self.signed { self.signed_bits } else { self.unsigned_bits };
        Some(bits & enum_mask(width))
    }

    fn width_limit_in_unsigned_parent(&self) -> usize {
        // VCS and Verilator can disagree when a signed operation is nested
        // inside an unsigned expression. Keep only bits shared by both
        // extensions of that subtree.
        if self.signed && self.has_operator {
            let difference = self.signed_bits ^ self.unsigned_bits;
            self.unsigned_width_limit.min(difference.trailing_zeros() as usize)
        } else {
            self.unsigned_width_limit
        }
    }
}

fn enum_arithmetic(
    db: &dyn WorkspaceSymbolIndexDb,
    expr: OwnerRef<ExprId>,
    depth: usize,
    remaining: &mut usize,
) -> Option<EnumArithmetic> {
    let depth = depth.checked_sub(1)?;
    *remaining = remaining.checked_sub(1)?;
    let data = expr.cont_id.data(db);
    let mut operand = |id| enum_arithmetic(db, expr.with_value(id), depth, remaining);
    match data.expr(expr.value) {
        Expr::Literal(Literal::Int(integer)) => {
            let bits = enum_literal_bits(integer, integer.get_bit_width())?;
            let mut value = EnumArithmetic::from_bits(&bits, integer.is_signed())?;
            match integer_sizing(db, expr)? {
                IntegerSizing::Explicit => {}
                IntegerSizing::Decimal if value.width > 32 => return None,
                IntegerSizing::Decimal => value = EnumArithmetic::literal(value.unsigned_bits, 32, true),
                IntegerSizing::UnsizedBased => {
                    value = EnumArithmetic::literal(value.unsigned_bits, value.width.max(32), value.signed);
                }
            }
            Some(value)
        }
        Expr::Ident(_) | Expr::Field { .. } => enum_constant_operand(db, expr, depth, remaining),
        // Slang represents ordered function arguments as properties.
        Expr::Property(PropertyExpr::Simple(inner))
        | Expr::Sequence(SequenceExpr::Simple { expr: inner, repetition: None }) => operand(*inner),
        Expr::Call { callee, args } => {
            let Expr::Ident(name) = data.expr(*callee) else { return None };
            let [Arg::Ordered(arg)] = args.as_ref() else { return None };
            if name.as_str() != "$clog2" {
                return None;
            }
            // The argument is self-determined and interpreted as unsigned.
            let value = operand(*arg)?;
            let bits = value.bits_at(value.width)?;
            let width = u128::BITS - bits.saturating_sub(1).leading_zeros();
            Some(EnumArithmetic::literal(u128::from(width), 32, true))
        }
        Expr::Unary { op, expr } => {
            let value = operand(*expr)?;
            let apply = |bits: u128| match op {
                UnaryOp::Pos => Some(bits),
                UnaryOp::Neg => Some(bits.wrapping_neg()),
                UnaryOp::BitNeg => Some(!bits),
                _ => None,
            };
            Some(EnumArithmetic {
                signed_bits: apply(value.signed_bits)?,
                unsigned_bits: apply(value.unsigned_bits)?,
                has_operator: true,
                ..value
            })
        }
        Expr::Binary { op, lhs, rhs } => {
            let left = operand(*lhs)?;
            let right = operand(*rhs)?;
            let apply = |lhs: u128, rhs: u128| match op {
                BinaryOp::Add => Some(lhs.wrapping_add(rhs)),
                BinaryOp::Sub => Some(lhs.wrapping_sub(rhs)),
                BinaryOp::Mul => Some(lhs.wrapping_mul(rhs)),
                BinaryOp::BitAnd => Some(lhs & rhs),
                BinaryOp::BitOr => Some(lhs | rhs),
                BinaryOp::BitXor => Some(lhs ^ rhs),
                BinaryOp::BitXnor => Some(!(lhs ^ rhs)),
                _ => None,
            };
            let signed = left.signed && right.signed;
            let unsigned_width_limit = if signed {
                u128::BITS as usize
            } else {
                left.width_limit_in_unsigned_parent().min(right.width_limit_in_unsigned_parent())
            };
            Some(EnumArithmetic {
                signed_bits: apply(left.signed_bits, right.signed_bits)?,
                unsigned_bits: apply(left.unsigned_bits, right.unsigned_bits)?,
                width: left.width.max(right.width),
                signed,
                has_operator: true,
                unsigned_width_limit,
            })
        }
        _ => None,
    }
}

fn enum_constant_operand(
    db: &dyn WorkspaceSymbolIndexDb,
    expr: OwnerRef<ExprId>,
    depth: usize,
    remaining: &mut usize,
) -> Option<EnumArithmetic> {
    let def = SemanticsImpl::new(db).expr_to_def(expr).unique()?;
    let origin = def.declaration_origin(db);
    // Package constants and their enum encodings do not vary by instance.
    if origin.container_id(db).module_kind(db) != Some(ModuleKind::Package) {
        return None;
    }
    if matches!(origin.loc(db), DefOriginLoc::EnumMember { .. }) {
        let constant = trace_enum_value_at(db, def, depth, remaining)?;
        return EnumArithmetic::from_bits(&constant.bits, constant.signed);
    }
    package_parameter_value(db, def, depth, remaining)
}

fn parameter_declarator(
    db: &dyn WorkspaceSymbolIndexDb,
    def: DefId,
) -> Option<(OwnerRef<DeclId>, bool)> {
    let origin = def.declaration_origin(db);
    let decl = origin.as_decl(db)?;
    let data = decl.cont_id.data(db);
    let declarator = data.declarator(decl.value);
    let DeclaratorParent::DeclarationId(parent) = declarator.parent else {
        return None;
    };
    let Declaration::ParamDecl(param) = data.declaration(parent) else {
        return None;
    };
    Some((decl, param.inferred_type))
}

fn package_parameter_value(
    db: &dyn WorkspaceSymbolIndexDb,
    def: DefId,
    depth: usize,
    remaining: &mut usize,
) -> Option<EnumArithmetic> {
    let (decl, inferred_type) = parameter_declarator(db, def)?;
    let data = decl.cont_id.data(db);
    let declarator = data.declarator(decl.value);
    if !declarator.dimensions.is_empty() {
        return None;
    }
    let initializer = declarator.initializer?;
    if inferred_type && !matches!(data.expr(initializer), Expr::Literal(Literal::Int(_)) | Expr::Call { .. }) {
        return None;
    }
    let value = enum_arithmetic(db, decl.with_value(initializer), depth, remaining)?;
    if inferred_type {
        return Some(value);
    }
    let types = TypeSystem::new(db);
    let width = types.packed_integer_width_of_def(def)? as usize;
    if !(1..=u128::BITS as usize).contains(&width) {
        return None;
    }
    let signed = types.packed_signedness_of_def(def)?;
    Some(EnumArithmetic::literal(value.bits_at(width)?, width, signed))
}

fn increment_enum_value(bits: String, signed: bool, offset: usize) -> Option<TraceEnumValue> {
    let mut bits = bits.into_bytes();
    // An offset spanning the entire base type necessarily crosses its maximum.
    if bits.len() < usize::BITS as usize && offset >> bits.len() != 0 {
        return None;
    }
    let was_negative = signed && bits[0] == b'1';
    let mut carry = offset;
    for bit in bits.iter_mut().rev() {
        let add = (carry & 1) + usize::from(*bit == b'1');
        *bit = if add & 1 == 0 { b'0' } else { b'1' };
        carry = (carry >> 1) + (add >> 1);
    }
    let is_negative = signed && bits[0] == b'1';
    if (carry != 0 && (!was_negative || is_negative)) || (!was_negative && is_negative) {
        return None;
    }
    Some(TraceEnumValue { bits: String::from_utf8(bits).ok()?, signed })
}

fn trace_lexical_scope(db: &dyn WorkspaceSymbolIndexDb, def: DefId) -> Vec<String> {
    let mut scope = Vec::new();
    let mut owner = def.declaration_origin(db).container_id(db);
    while matches!(owner.kind(db), OwnerKind::Block | OwnerKind::GenerateBlock | OwnerKind::ProceduralBlock | OwnerKind::Subroutine) {
        if let Some(name) = owner.name(db) {
            scope.push(name.to_string());
        }
        let Some(parent) = owner.parent(db) else { break };
        owner = parent;
    }
    scope.reverse();
    scope
}

fn resolve_signal(db: &RootDb, position: FilePosition) -> Option<DefId> {
    let signal = resolve_definition(db, position)?;
    access::is_data_definition(db, signal).then_some(signal)
}

fn interface_array_access(
    db: &RootDb,
    operand: Option<&InterfaceOperand>,
) -> Option<InterfaceArrayAccess> {
    let operand = operand?;
    operand.index?;
    let source = operand.formal.declaration_origin(db).name_range(db)?;
    let (file_id, range) = resolve_source_range(db, source.file_id, source.value)?;
    Some(InterfaceArrayAccess {
        formal: FileRange { file_id, range },
        member_path: operand.path.clone(),
    })
}

fn resolve_definition(
    db: &RootDb,
    FilePosition { file_id, offset }: FilePosition,
) -> Option<DefId> {
    let sema = Semantics::new(db);
    let parsed = sema.parse_file(file_id);
    let root = parsed.root();
    let target =
        resolve_semantic_target(db, file_id, offset, root, crate::token::navigation_precedence);
    let SemanticTarget::Source(target) = target.unique_for_intent(TargetIntent::FindReferences)?
    else {
        return None;
    };
    let mut definitions = target
        .into_tokens()
        .into_iter()
        .filter_map(|token| trace_definition(db, &[], file_id, token))
        .map(|class| match class {
            DefinitionClass::Definition(def) => def,
            DefinitionClass::PortConnShorthand { local, .. } => local,
        })
        .collect::<Vec<_>>();
    definitions.sort_unstable();
    definitions.dedup();
    let [signal] = definitions.as_slice() else {
        return None;
    };
    Some(*signal)
}

#[salsa::tracked(lru = 64, returns(clone))]
fn file_assignment_index(
    db: &dyn WorkspaceSymbolIndexDb,
    key: SourceFileQueryKey,
    bindings: Vec<(DefId, DefId, Option<hir_def::Ident>)>,
    module: Option<String>,
) -> Option<Arc<FileAssignmentIndex>> {
    let bindings = &bindings;
    let file_id = key.file_id(db);
    let hir_file = file_id.into();
    let tree = db.parse(hir_file);
    let root = if let Some(module) = module {
        let mut declarations = tree.root().elem_preorder().filter_map(|event| {
            let WalkEvent::Enter(SyntaxElement::Node(node)) = event else { return None };
            let name = ast::ModuleDeclaration::cast(node)?.name()?;
            (name.raw_text().trim().trim_start_matches('\\') == module).then_some(node)
        });
        let root = declarations.next()?;
        if declarations.next().is_some() {
            return None;
        }
        root
    } else {
        tree.root()
    };
    let mut index = FileAssignmentIndex::default();
    let mut generate_sites = FxHashSet::default();
    let mut record_generate_site = |node: SyntaxNode<'_>| {
        let Some(range) = node.text_range() else { return };
        generate_sites.insert((range.start(), None));
        if let Some(token) = ast::GenerateBlock::cast(node).and_then(|block| block.name())
            && let Some(label) = (SyntaxTokenWithParent { parent: node, tok: token }).text_range()
        {
            generate_sites.insert((label.start(), Some(range.start())));
        }
    };
    let mut nested_modules = 0usize;
    let mut initial = None;
    for event in root.elem_preorder() {
        if let WalkEvent::Leave(SyntaxElement::Node(node)) = event {
            if ast::ModuleDeclaration::can_cast(root.kind()) && node != root && ast::ModuleDeclaration::can_cast(node.kind()) {
                nested_modules -= 1;
            }
            if node.kind() == SyntaxKind::INITIAL_BLOCK {
                initial = None;
            }
        }
        let WalkEvent::Enter(SyntaxElement::Node(node)) = event else {
            continue;
        };
        if node != root && ast::ModuleDeclaration::can_cast(root.kind())
            && ast::ModuleDeclaration::can_cast(node.kind())
        {
            nested_modules += 1;
        }
        if nested_modules != 0 {
            continue;
        }
        if node.kind() == SyntaxKind::INITIAL_BLOCK {
            initial = Some(InitialSchedule::default());
        } else if let Some(schedule) = &mut initial
            && let Some(statement) = ast::Statement::cast(node)
            && schedule.advance(statement).is_none()
        {
            initial = None;
        }
        if let Some(condition) = ast::IfGenerate::cast(node) {
            record_generate_site(condition.block().syntax());
            // A direct `else if` is visited as its own condition. Counting
            // the `if` token as another block makes its `begin` line look
            // ambiguous to elaborators that provide line numbers only.
            if let Some(other) = condition.else_clause()
                && !ast::IfGenerate::can_cast(other.clause().syntax().kind())
            {
                record_generate_site(other.clause().syntax());
            }
        } else if let Some(case) = ast::CaseGenerate::cast(node) {
            for clause in case.items().children().filter_map(generate_case_clause) {
                record_generate_site(clause);
            }
        } else if let Some(generate) = ast::LoopGenerate::cast(node) {
            record_generate_site(generate.block().syntax());
        } else if ast::GenerateBlock::can_cast(node.kind()) {
            record_generate_site(node);
        }
        let relation = if let Some(gate) = ast::PrimitiveInstantiation::cast(node) {
            primitive::index_primitive(db, bindings, file_id, gate, &mut index);
            continue;
        } else if let Some(binary) = ast::BinaryExpression::cast(node)
            && access::assignment_operator(binary).is_some()
        {
            let offset = initial.as_ref().map(|schedule| schedule.elapsed_fs);
            let relation = assignment_relation(db, bindings, file_id, binary, offset);
            if let Some(write) = &relation
                && matches!(binary.left(), ast::Expression::PrimaryExpression(
                    ast::PrimaryExpression::ConcatenationExpression(_)
                ))
                && let Some(parts) = packed_write_components(db, bindings, file_id, binary, write)
            {
                db.unwind_if_revision_cancelled();
                for part in parts {
                    index.insert(part);
                }
                continue;
            }
            relation
        } else if let Some(declaration) = ast::Declarator::cast(node) {
            initializer_relation(db, bindings, file_id, declaration)
        } else if let Some(operand) = increment_operand(node) {
            update_relation(db, bindings, file_id, node, operand)
        } else if let Some(statement) = ast::ProceduralDeassignStatement::cast(node) {
            let kind = if node.kind() == SyntaxKind::PROCEDURAL_RELEASE_STATEMENT {
                AssignmentKind::Release
            } else {
                AssignmentKind::Deassign
            };
            unresolved_effect_relation(db, bindings, file_id, node, kind, statement.variable(), None)
        } else if let Some(invocation) = ast::InvocationExpression::cast(node)
            && call_can_write(db, file_id, invocation)
        {
            index_task_inputs(db, bindings, file_id, invocation, &mut index);
            unresolved_effect_relation(
                db, bindings,
                file_id,
                node,
                AssignmentKind::SubroutineCall,
                ast::Expression::InvocationExpression(invocation),
                None,
            )
        } else {
            continue;
        };
        if let Some(relation) = relation {
            db.unwind_if_revision_cancelled();
            index.insert(relation);
        }
    }
    if index.assignments.iter().flat_map(|item| &item.generate_branches).any(|branch| {
        branch.selected.iter().chain(&branch.alternatives).any(|label| label.name.is_empty())
    }) {
        let lines = utils::line_index::LineIndex::new(&db.file_text(file_id));
        let mut counts = FxHashMap::<u32, usize>::default();
        let line_at = |offset| lines.try_line_col(offset).map(|position| position.line);
        for (offset, block_start) in generate_sites {
            if let Some(line) = line_at(offset)
                && block_start.and_then(line_at) != Some(line)
            {
                *counts.entry(line).or_default() += 1;
            }
        }
        for branch in index.assignments.iter_mut().flat_map(|item| &mut item.generate_branches) {
            for label in branch.selected.iter_mut().chain(&mut branch.alternatives) {
                if label.name.is_empty() {
                    label.unique_line = line_at(label.source.range.start())
                        .and_then(|line| counts.get(&line)) == Some(&1);
                }
            }
        }
    }
    Some(Arc::new(index))
}

fn index_task_inputs(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    invocation: ast::InvocationExpression<'_>,
    index: &mut FileAssignmentIndex,
) -> Option<()> {
    let callee = local_callee(db, file_id, invocation)?;
    let task = db.subroutine(callee);
    if task.kind != SubroutineKind::Task || !task.has_body {
        return None;
    }
    let node = invocation.syntax();
    for (ordinal, argument) in invocation.arguments()?.parameters().children().enumerate() {
        let (port, value) = match argument {
            ast::Argument::OrderedArgument(argument) => (ordinal, argument.expr()),
            ast::Argument::NamedArgument(argument) => {
                let Some(name) = hir_def::lower_ident_opt(argument.name()) else { continue };
                let Some(port) = task.ports.iter().position(|port| port.name.as_ref() == Some(&name))
                    else { continue };
                let Some(value) = argument.expr() else { continue };
                (port, value)
            }
            ast::Argument::EmptyArgument(_) => continue,
        };
        if !task.ports.get(port).is_some_and(|port| port.direction == SubroutinePortDir::Input) {
            continue;
        }
        let ast::PropertyExpr::SimplePropertyExpr(value) = value else { continue };
        let ast::SequenceExpr::SimpleSequenceExpr(value) = value.expr() else { continue };
        if value.repetition().is_some() {
            continue;
        }
        let expression = value.expr();
        let Some((source_file, range)) = argument.syntax().text_range()
            .and_then(|range| resolve_source_range(db, file_id.into(), range))
            else { continue };
        let target = DefId::from_source(db, DefOriginLoc::SubroutinePort(
            OwnerRef::new(callee, SubroutinePortId(port as u32)),
        ));
        let mut relation = AssignmentRelation {
            primitive: None,
            kind: AssignmentKind::TaskInput,
            location: FileRange { file_id: source_file, range },
            process: None,
            preceding_runtime_guard: None,
            macro_operator: None,
            latch_process: false,
            implicit_sensitivity_process: false,
            targets: vec![target],
            hierarchical_targets: Vec::new(),
            inputs: Vec::new(),
            guards: Vec::new(),
            case_entries: Vec::new(),
            wait_entries: Vec::new(),
            standalone_wait_entries: Vec::new(),
            wait_predicates: Vec::new(),
            generate_branches: enclosing_generate_branches(db, bindings, file_id, node),
            value: lower_value(db, bindings, file_id, expression),
            word_read: None,
            field_read: None,
            target_field: None,
            target_range: None,
            target_coordinates: None,
            target_index: None,
            target_element_index: None,
            target_indexed_part: None,
            has_unresolved_operands: false,
            trigger_resolved: None,
            delay_free_continuous: false,
            continuous_drive_strength: None,
            continuous_delay_fs: None,
            continuous_variable_delay: None,
            continuous_delay_expression: None,
            continuous_delay_tuple: None,
            delayed_nonblocking_value: None,
            linear_write_order: None,
            initial_offset_fs: None,
            initialization_at_start: false,
            unresolved_control_only: false,
            unresolved_effects: Vec::new(),
        };
        collect_operands(db, bindings, file_id, expression.syntax(),
            AssignmentInputKind::Data, false, &mut relation);
        collect_enclosing_controls(db, bindings, file_id, node, &mut relation);
        index.insert(relation);
    }
    Some(())
}

fn is_observation_task(name: &str) -> bool {
    matches!(
        name,
        "$dumpfile" | "$dumpvars" | "$display" | "$write"
            | "$fsdbDumpfile" | "$fsdbDumpvars" | "$fsdbDumpMDA"
    )
}

fn call_can_write(
    db: &dyn WorkspaceSymbolIndexDb,
    file_id: FileId,
    invocation: ast::InvocationExpression<'_>,
) -> bool {
    let system_name = crate::signature_help::system_identifier_of(invocation.left());
    // Loading the simulator's PLI table registers the FSDB dump tasks too.
    // Their signal arguments are observed, never assigned by the recorder.
    if system_name.as_deref().is_some_and(is_observation_task) {
        return false;
    }
    if invocation.syntax().parent().is_some_and(|parent| {
        ast::ExpressionStatement::can_cast(parent.kind())
            || ast::VoidCastedCallStatement::can_cast(parent.kind())
    }) {
        return true;
    }
    if let Some(name) = system_name.as_deref() {
        return is_runtime_input(Some(name)) || registered_system_call(db, file_id, name);
    }
    invocation.arguments().is_some() && access::dpi_writes_arguments(db, file_id, invocation)
}

fn registered_system_call(db: &dyn WorkspaceSymbolIndexDb, file_id: FileId, name: &str) -> bool {
    db.project_config()
        .explicit_inputs(db.file_compilation_profile(file_id))
        .is_some_and(|inputs| inputs.external_system_calls.iter().any(|call| call == name))
}

fn undelayed_continuous_target(
    db: &dyn WorkspaceSymbolIndexDb,
    target: DefId,
    resolved_net_only: bool,
) -> bool {
    let DefOriginLoc::Decl(decl) = target.declaration_origin(db).loc(db) else {
        return false;
    };
    let body = decl.cont_id.data(db);
    let net_kind = |kind| matches!(kind, NetKind::Wire | NetKind::Tri)
        || (!resolved_net_only && kind == NetKind::Uwire);
    match body.declarator(decl.value).parent {
        DeclaratorParent::DeclarationId(parent) => match body.declaration(parent) {
            Declaration::NetDecl(net) => {
                net.delay.is_none()
                    && net.strength.is_none()
                    && net.net_kind.is_some_and(net_kind)
            }
            Declaration::DataDecl(data) => {
                !resolved_net_only && !data.const_kw
                    && TypeSystem::new(db).packed_signedness_of_def(target).is_some()
            }
            _ => false,
        },
        DeclaratorParent::PortDeclId(port) if matches!(&body.ports, Ports::Ansi(_)) => {
            match &body.ports.get(port).header {
                PortHeader::Net { dir: PortDirection::Output | PortDirection::Inout, net_ty } => {
                    net_kind(net_ty.kind)
                }
                // An output variable can be driven by a continuous assignment.
                // Preserve X/Z semantics and keep it out of net resolution.
                PortHeader::Var { dir: PortDirection::Output, .. } if !resolved_net_only => {
                    let types = TypeSystem::new(db);
                    types.packed_vector_is_two_state(target) == Some(false)
                        && types.packed_signedness_of_def(target).is_some()
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn drive_strength_rank(strength: Strength) -> u8 {
    match strength {
        Strength::Highz => 0,
        Strength::Weak => 1,
        Strength::Pull => 2,
        Strength::Strong => 3,
        Strength::Supply => 4,
    }
}

fn time_unit_fs(unit: syntax::value::TimeUnit) -> u64 {
    use syntax::value::TimeUnit::*;
    match unit {
        Seconds => 1_000_000_000_000_000,
        Milliseconds => 1_000_000_000_000,
        Microseconds => 1_000_000_000,
        Nanoseconds => 1_000_000,
        Picoseconds => 1_000,
        Femtoseconds => 1,
    }
}

fn scale_token_fs(token: syntax::SyntaxToken<'_>) -> Option<u64> {
    let magnitude = token.real()?;
    if !matches!(magnitude, 1.0 | 10.0 | 100.0) {
        return None;
    }
    Some(time_unit_fs(token.time_unit()?) * magnitude as u64)
}

fn assignment_timescale(node: SyntaxNode<'_>) -> Option<(u64, u64)> {
    let module = syntax::SyntaxAncestors::start_from(node).find_map(ast::ModuleDeclaration::cast)?;
    let first = module.syntax().first_token()?.tok.range()?;
    let mut directive = None;
    for token in module.syntax().find_root().tokens() {
        for node in token.tok.trivias().filter_map(|trivia| trivia.syntax()) {
            match node.kind() {
                SyntaxKind::TIME_SCALE_DIRECTIVE => {
                    let unit = node.child_token(1).and_then(scale_token_fs);
                    let precision = node.child_token(3).and_then(scale_token_fs);
                    directive = unit.zip(precision);
                }
                SyntaxKind::RESET_ALL_DIRECTIVE => directive = None,
                _ => {}
            }
        }
        if token.tok.range() == Some(first) {
            break;
        }
    }
    let (mut unit, mut precision) = directive.map_or((None, None), |(unit, precision)| {
        (Some(unit), Some(precision))
    });
    for member in module.members().children() {
        let ast::Member::TimeUnitsDeclaration(declaration) = member else { continue };
        match declaration.keyword()?.kind() {
            TokenKind::TIME_UNIT_KEYWORD => {
                unit = declaration.time().and_then(scale_token_fs);
                if let Some(divider) = declaration.divider() {
                    precision = divider.value().and_then(scale_token_fs);
                }
            }
            TokenKind::TIME_PRECISION_KEYWORD => precision = declaration.time().and_then(scale_token_fs),
            _ => {}
        }
    }
    let (unit, precision) = (unit?, precision?);
    (precision <= unit).then_some((unit, precision))
}

fn literal_delay_fs(expression: ast::Expression<'_>, unit: u64, precision: u64) -> Option<u64> {
    if !matches!(expression.syntax().kind(), SyntaxKind::INTEGER_LITERAL_EXPRESSION
        | SyntaxKind::REAL_LITERAL_EXPRESSION | SyntaxKind::TIME_LITERAL_EXPRESSION)
    {
        return None;
    }
    let token = expression.syntax().child_token(0)?;
    let raw = token.raw_text();
    let (number, unit) = match token.kind() {
        TokenKind::INTEGER_LITERAL | TokenKind::REAL_LITERAL => (raw.as_str(), unit),
        TokenKind::TIME_LITERAL => {
            let time_unit = token.time_unit()?;
            (raw.strip_suffix(&time_unit.to_string())?, time_unit_fs(time_unit))
        }
        _ => return None,
    };
    let number = number.replace('_', "");
    let (integer, fraction) = number.split_once('.').unwrap_or((&number, ""));
    let denominator = 10u128.checked_pow(fraction.len().try_into().ok()?)?;
    let integer: u128 = integer.parse().ok()?;
    let fraction: u128 = if fraction.is_empty() { 0 } else { fraction.parse().ok()? };
    let numerator = integer.checked_mul(denominator)?.checked_add(fraction)?
        .checked_mul(u128::from(unit))?;
    let divisor = denominator.checked_mul(u128::from(precision))?;
    let ticks = numerator.checked_add(divisor / 2)? / divisor;
    ticks.checked_mul(u128::from(precision))?.try_into().ok()
}

fn continuous_delay_fs(delay: ast::TimingControl<'_>) -> Option<[u64; 3]> {
    let (unit, precision) = assignment_timescale(delay.syntax())?;
    let read = |expression| literal_delay_fs(expression, unit, precision);
    match delay {
        ast::TimingControl::Delay(delay) if delay.syntax().kind() == SyntaxKind::DELAY_CONTROL => {
            let value = read(delay.delay_value())?;
            Some([value; 3])
        }
        ast::TimingControl::Delay3(delay) => {
            let rise = read(delay.delay_1())?;
            let fall = match delay.delay_2() {
                Some(expression) => read(expression)?,
                None => rise,
            };
            let release = match delay.delay_3() {
                Some(expression) => read(expression)?,
                None => rise.min(fall),
            };
            Some([rise, fall, release])
        }
        _ => None,
    }
}

// Follow the syntax walk once, in execution order only for a straight-line
// prefix. A wait, task, fork, branch or intra-assignment delay ends the proof
// for the rest of this process. Round every delay before adding it.
#[derive(Default)]
struct InitialSchedule {
    scale: Option<(u64, u64)>,
    elapsed_fs: u64,
}

impl InitialSchedule {
    fn advance(&mut self, statement: ast::Statement<'_>) -> Option<()> {
        use ast::Statement::*;
        match statement {
            EmptyStatement(_) => {}
            BlockStatement(block) if block.syntax().kind() == SyntaxKind::SEQUENTIAL_BLOCK_STATEMENT => {}
            // Installing or removing a procedural override consumes no time.
            // Its lifetime is still unresolved, but subsequent statements in
            // this straight-line process keep their known execution offsets.
            ProceduralAssignStatement(_) | ProceduralDeassignStatement(_) => {}
            TimingControlStatement(timing) => {
                let ast::TimingControl::Delay(delay) = timing.timing_control() else { return None };
                if delay.syntax().kind() != SyntaxKind::DELAY_CONTROL {
                    return None;
                }
                if self.scale.is_none() {
                    self.scale = assignment_timescale(delay.syntax());
                }
                let (unit, precision) = self.scale?;
                let mut value = delay.delay_value();
                while let ast::Expression::PrimaryExpression(ast::PrimaryExpression::ParenthesizedExpression(inner)) = value {
                    value = inner.expression();
                }
                let duration = literal_delay_fs(value, unit, precision)?;
                self.elapsed_fs = self.elapsed_fs.checked_add(duration)?;
            }
            ExpressionStatement(statement) => {
                let expression = statement.expr();
                if let Some(binary) = ast::BinaryExpression::cast(expression.syntax()) {
                    access::assignment_operator(binary)?;
                    if matches!(binary.right(), ast::Expression::TimingControlExpression(_)) {
                        return None;
                    }
                } else {
                    let invocation = ast::InvocationExpression::cast(expression.syntax())?;
                    let name = crate::signature_help::system_identifier_of(invocation.left())?;
                    if !is_observation_task(&name) {
                        return None;
                    }
                }
            }
            _ => return None,
        }
        Some(())
    }
}

fn declaration_initializes_at_start(node: SyntaxNode<'_>) -> bool {
    let Some(declaration) = ast::DataDeclaration::cast(node) else {
        return false;
    };
    for modifier in declaration.modifiers().children() {
        match modifier.kind() {
            TokenKind::STATIC_KEYWORD => return true,
            TokenKind::AUTOMATIC_KEYWORD => return false,
            _ => {}
        }
    }
    let mut current = node.parent();
    while let Some(scope) = current {
        if let Some(module) = ast::ModuleDeclaration::cast(scope) {
            return !module
                .header()
                .lifetime()
                .is_some_and(|lifetime| lifetime.kind() == TokenKind::AUTOMATIC_KEYWORD);
        }
        if !matches!(
            scope.kind(),
            SyntaxKind::GENERATE_REGION
                | SyntaxKind::GENERATE_BLOCK
                | SyntaxKind::IF_GENERATE
                | SyntaxKind::CASE_GENERATE
                | SyntaxKind::LOOP_GENERATE
                | SyntaxKind::ELSE_CLAUSE
                | SyntaxKind::STANDARD_CASE_ITEM
                | SyntaxKind::DEFAULT_CASE_ITEM
        ) {
            return false;
        }
        current = scope.parent();
    }
    false
}

fn initializer_relation(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    declaration: ast::Declarator<'_>,
) -> Option<AssignmentRelation> {
    let initializer = declaration.initializer()?;
    let node = declaration.syntax();
    let parent = node.parent()?;
    let kind = match parent.kind() {
        SyntaxKind::NET_DECLARATION => AssignmentKind::Continuous,
        SyntaxKind::DATA_DECLARATION | SyntaxKind::FOR_VARIABLE_DECLARATION => {
            AssignmentKind::Initialization
        }
        _ => return None,
    };
    let token = SyntaxTokenWithParent { parent: node, tok: declaration.name()? };
    let DefinitionClass::Definition(target) =
        DefinitionClass::resolve(db, file_id.into(), token).unique()?
    else {
        return None;
    };
    let (location_file, range) = resolve_source_range(db, file_id.into(), node.text_range()?)?;
    let mut relation = AssignmentRelation {
        primitive: None,
        kind,
        location: FileRange { file_id: location_file, range },
        process: None,
        preceding_runtime_guard: None,
        macro_operator: None,
        latch_process: false,
        implicit_sensitivity_process: false,
        targets: vec![target],
        hierarchical_targets: Vec::new(),
        inputs: Vec::new(),
        guards: Vec::new(),
        case_entries: Vec::new(),
        wait_entries: Vec::new(),
        standalone_wait_entries: Vec::new(),
        wait_predicates: Vec::new(),
        generate_branches: enclosing_generate_branches(db, bindings, file_id, node),
        value: lower_value(db, bindings, file_id, initializer.expr()),
        word_read: lower_word_read(db, bindings, file_id, initializer.expr()),
        field_read: lower_field_read(db, bindings, file_id, initializer.expr()),
        target_field: None,
        target_range: None,
        target_coordinates: None,
        target_index: None,
        target_element_index: None,
        target_indexed_part: None,
        has_unresolved_operands: false,
        trigger_resolved: None,
        delay_free_continuous: ast::NetDeclaration::cast(parent)
            .is_some_and(|net| net.delay().is_none() && net.strength().is_none())
            && undelayed_continuous_target(db, target, false),
        continuous_drive_strength: None,
        continuous_delay_fs: None,
        continuous_variable_delay: None,
        continuous_delay_expression: None,
        continuous_delay_tuple: None,
        delayed_nonblocking_value: None,
        linear_write_order: None,
        initial_offset_fs: None,
        initialization_at_start: declaration_initializes_at_start(parent),
        unresolved_control_only: false,
        unresolved_effects: Vec::new(),
    };
    collect_operands(
        db, bindings,
        file_id,
        initializer.expr().syntax(),
        AssignmentInputKind::Data,
        false,
        &mut relation,
    );
    if !relation.initialization_at_start {
        collect_enclosing_controls(db, bindings, file_id, node, &mut relation);
    }
    Some(relation)
}

fn macro_operator(
    db: &dyn WorkspaceSymbolIndexDb,
    file_id: FileId,
    range: utils::line_index::TextRange,
    binary: ast::BinaryExpression<'_>,
) -> Option<MacroOperator> {
    use utils::line_index::{TextRange, TextSize};

    if db.file_text(file_id).as_bytes().get(usize::from(range.start())) != Some(&b'`') {
        return None;
    }
    let token = SyntaxTokenWithParent {
        parent: binary.syntax(),
        tok: binary.operator_token()?,
    };
    let index = token.preprocessor_trace_emitted_token_index()?;
    let parsed = db.parsed_compilation_unit(file_id);
    let trace = parsed.preprocessor_trace()?;
    let emitted = trace.emitted_tokens.get(index as usize)?;
    let TokenOrigin::MacroBody { macro_name, body_token_range, expansion_id, parent_expansion_id, .. } = &emitted.origin else {
        return None;
    };
    let source_file_for_buffer = |buffer_id| {
        let source_buffer = trace.source_buffers.iter().find(|buffer| buffer.buffer_id == buffer_id)?;
        db.files().iter().copied().find(|&candidate| {
            source_buffer_path(db, candidate).as_str() == source_buffer.path
        })
    };
    let source_file = source_file_for_buffer(body_token_range.buffer_id)?;
    let start = u32::try_from(body_token_range.range.start).ok()?;
    let end = u32::try_from(body_token_range.range.end).ok()?;
    if db.file_text(source_file).get(body_token_range.range.clone())? != token.tok.raw_text() {
        return None;
    }
    let rewrite = (|| {
        let statement = binary.syntax().parent()?;
        let process = std::iter::successors(statement.parent(), |node| node.parent()).find(|node| matches!(
            node.kind(), SyntaxKind::ALWAYS_FF_BLOCK | SyntaxKind::ALWAYS_BLOCK
        ))?;
        if process.text_range()? != range || !matches!(
            binary.left(),
            ast::Expression::Name(ast::Name::IdentifierName(_) | ast::Name::IdentifierSelectName(_))
        ) {
            return None;
        }
        let first = process.first_token()?.preprocessor_trace_emitted_token_index()? as usize;
        let last = process.tokens().last()?.preprocessor_trace_emitted_token_index()? as usize;
        let left = binary.syntax().first_token()?.preprocessor_trace_emitted_token_index()? as usize;
        let semicolon = statement.tokens().last()?.preprocessor_trace_emitted_token_index()? as usize;
        let operator = index as usize;
        if !(first < left && left < operator && operator < semicolon && semicolon <= last)
            || last - first > 256 || trace.emitted_tokens.get(semicolon)?.raw_text != ";"
        {
            return None;
        }
        let trace_index = db.trace_index(file_id);
        let usage = |id| trace.events.iter().find(|event| event.macro_expansion_id == Some(id));
        let mut outer = usage(*expansion_id)?;
        let mut parent = outer.parent_macro_expansion_id.or(*parent_expansion_id);
        let mut ancestry = vec![*expansion_id];
        while let Some(id) = parent {
            if ancestry.len() > 32 || ancestry.contains(&id) { return None; }
            ancestry.push(id);
            outer = usage(id)?;
            parent = outer.parent_macro_expansion_id;
        }
        let call = outer.range.as_ref()?;
        if call.buffer_id != binary.syntax().root_buffer_id()
            || call.range.start != usize::from(range.start())
            || call.range.end != usize::from(range.end())
        {
            return None;
        }
        let expanded = trace_index.emitted_range_for_call(outer.macro_call_id?)?;
        let from = expanded.start.raw();
        let to = from.checked_add(expanded.len)?;
        if from > first || to <= last || expanded.len > 1024 { return None; }

        let multiple_processes = from != first || to != last + 1;
        if multiple_processes {
            // The replacement may span siblings only when each emitted token
            // belongs to a complete process in the same syntax list.
            let mut next = from;
            for node in process.parent()?.children().filter_map(|child| child.as_node()) {
                let Some(begin) = node.first_token().and_then(|token| token.preprocessor_trace_emitted_token_index()) else {
                    continue;
                };
                let begin = begin as usize;
                if begin < from || begin >= to { continue; }
                if begin != next || !matches!(node.kind(), SyntaxKind::ALWAYS_FF_BLOCK | SyntaxKind::ALWAYS_BLOCK) {
                    return None;
                }
                next = node.tokens().last()?.preprocessor_trace_emitted_token_index()? as usize + 1;
            }
            if next != to { return None; }
        }

        let outer_id = *ancestry.last()?;
        let mut covered = FxHashSet::from_iter(ancestry.iter().copied());
        for emitted in trace.emitted_tokens.get(from..to)? {
            let (mut id, mut parent) = match emitted.origin {
                TokenOrigin::MacroBody { expansion_id, parent_expansion_id, .. } |
                TokenOrigin::MacroArgument { expansion_id, parent_expansion_id, .. } => (expansion_id, parent_expansion_id),
                _ => return None,
            };
            let mut additional = Vec::new();
            while !covered.contains(&id) {
                if ancestry.len() + additional.len() > 32 || additional.contains(&id) { return None; }
                additional.push(id);
                id = usage(id)?.parent_macro_expansion_id.or(parent)?;
                parent = None;
            }
            covered.extend(additional.iter().copied());
            ancestry.extend(additional);
        }
        let mut wrapper_definitions = Vec::new();
        let mut invocation = None;
        let mut definitions = FxHashSet::from_iter([usage(*expansion_id)?.macro_definition_id?]);
        for id in ancestry.into_iter().skip(1) {
            let definition_id = usage(id)?.macro_definition_id?;
            let definition = trace.events.iter().find(|event| {
                event.macro_call_id.is_none() && event.macro_definition_id == Some(definition_id)
            })?;
            let name = definition.name.as_ref()?;
            if id == outer_id { invocation = Some(name.raw_text.clone()); }
            if !definitions.insert(definition_id) { continue; }
            let position = name.range.as_ref()?;
            let file_id = source_file_for_buffer(position.buffer_id)?;
            let start = TextSize::from(u32::try_from(position.range.start).ok()?);
            let end = TextSize::from(u32::try_from(position.range.end).ok()?);
            if start > end { return None; }
            wrapper_definitions.push(FileRange { file_id, range: TextRange::new(start, end) });
        }
        let text = |from, to| trace.emitted_tokens.get(from..to).map(|tokens| {
            tokens.iter().map(|token| token.raw_text.as_str()).collect::<Vec<_>>().join(" ")
        });
        let multiple_assignments = process.node_preorder()
            .filter(|event| matches!(event, WalkEvent::Enter(node)
                if node.kind() == SyntaxKind::NONBLOCKING_ASSIGNMENT_EXPRESSION))
            .take(2)
            .count() > 1;
        Some((MacroRewrite {
            invocation,
            site: (multiple_processes || multiple_assignments).then_some(MacroRewriteSite {
                process: first - from,
                statement: left - from,
            }),
            prefix: text(from, left)?,
            lhs: text(left, operator)?,
            rhs: text(operator + 1, semicolon)?,
            suffix: text(semicolon + 1, to)?,
        }, wrapper_definitions))
    })();
    let (rewrite, wrapper_definitions) = rewrite
        .map(|(rewrite, definitions)| (Some(rewrite), definitions))
        .unwrap_or_default();
    Some(MacroOperator {
        name: macro_name.clone(),
        source: FileRange {
            file_id: source_file,
            range: TextRange::new(TextSize::from(start), TextSize::from(end)),
        },
        rewrite,
        wrapper_definitions,
    })
}

fn assignment_relation(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    binary: ast::BinaryExpression<'_>,
    initial_offset_fs: Option<u64>,
) -> Option<AssignmentRelation> {
    let node = binary.syntax();
    let parent = node.parent()?;
    let kind = match parent.kind() {
        SyntaxKind::CONTINUOUS_ASSIGN => AssignmentKind::Continuous,
        SyntaxKind::EXPRESSION_STATEMENT
            if node.kind() == SyntaxKind::NONBLOCKING_ASSIGNMENT_EXPRESSION =>
        {
            AssignmentKind::Nonblocking
        }
        SyntaxKind::EXPRESSION_STATEMENT => AssignmentKind::Blocking,
        SyntaxKind::PROCEDURAL_FORCE_STATEMENT => AssignmentKind::Force,
        SyntaxKind::PROCEDURAL_ASSIGN_STATEMENT => AssignmentKind::ProceduralAssign,
        _ if ast::ForLoopStatement::cast(parent).is_some_and(|loop_stmt| {
            loop_stmt.initializers().children().any(|init| node == init.syntax())
                || loop_stmt.steps().children().any(|step| node == step.syntax())
        }) =>
        {
            AssignmentKind::Blocking
        }
        _ => return None,
    };
    if kind.is_procedural_override() {
        return unresolved_effect_relation(
            db, bindings,
            file_id,
            node.parent()?,
            kind,
            binary.left(),
            Some(binary.right()),
        );
    }
    let (location_file, range) = resolve_source_range(db, file_id.into(), node.text_range()?)?;
    let mut relation = AssignmentRelation {
        primitive: None,
        kind,
        location: FileRange { file_id: location_file, range },
        process: None,
        preceding_runtime_guard: None,
        macro_operator: macro_operator(db, location_file, range, binary),
        latch_process: false,
        implicit_sensitivity_process: false,
        targets: Vec::new(),
        hierarchical_targets: Vec::new(),
        inputs: Vec::new(),
        guards: Vec::new(),
        case_entries: Vec::new(),
        wait_entries: Vec::new(),
        standalone_wait_entries: Vec::new(),
        wait_predicates: Vec::new(),
        generate_branches: enclosing_generate_branches(db, bindings, file_id, node),
        value: None,
        word_read: None,
        field_read: None,
        target_field: None,
        target_range: None,
        target_coordinates: None,
        target_index: None,
        target_element_index: None,
        target_indexed_part: None,
        has_unresolved_operands: false,
        trigger_resolved: None,
        delay_free_continuous: false,
        continuous_drive_strength: None,
        continuous_delay_fs: None,
        continuous_variable_delay: None,
        continuous_delay_expression: None,
        continuous_delay_tuple: None,
        delayed_nonblocking_value: None,
        linear_write_order: None,
        initial_offset_fs,
        initialization_at_start: false,
        unresolved_control_only: false,
        unresolved_effects: Vec::new(),
    };

    collect_operands(
        db, bindings,
        file_id,
        binary.left().syntax(),
        AssignmentInputKind::Data,
        true,
        &mut relation,
    );
    collect_operands(
        db, bindings,
        file_id,
        binary.right().syntax(),
        AssignmentInputKind::Data,
        false,
        &mut relation,
    );
    collect_enclosing_controls(db, bindings, file_id, node, &mut relation);
    if relation.targets.is_empty()
        && !relation.unresolved_effects.iter().any(|effect| {
            matches!(effect, TraceLimit::VirtualInterfaceBinding(_))
        })
    {
        return None;
    }
    if let Some(assign) = ast::ContinuousAssign::cast(parent)
        && let [target] = relation.targets.as_slice()
    {
        if let Some(strength) = assign.strength() {
            if undelayed_continuous_target(db, *target, true)
                && let DriveStrength(Some(zero), Some(one)) = lower_drive_strength(strength)
            {
                relation.continuous_delay_fs = assign.delay().and_then(continuous_delay_fs);
                if assign.delay().is_none() || relation.continuous_delay_fs.is_some() {
                    relation.continuous_drive_strength =
                        Some([drive_strength_rank(zero), drive_strength_rank(one)]);
                }
            }
        } else if let Some(delay) = assign.delay() {
            if undelayed_continuous_target(db, *target, true) {
                relation.continuous_delay_fs = continuous_delay_fs(delay);
                if relation.continuous_delay_fs.is_none() {
                    if let ast::TimingControl::Delay3(tuple) = delay
                        && let Some(fall) = tuple.delay_2()
                        && let Some((unit, _)) = assignment_timescale(delay.syntax())
                    {
                        let expressions = [Some(tuple.delay_1()), Some(fall), tuple.delay_3()];
                        let values = expressions.iter().flatten().map(|expression| {
                            lower_value(db, bindings, file_id, *expression)
                        }).collect::<Option<Vec<_>>>();
                        if let Some(values) = values {
                            relation.continuous_delay_tuple = Some((values, unit));
                            for expression in expressions.into_iter().flatten() {
                                collect_operands(
                                    db, bindings, file_id, expression.syntax(),
                                    AssignmentInputKind::Control, false, &mut relation,
                                );
                            }
                        }
                    }
                    let expression = match delay {
                        ast::TimingControl::Delay(delay)
                            if delay.syntax().kind() == SyntaxKind::DELAY_CONTROL =>
                            Some(delay.delay_value()),
                        ast::TimingControl::Delay3(delay)
                            if delay.delay_2().is_none() && delay.delay_3().is_none() =>
                            Some(delay.delay_1()),
                        _ => None,
                    };
                    if let Some(expression) = expression
                        && let Some(value) = lower_value(db, bindings, file_id, expression)
                        && let Some((unit, _)) = assignment_timescale(delay.syntax())
                    {
                        if let AssignmentValue::Signal(signal) = value {
                            relation.continuous_variable_delay = Some((signal, unit));
                        } else {
                            relation.continuous_delay_expression = Some((value, unit));
                        }
                        collect_operands(
                            db, bindings, file_id, expression.syntax(),
                            AssignmentInputKind::Control, false, &mut relation,
                        );
                    }
                }
            }
        } else {
            relation.delay_free_continuous = undelayed_continuous_target(db, *target, false);
        }
    }
    if access::assignment_operator(binary) == Some(ReferenceCategory::WRITE) {
        relation.target_field = lower_field_read(db, bindings, file_id, binary.left())
            .filter(|(signal, _)| relation.targets.contains(signal));
        let target = match lower_value(db, bindings, file_id, binary.left()) {
            // The signedness of a struct member applies to reads. Its lvalue
            // still designates the same bits in the packed receiver.
            Some(AssignmentValue::Cast(None, true, false, selection))
                if relation.target_field.is_some() => Some(*selection),
            target => target,
        };
        match target {
            Some(AssignmentValue::Signal(target) | AssignmentValue::ScopedSignal(target, _))
                if relation.targets == [target] =>
            {
                relation.value = lower_value(db, bindings, file_id, binary.right());
                if kind == AssignmentKind::Nonblocking
                    && let ast::Expression::TimingControlExpression(timed) = binary.right()
                    && let ast::TimingControl::Delay(delay) = timed.timing()
                    && delay.syntax().kind() == SyntaxKind::DELAY_CONTROL
                    && let Some((unit, precision)) = assignment_timescale(delay.syntax())
                    && let Some(delay_fs) = literal_delay_fs(delay.delay_value(), unit, precision)
                    && let Some(value) = lower_value(db, bindings, file_id, timed.expr())
                {
                    relation.delayed_nonblocking_value = Some((value, delay_fs));
                }
                relation.word_read = lower_word_read(db, bindings, file_id, binary.right());
                relation.field_read = lower_field_read(db, bindings, file_id, binary.right());
            }
            Some(AssignmentValue::Concat(parts))
                if parts.iter().enumerate().all(|(index, part)| {
                    matches!(part, AssignmentValue::ScopedComponent(_, _, component, _) if *component as usize == index)
                }) =>
            {
                relation.value = lower_value(db, bindings, file_id, binary.right());
            }
            Some(AssignmentValue::ScopedSelect(target, _, left, right))
                if relation.targets == [target] =>
            {
                relation.target_range = Some([left, right]);
                relation.value = lower_value(db, bindings, file_id, binary.right());
            }
            Some(AssignmentValue::Select(target, left, right)) if relation.targets == [target] => {
                relation.target_range = Some([left, right]);
                relation.value = lower_value(db, bindings, file_id, binary.right());
            }
            Some(AssignmentValue::PackedCoordinateSelect(target, coordinates)) if relation.targets == [target] => {
                relation.target_coordinates = Some(coordinates);
                relation.value = lower_value(db, bindings, file_id, binary.right());
            }
            Some(index @ (AssignmentValue::PackedIndexedSelect(target, _) |
                AssignmentValue::PackedPartSelect(target, ..) |
                AssignmentValue::PackedBoundSelect(target, ..))) if relation.targets == [target] => {
                relation.target_index = Some(index);
                relation.value = lower_value(db, bindings, file_id, binary.right());
            }
            Some(AssignmentValue::BitSelect(target, index)) if relation.targets == [target] => {
                relation.target_index = Some(*index);
                relation.value = lower_value(db, bindings, file_id, binary.right());
            }
            Some(AssignmentValue::IndexedPartSelect(target, index, part))
                if relation.targets == [target] =>
            {
                relation.target_index = Some(*index);
                relation.target_indexed_part = Some(part);
                relation.value = lower_value(db, bindings, file_id, binary.right());
            }
            _ => {
                if let [target] = relation.targets.as_slice()
                    && let ast::Expression::Name(ast::Name::IdentifierSelectName(name)) = binary.left()
                    && let Some(packed_word) =
                        TypeSystem::new(db).word_index_leaves_packed_vector(*target)
                {
                    let mut selectors = name.selectors().children();
                    if let Some(ast::Selector::BitSelect(select)) =
                        selectors.next().and_then(|selector| selector.selector())
                        && let Some(element) = lower_value(db, bindings, file_id, select.expr())
                    {
                        let selection = match selectors.next() {
                            None => Some(AssignmentValue::Signal(*target)),
                            Some(inner) if packed_word && selectors.next().is_none() => {
                                inner.selector().and_then(|selector| {
                                    lower_packed_selector(*target, selector, |expr| {
                                        lower_value(db, bindings, file_id, expr)
                                    })
                                    .filter(|value| !matches!(value, AssignmentValue::BoundSelect(..)))
                                })
                            }
                            _ => None,
                        };
                        if let Some(selection) = selection {
                            match selection {
                                AssignmentValue::Select(_, left, right) => {
                                    relation.target_range = Some([left, right]);
                                }
                                AssignmentValue::BitSelect(_, index) => {
                                    relation.target_index = Some(*index);
                                }
                                AssignmentValue::IndexedPartSelect(_, index, part) => {
                                    relation.target_index = Some(*index);
                                    relation.target_indexed_part = Some(part);
                                }
                                _ => {}
                            }
                            relation.target_element_index = Some(element);
                            relation.value = lower_value(db, bindings, file_id, binary.right());
                        }
                    }
                }
            }
        }
        if relation.target_field.is_some() && relation.value.is_none() {
            relation.value = lower_value(db, bindings, file_id, binary.right());
        }
    } else if kind == AssignmentKind::Blocking
        && let [target] = relation.targets.as_slice()
        && let Some(op) = match binary.operator_token().map(|token| token.kind()) {
            Some(TokenKind::AND_EQUAL) => Some(ValueBinary::BitAnd),
            Some(TokenKind::OR_EQUAL) => Some(ValueBinary::BitOr),
            Some(TokenKind::XOR_EQUAL) => Some(ValueBinary::BitXor),
            _ => None,
        }
        && let Some(AssignmentValue::Signal(receiver)) =
            lower_value(db, bindings, file_id, binary.left())
        && receiver == *target
        && let Some(rhs) = lower_value(db, bindings, file_id, binary.right())
    {
        // The receiver is read before each update. Restrict this expansion to
        // whole objects so an indexed lvalue is never evaluated twice.
        relation.value = Some(AssignmentValue::Binary(
            op,
            Box::new(AssignmentValue::Signal(receiver)),
            Box::new(rhs),
        ));
    }
    let mut seen = FxHashSet::default();
    relation.inputs.retain(|input| seen.insert(input.clone()));
    Some(relation)
}

/// Size the RHS once in the context of the complete concatenation, then
/// project its bits onto the ordered, disjoint packed destinations. Retain
/// the original multi-target relation when a shape or write order is unknown.
fn packed_write_components(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    binary: ast::BinaryExpression<'_>,
    write: &AssignmentRelation,
) -> Option<Vec<AssignmentRelation>> {
    if !matches!(
        write.kind,
        AssignmentKind::Blocking | AssignmentKind::Nonblocking | AssignmentKind::Continuous
    ) || !write.hierarchical_targets.is_empty()
        || access::assignment_operator(binary) != Some(ReferenceCategory::WRITE)
    {
        return None;
    }
    let continuous = matches!(write.kind, AssignmentKind::Continuous);
    if continuous {
        let assign = ast::ContinuousAssign::cast(binary.syntax().parent()?)?;
        if assign.delay().is_some() || assign.strength().is_some() {
            return None;
        }
    }
    let types = TypeSystem::new(db);
    let mut pending = vec![lower_value(db, bindings, file_id, binary.left())?];
    let mut parts = Vec::new();
    let mut ranges = FxHashMap::<DefId, Vec<(i32, i32)>>::default();
    let mut width = 0u32;
    while let Some(part) = pending.pop() {
        let (target, range) = match part {
            AssignmentValue::Concat(children) => {
                pending.extend(children.into_iter().rev());
                continue;
            }
            AssignmentValue::Signal(signal) => (signal, None),
            AssignmentValue::Select(signal, left, right) => (signal, Some([left, right])),
            _ => return None,
        };
        if parts.len() >= 64 || !write.targets.contains(&target) {
            return None;
        }
        let layout = types.literal_packed_range_of_def(target)?;
        let [left, right] = range.unwrap_or(layout);
        let (lo, hi) = (left.min(right), left.max(right));
        let written = ranges.entry(target).or_default();
        if lo < layout[0].min(layout[1])
            || hi > layout[0].max(layout[1])
            || (left != right && (left < right) != (layout[0] < layout[1]))
            || written.iter().any(|&(first, last)| lo <= last && hi >= first)
        {
            return None;
        }
        written.push((lo, hi));
        let size = left.abs_diff(right).checked_add(1)?;
        width = width.checked_add(size)?;
        if width > 4096 {
            return None;
        }
        parts.push((target, range, size, types.packed_vector_is_two_state(target)?));
    }
    if parts.is_empty() || !write.targets.iter().all(|target| ranges.contains_key(target)) {
        return None;
    }
    let rhs = lower_value(db, bindings, file_id, binary.right())?;
    let packed = AssignmentValue::Cast(Some(width), false, false, Box::new(rhs));
    let mut end = width as i32;
    let mut result = Vec::with_capacity(parts.len());
    for (target, range, size, two_state) in parts {
        let left = end - 1;
        end -= size as i32;
        let slice = AssignmentValue::Slice(Box::new(packed.clone()), left, end);
        let mut part = write.clone();
        part.targets = vec![target];
        part.target_range = range;
        part.delay_free_continuous = continuous && undelayed_continuous_target(db, target, false);
        part.value = Some(if two_state {
            AssignmentValue::Cast(Some(size), false, true, Box::new(slice))
        } else {
            slice
        });
        result.push(part);
    }
    Some(result)
}

fn increment_operand(node: SyntaxNode<'_>) -> Option<ast::Expression<'_>> {
    if let Some(prefix) = ast::PrefixUnaryExpression::cast(node) {
        return matches!(
            prefix.operator_token()?.kind(),
            TokenKind::DOUBLE_PLUS | TokenKind::DOUBLE_MINUS
        )
        .then(|| prefix.operand());
    }
    let postfix = ast::PostfixUnaryExpression::cast(node)?;
    matches!(postfix.operator_token()?.kind(), TokenKind::DOUBLE_PLUS | TokenKind::DOUBLE_MINUS)
        .then(|| postfix.operand())
}

fn update_relation(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    node: SyntaxNode<'_>,
    operand: ast::Expression<'_>,
) -> Option<AssignmentRelation> {
    let mut relation =
        unresolved_effect_relation(db, bindings, file_id, node, AssignmentKind::Blocking, operand, None)?;
    relation.unresolved_effects.push(TraceLimit::UpdateEvaluation(relation.location));
    match lower_value(db, bindings, file_id, operand) {
        Some(AssignmentValue::Select(target, left, right)) if relation.targets == [target] => {
            relation.target_range = Some([left, right]);
        }
        Some(AssignmentValue::PackedCoordinateSelect(target, coordinates)) if relation.targets == [target] => {
            relation.target_coordinates = Some(coordinates);
        }
        Some(index @ (AssignmentValue::PackedIndexedSelect(target, _) |
            AssignmentValue::PackedPartSelect(target, ..) |
            AssignmentValue::PackedBoundSelect(target, ..))) if relation.targets == [target] => {
            relation.target_index = Some(index);
        }
        Some(AssignmentValue::BitSelect(target, index)) if relation.targets == [target] => {
            relation.target_index = Some(*index);
        }
        _ => {}
    }
    Some(relation)
}

fn preceding_memory_guard(
    db: &dyn WorkspaceSymbolIndexDb,
    file_id: FileId,
    node: SyntaxNode<'_>,
) -> Option<FileRange> {
    let call = ast::InvocationExpression::cast(node)?;
    let name = crate::signature_help::system_identifier_of(call.left())?;
    if !matches!(name.as_str(), "$readmemh" | "$readmemb") {
        return None;
    }
    let statement = node.parent()?;
    if statement.kind() != SyntaxKind::EXPRESSION_STATEMENT {
        return None;
    }
    let block = ast::BlockStatement::cast(statement.parent()?)?;
    if block.syntax().kind() != SyntaxKind::SEQUENTIAL_BLOCK_STATEMENT {
        return None;
    }
    let mut previous = None;
    for item in block.items().children() {
        if item.syntax() == statement {
            let guard = ast::ConditionalStatement::cast(previous?)?;
            let (file_id, range) =
                resolve_source_range(db, file_id.into(), guard.syntax().text_range()?)?;
            return Some(FileRange { file_id, range });
        }
        previous = Some(item.syntax());
    }
    None
}

fn unresolved_effect_relation(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    node: SyntaxNode<'_>,
    kind: AssignmentKind,
    target: ast::Expression<'_>,
    value: Option<ast::Expression<'_>>,
) -> Option<AssignmentRelation> {
    let (location_file, range) = resolve_source_range(db, file_id.into(), node.text_range()?)?;
    let mut relation = AssignmentRelation {
        primitive: None,
        kind,
        location: FileRange { file_id: location_file, range },
        process: None,
        preceding_runtime_guard: preceding_memory_guard(db, file_id, node),
        macro_operator: None,
        latch_process: false,
        implicit_sensitivity_process: false,
        targets: Vec::new(),
        hierarchical_targets: Vec::new(),
        inputs: Vec::new(),
        guards: Vec::new(),
        case_entries: Vec::new(),
        wait_entries: Vec::new(),
        standalone_wait_entries: Vec::new(),
        wait_predicates: Vec::new(),
        generate_branches: enclosing_generate_branches(db, bindings, file_id, node),
        value: None,
        word_read: None,
        field_read: None,
        target_field: None,
        target_range: None,
        target_coordinates: None,
        target_index: None,
        target_element_index: None,
        target_indexed_part: None,
        // Gate indexing can resolve a plain combinational device after
        // collecting all terminals. Keep any lookup failures it encounters.
        has_unresolved_operands: kind != AssignmentKind::Primitive,
        trigger_resolved: None,
        delay_free_continuous: false,
        continuous_drive_strength: None,
        continuous_delay_fs: None,
        continuous_variable_delay: None,
        continuous_delay_expression: None,
        continuous_delay_tuple: None,
        delayed_nonblocking_value: None,
        linear_write_order: None,
        initial_offset_fs: None,
        initialization_at_start: false,
        unresolved_control_only: false,
        unresolved_effects: Vec::new(),
    };
    collect_operands(db, bindings, file_id, target.syntax(), AssignmentInputKind::Data, true, &mut relation);
    if relation.targets.is_empty() {
        return None;
    }
    if let Some(value) = value {
        collect_operands(
            db, bindings,
            file_id,
            value.syntax(),
            AssignmentInputKind::Data,
            false,
            &mut relation,
        );
    }
    collect_enclosing_controls(db, bindings, file_id, node, &mut relation);
    let mut seen = FxHashSet::default();
    relation.inputs.retain(|input| seen.insert(input.clone()));
    Some(relation)
}

fn lower_field_read(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    expression: ast::Expression<'_>,
) -> Option<(DefId, String)> {
    let ast::Expression::Name(ast::Name::ScopedName(name)) = expression else { return None };
    if name.separator()?.kind() != TokenKind::DOT {
        return None;
    }
    let ast::Name::IdentifierName(base) = name.left() else { return None };
    let ast::Name::IdentifierName(field) = name.right() else { return None };
    let token = SyntaxTokenWithParent { parent: field.syntax(), tok: field.identifier()? };
    if data_def(db, bindings, file_id, token)?.kind(db) != hir_def::symbol::DefKind::StructMember {
        return None;
    }
    let identifier = token.tok.raw_text();
    let field = identifier.trim().trim_start_matches('\\').to_owned();
    Some((identifier_def(db, bindings, file_id, base)?, field))
}

fn lower_word_read(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    expression: ast::Expression<'_>,
) -> Option<(DefId, AssignmentValue<DefId>)> {
    let ast::Expression::Name(ast::Name::IdentifierSelectName(name)) = expression else {
        return None;
    };
    let token = SyntaxTokenWithParent { parent: name.syntax(), tok: name.identifier()? };
    let signal = data_def(db, bindings, file_id, token)?;
    if TypeSystem::new(db).word_index_leaves_packed_vector(signal) != Some(true) {
        return None;
    }
    let mut selectors = name.selectors().children();
    let ast::Selector::BitSelect(select) = selectors.next()?.selector()? else {
        return None;
    };
    if selectors.next().is_some() {
        return None;
    }
    Some((signal, lower_value(db, bindings, file_id, select.expr())?))
}

fn signing_system_cast(
    invocation: ast::InvocationExpression<'_>,
) -> Option<(bool, ast::Expression<'_>)> {
    let signed = match crate::signature_help::system_identifier_of(invocation.left()).as_deref() {
        Some("$signed") => true,
        Some("$unsigned") => false,
        _ => return None,
    };
    Some((signed, single_ordered_argument(invocation)?))
}

fn single_ordered_argument(invocation: ast::InvocationExpression<'_>) -> Option<ast::Expression<'_>> {
    let arguments = invocation.arguments()?;
    let mut arguments = arguments.parameters().children();
    let argument = arguments.next()?;
    if arguments.next().is_some() {
        return None;
    }
    ordered_argument(argument)
}

fn ordered_argument(argument: ast::Argument<'_>) -> Option<ast::Expression<'_>> {
    let ast::Argument::OrderedArgument(argument) = argument else { return None };
    let ast::PropertyExpr::SimplePropertyExpr(property) = argument.expr() else {
        return None;
    };
    let ast::SequenceExpr::SimpleSequenceExpr(sequence) = property.expr() else {
        return None;
    };
    sequence.repetition().is_none().then(|| sequence.expr())
}

// Array queries read the declaration, not the current value of their operand.
// Retain instance parameters symbolically so a width override survives the
// file-level trace. Limit this to a single packed vector with known bounds.
fn lower_shape_query(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    invocation: ast::InvocationExpression<'_>,
) -> Option<(AssignmentValue<DefId>, Vec<DefId>)> {
    use AssignmentValue as Value;
    let name = crate::signature_help::system_identifier_of(invocation.left())?;
    let query = name.as_str();
    let integer = |n: i32| Value::Literal(format!("{n:032b}"), true);
    if query == "$clog2" {
        if let Some(ast::Expression::Name(ast::Name::IdentifierName(argument))) =
            single_ordered_argument(invocation)
            && let Some(def) = identifier_def(db, bindings, file_id, argument)
            && parameter_declarator(db, def).is_some()
            && def.declaration_origin(db).container_id(db).module_kind(db) != Some(ModuleKind::Package)
        {
            // The instance can override the argument after the file trace.
            return Some((Value::Unary(ValueUnary::Clog2, Box::new(Value::Signal(def))), vec![def]));
        }
        let call = ast::Expression::InvocationExpression(invocation);
        let expr = SemanticsImpl::new(db).resolve_expr(file_id.into(), call)?;
        let value = i32::try_from(packed_bound(db, expr, 32, &mut 1024)?).ok()?;
        return Some((integer(value), Vec::new()));
    }
    if !matches!(query, "$high" | "$low" | "$left" | "$right" | "$bits" | "$size") {
        return None;
    }
    let ast::Expression::Name(ast::Name::IdentifierName(argument)) = single_ordered_argument(invocation)? else {
        return None;
    };
    let def = identifier_def(db, bindings, file_id, argument)?;
    let types = TypeSystem::new(db);
    if query == "$bits" && types.packed_dimension_count_of_def(def) == Some(0) {
        return Some((integer(1), Vec::new()));
    }
    let [left, right] = types.single_packed_bounds(def)?;
    let parameters = std::cell::RefCell::new(Vec::new());
    let bound = |expr: OwnerRef<ExprId>| {
        if let Some(value) = packed_bound(db, expr, 32, &mut 1024) {
            return Some(integer(i32::try_from(value).ok()?));
        }
        let file = expr.cont_id.file(db);
        if file != file_id.into() {
            return None;
        }
        let source = db.body_with_source_map(expr.cont_id).source_map().expr_srcs.hir_to_src(expr.value)?;
        let tree = db.parse(file);
        let node = db.ast_id_map(file).node(source, &tree)?;
        // Do not recurse through declarations such as $bits(other_vector).
        if node.elem_preorder().enumerate().any(|(i, event)| {
            i > 512 || matches!(event, WalkEvent::Enter(SyntaxElement::Node(n))
                if ast::InvocationExpression::cast(n).is_some())
        }) {
            return None;
        }
        let value = lower_value_at_depth(db, bindings, file_id, ast::Expression::cast(node)?, 0, ValueContext::Index)?;
        let value = value.try_map(&|parameter| {
            parameter_declarator(db, parameter)?;
            let mut seen = parameters.borrow_mut();
            if !seen.contains(&parameter) {
                seen.push(parameter);
            }
            Some(parameter)
        })?;
        Some(Value::Cast(Some(32), true, false, Box::new(value)))
    };
    let result = match query {
        "$left" => bound(left)?,
        "$right" => bound(right)?,
        _ => {
            let (a, b) = (bound(left)?, bound(right)?);
            let binary = |op, a, b| Value::Binary(op, Box::new(a), Box::new(b));
            let descending = binary(ValueBinary::Greater, a.clone(), b.clone());
            let (yes, no) = match query {
                "$high" => (a, b),
                "$low" => (b, a),
                _ => {
                    let size = |a, b| binary(ValueBinary::Add, binary(ValueBinary::Subtract, a, b), integer(1));
                    (size(a.clone(), b.clone()), size(b, a))
                }
            };
            let conditional = Value::Conditional(Box::new(descending), Box::new(yes), Box::new(no));
            Value::Cast(Some(32), true, false, Box::new(conditional))
        }
    };
    Some((result, parameters.into_inner()))
}

fn lower_value(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    expression: ast::Expression<'_>,
) -> Option<AssignmentValue<DefId>> {
    lower_value_at_depth(db, bindings, file_id, expression, 0, ValueContext::Runtime)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ValueContext {
    Runtime,
    Index,
    Generate,
}

fn generate_constant(db: &dyn WorkspaceSymbolIndexDb, def: DefId) -> Option<AssignmentValue<DefId>> {
    let origin = def.declaration_origin(db);
    if matches!(origin.loc(db), DefOriginLoc::EnumMember { .. }) {
        let value = trace_enum_value(db, def)?;
        return Some(AssignmentValue::Literal(value.bits, value.signed));
    }
    if origin.container_id(db).module_kind(db) != Some(ModuleKind::Package) {
        return None;
    }
    let value = package_parameter_value(db, def, 32, &mut 1024)?;
    let width = value.width;
    let bits = value.bits_at(width)?;
    Some(AssignmentValue::Literal(format!("{bits:0width$b}"), value.signed))
}

fn lower_value_at_depth(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    expression: ast::Expression<'_>,
    depth: usize,
    context: ValueContext,
) -> Option<AssignmentValue<DefId>> {
    if depth >= 32 {
        return None;
    }
    use ast::{Expression, Name, PrimaryExpression};
    let lower = |expr| lower_value_at_depth(db, bindings, file_id, expr, depth + 1, context);
    let boxed = |expr| lower(expr).map(Box::new);
    match expression {
        Expression::Name(Name::IdentifierName(name)) => {
            let token = SyntaxTokenWithParent { parent: name.syntax(), tok: name.identifier()? };
            let definition = trace_definition(db, bindings, file_id, token);
            if let Some(index) = generate_index(db, token, definition.as_ref()) {
                return Some(AssignmentValue::GenerateIndex(index));
            }
            let def = identifier_def(db, bindings, file_id, name)?;
            if context == ValueContext::Generate && let Some(value) = generate_constant(db, def) {
                return Some(value);
            }
            Some(AssignmentValue::Signal(def))
        }
        Expression::Name(Name::ScopedName(name)) => {
            let Name::IdentifierName(component) = name.right() else { return None };
            let token =
                SyntaxTokenWithParent { parent: component.syntax(), tok: component.identifier()? };
            if name.separator()?.kind() == TokenKind::DOUBLE_COLON && context == ValueContext::Generate {
                return generate_constant(db, data_def(db, bindings, file_id, token)?);
            }
            if name.separator()?.kind() != TokenKind::DOT {
                return None;
            }
            if virtual_interface_access(db, file_id, token).is_some() {
                return None;
            }
            let (source, range) = resolve_source_range(db, file_id.into(), token.text_range()?)?;
            if source != file_id {
                return None;
            }
            let offset = range.start().into();
            if let Some((_, parts)) = compound_interface_operand(db, bindings, file_id, token) {
                return Some(AssignmentValue::Concat(parts.into_iter().enumerate().map(
                    |(component, (signal, range))| {
                        AssignmentValue::ScopedComponent(signal, offset, component as u32, range.fixed())
                    },
                ).collect()));
            }
            let def = data_def(db, bindings, file_id, token)?;
            if def.kind(db) == hir_def::symbol::DefKind::StructMember {
                let Name::IdentifierName(base) = name.left() else { return None };
                let receiver = identifier_def(db, bindings, file_id, base)?;
                let mut remaining = 1024;
                let ([left, right], signed) = TypeSystem::new(db)
                    .packed_member_range_with(receiver, def, |expr| {
                        packed_bound(db, expr, 32, &mut remaining)
                    })?;
                let selected = AssignmentValue::Select(receiver, left, right);
                return Some(if signed {
                    AssignmentValue::Cast(None, true, false, Box::new(selected))
                } else {
                    selected
                });
            }
            let selection = interface_operand(db, bindings, file_id, token)
                .and_then(|operand| operand.selection.fixed());
            Some(match selection {
                Some([left, right]) => AssignmentValue::ScopedSelect(def, offset, left, right),
                None => AssignmentValue::ScopedSignal(def, offset),
            })
        }
        Expression::Name(Name::IdentifierSelectName(name)) => {
            let def = data_def(
                db, bindings,
                file_id,
                SyntaxTokenWithParent { parent: name.syntax(), tok: name.identifier()? },
            )?;
            let selectors = name.selectors().children().map(|select| select.selector())
                .collect::<Option<Vec<_>>>()?;
            let types = TypeSystem::new(db);
            let count = types.packed_dimension_count_of_def(def)
                .or_else(|| packed_enum_array(db, def).map(|_| 2));
            if count.is_some_and(|count| count > 1) || count.is_none() && named_packed_array(db, def) {
                if selectors.is_empty() || count.is_some_and(|count| selectors.len() > count) {
                    return None;
                }
                let (last, prefix) = selectors.split_last()?;
                let mut coordinates = prefix.iter().map(|selector| {
                    let ast::Selector::BitSelect(select) = selector else { return None };
                    lower(select.expr())
                }).collect::<Option<Vec<_>>>()?;
                match last {
                    ast::Selector::BitSelect(select) => coordinates.push(lower(select.expr())?),
                    selector => {
                        let (index, part) = match lower_packed_selector(def, *selector, lower)? {
                            AssignmentValue::IndexedPartSelect(_, index, part) => (index, part),
                            AssignmentValue::Select(_, left, right) => (
                                Box::new(AssignmentValue::Literal(format!("{right:032b}"), true)),
                                IndexedPartSelect {
                                    width: left.abs_diff(right) + 1,
                                    ascending_indices: left >= right,
                                },
                            ),
                            AssignmentValue::BoundSelect(_, left, right) => {
                                return Some(AssignmentValue::PackedBoundSelect(
                                    def, coordinates, types.literal_packed_dimensions_of_def(def), left, right,
                                ));
                            }
                            _ => return None,
                        };
                        return Some(AssignmentValue::PackedPartSelect(
                            def, coordinates, types.literal_packed_dimensions_of_def(def), index, part,
                        ));
                    }
                }
                let Some(point) = coordinates.iter().map(packed_literal_coordinate).collect::<Option<Vec<_>>>() else {
                    return Some(AssignmentValue::PackedIndexedSelect(def, coordinates));
                };
                return match types.literal_packed_dimensions_of_def(def) {
                    Some(dimensions) => lower_packed_coordinates(def, &dimensions, &point),
                    None => Some(AssignmentValue::PackedCoordinateSelect(def, point)),
                };
            }
            let [selector] = selectors.as_slice() else { return None };
            lower_select(db, def, *selector, lower)
        }
        Expression::ElementSelectExpression(select) => {
            let AssignmentValue::Signal(def) = lower(select.left())? else {
                return None;
            };
            lower_select(db, def, select.select().selector()?, lower)
        }
        Expression::PrimaryExpression(PrimaryExpression::ParenthesizedExpression(inner)) => {
            lower(inner.expression())
        }
        Expression::PrimaryExpression(PrimaryExpression::LiteralExpression(literal)) => {
            let token = literal.literal()?;
            if context != ValueContext::Runtime && token.kind() == TokenKind::INTEGER_LITERAL {
                let value = i32::try_from(token.int()?.get_single_word()?).ok()?;
                return Some(AssignmentValue::Literal(format!("{value:032b}"), true));
            }
            match token.raw_text().to_ascii_lowercase().as_str() {
                "0" => Some(AssignmentValue::UnsignedBit(false)),
                "1" => Some(AssignmentValue::UnsignedBit(true)),
                "'0" => Some(AssignmentValue::FillBit(false)),
                "'1" => Some(AssignmentValue::FillBit(true)),
                "'x" => Some(AssignmentValue::FillUnknown('x')),
                "'z" => Some(AssignmentValue::FillUnknown('z')),
                _ if token.kind() == TokenKind::INTEGER_LITERAL => integer_value(&token.int()?),
                _ => None,
            }
        }
        Expression::PrimaryExpression(PrimaryExpression::IntegerVectorExpression(literal)) => {
            integer_value(&literal.value()?.int()?)
        }
        Expression::PrimaryExpression(PrimaryExpression::ConcatenationExpression(concat)) => {
            Some(AssignmentValue::Concat(
                concat.expressions().children().map(lower).collect::<Option<_>>()?,
            ))
        }
        Expression::PrimaryExpression(PrimaryExpression::MultipleConcatenationExpression(repeat)) => {
            let count = boxed(repeat.expression())?;
            let parts = repeat.concatenation().expressions().children()
                .map(lower).collect::<Option<Vec<_>>>()?;
            Some(AssignmentValue::BoundRepeat(count, Box::new(AssignmentValue::Concat(parts))))
        }
        Expression::CastExpression(cast) => {
            let ast::DataType::IntegerType(ty) = cast.left().as_data_type()? else {
                return None;
            };
            if ty.dimensions().children().next().is_some() {
                return None;
            }
            use ast::IntegerType::*;
            let (width, default_signed, two_state) = match ty {
                ByteType(_) => (8, true, true),
                ShortIntType(_) => (16, true, true),
                IntType(_) => (32, true, true),
                LongIntType(_) => (64, true, true),
                IntegerType(_) => (32, true, false),
                TimeType(_) => (64, false, false),
                BitType(_) => (1, false, true),
                LogicType(_) | RegType(_) => (1, false, false),
            };
            let signed = ty
                .signing()
                .map_or(default_signed, |token| token.kind() == TokenKind::SIGNED_KEYWORD);
            Some(AssignmentValue::Cast(
                Some(width),
                signed,
                two_state,
                boxed(Expression::cast(cast.right().syntax())?)?,
            ))
        }
        Expression::SignedCastExpression(cast) => {
            let inner = Expression::cast(cast.inner().syntax())?;
            let signed = match cast.signing()?.kind() {
                TokenKind::SIGNED_KEYWORD => true,
                TokenKind::UNSIGNED_KEYWORD => false,
                _ => return None,
            };
            Some(AssignmentValue::Cast(None, signed, false, boxed(inner)?))
        }
        Expression::InvocationExpression(invocation) => {
            if let Some((query, _)) = lower_shape_query(db, bindings, file_id, invocation) {
                return Some(query);
            }
            if let Some((value, _)) = lookup::lower_enum_function(db, bindings, file_id, invocation) {
                return Some(value);
            }
            if context == ValueContext::Generate
                && let Some(value) = lookup::lower_generate_reduction(db, bindings, file_id, invocation)
            {
                return Some(value);
            }
            let (signed, inner) = signing_system_cast(invocation)?;
            Some(AssignmentValue::Cast(None, signed, false, boxed(inner)?))
        }
        Expression::PrefixUnaryExpression(unary) => {
            let op = match unary.operator_token()?.kind() {
                TokenKind::TILDE => ValueUnary::BitNot,
                TokenKind::PLUS => return lower(unary.operand()),
                TokenKind::MINUS => ValueUnary::Negate,
                TokenKind::EXCLAMATION => ValueUnary::Not,
                TokenKind::AND => ValueUnary::ReduceAnd,
                TokenKind::OR => ValueUnary::ReduceOr,
                TokenKind::XOR => ValueUnary::ReduceXor,
                _ => return None,
            };
            Some(AssignmentValue::Unary(op, boxed(unary.operand())?))
        }
        Expression::BinaryExpression(binary) => {
            if binary.operator_token()?.kind() == TokenKind::DOUBLE_STAR {
                return lookup::power_of_two(binary, lower);
            }
            let op = match binary.operator_token()?.kind() {
                TokenKind::AND => ValueBinary::BitAnd,
                TokenKind::OR => ValueBinary::BitOr,
                TokenKind::XOR => ValueBinary::BitXor,
                TokenKind::DOUBLE_AND => ValueBinary::And,
                TokenKind::DOUBLE_OR => ValueBinary::Or,
                TokenKind::DOUBLE_EQUALS => ValueBinary::Equal,
                TokenKind::EXCLAMATION_EQUALS => ValueBinary::NotEqual,
                TokenKind::TRIPLE_EQUALS => ValueBinary::CaseEqual,
                TokenKind::EXCLAMATION_DOUBLE_EQUALS => ValueBinary::CaseNotEqual,
                TokenKind::LESS_THAN => ValueBinary::Less,
                TokenKind::LESS_THAN_EQUALS => ValueBinary::LessEqual,
                TokenKind::GREATER_THAN => ValueBinary::Greater,
                TokenKind::GREATER_THAN_EQUALS => ValueBinary::GreaterEqual,
                TokenKind::PLUS => ValueBinary::Add,
                TokenKind::MINUS => ValueBinary::Subtract,
                TokenKind::STAR => ValueBinary::Multiply,
                TokenKind::SLASH => ValueBinary::Divide,
                TokenKind::PERCENT => ValueBinary::Modulo,
                TokenKind::LEFT_SHIFT | TokenKind::TRIPLE_LEFT_SHIFT => ValueBinary::ShiftLeft,
                TokenKind::RIGHT_SHIFT => ValueBinary::ShiftRight,
                TokenKind::TRIPLE_RIGHT_SHIFT => ValueBinary::ArithmeticShiftRight,
                _ => return None,
            };
            Some(AssignmentValue::Binary(op, boxed(binary.left())?, boxed(binary.right())?))
        }
        Expression::ConditionalExpression(conditional) => {
            let mut conditions = conditional.predicate().conditions().children();
            let condition = conditions.next()?;
            if conditions.next().is_some() || condition.matches_clause().is_some() {
                return None;
            }
            Some(AssignmentValue::Conditional(
                boxed(condition.expr())?,
                boxed(conditional.left())?,
                boxed(conditional.right())?,
            ))
        }
        _ => None,
    }
}

fn integer_value(integer: &syntax::value::SVInt) -> Option<AssignmentValue<DefId>> {
    let width = integer.get_bit_width();
    if !(1..=4096).contains(&width) {
        return None;
    }
    let serialized = integer.serialize(2).to_ascii_lowercase();
    let negative = serialized.strip_prefix('-');
    let magnitude = negative.unwrap_or(&serialized);
    if magnitude.is_empty()
        || magnitude.len() > width
        || !magnitude.bytes().all(|bit| matches!(bit, b'0' | b'1' | b'x' | b'z'))
    {
        return None;
    }
    let first = magnitude.as_bytes()[0];
    let pad = if matches!(first, b'x' | b'z') { first } else { b'0' };
    let mut bits = vec![pad; width - magnitude.len()];
    bits.extend_from_slice(magnitude.as_bytes());
    if negative.is_some() {
        if !integer.is_signed() || integer.has_unknown() {
            return None;
        }
        // Slang formats a signed negative as minus and magnitude. Its two's
        // complement keeps the low set bit and flips all more significant bits.
        let low_set = bits.iter().rposition(|&bit| bit == b'1')?;
        for bit in &mut bits[..low_set] {
            *bit = if *bit == b'0' { b'1' } else { b'0' };
        }
    }
    Some(AssignmentValue::Literal(String::from_utf8(bits).ok()?, integer.is_signed()))
}

fn lower_select<'a>(
    db: &dyn WorkspaceSymbolIndexDb,
    def: DefId,
    selector: ast::Selector<'a>,
    lower: impl Fn(ast::Expression<'a>) -> Option<AssignmentValue<DefId>>,
) -> Option<AssignmentValue<DefId>> {
    // A subscript on an unpacked or multidimensional packed array can select
    // more than one bit. The trace value format models a single packed range.
    TypeSystem::new(db).packed_signedness_of_def(def)?;
    lower_packed_selector(def, selector, lower)
}

fn lower_packed_selector<'a>(
    def: DefId,
    selector: ast::Selector<'a>,
    lower: impl Fn(ast::Expression<'a>) -> Option<AssignmentValue<DefId>>,
) -> Option<AssignmentValue<DefId>> {
    let index = |expression: ast::Expression<'_>| -> Option<i32> {
        let ast::Expression::PrimaryExpression(ast::PrimaryExpression::LiteralExpression(literal)) =
            expression
        else {
            return None;
        };
        let token = literal.literal()?;
        if token.kind() != TokenKind::INTEGER_LITERAL {
            return None;
        }
        i32::try_from(token.int()?.get_single_word()?).ok()
    };
    let (left, right) = match selector {
        ast::Selector::BitSelect(select) => {
            if let Some(bit) = index(select.expr()) {
                (bit, bit)
            } else {
                return Some(AssignmentValue::BitSelect(def, Box::new(lower(select.expr())?)));
            }
        }
        ast::Selector::RangeSelect(select @ ast::RangeSelect::SimpleRangeSelect(_)) => {
            match (index(select.left()), index(select.right())) {
                (Some(left), Some(right)) => (left, right),
                _ => return Some(AssignmentValue::BoundSelect(
                    def, Box::new(lower(select.left())?), Box::new(lower(select.right())?),
                )),
            }
        }
        ast::Selector::RangeSelect(select) => {
            let width = u32::try_from(index(select.right())?).ok()?;
            if width == 0 || width > 4096 {
                return None;
            }
            let part = IndexedPartSelect {
                width,
                ascending_indices: matches!(select, ast::RangeSelect::AscendingRangeSelect(_)),
            };
            return Some(AssignmentValue::IndexedPartSelect(def, Box::new(lower(select.left())?), part));
        }
    };
    (left.abs_diff(right) < 4096).then_some(AssignmentValue::Select(def, left, right))
}

fn packed_literal_coordinate(value: &AssignmentValue<DefId>) -> Option<i32> {
    match value {
        AssignmentValue::UnsignedBit(bit) => Some(i32::from(*bit)),
        AssignmentValue::Literal(bits, signed) => {
            let value = EnumArithmetic::from_bits(bits, *signed)?;
            if *signed {
                i32::try_from(value.signed_bits as i128).ok()
            } else {
                i32::try_from(value.unsigned_bits).ok()
            }
        }
        AssignmentValue::Unary(ValueUnary::Negate, operand) => packed_literal_coordinate(operand)?.checked_neg(),
        _ => None,
    }
}

fn lower_packed_coordinates(
    def: DefId,
    dimensions: &[[i32; 2]],
    point: &[i32],
) -> Option<AssignmentValue<DefId>> {
    let mut offset = 0i64;
    let mut width = 1i64;
    let mut selection_width = 1i64;
    for (index, [left, right]) in dimensions.iter().copied().enumerate().rev() {
        let size = i64::from(left.abs_diff(right)) + 1;
        if let Some(&coordinate) = point.get(index) {
            if coordinate < left.min(right) || coordinate > left.max(right) {
                return None;
            }
            offset = offset.checked_add(width.checked_mul(i64::from(coordinate.abs_diff(right)))?)?;
        } else {
            selection_width = selection_width.checked_mul(size)?;
        }
        width = width.checked_mul(size)?;
    }
    if selection_width > 4096 || width - 1 > i64::from(i32::MAX) {
        return None;
    }
    Some(AssignmentValue::Select(def, (offset + selection_width - 1) as i32, offset as i32))
}

fn generate_case_clause(item: ast::CaseItem<'_>) -> Option<SyntaxNode<'_>> {
    match item {
        ast::CaseItem::StandardCaseItem(item) => Some(item.clause().syntax()),
        ast::CaseItem::DefaultCaseItem(item) => Some(item.clause().syntax()),
        ast::CaseItem::PatternCaseItem(_) => None,
    }
}

fn generate_case_match(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    case: ast::CaseGenerate<'_>,
) -> Option<GenerateCaseMatch> {
    let lower = |expression| {
        let value = lower_value_at_depth(db, bindings, file_id, expression, 0, ValueContext::Generate)?;
        let supported = match &value {
            AssignmentValue::Literal(..) | AssignmentValue::GenerateIndex(_) => true,
            AssignmentValue::Unary(ValueUnary::Negate, operand) => {
                matches!(operand.as_ref(), AssignmentValue::Literal(..))
            }
            _ => false,
        };
        if !supported {
            return None;
        }
        value.try_map(&|_| None)
    };
    let selector = lower(case.condition())?;
    let mut labels = Vec::new();
    for item in case.items().children() {
        let ast::CaseItem::StandardCaseItem(item) = item else {
            return None;
        };
        let mut expressions = item.expressions().children().peekable();
        expressions.peek()?;
        for expression in expressions {
            if labels.len() == 32 {
                return None;
            }
            labels.push(lower(expression)?);
        }
    }
    (!labels.is_empty()).then_some(GenerateCaseMatch { selector, labels })
}

fn generate_parameter_dimensions(
    db: &dyn WorkspaceSymbolIndexDb,
    def: DefId,
) -> Option<Vec<[i32; 2]>> {
    if let Some((outer, inner)) = packed_enum_array(db, def) {
        return Some(vec![outer?, inner]);
    }
    let types = TypeSystem::new(db);
    if let Some(dimensions) = types.literal_packed_dimensions_of_def(def) {
        return Some(dimensions);
    }
    let [left, right] = types.single_packed_bounds(def)?;
    let mut remaining = 1024;
    Some(vec![[
        i32::try_from(packed_bound(db, left, 32, &mut remaining)?).ok()?,
        i32::try_from(packed_bound(db, right, 32, &mut remaining)?).ok()?,
    ]])
}

fn generate_condition(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    expression: ast::Expression<'_>,
) -> Option<(AssignmentValue<usize>, Vec<GenerateParameter>)> {
    let value = lower_value_at_depth(db, bindings, file_id, expression, 0, ValueContext::Generate)?;
    let parameters = std::cell::RefCell::new(Vec::new());
    let slots = std::cell::RefCell::new(FxHashMap::default());
    let condition = value.try_map(&|def| {
        if let Some(id) = slots.borrow().get(&def) {
            return Some(*id);
        }
        let (decl, _) = parameter_declarator(db, def)?;
        if decl.cont_id.module_kind(db) == Some(ModuleKind::Package) {
            return None;
        }
        let mut parameters = parameters.borrow_mut();
        let id = parameters.len();
        if id >= 32 {
            return None;
        }
        let source = def.declaration_origin(db).name_range(db)?;
        let (file_id, range) = resolve_source_range(db, source.file_id, source.value)?;
        parameters.push(GenerateParameter {
            name: def.name(db)?.to_string(),
            declaration: FileRange { file_id, range },
            packed_dimensions: generate_parameter_dimensions(db, def),
        });
        slots.borrow_mut().insert(def, id);
        Some(id)
    })?;
    Some((condition, parameters.into_inner()))
}

fn enclosing_generate_branches(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    mut child: SyntaxNode<'_>,
) -> Vec<GenerateBranch> {
    let label = |node| {
        let name = ast::GenerateBlock::cast(node).and_then(|block| block.name());
        let block = node.text_range();
        let (name, range) = if let Some(token) = name {
            (
                token.raw_text().trim().trim_start_matches('\\').to_owned(),
                SyntaxTokenWithParent { parent: node, tok: token }.text_range()?,
            )
        } else {
            (String::new(), block?)
        };
        Some(GenerateLabel {
            name,
            source: FileRange { file_id, range },
            block_end: block.map(|range| range.end()),
            unique_line: false,
        })
    };
    let mut branches: Vec<GenerateBranch> = Vec::new();
    while let Some(ancestor) = child.parent() {
        if ast::ModuleDeclaration::can_cast(ancestor.kind()) {
            break;
        }
        if let Some(condition) = ast::IfGenerate::cast(ancestor) {
            let first = label(condition.block().syntax());
            let otherwise = condition.else_clause();
            let in_first = child == condition.block().syntax();
            let mut next = otherwise.map(|part| part.clause().syntax());
            // A direct `else if` introduces no intervening generate scope.
            // Only an explicit enclosing block creates another path segment.
            if !in_first && next.and_then(ast::IfGenerate::cast).is_some()
                && let Some(inner) = branches.last_mut()
            {
                inner.alternatives.extend(first);
            } else {
                let mut branch = GenerateBranch::default();
                if in_first {
                    branch.selected = first;
                    while let Some(nested) = next.and_then(ast::IfGenerate::cast) {
                        branch.alternatives.extend(label(nested.block().syntax()));
                        next = nested.else_clause().map(|part| part.clause().syntax());
                    }
                    branch.alternatives.extend(next.and_then(label));
                    if let Some((condition, parameters)) =
                        generate_condition(db, bindings, file_id, condition.condition())
                    {
                        if otherwise.is_none() {
                            branch.lone_if_condition = Some(condition);
                        } else {
                            branch.selected_if_condition = Some(condition);
                        }
                        branch.condition_parameters = parameters;
                    }
                } else {
                    branch.selected = next.and_then(label);
                    branch.alternatives.extend(first);
                }
                branches.push(branch);
            }
        }
        if let Some(case) = ast::CaseGenerate::cast(ancestor) {
            let mut branch = GenerateBranch::default();
            for item in case.items().children() {
                let syntax = item.syntax();
                let site = generate_case_clause(item).and_then(label);
                if syntax == child {
                    branch.selected = site;
                } else {
                    branch.alternatives.extend(site);
                }
            }
            branch.case_without_default = generate_case_match(db, bindings, file_id, case);
            branches.push(branch);
        }
        if let Some(generate) = ast::LoopGenerate::cast(ancestor) {
            let mut branch = GenerateBranch {
                selected: label(child),
                loop_scope: true,
                loop_variable: generate
                    .identifier()
                    .map(|token| token.raw_text().trim().to_owned()),
                ..GenerateBranch::default()
            };
            if let Some(initial) = lower_value_at_depth(db, bindings, file_id, generate.initial_expr(), 0, ValueContext::Generate)
                .as_ref().and_then(packed_literal_coordinate)
                && let Some((condition, parameters)) =
                    generate_condition(db, bindings, file_id, generate.stop_expr())
            {
                branch.loop_test = Some(GenerateLoopTest { initial, condition });
                branch.condition_parameters = parameters;
            }
            branches.push(branch);
        }
        child = ancestor;
    }
    branches.reverse();
    branches
}

fn can_sample_wait(condition: ast::Expression<'_>, depth: usize) -> bool {
    if depth >= 32 {
        return false;
    }
    use ast::{Expression, Name, PrimaryExpression};
    match condition {
        Expression::Name(Name::IdentifierName(_)) => true,
        Expression::PrimaryExpression(PrimaryExpression::ParenthesizedExpression(inner)) => {
            can_sample_wait(inner.expression(), depth + 1)
        }
        Expression::PrimaryExpression(PrimaryExpression::LiteralExpression(literal)) => {
            literal.literal().is_some_and(|token| {
                token.kind() == TokenKind::INTEGER_LITERAL
                    || matches!(token.raw_text().to_ascii_lowercase().as_str(), "'0" | "'1" | "'x" | "'z")
            })
        }
        Expression::PrimaryExpression(PrimaryExpression::IntegerVectorExpression(_)) => true,
        Expression::PrefixUnaryExpression(unary) => {
            unary.operator_token().is_some_and(|token| {
                matches!(token.kind(), TokenKind::EXCLAMATION | TokenKind::TILDE)
            })
                && can_sample_wait(unary.operand(), depth + 1)
        }
        Expression::BinaryExpression(binary) => {
            binary.operator_token().is_some_and(|token| {
                matches!(
                    token.kind(),
                    TokenKind::DOUBLE_AND | TokenKind::DOUBLE_OR |
                    TokenKind::AND | TokenKind::OR | TokenKind::XOR |
                    TokenKind::DOUBLE_EQUALS | TokenKind::EXCLAMATION_EQUALS |
                    TokenKind::TRIPLE_EQUALS | TokenKind::EXCLAMATION_DOUBLE_EQUALS |
                    TokenKind::LESS_THAN | TokenKind::LESS_THAN_EQUALS |
                    TokenKind::GREATER_THAN | TokenKind::GREATER_THAN_EQUALS
                )
            }) && can_sample_wait(binary.left(), depth + 1)
                && can_sample_wait(binary.right(), depth + 1)
        }
        _ => false,
    }
}

// Priority is meaningful only for writes in the same activation. Every statement
// in this process must preserve the source order and the predicate inputs.
fn has_linear_writes(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    process: SyntaxNode<'_>,
    target: DefId,
    kind: AssignmentKind,
) -> bool {
    let mut count = 0;
    for event in process.node_preorder() {
        let WalkEvent::Enter(node) = event else { continue };
        count += 1;
        if count > 512 || ast::InvocationExpression::cast(node).is_some()
            || increment_operand(node).is_some()
            || ast::Declarator::cast(node).is_some_and(|item| item.initializer().is_some())
        {
            return false;
        }
        if ast::Statement::cast(node).is_some()
            && !matches!(node.kind(), SyntaxKind::SEQUENTIAL_BLOCK_STATEMENT
                | SyntaxKind::CONDITIONAL_STATEMENT | SyntaxKind::CASE_STATEMENT
                | SyntaxKind::EXPRESSION_STATEMENT | SyntaxKind::EMPTY_STATEMENT)
            && !(node.parent() == Some(process)
                && ast::TimingControlStatement::cast(node).is_some_and(|timing| matches!(
                    timing.timing_control(), ast::TimingControl::EventControl(_)
                    | ast::TimingControl::EventControlWithExpression(_)
                    | ast::TimingControl::ImplicitEventControl(_)
                )))
        {
            return false;
        }
        if let Some(binary) = ast::BinaryExpression::cast(node)
            && let Some(access) = access::assignment_operator(binary)
        {
            let nba = node.kind() == SyntaxKind::NONBLOCKING_ASSIGNMENT_EXPRESSION;
            if access != ReferenceCategory::WRITE || nba != (kind == AssignmentKind::Nonblocking)
                || !node.parent().is_some_and(|parent| parent.kind() == SyntaxKind::EXPRESSION_STATEMENT)
                || !matches!(lower_value(db, bindings, file_id, binary.left()),
                    Some(AssignmentValue::Signal(found)) if found == target)
                || (!nba && matches!(binary.right(), ast::Expression::TimingControlExpression(_)))
            {
                return false;
            }
        }
    }
    true
}

fn collect_enclosing_controls(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    mut child: SyntaxNode<'_>,
    relation: &mut AssignmentRelation,
) {
    let unresolved_data = relation.has_unresolved_operands;
    let assignment = child.text_range();
    while let Some(ancestor) = child.parent() {
        if matches!(
            ancestor.kind(),
            SyntaxKind::INITIAL_BLOCK
                | SyntaxKind::FINAL_BLOCK
                | SyntaxKind::ALWAYS_BLOCK
                | SyntaxKind::ALWAYS_COMB_BLOCK
                | SyntaxKind::ALWAYS_FF_BLOCK
                | SyntaxKind::ALWAYS_LATCH_BLOCK
        ) {
            relation.latch_process = ancestor.kind() == SyntaxKind::ALWAYS_LATCH_BLOCK;
            relation.implicit_sensitivity_process = ancestor.kind() == SyntaxKind::ALWAYS_COMB_BLOCK
                || ancestor.kind() == SyntaxKind::ALWAYS_BLOCK
                    && ast::TimingControlStatement::cast(child).is_some_and(|timing| {
                        matches!(timing.timing_control(), ast::TimingControl::ImplicitEventControl(_))
                    });
            relation.process = ancestor
                .text_range()
                .and_then(|range| resolve_source_range(db, file_id.into(), range))
                .map(|(file_id, range)| FileRange { file_id, range });
            if matches!(relation.kind, AssignmentKind::Blocking | AssignmentKind::Nonblocking)
                && let [target] = relation.targets.as_slice()
                && let Some(assignment) = assignment
                && has_linear_writes(db, bindings, file_id, ancestor, *target, relation.kind)
            {
                relation.linear_write_order = Some(u32::from(assignment.start()));
            }
            break;
        }
        if let Some(conditional) = ast::ConditionalStatement::cast(ancestor)
            && child != conditional.predicate().syntax()
        {
            let predicate = conditional.predicate().syntax();
            collect_operands(db, bindings, file_id, predicate, AssignmentInputKind::Control, false, relation);
            if let Some(range) = predicate.text_range()
                && let Some((source_file, range)) = resolve_source_range(db, file_id.into(), range)
            {
                relation.guards.push(AssignmentGuard {
                    location: FileRange { file_id: source_file, range },
                    case_selector: None,
                    taken_when_true: child == conditional.statement().syntax(),
                    expression: guard_expression(db, bindings, file_id, conditional.predicate()),
                });
            } else {
                relation.has_unresolved_operands = true;
            }
        }
        if let Some(case) = ast::CaseStatement::cast(ancestor) {
            collect_case_controls(db, bindings, file_id, case, child, relation);
        }
        if let Some(assignment) = assignment
            && ancestor.kind() == SyntaxKind::SEQUENTIAL_BLOCK_STATEMENT
            && let Some(block) = ast::BlockStatement::cast(ancestor)
            && let Some(condition) = preceding_standalone_wait(block, assignment)
        {
            relation.has_unresolved_operands = true;
            collect_operands(db, bindings, file_id, condition.syntax(), AssignmentInputKind::Control, false, relation);
            if let Some((source, range)) = condition.syntax().text_range()
                .and_then(|range| resolve_source_range(db, file_id.into(), range))
            {
                let location = FileRange { file_id: source, range };
                relation.unresolved_effects.push(TraceLimit::ProceduralTiming(location));
                if can_sample_wait(condition, 0) {
                    relation.standalone_wait_entries.push(location);
                    if let Some(predicate) = lower_guard(db, bindings, file_id, condition, 0) {
                        relation.wait_predicates.push((location, predicate));
                    }
                }
            }
        }
        if let Some(condition) = procedural_loop_condition(ancestor, child) {
            relation.has_unresolved_operands = true;
            if let Some(condition) = condition {
                collect_operands(
                    db, bindings,
                    file_id,
                    condition,
                    AssignmentInputKind::Control,
                    false,
                    relation,
                );
            }
            if let Some((variable, bounds)) =
                procedural_loop_index(db, bindings, file_id, ancestor, child, relation)
            {
                for input in &mut relation.inputs {
                    if input.signal == variable {
                        input.loop_index = Some(bounds);
                    }
                }
            }
            if let Some((file_id, range)) = ancestor
                .text_range()
                .and_then(|range| resolve_source_range(db, file_id.into(), range))
            {
                relation
                    .unresolved_effects
                    .push(TraceLimit::ProceduralLoop(FileRange { file_id, range }));
            }
        }
        let assertion_condition = ast::ConcurrentAssertionStatement::cast(ancestor)
            .map(|assertion| assertion.property_spec().syntax())
            .or_else(|| {
                ast::ImmediateAssertionStatement::cast(ancestor)
                    .map(|assertion| assertion.expr().syntax())
            });
        if let Some(condition) = assertion_condition {
            relation.has_unresolved_operands = true;
            collect_operands(db, bindings, file_id, condition, AssignmentInputKind::Control, false, relation);
        }
        let unresolved_timing = if let Some(wait) = ast::WaitStatement::cast(ancestor) {
            if can_sample_wait(wait.expr(), 0)
                && let Some((source, range)) = wait.expr().syntax().text_range()
                    .and_then(|range| resolve_source_range(db, file_id.into(), range))
            {
                let location = FileRange { file_id: source, range };
                relation.wait_entries.push(location);
                if let Some(predicate) = lower_guard(db, bindings, file_id, wait.expr(), 0) {
                    relation.wait_predicates.push((location, predicate));
                }
            }
            Some(wait.expr().syntax())
        } else if let Some(timing) = ast::TimingControlStatement::cast(ancestor) {
            let control = timing.timing_control();
            match control {
                ast::TimingControl::Delay(_) if relation.initial_offset_fs.is_some() => None,
                ast::TimingControl::EventControl(_)
                | ast::TimingControl::EventControlWithExpression(_) => {
                    collect_trigger_inputs(db, bindings, file_id, control.syntax(), relation);
                    None
                }
                ast::TimingControl::ImplicitEventControl(_)
                    if ancestor.parent().is_some_and(|parent| parent.kind() == SyntaxKind::ALWAYS_BLOCK) =>
                {
                    None
                }
                _ => Some(control.syntax()),
            }
        } else {
            None
        };
        if let Some(control) = unresolved_timing {
            relation.has_unresolved_operands = true;
            collect_operands(db, bindings, file_id, control, AssignmentInputKind::Control, false, relation);
            if let Some((file_id, range)) = control
                .text_range()
                .and_then(|range| resolve_source_range(db, file_id.into(), range))
            {
                relation
                    .unresolved_effects
                    .push(TraceLimit::ProceduralTiming(FileRange { file_id, range }));
            }
        }
        child = ancestor;
    }
    relation.guards.reverse();
    relation.unresolved_control_only = !unresolved_data && relation.has_unresolved_operands;
}

fn preceding_standalone_wait<'a>(
    block: ast::BlockStatement<'a>,
    assignment: utils::line_index::TextRange,
) -> Option<ast::Expression<'a>> {
    let mut preceding = None;
    for item in block.items().children() {
        let node = item.syntax();
        if let Some(range) = node.text_range()
            && range.start() <= assignment.start()
            && range.end() >= assignment.end()
        {
            return (node.kind() == SyntaxKind::EXPRESSION_STATEMENT)
                .then_some(preceding).flatten();
        }
        if let Some(wait) = ast::WaitStatement::cast(node)
            && wait.statement().syntax().kind() == SyntaxKind::EMPTY_STATEMENT
        {
            preceding = Some(wait.expr());
        } else if !ast::TimingControlStatement::cast(node).is_some_and(|timing| {
            timing.statement().syntax().kind() == SyntaxKind::EMPTY_STATEMENT
                && timing.timing_control().syntax().kind() == SyntaxKind::DELAY_CONTROL
        }) {
            preceding = None;
        }
    }
    None
}

fn unit_step_for_header(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    stmt: ast::ForLoopStatement<'_>,
    context: ValueContext,
) -> Option<(DefId, i32, AssignmentValue<DefId>)> {
    let mut initializers = stmt.initializers().children();
    let variable = ast::ForVariableDeclaration::cast(initializers.next()?.syntax())?;
    let ty = ast::IntegerType::cast(variable.type_()?.syntax())?;
    if initializers.next().is_some() || !matches!(ty, ast::IntegerType::IntType(_))
        || ty.dimensions().children().next().is_some()
    {
        return None;
    }
    let declaration = variable.declarator();
    let token = SyntaxTokenWithParent { parent: declaration.syntax(), tok: declaration.name()? };
    let DefinitionClass::Definition(index) =
        DefinitionClass::resolve(db, file_id.into(), token).unique()?
    else {
        return None;
    };
    let lower = |expr| lower_value_at_depth(db, bindings, file_id, expr, 0, context);
    let start = packed_literal_coordinate(&lower(declaration.initializer()?.expr())?)?;
    let test = ast::BinaryExpression::cast(stmt.stop_expr()?.syntax())?;
    if test.operator_token()?.kind() != TokenKind::LESS_THAN
        || lower(test.left())? != AssignmentValue::Signal(index)
    {
        return None;
    }
    let mut steps = stmt.steps().children();
    let step = steps.next()?.syntax();
    let operator = ast::PostfixUnaryExpression::cast(step).and_then(|expr| expr.operator_token())
        .or_else(|| ast::PrefixUnaryExpression::cast(step)?.operator_token())?;
    if start < 0 || steps.next().is_some()
        || operator.kind() != TokenKind::DOUBLE_PLUS
        || lower(increment_operand(step)?)? != AssignmentValue::Signal(index)
    {
        return None;
    }
    Some((index, start, lower(test.right())?))
}

// A word or lane can constrain a loop-local index even when the simulator
// never dumped it. Keep the execution frontier: a bound is not a callback.
fn procedural_loop_index(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    node: SyntaxNode<'_>,
    child: SyntaxNode<'_>,
    relation: &AssignmentRelation,
) -> Option<(DefId, ProceduralLoopIndex<DefId>)> {
    let stmt = ast::ForLoopStatement::cast(node)?;
    if child != stmt.statement().syntax()
        || !matches!(relation.kind, AssignmentKind::Blocking | AssignmentKind::Nonblocking)
        || relation.targets.len() != 1
    {
        return None;
    }
    let (index, start, upper) =
        unit_step_for_header(db, bindings, file_id, stmt, ValueContext::Runtime)?;
    if relation.targets.contains(&index) { return None; }
    // A cast to int is lossless for the nonnegative i32 bounds accepted here.
    // Carry the actual parameter identity to the instance binder.
    let upper = match &upper {
        AssignmentValue::Cast(Some(32), true, true, value) => value.as_ref(),
        value => value,
    };
    let bounds = match upper {
        AssignmentValue::Signal(def) if parameter_declarator(db, *def).is_some() => {
            ProceduralLoopIndex::Parameter { start, end_parameter: *def }
        }
        _ => {
            let end_exclusive = packed_literal_coordinate(upper)?;
            if start >= end_exclusive { return None }
            ProceduralLoopIndex::Fixed { start, end_exclusive }
        }
    };
    // The counter cannot change within the body. A pure lookup is safe,
    // and complementary branches may each assign the very same lvalue.
    let mut writes = 0;
    for (count, event) in child.node_preorder().enumerate() {
        let WalkEvent::Enter(item) = event else { continue };
        if count > 512 || increment_operand(item).is_some() || ast::Declarator::cast(item).is_some()
            || ast::Statement::cast(item).is_some() && !matches!(
                item.kind(),
                SyntaxKind::SEQUENTIAL_BLOCK_STATEMENT
                    | SyntaxKind::CONDITIONAL_STATEMENT
                    | SyntaxKind::EXPRESSION_STATEMENT
            )
        {
            return None;
        }
        if let Some(call) = ast::InvocationExpression::cast(item) {
            lookup::lower_enum_function(db, bindings, file_id, call)?;
        }
        if let Some(binary) = ast::BinaryExpression::cast(item)
            && access::assignment_operator(binary).is_some()
        {
            writes += 1;
        }
    }
    if writes == 2
        && let Some(conditional) = single_statement(child).and_then(ast::ConditionalStatement::cast)
    {
        let target = |clause| {
            let statement = ast::ExpressionStatement::cast(single_statement(clause)?)?;
            let binary = ast::BinaryExpression::cast(statement.expr().syntax())?;
            access::assignment_operator(binary)?;
            lower_value(db, bindings, file_id, binary.left())
        };
        if target(conditional.statement().syntax())? != target(conditional.else_clause()?.clause().syntax())? {
            return None;
        }
    } else if writes > 1 {
        // Several independent outputs may use the same loop counter. Require
        // one direct indexed write per receiver and no reads of those outputs.
        let block = ast::BlockStatement::cast(child)?;
        let mut receivers = FxHashSet::default();
        let mut values = Vec::new();
        for item in block.items().children() {
            let statement = ast::ExpressionStatement::cast(item.syntax())?;
            let binary = ast::BinaryExpression::cast(statement.expr().syntax())?;
            if access::assignment_operator(binary)? != ReferenceCategory::WRITE {
                return None;
            }
            let target = match lower_value(db, bindings, file_id, binary.left())? {
                AssignmentValue::BitSelect(target, selector)
                    if *selector == AssignmentValue::Signal(index) => target,
                AssignmentValue::PackedIndexedSelect(target, selectors)
                    if selectors == [AssignmentValue::Signal(index)] => target,
                _ => return None,
            };
            if target == index || !receivers.insert(target) {
                return None;
            }
            values.push(lower_value(db, bindings, file_id, binary.right())?);
        }
        if receivers.len() != writes { return None }
        for value in values {
            value.try_map(&|signal| (!receivers.contains(&signal)).then_some(signal))?;
        }
    } else if writes != 1 {
        return None;
    }
    Some((index, bounds))
}

fn single_statement(node: SyntaxNode<'_>) -> Option<SyntaxNode<'_>> {
    let Some(block) = ast::BlockStatement::cast(node) else { return Some(node) };
    let mut items = block.items().children();
    let single = items.next()?.syntax();
    items.next().is_none().then_some(single)
}

fn procedural_loop_condition<'a>(
    node: SyntaxNode<'a>,
    child: SyntaxNode<'a>,
) -> Option<Option<SyntaxNode<'a>>> {
    use ast::Statement::*;
    Some(match ast::Statement::cast(node)? {
        ForLoopStatement(loop_stmt)
            if child == loop_stmt.statement().syntax()
                || loop_stmt.steps().children().any(|step| child == step.syntax()) =>
        {
            loop_stmt.stop_expr().map(|expr| expr.syntax())
        }
        LoopStatement(loop_stmt) if child == loop_stmt.statement().syntax() => {
            Some(loop_stmt.expr().syntax())
        }
        DoWhileStatement(loop_stmt) if child == loop_stmt.statement().syntax() => {
            Some(loop_stmt.expr().syntax())
        }
        ForeachLoopStatement(loop_stmt) if child == loop_stmt.statement().syntax() => {
            Some(loop_stmt.loop_list().array_name().syntax())
        }
        ForeverStatement(loop_stmt) if child == loop_stmt.statement().syntax() => None,
        _ => return None,
    })
}

fn case_entry_sampleable(term: &AssignmentValue<DefId>) -> bool {
    match term {
        AssignmentValue::Signal(_) | AssignmentValue::Select(..) |
        AssignmentValue::Literal(..) | AssignmentValue::UnsignedBit(_) |
        AssignmentValue::FillBit(_) | AssignmentValue::FillUnknown(_) => true,
        AssignmentValue::BitSelect(_, index) | AssignmentValue::IndexedPartSelect(_, index, _) =>
            case_entry_sampleable(index),
        AssignmentValue::PackedIndexedSelect(_, indices) =>
            indices.iter().all(case_entry_sampleable),
        AssignmentValue::PackedPartSelect(_, prefix, Some(_), index, _) =>
            prefix.iter().all(case_entry_sampleable) && case_entry_sampleable(index),
        AssignmentValue::Unary(_, input) => case_entry_sampleable(input),
        AssignmentValue::Binary(
            ValueBinary::BitAnd | ValueBinary::BitOr | ValueBinary::BitXor |
            ValueBinary::And | ValueBinary::Or |
            ValueBinary::Add | ValueBinary::Subtract | ValueBinary::Multiply |
            ValueBinary::Divide | ValueBinary::Modulo |
            ValueBinary::ShiftLeft | ValueBinary::ShiftRight | ValueBinary::ArithmeticShiftRight |
            ValueBinary::Equal | ValueBinary::NotEqual |
            ValueBinary::CaseEqual | ValueBinary::CaseNotEqual |
            ValueBinary::Less | ValueBinary::LessEqual | ValueBinary::Greater | ValueBinary::GreaterEqual,
            left,
            right,
        ) => case_entry_sampleable(left) && case_entry_sampleable(right),
        AssignmentValue::Concat(parts) => parts.iter().all(case_entry_sampleable),
        AssignmentValue::Conditional(condition, left, right) =>
            [condition, left, right].into_iter().all(|part| case_entry_sampleable(part)),
        _ => false,
    }
}

fn collect_case_controls<'a>(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    case: ast::CaseStatement<'a>,
    child: SyntaxNode<'a>,
    relation: &mut AssignmentRelation,
) {
    let kind = match (case.case_keyword().map(|token| token.kind()), case.matches_or_inside()) {
        (Some(TokenKind::CASE_KEYWORD), Some(token))
            if token.kind() == TokenKind::INSIDE_KEYWORD =>
        {
            Some(CaseMatchKind::Inside)
        }
        (Some(TokenKind::CASE_KEYWORD), None) => Some(CaseMatchKind::Equal),
        (Some(TokenKind::CASE_Z_KEYWORD), None) => Some(CaseMatchKind::WildcardZ),
        (Some(TokenKind::CASE_X_KEYWORD), None) => Some(CaseMatchKind::WildcardX),
        _ => None,
    };
    let case_match = kind.and_then(|kind| {
        let (selector, labels) = lower_case_labels(db, bindings, file_id, case, kind)?;
        Some((selector, labels, kind))
    });
    let collect = |expr: SyntaxNode<'_>, relation: &mut AssignmentRelation| {
        collect_operands(db, bindings, file_id, expr, AssignmentInputKind::Control, false, relation);
    };
    collect(case.expr().syntax(), relation);
    let case_selector = case.expr().syntax().text_range()
        .and_then(|range| resolve_source_range(db, file_id.into(), range))
        .map(|(file_id, range)| FileRange { file_id, range });
    let default_branch = child.kind() == SyntaxKind::DEFAULT_CASE_ITEM;
    if let Some((selector, labels, _)) = &case_match
        && case_entry_sampleable(selector)
        && labels.iter().flatten().all(case_entry_sampleable)
        && let Some(arm) = ast::CaseItem::cast(child)
        && let Some(body) = generate_case_clause(arm)
    {
        let block = ast::BlockStatement::cast(body);
        let wrap_block = block.is_some_and(|block| {
            block.items().children().any(|item| ast::Statement::cast(item.syntax()).is_none())
        });
        let named_declarations = wrap_block && block.is_some_and(|block| block.name().is_some());
        let module_operand = |def: DefId| {
            (def.declaration_origin(db).container_id(db).kind(db) == OwnerKind::Module)
                .then_some(def)
        };
        let module_read = named_declarations &&
            std::iter::once(selector).chain(labels.iter().flatten())
                .all(|term| term.clone().try_map(&module_operand).is_some());
        let location = |node: SyntaxNode<'_>| {
            let (file_id, range) = resolve_source_range(db, file_id.into(), node.text_range()?)?;
            Some(FileRange { file_id, range })
        };
        let local_capture = (named_declarations && !module_read).then(|| {
            let mut statement = case.syntax();
            let mut predicates = Vec::new();
            // A named arm with shadowing declarations needs the outer-scope values.
            // Bare conditional arms can share a snapshot taken before the outermost if.
            let scope = loop {
                let parent = statement.parent()?;
                let conditional = if let Some(clause) = ast::ElseClause::cast(parent) {
                    if clause.clause().syntax() != statement {
                        return None;
                    }
                    ast::ConditionalStatement::cast(parent.parent()?)?
                } else if let Some(conditional) = ast::ConditionalStatement::cast(parent) {
                    if conditional.statement().syntax() != statement {
                        return None;
                    }
                    conditional
                } else {
                    break parent;
                };
                if conditional.label().is_some() || conditional.attributes().children().next().is_some() {
                    return None;
                }
                let predicate = conditional.predicate();
                let mut conditions = predicate.conditions().children();
                let condition = conditions.next()?;
                if conditions.next().is_some() || condition.matches_clause().is_some() ||
                    !can_sample_wait(condition.expr(), 0)
                {
                    return None;
                }
                predicates.push(location(predicate.syntax())?);
                statement = conditional.syntax();
            };
            let block = ast::BlockStatement::cast(scope)?;
            if scope.kind() != SyntaxKind::SEQUENTIAL_BLOCK_STATEMENT ||
                !block.items().children().any(|item| item.syntax() == statement)
            {
                return None;
            }
            predicates.reverse();
            Some((location(scope)?, predicates))
        }).flatten();
        let sampleable_scope = block.is_none_or(|_| body.kind() == SyntaxKind::SEQUENTIAL_BLOCK_STATEMENT)
            && (!named_declarations || module_read || local_capture.is_some());
        if sampleable_scope
            && let (Some(selector), Some(body)) = (location(case.expr().syntax()), location(body))
            && selector.file_id == body.file_id
        {
            let (local_capture_scope, local_capture_if_predicates) = local_capture
                .map(|(scope, predicates)| (Some(scope), predicates))
                .unwrap_or_default();
            relation.case_entries.push(CaseEntry {
                selector, body, default_branch, wrap_block: wrap_block && !named_declarations,
                module_read, local_capture_scope, local_capture_if_predicates,
            });
        }
    }
    let guard_start = relation.guards.len();
    relation.has_unresolved_operands |= case_match.is_none();
    let mut label_offset = 0;
    for item in case.items().children() {
        match item {
            ast::CaseItem::StandardCaseItem(item) => {
                let first_label = label_offset;
                for expression in item.expressions().children() {
                    collect(expression.syntax(), relation);
                    label_offset += 1;
                }
                let selected = item.syntax() == child;
                let guard = case_match.as_ref().and_then(|(selector, labels, kind)| {
                    let location = case_item_location(db, file_id, item)?;
                    let mut terms = labels.clone();
                    // Later labels set width and signedness without being evaluated.
                    for value in terms.iter_mut().skip(label_offset).flatten() {
                        if let AssignmentValue::Signal(def) = *value {
                            let types = TypeSystem::new(db);
                            if let (Some([left, right]), Some(signed)) = (
                                types.literal_packed_range_of_def(def),
                                types.packed_signedness_of_def(def),
                            ) && let Some(width) = left.abs_diff(right).checked_add(1)
                                && width <= 4096
                            {
                                *value = AssignmentValue::TypeShape(width, signed);
                            }
                        }
                    }
                    Some(AssignmentGuard {
                        location,
                        case_selector,
                        taken_when_true: selected,
                        expression: Some(GuardExpression::Value(AssignmentValue::CaseMatch(
                            Box::new(selector.clone()),
                            terms,
                            [first_label, label_offset],
                            *kind,
                        ))),
                    })
                });
                if let Some(guard) = guard {
                    relation.guards.push(guard);
                } else {
                    relation.has_unresolved_operands = true;
                }
            }
            ast::CaseItem::PatternCaseItem(item) => {
                relation.has_unresolved_operands = true;
                collect(item.pattern().syntax(), relation);
                if let Some(predicate) = item.expr() {
                    collect(predicate.syntax(), relation);
                }
            }
            ast::CaseItem::DefaultCaseItem(_) => {}
        }
        if item.syntax() == child && !default_branch {
            break;
        }
    }
    relation.guards[guard_start..].reverse();
}

fn lower_case_labels(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    case: ast::CaseStatement<'_>,
    kind: CaseMatchKind,
) -> Option<(AssignmentValue<DefId>, Vec<Vec<AssignmentValue<DefId>>>)> {
    const MAX_LABELS: usize = 128;
    let selector = lower_value(db, bindings, file_id, case.expr())?;
    let mut labels = Vec::new();
    for item in case.items().children() {
        let expressions = match item {
            ast::CaseItem::StandardCaseItem(item) => item.expressions(),
            ast::CaseItem::DefaultCaseItem(_) => continue,
            ast::CaseItem::PatternCaseItem(_) => return None,
        };
        for expression in expressions.children() {
            if labels.len() == MAX_LABELS {
                return None;
            }
            let lower = |expr| lower_value(db, bindings, file_id, expr);
            let label = if let Some(range) = ast::ValueRangeExpression::cast(expression.syntax()) {
                if kind != CaseMatchKind::Inside || range.op()?.kind() != TokenKind::COLON {
                    return None;
                }
                vec![lower(range.left())?, lower(range.right())?]
            } else {
                vec![lower(expression)?]
            };
            labels.push(label);
        }
    }
    Some((selector, labels))
}

fn case_item_location(
    db: &dyn WorkspaceSymbolIndexDb,
    file_id: FileId,
    item: ast::StandardCaseItem<'_>,
) -> Option<FileRange> {
    let mut labels = item.expressions().children();
    let first_label = labels.next()?;
    let (source_file, first) =
        resolve_source_range(db, file_id.into(), first_label.syntax().text_range()?)?;
    let range = labels
        .last()
        .and_then(|label| resolve_source_range(db, file_id.into(), label.syntax().text_range()?))
        .filter(|(last_file, last)| *last_file == source_file && last.start() >= first.start())
        .map_or(first, |(_, last)| first.cover(last));
    Some(FileRange { file_id: source_file, range })
}

fn guard_expression(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    predicate: ast::ConditionalPredicate<'_>,
) -> Option<GuardExpression<DefId>> {
    let mut conditions = predicate.conditions().children();
    let condition = conditions.next()?;
    if conditions.next().is_some() || condition.matches_clause().is_some() {
        return None;
    }
    lower_guard(db, bindings, file_id, condition.expr(), 0)
}

fn lower_guard(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    expression: ast::Expression<'_>,
    depth: usize,
) -> Option<GuardExpression<DefId>> {
    if depth >= 32 {
        return None;
    }
    match expression {
        ast::Expression::Name(ast::Name::IdentifierName(name)) => {
            identifier_def(db, bindings, file_id, name).map(GuardExpression::Signal)
        }
        ast::Expression::PrimaryExpression(ast::PrimaryExpression::ParenthesizedExpression(
            expr,
        )) => lower_guard(db, bindings, file_id, expr.expression(), depth + 1),
        ast::Expression::PrefixUnaryExpression(expr)
            if expr.operator_token()?.kind() == TokenKind::EXCLAMATION =>
        {
            Some(GuardExpression::Not(Box::new(lower_guard(
                db, bindings,
                file_id,
                expr.operand(),
                depth + 1,
            )?)))
        }
        ast::Expression::BinaryExpression(expr) => {
            let operator = match expr.operator_token()?.kind() {
                TokenKind::DOUBLE_AND => GuardExpression::And,
                TokenKind::DOUBLE_OR => GuardExpression::Or,
                _ => {
                    return lower_value_at_depth(db, bindings, file_id, expression, depth, ValueContext::Runtime)
                        .map(GuardExpression::Value);
                }
            };
            Some(operator(
                Box::new(lower_guard(db, bindings, file_id, expr.left(), depth + 1)?),
                Box::new(lower_guard(db, bindings, file_id, expr.right(), depth + 1)?),
            ))
        }
        // A condition and its reduction OR have the same four-state truth value.
        ast::Expression::PrefixUnaryExpression(expr)
            if expr.operator_token()?.kind() == TokenKind::OR =>
        {
            lower_guard(db, bindings, file_id, expr.operand(), depth + 1)
        }
        _ => lower_value_at_depth(db, bindings, file_id, expression, depth, ValueContext::Runtime).map(GuardExpression::Value),
    }
}

fn identifier_def(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    name: ast::IdentifierName<'_>,
) -> Option<DefId> {
    data_def(db, bindings, file_id, SyntaxTokenWithParent { parent: name.syntax(), tok: name.identifier()? })
}

fn generate_index(
    db: &dyn WorkspaceSymbolIndexDb,
    token: SyntaxTokenWithParent<'_>,
    definition: Option<&DefinitionClass>,
) -> Option<String> {
    ast::IdentifierName::cast(token.parent)?;
    if definition.is_some_and(|class| {
        !matches!(class, DefinitionClass::Definition(def) if def.kind(db) == hir_def::symbol::DefKind::Genvar)
    }) {
        return None;
    }
    let text = token.tok.raw_text();
    let name = text.trim();
    let mut child = token.parent;
    while let Some(parent) = child.parent() {
        if ast::ModuleDeclaration::can_cast(parent.kind()) {
            break;
        }
        if let Some(generate) = ast::LoopGenerate::cast(parent)
            && (generate.block().syntax() == child || generate.stop_expr().syntax() == child)
            && generate.identifier().is_some_and(|id| id.raw_text().trim() == name)
        {
            return Some(name.to_owned());
        }
        child = parent;
    }
    None
}

fn data_def(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    token: SyntaxTokenWithParent<'_>,
) -> Option<DefId> {
    let DefinitionClass::Definition(def) = trace_definition(db, bindings, file_id, token)? else {
        return None;
    };
    access::is_data_definition(db, def).then_some(def)
}

fn trace_definition(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    token: SyntaxTokenWithParent<'_>,
) -> Option<DefinitionClass> {
    let resolved = DefinitionClass::resolve(db, file_id.into(), token);
    if !resolved.is_unresolved() {
        return resolved.unique();
    }
    if let Some(operand) = interface_operand(db, bindings, file_id, token) {
        let members = resolve_interface_members(db, bindings, operand.formal, &operand.member)?;
        let [(definition, _)] = members.as_slice() else { return None; };
        return Some(DefinitionClass::Definition(*definition));
    }
    sibling_definition(db, file_id, token).map(DefinitionClass::Definition)
}

// Resolve a short upward XMR only when lexical resolution failed and all
// possible parents select the same declaration. The elaborated database
// subsequently chooses the physical instance for each access.
fn sibling_definition(
    db: &dyn WorkspaceSymbolIndexDb,
    file_id: FileId,
    token: SyntaxTokenWithParent<'_>,
) -> Option<DefId> {
    use hir_def::{pathres, symbol::{DefKind, NameContext}};
    let name = ast::ScopedName::cast(token.parent.parent()?)?;
    let (member, _, qualifier) = dotted_reference(name.syntax())?;
    let qualifier = qualifier?;
    let ast::Name::IdentifierName(left) = name.left() else { return None };
    let is_member = name.right().syntax() == token.parent;
    if is_member {
        let prefix = SyntaxTokenWithParent { parent: left.syntax(), tok: left.identifier()? };
        if !DefinitionClass::resolve(db, file_id.into(), prefix).is_unresolved() {
            return None;
        }
    }
    let module = syntax::SyntaxAncestors::start_from(token.parent)
        .find_map(ast::ModuleDeclaration::cast)?;
    let module = hir_def::lower_ident_opt(module.name())?;
    let hierarchy = trace_hierarchy(db);
    let parents = hierarchy.parents.get(&module)?;
    let units = db.unit_index();
    units.module_ids(&module).unique()?;
    let path = [qualifier, member];
    let mut result = None;
    for parent in parents {
        let owner = units.module_ids(parent).unique()?;
        let instance = pathres::resolve_name(db, owner, &path[0], NameContext::Value).unique()?;
        if instance.kind(db) != DefKind::Instance {
            return None;
        }
        let target = if is_member {
            pathres::resolve_path(db, owner, &path, NameContext::Value).unique()?
        } else {
            instance
        };
        if result.is_some_and(|previous| previous != target) {
            return None;
        }
        result = Some(target);
    }
    result
}

fn interface_operand(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    token: SyntaxTokenWithParent<'_>,
) -> Option<InterfaceOperand> {
    let name = token.parent.parent().and_then(ast::ScopedName::cast)?;
    if name.right().syntax() != token.parent || name.separator()?.kind() != TokenKind::DOT {
        return None;
    }
    let (port, identifier, selector) = match name.left() {
        ast::Name::IdentifierName(port) => (port.syntax(), port.identifier()?, None),
        ast::Name::IdentifierSelectName(port) => {
            let mut selectors = port.selectors().children();
            let ast::Selector::BitSelect(select) = selectors.next()?.selector()? else {
                return None;
            };
            if selectors.next().is_some() {
                return None;
            }
            (port.syntax(), port.identifier()?, Some(select.expr()))
        }
        _ => return None,
    };
    let formal_name = hir_def::lower_ident_opt(Some(identifier))?;
    let DefinitionClass::Definition(formal) = DefinitionClass::resolve(
        db,
        file_id.into(),
        SyntaxTokenWithParent { parent: port, tok: identifier },
    )
    .unique()?
    else {
        return None;
    };
    formal.interface_port(db)?;
    let member = hir_def::lower_ident_opt(Some(token.tok))?;
    let mut index = None;
    let mut index_expression = None;
    if let Some(selector) = selector {
        index = interface_array_index(selector);
        if index.is_none() {
            // Only elaboration constants can select an interface array element.
            index_expression = Some(
                lower_value_at_depth(db, bindings, file_id, selector, 0, ValueContext::Index)?
                    .try_map(&|definition| (definition.kind(db) == hir_def::symbol::DefKind::Param).then_some(definition))?,
            );
        }
    }
    let path = match index {
        Some(index) => format!("{formal_name}[{index}].{member}"),
        None => format!("{formal_name}.{member}"),
    };
    let selection = resolve_interface_members(db, bindings, formal, &member)
        .map_or(ModportSelection::Whole, |members| match members.as_slice() {
            [(_, range)] => *range,
            _ => ModportSelection::Whole,
        });
    Some(InterfaceOperand { formal, member, path, index, index_expression, selection, component: None })
}

fn compound_interface_operand(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    token: SyntaxTokenWithParent<'_>,
) -> Option<(InterfaceOperand, Vec<(DefId, ModportSelection)>)> {
    let operand = interface_operand(db, bindings, file_id, token)?;
    let parts = resolve_interface_members(db, bindings, operand.formal, &operand.member)?;
    (parts.len() > 1 && parts.iter().all(|(def, _)| access::is_data_definition(db, *def)))
        .then_some((operand, parts))
}

fn interface_array_index(expression: ast::Expression<'_>) -> Option<i32> {
    let (sign, expression) = match expression {
        ast::Expression::PrefixUnaryExpression(unary) => match unary.operator_token()?.kind() {
            TokenKind::PLUS => (1, unary.operand()),
            TokenKind::MINUS => (-1, unary.operand()),
            _ => return None,
        },
        _ => (1, expression),
    };
    let ast::Expression::PrimaryExpression(ast::PrimaryExpression::LiteralExpression(literal)) =
        expression
    else {
        return None;
    };
    let token = literal.literal()?;
    if token.kind() != TokenKind::INTEGER_LITERAL {
        return None;
    }
    let value = i64::try_from(token.int()?.get_single_word()?).ok()?;
    i32::try_from(value * sign).ok()
}

fn collect_trigger_inputs(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    timing: SyntaxNode<'_>,
    relation: &mut AssignmentRelation,
) {
    for event in timing.elem_preorder() {
        let WalkEvent::Enter(SyntaxElement::Node(node)) = event else {
            continue;
        };
        let Some(signal_event) = ast::SignalEventExpression::cast(node) else {
            continue;
        };
        let edge = match signal_event.edge().map(|token| token.kind()) {
            Some(TokenKind::POS_EDGE_KEYWORD) => TriggerEdge::Rising,
            Some(TokenKind::NEG_EDGE_KEYWORD) => TriggerEdge::Falling,
            Some(TokenKind::EDGE_KEYWORD) => TriggerEdge::Either,
            _ => TriggerEdge::Change,
        };
        let input_count = relation.inputs.len();
        collect_operands(
            db, bindings,
            file_id,
            signal_event.expr().syntax(),
            AssignmentInputKind::Trigger(edge),
            false,
            relation,
        );
        let mut expression = signal_event.expr();
        while let ast::Expression::PrimaryExpression(ast::PrimaryExpression::ParenthesizedExpression(inner)) = expression {
            expression = inner.expression();
        }
        let simple_signal = matches!(expression, ast::Expression::Name(ast::Name::IdentifierName(_)));
        let iff = signal_event.iff_clause();
        let qualifier = iff.as_ref().and_then(|iff| lower_guard(db, bindings, file_id, iff.expr(), 0));
        let resolved = relation.inputs.len() == input_count + 1
            && simple_signal
            && (iff.is_none() || qualifier.is_some());
        if resolved {
            relation.inputs[input_count].trigger_qualifier = qualifier;
        }
        relation.trigger_resolved = Some(relation.trigger_resolved.unwrap_or(true) && resolved);
        if let Some(iff) = iff {
            relation.has_unresolved_operands |= !resolved;
            collect_operands(
                db, bindings,
                file_id,
                iff.expr().syntax(),
                AssignmentInputKind::Control,
                false,
                relation,
            );
        }
        if !simple_signal {
            relation.has_unresolved_operands = true;
        }
    }
}

fn collect_operands(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    root: SyntaxNode<'_>,
    kind: AssignmentInputKind,
    collect_targets: bool,
    relation: &mut AssignmentRelation,
) {
    let hir_file = file_id.into();
    let external_call = ast::InvocationExpression::cast(root).filter(|invocation| {
        collect_targets
            && crate::signature_help::system_identifier_of(invocation.left())
                .is_some_and(|name| registered_system_call(db, file_id, &name))
    });
    let primitive_output = collect_targets && relation.kind == AssignmentKind::Primitive;
    let classify = |signal: DefId, token: SyntaxTokenWithParent<'_>| {
        let mut category = access::classify(db, file_id, signal, token, &ReferenceContext::Plain);
        // Each pass direction has a separate relation. Its own target is
        // read by the reverse relation, not by this one. Keep index reads.
        if primitive_output && category.contains(ReferenceCategory::WRITE) {
            category.remove(ReferenceCategory::READ);
        }
        if let Some(call) = external_call
            && matches!(
                signal.kind(db),
                hir_def::symbol::DefKind::Net
                    | hir_def::symbol::DefKind::Variable
                    | hir_def::symbol::DefKind::Port
                    | hir_def::symbol::DefKind::NonAnsiPort
                    | hir_def::symbol::DefKind::SubroutinePort
                    | hir_def::symbol::DefKind::StructMember
            )
            && access::is_direct_call_argument(token, call)
        {
            category |= ReferenceCategory::READ | ReferenceCategory::WRITE;
        }
        category
    };
    let mut summarized_call = None;
    for event in root.elem_preorder() {
        if let Some(query) = summarized_call {
            if event == WalkEvent::Leave(SyntaxElement::Node(query)) {
                summarized_call = None;
            }
            continue;
        }
        if let WalkEvent::Enter(SyntaxElement::Node(node)) = event
            && increment_operand(node).is_some()
        {
            relation.has_unresolved_operands = true;
            if let Some((file_id, range)) =
                node.text_range().and_then(|range| resolve_source_range(db, hir_file, range))
            {
                let effect = TraceLimit::UpdateEvaluation(FileRange { file_id, range });
                if !relation.unresolved_effects.contains(&effect) {
                    relation.unresolved_effects.push(effect);
                }
            }
        }
        if let WalkEvent::Enter(SyntaxElement::Node(node)) = event
            && let Some(invocation) = ast::InvocationExpression::cast(node)
        {
            if signing_system_cast(invocation).is_some() {
                continue;
            }
            if let Some((_, inputs)) = lower_shape_query(db, bindings, file_id, invocation)
                .or_else(|| lookup::lower_enum_function(db, bindings, file_id, invocation))
                && let Some((file_id, range)) =
                    node.text_range().and_then(|range| resolve_source_range(db, hir_file, range))
            {
                summarized_call = Some(node);
                for signal in inputs {
                    relation.inputs.push(AssignmentInput {
                        signal,
                        kind,
                        location: FileRange { file_id, range },
                        loop_index: None,
                        read_bit: None,
                        trigger_qualifier: None,
                        hierarchical: false,
                        hierarchical_path: None,
                        hierarchical_indices: Vec::new(),
                        interface_operand: None,
                    });
                }
                continue;
            }
            let system_name = crate::signature_help::system_identifier_of(invocation.left());
            relation.has_unresolved_operands = true;
            if let Some(callee) = local_callee(db, file_id, invocation) {
                collect_subroutine_reads(db, callee, kind, relation);
            }
            if let Some((file_id, range)) =
                node.text_range().and_then(|range| resolve_source_range(db, hir_file, range))
            {
                let site = FileRange { file_id, range };
                let effect = if is_runtime_input(system_name.as_deref()) {
                    TraceLimit::RuntimeInput(site)
                } else {
                    TraceLimit::SubroutineEffects(site)
                };
                if !relation.unresolved_effects.contains(&effect) {
                    relation.unresolved_effects.push(effect);
                }
            }
        }
        let WalkEvent::Enter(SyntaxElement::Token(token)) = event else {
            continue;
        };
        if token.kind() == TokenKind::SYSTEM_IDENTIFIER
            && token.parent.parent().and_then(ast::InvocationExpression::cast).is_some_and(
                |call| call.left().syntax() == token.parent && signing_system_cast(call).is_some(),
            )
        {
            continue;
        }
        if !token.kind().name_like() {
            continue;
        }
        if let Some(name) = virtual_interface_access(db, file_id, token) {
            relation.has_unresolved_operands = true;
            if let Some((file_id, range)) =
                name.syntax().text_range().and_then(|range| resolve_source_range(db, hir_file, range))
            {
                let effect = TraceLimit::VirtualInterfaceBinding(FileRange { file_id, range });
                if !relation.unresolved_effects.contains(&effect) {
                    relation.unresolved_effects.push(effect);
                }
            }
            continue;
        }
        if let Some((operand, parts)) = compound_interface_operand(db, bindings, file_id, token) {
            let Some((file_id, range)) = token.text_range().and_then(|range| resolve_source_range(db, hir_file, range)) else {
                relation.has_unresolved_operands = true;
                continue;
            };
            let location = FileRange { file_id, range };
            let category = classify(parts[0].0, token);
            let count = parts.len() as u32;
            for (component, (signal, range)) in parts.into_iter().enumerate() {
                let mut operand = operand.clone();
                operand.component = Some([component as u32, count]);
                operand.selection = range;
                if collect_targets && category.contains(ReferenceCategory::WRITE) {
                    if !relation.targets.contains(&signal) {
                        relation.targets.push(signal);
                    }
                    relation.hierarchical_targets.push(HierarchicalTarget {
                        signal, location, hierarchical_path: None, hierarchical_indices: Vec::new(),
                        interface_operand: Some(operand.clone()),
                    });
                }
                if category.contains(ReferenceCategory::READ) {
                    relation.inputs.push(AssignmentInput {
                        signal, kind, loop_index: None, read_bit: None, trigger_qualifier: None, location, hierarchical: true, hierarchical_path: None,
                        hierarchical_indices: Vec::new(),
                        interface_operand: Some(operand),
                    });
                }
            }
            continue;
        }
        let definition = trace_definition(db, bindings, file_id, token);
        if generate_index(db, token, definition.as_ref()).is_some() {
            continue;
        }
        let Some(class) = definition else {
            relation.has_unresolved_operands = true;
            continue;
        };
        let DefinitionClass::Definition(signal) = class else {
            relation.has_unresolved_operands = true;
            continue;
        };
        if signal.interface_port(db).is_some() {
            continue;
        }
        let category = classify(signal, token);
        // A field declaration is shared by every object of this type. Keep
        // the actual receiver as the graph vertex, never a net named after
        // the member in the surrounding module.
        if signal.kind(db) == hir_def::symbol::DefKind::StructMember
            && let Some(name) = token.parent.parent().and_then(ast::ScopedName::cast)
            && name.right().syntax() == token.parent
            && let ast::Name::IdentifierName(base) = name.left()
            && let Some(receiver) = identifier_def(db, bindings, file_id, base)
            && (relation.targets.contains(&receiver)
                || relation.inputs.iter().any(|input| input.signal == receiver))
        {
            continue;
        }
        let writes_target = collect_targets
            && category.contains(ReferenceCategory::WRITE)
            && !syntax::SyntaxAncestors::start_from(token.parent)
                .take_while(|ancestor| *ancestor != root)
                .any(|ancestor| increment_operand(ancestor).is_some());
        let scoped = token.parent.parent().and_then(ast::ScopedName::cast).filter(|name| {
            signal.kind(db) != hir_def::symbol::DefKind::StructMember
                && name.right().syntax() == token.parent
                && name.separator().is_some_and(|part| part.kind() == TokenKind::DOT)
        });
        let hierarchical = scoped.is_some();
        let location = || {
            let (file_id, range) = resolve_source_range(db, hir_file, token.text_range()?)?;
            Some(FileRange { file_id, range })
        };
        let interface_operand =
            hierarchical.then(|| interface_operand(db, bindings, file_id, token)).flatten();
        let (hierarchical_path, hierarchical_indices) = scoped
            .filter(|_| interface_operand.is_none())
            .and_then(|name| hierarchical_scopes(db, bindings, file_id, name.left()))
            .map_or_else(|| (None, Vec::new()), |(path, indices)| (Some(path), indices));
        if writes_target
            && hierarchical
            && let Some(location) = location()
        {
            relation.hierarchical_targets.push(HierarchicalTarget {
                signal,
                location,
                hierarchical_path: hierarchical_path.clone(),
                hierarchical_indices: hierarchical_indices.clone(),
                interface_operand: interface_operand.clone(),
            });
        }
        if writes_target && !relation.targets.contains(&signal) {
            relation.targets.push(signal);
        }
        if category.contains(ReferenceCategory::READ)
            && let Some(location) = location()
        {
            relation.inputs.push(AssignmentInput {
                loop_index: None,
                signal,
                kind,
                read_bit: None,
                trigger_qualifier: None,
                location,
                hierarchical,
                hierarchical_path,
                hierarchical_indices,
                interface_operand,
            });
        }
    }
}

fn hierarchical_scopes(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    mut name: ast::Name<'_>,
) -> Option<(Vec<String>, Vec<(usize, AssignmentValue<DefId>)>)> {
    let segment = |name: ast::Name<'_>| -> Option<(String, Option<AssignmentValue<DefId>>)> {
        match name {
            ast::Name::IdentifierName(name) => {
                Some((hir_def::lower_ident_opt(name.identifier())?.as_str().to_owned(), None))
            }
            ast::Name::IdentifierSelectName(name) => {
                let mut selectors = name.selectors().children();
                let ast::Selector::BitSelect(index) = selectors.next()?.selector()? else {
                    return None;
                };
                if selectors.next().is_some() {
                    return None;
                }
                let ident = hir_def::lower_ident_opt(name.identifier())?;
                let index = index.expr();
                if let Some(value) = interface_array_index(index) {
                    return Some((format!("{}[{value}]", ident.as_str()), None));
                }
                let expression = lower_value_at_depth(db, bindings, file_id, index, 0, ValueContext::Index)?
                    .try_map(&|def| (def.kind(db) == hir_def::symbol::DefKind::Param).then_some(def))?;
                Some((format!("{}[?]", ident.as_str()), Some(expression)))
            }
            _ => None,
        }
    };

    let mut scopes = Vec::new();
    while let ast::Name::ScopedName(scoped) = name {
        if scopes.len() >= 63 || scoped.separator()?.kind() != TokenKind::DOT {
            return None;
        }
        scopes.push(segment(scoped.right())?);
        name = scoped.left();
    }
    scopes.push(segment(name)?);
    let mut path = Vec::new();
    let mut indices = Vec::new();
    for (position, (name, expression)) in scopes.into_iter().rev().enumerate() {
        path.push(name);
        if let Some(expression) = expression {
            indices.push((position, expression));
        }
    }
    Some((path, indices))
}

fn virtual_interface_access<'a>(
    db: &dyn WorkspaceSymbolIndexDb,
    file_id: FileId,
    token: SyntaxTokenWithParent<'a>,
) -> Option<ast::ScopedName<'a>> {
    use hir_def::expr::data_ty::DataTy;
    let name = token.parent.parent().and_then(ast::ScopedName::cast)?;
    if name.separator()?.kind() != TokenKind::DOT
        || (name.left().syntax() != token.parent && name.right().syntax() != token.parent)
    {
        return None;
    }
    let ast::Name::IdentifierName(handle) = name.left() else {
        return None;
    };
    let handle = SyntaxTokenWithParent { parent: handle.syntax(), tok: handle.identifier()? };
    let DefinitionClass::Definition(definition) =
        DefinitionClass::resolve(db, file_id.into(), handle).unique()?
    else {
        return None;
    };
    matches!(
        definition.data_type(db),
        Some(DataTy::Unsupported(SyntaxKind::VIRTUAL_INTERFACE_TYPE))
    ).then_some(name)
}

fn is_runtime_input(system_name: Option<&str>) -> bool {
    matches!(system_name, Some("$test$plusargs" | "$value$plusargs" | "$readmemh" | "$readmemb"))
}

fn local_callee(
    db: &dyn WorkspaceSymbolIndexDb,
    file_id: FileId,
    invocation: ast::InvocationExpression<'_>,
) -> Option<OwnerId> {
    let ast::Expression::Name(ast::Name::IdentifierName(_)) = invocation.left() else {
        return None;
    };
    let sema = SemanticsImpl::new(db);
    let expression = sema.resolve_expr(file_id.into(), invocation.left())?;
    let callee = sema.expr_to_def(expression).unique()?.primary_origin(db).as_subroutine(db)?;
    let parent = callee.parent(db)?;
    if callee.file(db) != file_id.into() || parent.module_kind(db).is_none() {
        return None;
    }
    let mut caller = sema.container_for_node(file_id.into(), invocation.syntax());
    while let Some(owner) = caller {
        if owner == parent {
            return Some(callee);
        }
        caller = owner.parent(db);
    }
    None
}

fn collect_subroutine_reads(
    db: &dyn WorkspaceSymbolIndexDb,
    callee: OwnerId,
    kind: AssignmentInputKind,
    relation: &mut AssignmentRelation,
) {
    let mut pending = VecDeque::from([callee]);
    let mut seen = FxHashSet::default();
    let mut reads = FxHashSet::default();
    while let Some(owner) = pending.pop_front() {
        if !seen.insert(owner) {
            continue;
        }
        if seen.len() > 128 {
            break;
        }
        let access = local_subroutine_access(db, owner);
        pending.extend(access.callees.iter().copied());
        relation.inputs.extend(access.reads.iter().filter_map(|&(signal, location)| {
            reads.insert((signal, location)).then_some(AssignmentInput {
                loop_index: None,
                signal,
                kind,
                read_bit: None,
                trigger_qualifier: None,
                location,
                hierarchical: false,
                hierarchical_path: None,
                hierarchical_indices: Vec::new(),
                interface_operand: None,
            })
        }));
    }
}

#[derive(Default, PartialEq, Eq)]
struct LocalSubroutineAccess {
    reads: Vec<(DefId, FileRange)>,
    callees: Vec<OwnerId>,
}

#[salsa::tracked(lru = 128, returns(clone))]
fn local_subroutine_access(
    db: &dyn WorkspaceSymbolIndexDb,
    callee: OwnerId,
) -> Arc<LocalSubroutineAccess> {
    let mut access = LocalSubroutineAccess::default();
    let Some(parent) = callee.parent(db) else {
        return Arc::new(access);
    };
    let hir_file = callee.file(db);
    let Some(file_id) = hir_file.source_file_id(db) else {
        return Arc::new(access);
    };
    let tree = db.parse(hir_file);
    let Some(declaration) = db.ast_id_map(hir_file).node(callee.ast_id(db), &tree) else {
        return Arc::new(access);
    };
    for event in declaration.elem_preorder().take(8192) {
        if let WalkEvent::Enter(SyntaxElement::Node(node)) = event
            && let Some(invocation) = ast::InvocationExpression::cast(node)
            && let Some(target) = local_callee(db, file_id, invocation)
            && !access.callees.contains(&target)
        {
            access.callees.push(target);
        }
        let WalkEvent::Enter(SyntaxElement::Token(token)) = event else {
            continue;
        };
        if !token.kind().name_like()
            || token.parent.parent().and_then(ast::ScopedName::cast).is_some()
        {
            continue;
        }
        let Some(DefinitionClass::Definition(signal)) = trace_definition(db, &[], file_id, token) else {
            continue;
        };
        if signal.declaration_origin(db).loc(db).container_id(db) != parent
            || !access::classify(db, file_id, signal, token, &ReferenceContext::Plain)
                .contains(ReferenceCategory::READ)
        {
            continue;
        }
        if let Some((file_id, range)) =
            token.text_range().and_then(|range| resolve_source_range(db, hir_file, range))
        {
            access.reads.push((signal, FileRange { file_id, range }));
        }
    }
    Arc::new(access)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_utils::{position, setup_marked_with_path, strip_markers};

    #[test]
    fn projects_nested_concatenation_writes_before_traversing_drivers_and_loads() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb;
    logic [0:3] /*marker:q*/q;
    bit flag;
    logic [7:0] /*marker:d*/d;
    initial {q[0:1], {flag, q[2:3]}} <= d;
endmodule
"#,
            "/concatenated.sv",
        );
        let snapshot = host.make_analysis();
        let query =
            |name| snapshot.file_signal_relations(position(file, &markers, name)).unwrap().unwrap();
        let drivers = query("q").drivers;
        assert_eq!(drivers.len(), 2);
        for (write, range, high, low) in [(&drivers[0], [0, 1], 4, 3), (&drivers[1], [2, 3], 1, 0)]
        {
            assert_eq!(write.targets.len(), 1);
            assert_eq!(write.target_range, Some(range));
            let Some(AssignmentValue::Slice(value, left, right)) = &write.value else { panic!() };
            assert_eq!((*left, *right), (high, low));
            assert!(matches!(**value, AssignmentValue::Cast(Some(5), false, false, _)));
        }
        let loads = query("d").loads;
        assert_eq!(loads.len(), 3);
        let Some(AssignmentValue::Cast(Some(1), false, true, flag)) = &loads[1].value else {
            panic!("bit destination must convert only its own slice");
        };
        assert!(matches!(**flag, AssignmentValue::Slice(_, 2, 2)));
    }

    #[test]
    fn keeps_ambiguous_concatenation_writes_conservative() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb;
    logic [3:0] /*marker:q*/q;
    logic [3:0] d;
    int i;
    initial begin
        {q[2:1], q[1:0]} <= d;
        {q[3:1], q[i]} = d;
    end
endmodule
"#,
            "/ambiguous.sv",
        );
        let result = host
            .make_analysis()
            .file_signal_relations(position(file, &markers, "q"))
            .unwrap()
            .unwrap();
        assert_eq!(result.drivers.len(), 2);
        assert!(result.drivers.iter().all(|d| d.target_range.is_none() && d.value.is_none()));
    }

    #[test]
    fn preserves_continuous_concatenation_timing_boundaries() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb;
    logic [3:0] d;
    wire [1:0] /*marker:q*/q, r, /*marker:t*/t, u;
    assign {q, r} = d;
    assign #2 {t, u} = d;
endmodule
"#,
            "/continuous.sv",
        );
        let snapshot = host.make_analysis();
        let drivers = |name| {
            snapshot.file_signal_relations(position(file, &markers, name)).unwrap().unwrap().drivers
        };
        let direct = drivers("q");
        assert_eq!(direct.len(), 1);
        assert!(direct[0].delay_free_continuous);
        assert!(matches!(direct[0].value, Some(AssignmentValue::Slice(_, 3, 2))));
        let delayed = drivers("t");
        assert_eq!(delayed.len(), 1);
        assert!(!delayed[0].delay_free_continuous);
        assert_eq!(delayed[0].targets.len(), 2);
        assert!(delayed[0].value.is_none());
    }

    #[test]
    fn traces_literal_packed_bounds_without_inventing_instance_widths() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb #(parameter WIDTH = 4)(output wire [2:-1] /*marker:q*/q);
    wire [-1:2] ascending;
    wire [WIDTH-1:0] parameterized;
    assign q = ascending ^ parameterized;
endmodule
"#,
            "/packed_bounds.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 },
        ).unwrap().unwrap();
        let range = |name| trace.signals.iter().find(|signal| signal.name == name).unwrap().packed_range;
        assert_eq!(range("q"), Some([2, -1]));
        assert_eq!(range("ascending"), Some([-1, 2]));
        assert_eq!(range("parameterized"), None);
    }

    #[test]
    fn trace_keeps_the_definitions_of_transparent_macro_wrappers() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
`define UPDATE(Q, D, CLK) always_ff @(posedge (CLK)) Q <= (D);
`define FORWARD(Q, D, CLK) `UPDATE(Q, D, CLK)
`define WRAP(Q, D, CLK) `FORWARD(Q, D, CLK)
`define WITH_SIBLING(Q, R, D, CLK) `UPDATE(Q, D, CLK) `UPDATE(R, D, CLK)
module tb(input logic clk, d, output logic /*marker:q*/q,
          output logic /*marker:r*/r, output logic /*marker:sibling*/sibling);
    `WRAP(q, d, clk)
    `WITH_SIBLING(r, sibling, d, clk)
endmodule
"#,
            "/trace_macro_wrappers.sv",
        );
        let analysis = host.make_analysis();
        let trace = |marker| analysis.trace_file_assignments(
            position(file, &markers, marker),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 },
        ).unwrap().unwrap();
        let q = trace("q");
        let driver = q.assignments.iter().find(|assignment| assignment.targets == [q.root]).unwrap();
        let operator = driver.macro_operator.as_ref().unwrap();
        assert_eq!(operator.rewrite.as_ref().unwrap().invocation.as_deref(), Some("WRAP"));
        let text = host.raw_db().file_text(file);
        let names = operator.wrapper_definitions.iter().map(|source| {
            assert_eq!(source.file_id, file);
            &text[usize::from(source.range.start())..usize::from(source.range.end())]
        }).collect::<Vec<_>>();
        assert_eq!(names, ["FORWARD", "WRAP"]);
        let r = trace("r");
        let driver = r.assignments.iter().find(|assignment| assignment.targets == [r.root]).unwrap();
        let first = driver.macro_operator.as_ref().unwrap().rewrite.as_ref().unwrap();
        assert_eq!(first.site.as_ref().unwrap().process, 0);
        assert!(first.suffix.starts_with("always_ff"));
        let sibling = trace("sibling");
        let driver = sibling.assignments.iter().find(|assignment| assignment.targets == [sibling.root]).unwrap();
        let second = driver.macro_operator.as_ref().unwrap().rewrite.as_ref().unwrap();
        assert!(second.prefix.starts_with(&format!("{} {} <= {} ; ", first.prefix, first.lhs, first.rhs)));
        assert!(second.site.as_ref().unwrap().process > first.site.as_ref().unwrap().statement);
    }

    #[test]
    fn traces_repeated_assignment_macro_calls_in_one_process() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
`define PUT(Q, D) Q <= D;
`define WRITES(Q, A, B, C, EN) always @(posedge C) begin `PUT(Q, A) if (EN) `PUT(Q, B) end
module tb(input logic a, b, clk, en, output logic /*marker:q*/q);
    `WRITES(q, a, b,
            clk, en)
endmodule
"#,
            "/trace_repeated_macro_writes.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 },
        ).unwrap().unwrap();
        let assignments = trace.assignments.iter().filter(|assignment| assignment.targets == [trace.root])
            .collect::<Vec<_>>();
        assert_eq!(assignments.len(), 2);
        assert_eq!(assignments[0].location, assignments[1].location);
        let operators = assignments.iter().map(|assignment| assignment.macro_operator.as_ref().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(operators[0].source, operators[1].source);
        let sites = operators.iter().map(|operator| operator.rewrite.as_ref().unwrap().site.as_ref().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(sites[0].process, sites[1].process);
        assert_ne!(sites[0].statement, sites[1].statement);
    }

    #[test]
    fn traces_the_operator_in_the_macro_body_and_keeps_the_call_site() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
`define UPDATE(Q, D, CLK) always_ff @(posedge (CLK)) Q <= (D);
module tb(input logic clk, d, output logic /*marker:q*/q, output logic /*marker:r*/r);
    `UPDATE(q, d, clk)
    always_ff @(posedge clk) r <= q;
endmodule
"#,
            "/trace_macro.sv",
        );
        let analysis = host.make_analysis();
        let trace = |marker| analysis.trace_file_assignments(
            position(file, &markers, marker),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 },
        ).unwrap().unwrap();
        let q = trace("q");
        let driver = q.assignments.iter().find(|assignment| assignment.targets == [q.root]).unwrap();
        let text = host.raw_db().file_text(file);
        let slice = |range: utils::line_index::TextRange| {
            &text[usize::from(range.start())..usize::from(range.end())]
        };
        assert_eq!(slice(driver.location.range), "`UPDATE(q, d, clk)");
        let origin = driver.macro_operator.as_ref().unwrap();
        assert_eq!(origin.name, "UPDATE");
        assert_eq!(origin.source.file_id, file);
        assert_eq!(slice(origin.source.range), "<=");
        assert!(origin.source.range.end() < driver.location.range.start());
        let r = trace("r");
        assert!(r.assignments.iter().any(|assignment| {
            assignment.targets == [r.root] && assignment.macro_operator.is_none()
        }));
    }

    #[test]
    fn lowers_packed_coordinate_reads_in_declaration_order() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input wire [1:0][-1:2] data, output wire [4:0] /*marker:q*/q);
    assign q = {data[1], data[0][-1]};
endmodule
"#,
            "/packed_coordinates.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 },
        ).unwrap().unwrap();
        let input = trace.signals.iter().find(|signal| signal.name == "data").unwrap();
        assert_eq!(input.packed_dimensions.as_deref(), Some([[1, 0], [-1, 2]].as_slice()));
        assert!(trace.assignments.iter().any(|assignment| matches!(
            &assignment.value,
            Some(AssignmentValue::Concat(parts))
                if parts == &[AssignmentValue::Select(input.def, 7, 4), AssignmentValue::Select(input.def, 3, 3)]
        )));
    }

    #[test]
    fn exposes_resolved_package_parameters_as_trace_operands() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package ops;
    parameter MODE = 2'b10;
    localparam logic [2:0] MASK = MODE + 2'd3;
    parameter UNSUPPORTED = 8'd6 / 8'd2;
endpackage
module dut #(parameter OVERRIDABLE = 1'b0)(output wire [5:0] /*marker:q*/q);
    import ops::*;
    assign q = {MODE, ops::MASK, OVERRIDABLE} ^ UNSUPPORTED;
endmodule
"#,
            "/package_parameters.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let find = |name| trace.signals.iter().find(|signal| signal.name == name).unwrap();
        for (name, bits) in [("MODE", "10"), ("MASK", "101")] {
            let parameter = find(name);
            assert_eq!(parameter.package_parameter_value, Some(TraceEnumValue {
                bits: bits.into(), signed: false,
            }));
            assert!(parameter.declaration.is_some());
        }
        assert_eq!(find("UNSUPPORTED").package_parameter_value_unavailable, Some(true));
        assert_eq!(find("OVERRIDABLE").package_parameter_value, None);
        assert_eq!(find("OVERRIDABLE").package_parameter_value_unavailable, None);
        assert_eq!(find("OVERRIDABLE").instance_parameter, Some(true));
        assert_eq!(find("MODE").instance_parameter, None);
    }

    #[test]
    fn traces_literal_package_enum_values_with_the_base_type() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package ops;
    parameter WIDTH = 7;
    typedef enum logic [WIDTH-1:0] {
        OP_ZERO, OP_ONE, OP_AND = 7'b0010101, OP_NEXT, OP_EXPR = 7'd17 + 7'd2,
        OP_AFTER_EXPR, OP_UNRESOLVED = 7'd70 / 7'd2, OP_AFTER_UNRESOLVED,
        OP_RESTART = 7'd31, OP_AFTER_RESTART, OP_MIXED = 8'd44 + 7'd2, OP_AFTER_MIXED,
        OP_MASKED = ((7'd3 * 7'd9) - 7'd3) & ~7'h40, OP_AFTER_MASKED
    } opcode_t;
    typedef enum logic signed [3:0] {
        NEG_BASE = -(8'sd1 + 3'sd1), NEG_NEXT, SIGNED_ZERO
    } signed_opcode_t;
    typedef enum logic [7:0] {
        MIXED_SIGN = (4'shf + 3'sd2) + 8'd1, MIXED_SIGN_NEXT,
        DIRECT_MIX = 4'shf + 8'd2, DIRECT_MIX_NEXT,
        POSITIVE_MIX = (4'sd2 + 3'sd1) + 8'd4
    } mixed_sign_t;
    typedef enum logic signed [67:0] {
        WIDE_BASE = 68'shffffffffffffffffe, WIDE_NEXT
    } wide_opcode_t;
endpackage
module dut(input wire [6:0] op, input wire signed [67:0] wide, output wire /*marker:q*/q);
    import ops::*;
    assign q = op == OP_ZERO || op == OP_ONE || op == OP_AND || op == OP_NEXT ||
        op == OP_EXPR || op == OP_AFTER_EXPR || op == OP_AFTER_RESTART ||
        op == OP_UNRESOLVED || op == OP_AFTER_UNRESOLVED ||
        op == OP_MIXED || op == OP_AFTER_MIXED ||
        op == OP_MASKED || op == OP_AFTER_MASKED ||
        op == NEG_BASE || op == NEG_NEXT || op == SIGNED_ZERO ||
        op == MIXED_SIGN || op == MIXED_SIGN_NEXT || op == DIRECT_MIX ||
        op == DIRECT_MIX_NEXT || op == POSITIVE_MIX ||
        wide == WIDE_BASE || wide == WIDE_NEXT;
endmodule
"#,
            "/literal_enum.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let find = |name| trace.signals.iter().find(|signal| signal.name == name).unwrap();
        assert_eq!(find("OP_AND").enum_value, Some(TraceEnumValue {
            bits: "0010101".into(), signed: false,
        }));
        assert_eq!(find("OP_ZERO").enum_value.as_ref().unwrap().bits, "0000000");
        assert_eq!(find("OP_ONE").enum_value.as_ref().unwrap().bits, "0000001");
        assert_eq!(find("OP_NEXT").enum_value.as_ref().unwrap().bits, "0010110");
        assert_eq!(find("OP_EXPR").enum_value.as_ref().unwrap().bits, "0010011");
        assert_eq!(find("OP_AFTER_EXPR").enum_value.as_ref().unwrap().bits, "0010100");
        assert_eq!(find("OP_UNRESOLVED").enum_value, None);
        assert_eq!(find("OP_AFTER_UNRESOLVED").enum_value, None);
        assert_eq!(find("OP_AFTER_RESTART").enum_value.as_ref().unwrap().bits, "0100000");
        assert_eq!(find("OP_MIXED").enum_value.as_ref().unwrap().bits, "0101110");
        assert_eq!(find("OP_AFTER_MIXED").enum_value.as_ref().unwrap().bits, "0101111");
        assert_eq!(find("OP_MASKED").enum_value.as_ref().unwrap().bits, "0011000");
        assert_eq!(find("OP_AFTER_MASKED").enum_value.as_ref().unwrap().bits, "0011001");
        assert_eq!(find("MIXED_SIGN").enum_value, None);
        assert_eq!(find("MIXED_SIGN_NEXT").enum_value, None);
        assert_eq!(find("DIRECT_MIX").enum_value.as_ref().unwrap().bits, "00010001");
        assert_eq!(find("DIRECT_MIX_NEXT").enum_value.as_ref().unwrap().bits, "00010010");
        assert_eq!(find("POSITIVE_MIX").enum_value.as_ref().unwrap().bits, "00000111");
        for (name, bits) in [("NEG_BASE", "1110"), ("NEG_NEXT", "1111"), ("SIGNED_ZERO", "0000")] {
            assert_eq!(find(name).enum_value, Some(TraceEnumValue { bits: bits.into(), signed: true }));
        }
        assert_eq!(find("WIDE_BASE").enum_value, Some(TraceEnumValue {
            bits: "1".repeat(67) + "0", signed: true,
        }));
        assert_eq!(find("WIDE_NEXT").enum_value, Some(TraceEnumValue {
            bits: "1".repeat(68), signed: true,
        }));
    }

    #[test]
    fn increments_enum_values_across_zero_and_rejects_overflow() {
        let increment = |bits: &str, signed, offset| {
            increment_enum_value(bits.into(), signed, offset).map(|value| value.bits)
        };
        assert_eq!(increment("110", true, 3).as_deref(), Some("001"));
        assert_eq!(increment("100", true, 7).as_deref(), Some("011"));
        assert_eq!(increment("100", true, 8), None);
        assert_eq!(increment("110", true, 6), None);
        assert_eq!(increment("011", true, 1), None);
        assert_eq!(increment("111", false, 1), None);
        assert_eq!(increment("110", false, 1).as_deref(), Some("111"));
    }

    #[test]
    fn traces_enum_ranges_using_typed_package_widths_and_clog2() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package formats;
    localparam int unsigned COUNT = 5;
    localparam int unsigned BITS = $clog2(COUNT);
    localparam int unsigned OP_BITS = 4;
    typedef enum logic [BITS-1:0] { FIRST = 'd0, LAST = 'd4 } format_t;
    typedef enum logic [0:OP_BITS-1] { MUL = 4'd9, ADD } op_t;
    typedef enum logic signed [$clog2(8)-1:0] { NEG = -1 } signed_t;
    typedef enum logic [$clog2(0):0] { ZERO } zero_t;
    typedef enum logic [$clog2(1):0] { ONE } one_t;
    typedef enum logic [$clog2(-1)-1:0] { NEG_COUNT = 3 } neg_count_t;
    typedef enum logic [$clog2(64'd4294967297)-1:0] { LARGE_COUNT = 4 } large_count_t;
    typedef enum logic [$clog2(5'b1x000):0] { UNKNOWN } unknown_t;
    typedef enum logic [3:0] { BAD = 32'd2, TOO_HIGH = 'd17, EXACT = (3) } narrow_t;
endpackage
module dut #(parameter int COUNT = 65)(input wire [6:0] a, output wire /*marker:q*/q);
    import formats::*;
    typedef enum logic [$clog2(COUNT)-1:0] { INSTANCE } instance_t;
    assign q = a == FIRST || a == LAST || a == MUL || a == ADD || a == NEG ||
        a == ZERO || a == ONE || a == UNKNOWN || a == INSTANCE ||
        a == BAD || a == TOO_HIGH || a == EXACT || a == NEG_COUNT || a == LARGE_COUNT;
endmodule
"#,
            "/enum_width.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let value = |name| {
            trace.signals.iter().find(|signal| signal.name == name).unwrap().enum_value.as_ref()
                .map(|value| (value.bits.as_str(), value.signed))
        };
        assert_eq!(value("FIRST"), Some(("000", false)));
        assert_eq!(value("LAST"), Some(("100", false)));
        assert_eq!(value("MUL"), Some(("1001", false)));
        assert_eq!(value("ADD"), Some(("1010", false)));
        assert_eq!(value("NEG"), Some(("111", true)));
        assert_eq!(value("ZERO"), Some(("0", false)));
        assert_eq!(value("ONE"), Some(("0", false)));
        assert_eq!(value("UNKNOWN"), None);
        assert_eq!(value("INSTANCE"), None);
        assert_eq!(value("BAD"), None);
        assert_eq!(value("TOO_HIGH"), None);
        assert_eq!(value("EXACT"), Some(("0011", false)));
        assert_eq!(value("NEG_COUNT"), Some(("00000000000000000000000000000011", false)));
        assert_eq!(value("LARGE_COUNT"), Some(("000000000000000000000000000000100", false)));
    }

    #[test]
    fn traces_enum_initializers_with_resolved_package_constants() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package settings;
    parameter RAW = 6'd4;
    localparam logic [5:0] OFFSET = RAW + 6'd1;
    localparam logic [7:0] WIDE = 8'd64;
endpackage
package states;
    import settings::RAW;
    typedef enum logic [5:0] {
        IDLE = RAW, READY = IDLE + settings::OFFSET, RUN,
        INVALID = settings::WIDE + 6'd1, UNRESOLVED
    } state_t;
endpackage
module dut #(parameter logic [5:0] RAW = 6'd40)(
    input wire [5:0] value, output wire /*marker:q*/q
);
    import states::*;
    typedef enum logic [5:0] { INSTANCE = RAW, INSTANCE_NEXT } instance_t;
    assign q = value == IDLE || value == READY || value == RUN ||
        value == INVALID || value == UNRESOLVED || value == INSTANCE || value == INSTANCE_NEXT;
endmodule
"#,
            "/enum_names.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let value = |name| {
            trace.signals.iter().find(|signal| signal.name == name).unwrap().enum_value.as_ref()
                .map(|value| value.bits.as_str())
        };
        assert_eq!(value("IDLE"), Some("000100"));
        assert_eq!(value("READY"), Some("001001"));
        assert_eq!(value("RUN"), Some("001010"));
        for name in ["INVALID", "UNRESOLVED", "INSTANCE", "INSTANCE_NEXT"] {
            assert_eq!(value(name), None, "{name}");
        }
    }

    #[test]
    fn traces_enumerated_ranges_in_declaration_order() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package states;
    typedef enum logic [4:0] {
        IDLE, SLOT[2] = 5'd4, UP[3:4], DOWN[7:6] = 5'd16, NEXT
    } state_t;
endpackage
module dut(input wire [4:0] value, output wire /*marker:q*/q);
    import states::*;
    assign q = value == SLOT0 || value == states::SLOT1 || value == UP3 ||
        value == UP4 || value == states::DOWN7 || value == DOWN6 || value == NEXT;
endmodule
"#,
            "/enum_ranges.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let find = |name| trace.signals.iter().find(|signal| signal.name == name).unwrap();
        for (name, bits) in [
            ("SLOT0", "00100"), ("SLOT1", "00101"), ("UP3", "00110"), ("UP4", "00111"),
            ("DOWN7", "10000"), ("DOWN6", "10001"), ("NEXT", "10010"),
        ] {
            let signal = find(name);
            assert_eq!(signal.enum_value.as_ref().unwrap().bits, bits, "{name}");
            assert!(signal.declaration.is_some(), "{name}");
        }
        assert_ne!(find("SLOT0").def, find("SLOT1").def);
        assert_eq!(find("SLOT0").declaration, find("SLOT1").declaration);
        assert_ne!(find("DOWN7").def, find("DOWN6").def);
        assert_eq!(find("DOWN7").declaration, find("DOWN6").declaration);
    }

    #[test]
    fn traces_arbiter_owner_and_keeps_both_continuous_drivers() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module requester(input logic request, enabled, output wire active);
    assign active = request & enabled;
endmodule
module arbiter(
    input logic clk, rst_n, accept, input logic [1:0] request,
    output wire [1:0] grant, output logic /*marker:owner*/owner_q
);
    requester hart0(request[0], rst_n, );
    requester hart1(request[1], rst_n, );
    assign grant[0] = hart0.active;
    assign grant[1] = hart1.active & !hart0.active;
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) owner_q <= 0;
        else if (accept && (|grant)) owner_q <= grant[1];
    end
endmodule
module tb(
    input logic clk, rst_n, accept, input logic [1:0] /*marker:req*/request,
    output wire /*marker:selected*/selected_request
);
    wire [1:0] grant;
    arbiter dut(clk, rst_n, accept, request, grant, );
    assign selected_request = grant[0] ? request[0] : 1'bz;
    assign selected_request = grant[1] ? request[1] : 1'bz;
endmodule
"#,
            "/arbiter.sv",
        );
        let snapshot = host.make_analysis();
        let query = |marker, direction| {
            snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    direction,
                    TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
                )
                .unwrap()
                .unwrap()
        };
        let owner = query("owner", TraceDirection::Drivers);
        let writes: Vec<_> = owner
            .assignments
            .iter()
            .filter(|assignment| assignment.targets.contains(&owner.root))
            .collect();
        assert_eq!(writes.len(), 2);
        assert!(writes.iter().all(|assignment| assignment.kind == AssignmentKind::Nonblocking));
        assert!(writes.iter().all(|assignment| assignment.inputs.iter().any(
            |input| input.kind == AssignmentInputKind::Trigger(TriggerEdge::Rising)
        )));
        let remote: Vec<_> = owner
            .assignments
            .iter()
            .flat_map(|assignment| &assignment.inputs)
            .filter(|input| input.hierarchical)
            .collect();
        assert_eq!(remote.len(), 3);
        assert!(remote.iter().all(|input| input.signal == remote[0].signal));
        assert_ne!(remote[0].location, remote[1].location);

        let selected = query("selected", TraceDirection::Drivers);
        assert_eq!(selected.assignments.len(), 2);
        assert!(selected.assignments.iter().all(|assignment| {
            assignment.kind == AssignmentKind::Continuous
                && assignment.targets == [selected.root]
        }));
        assert_ne!(selected.assignments[0].location, selected.assignments[1].location);
        assert_eq!(query("req", TraceDirection::Loads).assignments, selected.assignments);
    }

    #[test]
    fn separates_startup_initializers_from_scope_entry_initializers() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top(input logic clk, value);
    logic /*marker:module*/module_init = value;
    if (1) begin : generated
        logic /*marker:generate*/generate_init = value;
    end
    always @(posedge clk) begin : sample
        static logic /*marker:static*/static_init = value;
        automatic logic /*marker:automatic*/automatic_init = value;
        for (int /*marker:loop*/index = 1; index < 2; index++) begin
        end
    end
endmodule
"#,
            "/init.sv",
        );
        let snapshot = host.make_analysis();
        for (marker, startup) in [
            ("module", true),
            ("generate", true),
            ("static", true),
            ("automatic", false),
            ("loop", false),
        ] {
            let trace = snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Drivers,
                    TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 },
                )
                .unwrap()
                .unwrap();
            let initializer = trace.assignments.iter().find(|assignment| {
                assignment.targets.contains(&trace.root) && assignment.kind == AssignmentKind::Initialization
            }).expect(marker);
            assert_eq!(initializer.initialization_at_start, startup, "{marker}");
            assert_eq!(
                initializer.inputs.iter().any(|input| matches!(input.kind, AssignmentInputKind::Trigger(_))),
                !startup,
                "{marker}",
            );
        }
    }

    #[test]
    fn marks_write_order_only_for_linear_single_target_processes() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module dut(input logic clk, a, b,
    output logic /*marker:q*/q, /*marker:r*/r, /*marker:s*/s, control);
    always @(posedge clk) begin
        if (a) q <= 1'b0;
        if (b) q <= 1'b1;
    end
    always @(posedge clk) begin
        r <= 1'b0;
        repeat (2) if (a) r <= 1'b1;
    end
    always_comb begin
        control = a;
        s = b;
        if (control) s = ~b;
    end
endmodule
"#,
            "/linear_nba.sv",
        );
        for name in ["q", "r", "s"] {
            let trace = host.make_analysis().trace_file_assignments(
                position(file, &markers, name),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 2, max_signals: 16, max_assignments: 8 },
            ).unwrap().unwrap();
            let writes: Vec<_> = trace.assignments.iter().filter(|relation| relation.targets == [trace.root]).collect();
            assert_eq!(writes.len(), 2);
            if name == "q" {
                assert!(writes[0].linear_write_order.unwrap() < writes[1].linear_write_order.unwrap());
            } else {
                assert!(writes.iter().all(|write| write.linear_write_order.is_none()));
            }
        }
    }

    #[test]
    fn preserves_fixed_delayed_nba_rhs_as_separate_evidence() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
`timescale 1ns/10ps
module dut(input logic clk, d, input integer runtime_delay,
    output logic /*marker:q*/q, /*marker:r*/r, /*marker:s*/s);
    always @(posedge clk) begin
        q <= #2 d;
        r <= #runtime_delay d;
        s <= d;
    end
endmodule
"#,
            "/delayed_nba.sv",
        );
        for name in ["q", "r", "s"] {
            let trace = host.make_analysis().trace_file_assignments(
                position(file, &markers, name),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 2, max_signals: 16, max_assignments: 8 },
            ).unwrap().unwrap();
            let d = trace.signals.iter().find(|signal| signal.name == "d").unwrap().def;
            let assignment = trace.assignments.iter().find(|relation| relation.targets == [trace.root]).unwrap();
            assert_eq!(assignment.value, (name == "s").then_some(AssignmentValue::Signal(d)));
            assert_eq!(assignment.delayed_nonblocking_value,
                (name == "q").then_some((AssignmentValue::Signal(d), 2_000_000)));
        }
    }

    #[test]
    fn identifies_delay_free_continuous_net_writes() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top(input logic a,
    output wire /*marker:output_net*/net_out,
    output tri /*marker:output_delayed*/delayed_port,
    output uwire /*marker:output_strength*/strength_port,
    output logic /*marker:output_variable*/variable_out,
    output var logic [1:0] /*marker:output_vector*/vector_out,
    output logic /*marker:output_variable_delayed*/variable_delayed,
    output bit /*marker:output_bit*/bit_out,
    output logic /*marker:output_procedural*/procedural_out,
    output wand /*marker:output_wired_and*/wired_and,
    inout tri /*marker:inout_net*/inout_net,
    inout tri /*marker:inout_delayed*/inout_delayed,
    inout wire /*marker:inout_strength*/inout_strength,
    inout wand /*marker:inout_wired_and*/inout_wired_and
);
    wire /*marker:initializer*/copied = a;
    wire /*marker:direct*/direct_out;
    assign direct_out = ~a;
    logic /*marker:local_variable*/local_variable;
    assign local_variable = a;
    logic /*marker:delayed_variable*/delayed_variable;
    assign #2 delayed_variable = a;
    wire /*marker:delayed*/delayed_out;
    assign #2 delayed_out = a;
    wire #2 /*marker:netdelay*/delayed_net;
    assign delayed_net = a;
    assign net_out = a;
    assign #2 delayed_port = a;
    assign (strong0, weak1) strength_port = a;
    assign variable_out = a;
    assign vector_out = {a, ~a};
    assign #2 variable_delayed = a;
    assign bit_out = a;
    always_comb procedural_out = a;
    assign wired_and = a;
    assign inout_net = a ? 1'b1 : 1'bz;
    assign #2 inout_delayed = a ? 1'b1 : 1'bz;
    assign (weak1, strong0) inout_strength = a ? 1'b1 : 1'bz;
    assign inout_wired_and = a ? 1'b1 : 1'bz;
endmodule
"#,
            "/continuous.sv",
        );
        let snapshot = host.make_analysis();
        for (marker, expected) in [
            ("initializer", true), ("direct", true), ("delayed", false), ("netdelay", false),
            ("local_variable", true), ("delayed_variable", false),
            ("output_net", true), ("output_delayed", false), ("output_strength", false),
            ("output_variable", true), ("output_vector", true),
            ("output_variable_delayed", false), ("output_bit", false),
            ("output_procedural", false), ("output_wired_and", false),
            ("inout_net", true), ("inout_delayed", false),
            ("inout_strength", false), ("inout_wired_and", false),
        ] {
            let trace = snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Drivers,
                    TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 },
                )
                .unwrap()
                .unwrap();
            assert_eq!(trace.assignments.len(), 1, "{marker}");
            assert_eq!(trace.assignments[0].delay_free_continuous, expected, "{marker}");
            if matches!(marker, "output_variable" | "output_vector") {
                let signal = trace.signals.iter().find(|signal| signal.def == trace.root).unwrap();
                assert!(!signal.plain_resolved_net, "{marker}");
            }
            let strength = (marker == "inout_strength").then_some([3, 1]);
            assert_eq!(trace.assignments[0].continuous_drive_strength, strength, "{marker}");
            if marker.starts_with("inout_") {
                let signal = trace.signals.iter().find(|signal| signal.def == trace.root).unwrap();
                assert_eq!(signal.plain_resolved_net, marker != "inout_wired_and", "{marker}");
            }
        }
    }

    #[test]
    fn keeps_the_instance_parameter_in_a_clog2_replication_count() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top #(parameter int WIDTH = 5)(input wire d, output wire [7:0] /*marker:q*/q);
    assign q = {($clog2(WIDTH)){d, 1'b0}};
endmodule
"#,
            "/repeat.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"), TraceDirection::Drivers,
            TraceBudget { max_depth: 4, max_signals: 16, max_assignments: 16 },
        ).unwrap().unwrap();
        let named = |name| trace.signals.iter().find(|s| s.name == name).unwrap().def;
        let assignment = &trace.assignments[0];
        assert!(!assignment.has_unresolved_operands);
        assert!(assignment.inputs.iter().any(|input| input.signal == named("WIDTH")));
        assert!(assignment.inputs.iter().any(|input| input.signal == named("d")));
        let Some(AssignmentValue::BoundRepeat(count, part)) = &assignment.value else { panic!() };
        assert_eq!(**count, AssignmentValue::Unary(
            ValueUnary::Clog2, Box::new(AssignmentValue::Signal(named("WIDTH"))),
        ));
        assert!(matches!(&**part, AssignmentValue::Concat(parts) if parts.len() == 2));
    }

    #[test]
    fn packed_fields_select_their_own_receiver_in_expressions_and_writes() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package shape;
    localparam int unsigned WIDTH = $clog2(5);
    typedef enum logic [WIDTH-1:0] { IDLE = 'd0, RUN = 'd4 } mode_t;
    typedef struct packed {
        logic enable;
        mode_t mode;
        logic signed [1:0] count;
    } state_t;
endpackage
module top(input wire en, output wire /*marker:q*/q);
    import shape::*;
    state_t left, right;
    always_comb begin
        left.enable = en;
        left.mode = RUN;
        right.count = -1;
    end
    assign q = left.enable && (left.mode == RUN) && right.count < 0;
endmodule
"#,
            "/packed_fields.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let named = |name| trace.signals.iter().find(|s| s.name == name).unwrap().def;
        let driver = trace.assignments.iter().find(|a| a.targets == [trace.root]).unwrap();
        assert!(driver.value.is_some());
        assert!(trace.signals.iter().all(|s| !matches!(s.name.as_str(), "enable" | "mode" | "count")));
        for signal in trace.signals.iter().filter(|s| matches!(s.name.as_str(), "left" | "right")) {
            assert_eq!(signal.packed_range, Some([5, 0]));
            assert_eq!(signal.signed, Some(false));
        }
        for (name, field, range) in [
            ("left", "enable", [5, 5]),
            ("left", "mode", [4, 2]),
            ("right", "count", [1, 0]),
        ] {
            let receiver = named(name);
            let write = trace.assignments.iter().find(|a| {
                a.target_field.as_ref().is_some_and(|(def, member)| *def == receiver && member == field)
            }).unwrap();
            assert_eq!(write.targets, [receiver]);
            assert_eq!(write.target_range, Some(range), "{name}.{field}");
        }
    }

    #[test]
    fn packed_struct_offsets_include_nested_fields_and_named_array_bounds() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package layout;
    localparam int LAST = 2;
    typedef struct packed { logic [2:0] payload; logic valid; } lane_t;
    typedef struct packed { lane_t [1:LAST] lanes; logic failed; } packet_t;
    typedef struct packed { logic flag; packet_t packet; lane_t tail; } frame_t;
endpackage
module top(input logic [8:0] bits);
    localparam int LAST = 5;
    layout::frame_t /*marker:frame*/frame;
    always_comb frame.packet = bits;
endmodule
"#,
            "/nested_layout.sv",
        );
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "frame"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let frame = trace.signals.iter().find(|s| s.def == trace.root).unwrap();
        assert_eq!(frame.packed_range, Some([13, 0]));
        let write = trace.assignments.iter().find(|a| a.targets == [trace.root]).unwrap();
        assert_eq!(write.target_range, Some([12, 4]));
    }

    #[test]
    fn packed_queries_use_elaborated_bounds_without_reading_the_argument_value() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module query #(parameter int W = 8)(
    input logic [W-1:0] /*marker:d*/d, input logic [2:5] a,
    input logic [1:0] words [4],
    output wire /*marker:q*/q, output wire [31:0] /*marker:size*/width,
    output wire [31:0] /*marker:bounds*/bounds, output wire [31:0] /*marker:unknown*/unknown);
    assign q = d[$high(d)];
    assign width = $bits(d);
    assign bounds = $low(a) + $high(a) + $left(a) + $right(a) + $size(a) + $clog2(5);
    assign unknown = $high(words);
endmodule
"#,
            "/packed_queries.sv",
        );
        let trace = |marker, direction| host.make_analysis().trace_file_assignments(
            position(file, &markers, marker),
            direction,
            TraceBudget { max_depth: 2, max_signals: 16, max_assignments: 16 },
        ).unwrap().unwrap();
        let q = trace("q", TraceDirection::Drivers);
        let driver = &q.assignments[0];
        assert!(!driver.has_unresolved_operands);
        assert!(matches!(driver.value, Some(AssignmentValue::BitSelect(..))));
        assert_eq!(driver.inputs.len(), 2);
        assert!(q.signals.iter().any(|s| s.name == "W"));
        let width = trace("size", TraceDirection::Drivers);
        assert!(!width.signals.iter().any(|s| s.name == "d"));
        assert!(width.signals.iter().any(|s| s.name == "W"));
        assert_eq!(trace("d", TraceDirection::Loads).assignments.len(), 1);
        let bounds = trace("bounds", TraceDirection::Drivers);
        assert!(bounds.assignments[0].value.is_some());
        assert!(bounds.assignments[0].inputs.is_empty());
        assert!(!bounds.assignments[0].has_unresolved_operands);
        let unknown = trace("unknown", TraceDirection::Drivers);
        assert!(unknown.assignments[0].has_unresolved_operands);
        assert!(unknown.assignments[0].value.is_none());
    }

    #[test]
    fn preserves_generate_parameter_sources_without_adding_data_inputs() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tree #(parameter int unsigned NumIn = 4)(input wire d, output wire [2:0] /*marker:out*/q);
    for (genvar i = 0; i < 3; i++) begin : lanes
        if (unsigned'(i) * 2 == NumIn - 1) begin : last
            assign q[i] = d;
        end
        if (d) begin : invalid
            assign q[i] = 1'b0;
        end
    end
endmodule
"#,
            "/gen_parameter.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "out"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        assert!(!trace.signals.iter().any(|signal| signal.name == "NumIn"));
        assert_eq!(trace.assignments.len(), 2);
        for assignment in trace.assignments {
            let branch = &assignment.generate_branches[1];
            let valid = branch.selected.as_ref().unwrap().name == "last";
            assert_eq!(branch.lone_if_condition.is_some(), valid);
            assert_eq!(branch.condition_parameters.len(), usize::from(valid));
            if valid {
                assert_eq!(branch.condition_parameters[0].name, "NumIn");
                assert_eq!(branch.condition_parameters[0].declaration.file_id, file);
            }
        }
    }

    #[test]
    fn traces_total_package_enum_lookups_and_keeps_effectful_calls_unresolved() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package operations;
    typedef enum logic [1:0] {ADD, SUB, SHIFT, MOVE} op_t;
    typedef enum logic [1:0] {ALU, BARREL, OTHER} unit_t;
    function automatic unit_t unit_for(op_t op);
        unique case (op)
            ADD, SUB: return ALU;
            SHIFT: return BARREL;
            default: return OTHER;
        endcase
    endfunction
    function automatic unit_t invalid(op_t op);
        case (op)
            ADD: return ALU;
            default: begin $display("other"); return OTHER; end
        endcase
    endfunction
endpackage
module top(input operations::op_t op_i, input wire [2:0] ready,
           output wire /*marker:result*/q, output wire /*marker:unsafe*/r);
    assign q = ready[operations::unit_for(op_i)];
    assign r = ready[operations::invalid(op_i)];
endmodule
"#,
            "/operations.sv",
        );
        let analysis = host.make_analysis();
        let trace = |marker| analysis.trace_file_assignments(
            position(file, &markers, marker), TraceDirection::Drivers,
            TraceBudget { max_depth: 5, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let valid = trace("result");
        let assignment = &valid.assignments[0];
        assert!(!assignment.has_unresolved_operands, "{assignment:?}");
        assert_eq!(assignment.inputs.len(), 2);
        assert!(matches!(&assignment.value, Some(AssignmentValue::BitSelect(_, index))
            if matches!(index.as_ref(), AssignmentValue::Conditional(condition, _, _)
                if matches!(condition.as_ref(), AssignmentValue::CaseMatch(_, labels, [0, 2], CaseMatchKind::Equal)
                    if labels.len() == 2))));
        let invalid = trace("unsafe");
        assert!(invalid.frontier.iter().any(|stop| matches!(stop.reason, TraceLimit::SubroutineEffects(_))));
    }

    #[test]
    fn proves_the_unknown_only_default_before_lowering_an_enum_width_case() {
        for (labels, check, expected) in [
            ("C, D", "if (!$isunknown(op)) $fatal(1);", true),
            ("C", "if (!$isunknown(op)) $fatal(1);", false),
            ("C, C", "if (!$isunknown(op)) $fatal(1);", false),
            ("C, D", "if (!$isunknown(A)) $fatal(1);", false),
            ("C, D", "if ($isunknown(op)) $fatal(1);", false),
            ("C, D", "if (!$isunknown(op)) $fatal(1); else $display(op);", false),
            ("C, D", "$fatal(1);", false),
        ] {
            let source = format!(r#"
package formats;
    localparam int unsigned WIDTH = $clog2(4);
    typedef enum logic [WIDTH-1:0] {{A, B, C, D}} fmt_t;
    function automatic int unsigned bits(fmt_t op);
        unique case (op)
            A: return 8;
            B: return 16;
            {labels}: return 32;
            default: begin
                {check}
                return A;
            end
        endcase
    endfunction
endpackage
module top(input formats::fmt_t fmt, output wire [31:0] /*marker:q*/q);
    assign q = formats::bits(fmt);
endmodule
"#);
            let (host, file, _, markers) = setup_marked_with_path(&source, "/width.sv");
            let trace = host.make_analysis().trace_file_assignments(
                position(file, &markers, "q"), TraceDirection::Drivers,
                TraceBudget { max_depth: 4, max_signals: 8, max_assignments: 8 },
            ).unwrap().unwrap();
            let assignment = &trace.assignments[0];
            let resolved = matches!(&assignment.value, Some(AssignmentValue::Conditional(..)));
            assert_eq!(resolved, expected, "{labels}: {check} {assignment:?}");
            let effect = trace.frontier.iter().any(|s| matches!(s.reason, TraceLimit::SubroutineEffects(_)));
            assert_eq!(effect, !expected, "{labels}: {check}");
        }
    }

    #[test]
    fn generate_tests_preserve_package_shapes_and_fold_enum_members() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package lane_types;
    localparam int N = 4;
    typedef logic [0:N-1] mask_t;
    typedef enum logic [1:0] {OFF, PASS, INVERT} mode_t;
    typedef mode_t [0:N-1] modes_t;
endpackage
module tree #(parameter lane_types::mask_t Mask = '0,
              parameter lane_types::modes_t Modes = '0, parameter int N = 9)
             (input wire d, output wire [3:0] /*marker:out*/q);
    for (genvar i = 0; i < lane_types::N; i++) begin : lanes
        if (Mask[i] && (Modes[i] == lane_types::INVERT)) begin : enabled
            assign q[i] = ~d;
        end
    end
endmodule
"#,
            "/lane_types.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "out"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let [outer, inner] = trace.assignments[0].generate_branches.as_slice() else {
            panic!("expected an indexed scope and a conditional branch");
        };
        assert!(outer.loop_test.is_some());
        assert!(outer.condition_parameters.is_empty());
        let parameters = &inner.condition_parameters;
        assert_eq!(parameters.len(), 2, "{inner:?}");
        assert_eq!(parameters[0].packed_dimensions, Some(vec![[0, 3]]));
        assert_eq!(parameters[1].packed_dimensions, Some(vec![[0, 3], [1, 0]]));
        assert!(matches!(&inner.lone_if_condition, Some(AssignmentValue::Binary(_, _, compare))
            if matches!(compare.as_ref(), AssignmentValue::Binary(_, select, value)
                if matches!(select.as_ref(), AssignmentValue::PackedIndexedSelect(1, _))
                && matches!(value.as_ref(), AssignmentValue::Literal(bits, false) if bits == "10"))));
    }

    #[test]
    fn reads_constant_struct_tables_only_through_a_checked_enum_index() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package formats;
    typedef enum logic [1:0] { S, M, L } format_t;
    typedef struct packed { int unsigned e; int unsigned m; } row_t;
    localparam int N = 3;
    localparam row_t [N-1:0] ENCODINGS = '{'{11, 52}, '{8, 23}, '{5, 10}};
    row_t [N-1:0] writable;
    function automatic int unsigned bits(format_t fmt);
        return ENCODINGS[fmt].e + ENCODINGS[fmt].m + 1;
    endfunction
    function automatic int unsigned bias(format_t fmt);
        return unsigned'(2**(ENCODINGS[fmt].e-1)-1);
    endfunction
    function automatic int unsigned unknown(format_t fmt);
        return writable[fmt].e;
    endfunction
endpackage
module top(input formats::format_t mode, output wire [31:0] /*marker:out*/width,
           output wire [31:0] /*marker:offset*/offset, output wire [31:0] /*marker:mutable*/unsafe_q);
    assign width = formats::bits(mode);
    assign offset = formats::bias(mode);
    assign unsafe_q = formats::unknown(mode);
endmodule
"#,
            "/formats.sv",
        );
        let analysis = host.make_analysis();
        let trace = |marker| analysis.trace_file_assignments(
            position(file, &markers, marker), TraceDirection::Drivers,
            TraceBudget { max_depth: 4, max_signals: 16, max_assignments: 16 },
        ).unwrap().unwrap();
        let result = trace("out");
        let assignment = &result.assignments[0];
        assert!(!assignment.has_unresolved_operands, "{assignment:?}");
        assert_eq!(assignment.inputs.len(), 1);
        let selector = assignment.inputs[0].signal;
        use AssignmentValue as Value;
        let Some(Value::Cast(Some(32), false, true, value)) = &assignment.value else { panic!() };
        let Value::Binary(ValueBinary::Add, sum, _) = value.as_ref() else { panic!() };
        let Value::Binary(ValueBinary::Add, e, m) = sum.as_ref() else { panic!() };
        assert_eq!(e.as_ref(), &Value::UnsignedLookup(selector, 0, vec![5, 8, 11]));
        assert_eq!(m.as_ref(), &Value::UnsignedLookup(selector, 0, vec![10, 23, 52]));
        assert!(trace("offset").assignments[0].value.is_some());
        assert!(trace("mutable").frontier.iter()
            .any(|stop| matches!(stop.reason, TraceLimit::SubroutineEffects(_))));
    }

    #[test]
    fn generate_reductions_use_matching_parameter_types_and_keep_unproven_branches() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package lane_config;
    localparam int unsigned N = 4;
    typedef logic [0:N-1] mask_t;
    typedef logic [N-1:0] reversed_t;
    typedef enum logic [1:0] {OFF, PASS, INVERT} mode_t;
    typedef mode_t [0:N-1] modes_t;
    function automatic logic enabled(modes_t modes, mask_t mask);
        for (int unsigned i = 0; i < N; i++)
            if (mask[i] && modes[i] == INVERT) return 1'b1;
        return 1'b0;
    endfunction
    function automatic logic unchecked(modes_t modes, mask_t mask);
        for (int i = 0; i < N; i++)
            if (mask[i] && modes[i] == PASS) return 1'b1;
        $display("unexpected");
        return 1'b0;
    endfunction
endpackage
module top #(parameter lane_config::mask_t Mask = '0,
             parameter lane_config::reversed_t Desc = '0,
             parameter lane_config::modes_t Modes = '0)
            (input wire d, output wire /*marker:out*/q,
             output wire /*marker:wrong*/r, output wire /*marker:effect*/s);
    if (lane_config::enabled(Modes, Mask)) begin : active assign q = d; end
    if (lane_config::enabled(Modes, Desc)) begin : wrong assign r = d; end
    if (lane_config::unchecked(Modes, Mask)) begin : effect assign s = d; end
endmodule
"#,
            "/config.sv",
        );
        let analysis = host.make_analysis();
        let branch = |marker| analysis.trace_file_assignments(
            position(file, &markers, marker), TraceDirection::Drivers,
            TraceBudget { max_depth: 4, max_signals: 16, max_assignments: 16 },
        ).unwrap().unwrap().assignments[0].generate_branches[0].clone();
        let valid = branch("out");
        assert_eq!(valid.condition_parameters.len(), 2, "{valid:?}");
        assert_eq!(valid.condition_parameters[0].name, "Mask");
        assert_eq!(valid.condition_parameters[1].packed_dimensions, Some(vec![[0, 3], [1, 0]]));
        assert!(matches!(valid.lone_if_condition, Some(AssignmentValue::Binary(ValueBinary::Or, _, last))
            if matches!(last.as_ref(), AssignmentValue::Binary(ValueBinary::And, mask, compare)
                if matches!(mask.as_ref(), AssignmentValue::Select(0, 3, 3))
                && matches!(compare.as_ref(), AssignmentValue::Binary(ValueBinary::Equal, mode, _)
                    if matches!(mode.as_ref(), AssignmentValue::PackedCoordinateSelect(1, lane) if lane == &[3])))));
        for marker in ["wrong", "effect"] {
            assert!(branch(marker).lone_if_condition.is_none());
        }
    }

    #[test]
    fn traces_non_ansi_port_redeclarations_as_one_signal() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module dut(d, q);
    input d;
    output /*marker:out*/q;
    wire /*marker:net*/d;
    reg /*marker:storage*/q;
    always @* q = d;
endmodule
module unrelated;
    wire q;
endmodule
"#,
            "/ports.v",
        );
        let analysis = host.make_analysis();
        let trace = |marker, direction| analysis.trace_file_assignments(
            position(file, &markers, marker),
            direction,
            TraceBudget { max_depth: 4, max_signals: 8, max_assignments: 8 },
        ).unwrap().unwrap();
        let driver = trace("out", TraceDirection::Drivers);
        let via_storage = trace("storage", TraceDirection::Drivers);
        let load = trace("net", TraceDirection::Loads);
        assert_eq!(driver.signals, via_storage.signals);
        assert_eq!(driver.assignments.len(), 1);
        assert_eq!(load.assignments.len(), 1);
        for (name, marker) in [("d", "net"), ("q", "storage")] {
            let signal = driver.signals.iter().find(|s| s.name == name).unwrap();
            assert_eq!(signal.port_redeclarations.len(), 1);
            let other = signal.port_redeclarations[0];
            assert_eq!(other.range.start(), position(file, &markers, marker).offset);
            assert_ne!(signal.declaration.unwrap(), other);
            assert!(load.signals.contains(signal));
        }
    }

    #[test]
    fn leaves_type_parameter_array_shapes_to_the_selected_instance() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module pipe #(parameter type T = logic, parameter int Stages = 0)
    (input T data, output T /*marker:out*/q, output logic /*marker:bit*/b);
    T [0:Stages] stages;
    T [0:Stages] memory [2];
    assign stages[0] = data;
    assign q = stages[Stages];
    assign b = stages[0][3] ^ memory[1][0][0];
endmodule
"#,
            "/type_parameter_array.sv",
        );
        for marker in ["out", "bit"] {
            let trace = host.make_analysis().trace_file_assignments(
                position(file, &markers, marker),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
            ).unwrap().unwrap();
            let signal = |name| trace.signals.iter().find(|s| s.name == name).unwrap();
            let stages = signal("stages");
            assert!(stages.named_packed_array);
            assert!(stages.packed_dimensions.is_none() && stages.packed_dimension_count.is_none());
            assert!(trace.assignments.iter().any(|assignment|
                assignment.target_coordinates.as_deref() == Some([0].as_slice())));
            if marker == "out" {
                assert!(trace.assignments.iter().any(|assignment| matches!(
                    &assignment.value,
                    Some(AssignmentValue::PackedIndexedSelect(def, _)) if *def == stages.def
                )));
            } else {
                assert!(!signal("memory").named_packed_array);
            }
        }
    }

    #[test]
    fn keeps_all_axes_of_named_packed_arrays_until_elaboration() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package samples;
    typedef struct packed { logic sign; logic [0:2] magnitude; } sample_t;
endpackage
module select_sample(input logic [1:0] row, input logic [2:0] col);
    samples::sample_t [2:3][5:4] lanes;
    samples::sample_t /*marker:fixed*/picked, /*marker:dynamic*/selected;
    assign picked = lanes[2][4];
    assign selected = lanes[row][col];
endmodule
"#,
            "/sample_matrix.sv",
        );
        for marker in ["fixed", "dynamic"] {
            let trace = host.make_analysis().trace_file_assignments(
                position(file, &markers, marker),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
            ).unwrap().unwrap();
            let lanes = trace.signals.iter().find(|s| s.name == "lanes").unwrap();
            assert!(lanes.named_packed_array);
            let value = trace.assignments[0].value.as_ref().unwrap();
            if marker == "fixed" {
                assert!(matches!(value, AssignmentValue::PackedCoordinateSelect(def, point)
                    if *def == lanes.def && point == &[2, 4]));
            } else {
                assert!(matches!(value, AssignmentValue::PackedIndexedSelect(def, selectors)
                    if *def == lanes.def && selectors.len() == 2));
            }
        }
    }

    #[test]
    fn preserves_enum_element_bounds_for_instance_sized_packed_arrays() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
package control;
    localparam int unsigned WIDTH = 4;
    typedef enum logic [WIDTH-1:0] { A, B } command_t;
endpackage
module pipe #(parameter int Stages = 0)(output wire [3:0] /*marker:out*/op);
    control::command_t [0:Stages] ops;
    control::command_t [2:0] other;
    assign ops[0] = other[1];
    assign op = ops[Stages];
endmodule
"#,
            "/enum_array.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "out"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let signal = |name| trace.signals.iter().find(|s| s.name == name).unwrap();
        assert_eq!(signal("ops").packed_dimension_count, Some(2));
        assert_eq!(signal("ops").packed_element_range, Some([3, 0]));
        assert_eq!(signal("other").packed_dimensions.as_deref(), Some([[2, 0], [3, 0]].as_slice()));
        assert!(trace.assignments.iter().any(|assignment| matches!(
            &assignment.value,
            Some(AssignmentValue::PackedIndexedSelect(def, _)) if *def == signal("ops").def
        )));
        assert!(trace.assignments.iter().any(|assignment|
            assignment.target_coordinates.as_deref() == Some([0].as_slice())));
    }

    #[test]
    fn retains_power_of_two_offsets_in_generated_tree_selectors() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tree(input logic [7:0][3:0] words, output logic [7:0][3:0] /*marker:out*/nodes);
    for (genvar level = 0; level < 2; level++) begin : levels
        for (genvar lane = 0; lane < 2**level; lane++) begin : lanes
            assign nodes[2**level-1+lane] = words[2**(level+1)-1+lane*2];
        end
    end
endmodule
"#,
            "/generated_tree.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "out"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let [write] = trace.assignments.as_slice() else { panic!("expected a generated write") };
        let exponent = |expression: &AssignmentValue<DefId>| {
            use AssignmentValue as Value;
            let Value::PackedIndexedSelect(_, coordinates) = expression else { panic!("{expression:?}") };
            let Value::Binary(ValueBinary::Add, offset, _) = &coordinates[0] else { panic!() };
            let Value::Binary(ValueBinary::Subtract, power, _) = offset.as_ref() else { panic!() };
            let Value::Binary(ValueBinary::ShiftLeft, one, exponent) = power.as_ref() else { panic!() };
            assert_eq!(one.as_ref(), &Value::Literal(format!("{:032b}", 1), true));
            exponent.as_ref().clone()
        };
        let level = AssignmentValue::GenerateIndex("level".to_owned());
        assert_eq!(exponent(write.target_index.as_ref().unwrap()), level);
        assert!(matches!(exponent(write.value.as_ref().unwrap()),
            AssignmentValue::Binary(ValueBinary::Add, lhs, _) if *lhs == level));
    }

    #[test]
    fn generate_loop_entry_and_direct_else_if_use_the_enclosing_scope() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tree #(parameter int Count = 1)(input wire d, output wire [3:0] /*marker:out*/q);
    for (genvar i = 1; i < Count; i++) begin : lanes
        if (i == 1) begin : first
            assign q[i] = d;
        end else if (i + 1 == Count) begin : last
            assign q[i] = ~d;
        end else begin : middle
            assign q[i] = 1'b0;
        end
    end
endmodule
"#,
            "/loop_entry.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "out"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        assert_eq!(trace.assignments.len(), 3);
        for assignment in &trace.assignments {
            let [outer, inner] = assignment.generate_branches.as_slice() else {
                panic!("expected a loop and one generate selection");
            };
            let test = outer.loop_test.as_ref().unwrap();
            assert_eq!(test.initial, 1);
            assert_eq!(outer.condition_parameters[0].name, "Count");
            assert!(matches!(&test.condition, AssignmentValue::Binary(_, index, bound)
                if matches!(index.as_ref(), AssignmentValue::GenerateIndex(name) if name == "i")
                && matches!(bound.as_ref(), AssignmentValue::Signal(0))));
            let selected = inner.selected.as_ref().unwrap().name.as_str();
            assert_eq!(inner.selected_if_condition.is_some(), selected != "middle");
            let mut labels = vec![selected];
            labels.extend(inner.alternatives.iter().map(|label| label.name.as_str()));
            labels.sort_unstable();
            assert_eq!(labels, ["first", "last", "middle"]);
        }
    }

    #[test]
    fn retains_loop_indices_as_elaboration_constants() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top(input wire [-1:1] source, output wire [2:0] /*marker:out*/result);
    for (genvar lane = -1; lane <= 1; lane++) begin : lanes
        assign result[1-lane] = source[lane];
    end
endmodule
"#,
            "/trace.sv",
        );
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let [assignment] = trace.assignments.as_slice() else {
            panic!("expected one syntactic assignment");
        };
        let [branch] = assignment.generate_branches.as_slice() else {
            panic!("expected the enclosing loop");
        };
        assert!(branch.loop_scope);
        assert_eq!(branch.loop_variable.as_deref(), Some("lane"));
        assert_eq!(branch.selected.as_ref().unwrap().name, "lanes");
        assert!(!assignment.has_unresolved_operands);
        assert_eq!(assignment.inputs.len(), 1);
        assert!(matches!(
            &assignment.target_index,
            Some(AssignmentValue::Binary(ValueBinary::Subtract, _, index))
                if matches!(index.as_ref(), AssignmentValue::GenerateIndex(name) if name == "lane")
        ));
        assert!(matches!(
            &assignment.value,
            Some(AssignmentValue::BitSelect(_, index))
                if matches!(index.as_ref(), AssignmentValue::GenerateIndex(name) if name == "lane")
        ));
    }

    #[test]
    fn identifies_unnamed_generate_ranges_and_shared_source_lines() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module m #(parameter P = 1)(input wire a, b, output wire /*marker:target*/q, /*marker:shared*/r, /*marker:chain*/s);
    if (P) assign q = a;
    else assign q = b;
    if (P) assign r = a; else assign r = b;
    if (P == 1) begin
        assign s = a;
    end else if (P == 2) begin
        assign s = b;
    end else if (P == 3) begin
        assign s = ~b;
    end
endmodule
"#,
            "/trace.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "target"), TraceDirection::Drivers,
            TraceBudget { max_depth: 4, max_signals: 16, max_assignments: 16 },
        ).unwrap().unwrap();
        assert_eq!(trace.assignments.len(), 2);
        let mut ranges = trace.assignments.iter().map(|assignment| {
            let [branch] = assignment.generate_branches.as_slice() else {
                panic!("expected a generate branch");
            };
            let selected = branch.selected.as_ref().unwrap();
            let [other] = branch.alternatives.as_slice() else {
                panic!("expected the opposite branch");
            };
            assert!(selected.name.is_empty() && other.name.is_empty());
            assert!(selected.unique_line && other.unique_line);
            assert!(selected.source.range.intersect(other.source.range).is_none());
            selected.source.range
        }).collect::<Vec<_>>();
        ranges.sort_by_key(|range| range.start());
        assert!(ranges[0].end() < ranges[1].start());

        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "shared"), TraceDirection::Drivers,
            TraceBudget { max_depth: 4, max_signals: 16, max_assignments: 16 },
        ).unwrap().unwrap();
        assert_eq!(trace.assignments.len(), 2);
        for branch in trace.assignments.iter().flat_map(|assignment| &assignment.generate_branches) {
            assert!(!branch.selected.as_ref().unwrap().unique_line);
            assert!(!branch.alternatives[0].unique_line);
        }
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "chain"), TraceDirection::Drivers,
            TraceBudget { max_depth: 4, max_signals: 16, max_assignments: 16 },
        ).unwrap().unwrap();
        assert_eq!(trace.assignments.len(), 3);
        for assignment in trace.assignments {
            let [branch] = assignment.generate_branches.as_slice() else {
                panic!("direct else-if should not introduce another scope");
            };
            assert!(branch.selected.as_ref().unwrap().unique_line);
            assert_eq!(branch.alternatives.len(), 2);
            assert!(branch.alternatives.iter().all(|site| site.unique_line));
        }
    }

    #[test]
    fn retains_the_order_of_modport_concatenations() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface channel;
    logic [7:4] data;
    logic [0:3] other;
    modport tx(output .pair({data[4], other[2]}));
    modport rx(input .pair({data[4], {other[2], {data[7], data[4]}}}));
endinterface
module writer(input logic [1:0] a, channel.tx /*marker:writer*/link);
    assign link.pair = a;
endmodule
module reader(channel.rx /*marker:reader*/link, output wire [3:0] /*marker:q*/q);
    assign q = link.pair;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let budget = TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 };
        let at = |marker| position(file, &markers, marker);
        let driver = snapshot
            .trace_file_assignments(at("q"), TraceDirection::Drivers, budget)
            .unwrap()
            .unwrap();
        let [read] = driver.assignments.as_slice() else { panic!("expected one reader") };
        let Some(AssignmentValue::Concat(parts)) = &read.value else {
            panic!("expected the ordered operands");
        };
        let ranges = parts.iter().enumerate().map(|(index, part)| match part {
            AssignmentValue::ScopedComponent(_, _, component, Some(range)) => {
                assert_eq!(*component as usize, index);
                *range
            }
            _ => panic!("expected a selected component"),
        }).collect::<Vec<_>>();
        assert_eq!(ranges, [[4, 4], [2, 2], [7, 7], [4, 4]]);
        assert_eq!(read.inputs[0].signal, read.inputs[3].signal);
        let writer = snapshot.trace_bound_assignments(
            at("writer"), TraceDirection::Drivers, budget, Some(("pair", Some("other"))), &[],
        ).unwrap().unwrap();
        let [write] = writer.assignments.as_slice() else { panic!("expected one writer") };
        assert_eq!(write.hierarchical_targets.len(), 2);
        assert_eq!(write.hierarchical_targets[1].signal, writer.root);
        assert!(matches!(write.value, Some(AssignmentValue::Signal(_))));
    }

    #[test]
    fn retains_fixed_modport_alias_read_and_write_ranges() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface channel;
    wire [0:7] data;
    modport tx(output .send(data[1:2]));
    modport rx(input .receive(data[1:2]));
endinterface
module sender(input wire [1:0] a, channel.tx link);
    assign link./*marker:write*/send = a;
endmodule
module receiver(channel.rx link, output wire [1:0] /*marker:q*/q);
    assign q = link.receive;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let drivers = |marker| {
            snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Drivers,
                    TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
                )
                .unwrap()
                .unwrap()
        };
        let reading = drivers("q");
        let writing = drivers("write");
        let [read] = reading.assignments.as_slice() else { panic!("expected one read") };
        let [write] = writing.assignments.as_slice() else { panic!("expected one write") };
        assert_eq!(read.inputs[0].signal, writing.root);
        assert_eq!(read.inputs[0].interface_operand.as_ref().unwrap().selection.fixed(), Some([1, 2]));
        assert!(matches!(read.value, Some(AssignmentValue::ScopedSelect(_, _, 1, 2))));
        assert_eq!(write.target_range, Some([1, 2]));
        assert_eq!(write.hierarchical_targets[0].interface_operand.as_ref().unwrap().selection.fixed(), Some([1, 2]));
    }

    #[test]
    fn parameterized_modport_slices_require_a_range_from_the_bound_instance() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface channel #(parameter int BASE = 1);
    logic [7:0] data;
    modport tx(output .send(data[BASE +: 2]));
    modport rx(input .receive(data[BASE+1:BASE]));
endinterface
module sender(input logic [1:0] a, channel.tx link);
    assign link./*marker:write*/send = a;
endmodule
module receiver(channel.rx link, output wire [1:0] /*marker:q*/q);
    assign q = link.receive;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let drivers = |marker| {
            snapshot.trace_file_assignments(
                position(file, &markers, marker),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
            ).unwrap().unwrap()
        };
        let reading = drivers("q");
        let writing = drivers("write");
        let [read] = reading.assignments.as_slice() else { panic!("expected one read") };
        let [write] = writing.assignments.as_slice() else { panic!("expected one write") };
        assert_eq!(read.inputs[0].signal, writing.root);
        assert!(read.inputs[0].interface_operand.as_ref().unwrap().requires_range());
        assert!(write.hierarchical_targets[0].interface_operand.as_ref().unwrap().requires_range());
        assert_eq!(write.target_range, None);
    }

    #[test]
    fn tracks_members_exposed_by_named_modports() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface channel;
    logic datum, /*marker:backing*/hidden, alias_source;
    modport tx(output datum);
    modport rx(input datum, input .alias_source(hidden), input .complex(hidden ^ datum));
endinterface
module sender(input logic a, channel.tx link);
    assign link./*marker:write*/datum = a;
endmodule
module receiver(channel.rx /*marker:formal*/link, output logic /*marker:q*/q, invalid, aliased, expression);
    assign q = link.datum;
    assign invalid = link./*marker:hidden*/hidden;
    assign aliased = link./*marker:alias*/alias_source;
    assign expression = link./*marker:complex*/complex;
endmodule
module other_receiver(channel.rx link, output logic unrelated);
    assign unrelated = link.alias_source;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let budget = TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 };
        let query = |marker| {
            snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Drivers,
                    budget,
                )
                .unwrap()
        };
        let reader = query("q").unwrap();
        let [assignment] = reader.assignments.as_slice() else {
            panic!("expected the receiver assignment")
        };
        assert!(!assignment.has_unresolved_operands);
        assert_eq!(assignment.inputs.len(), 1);
        assert!(assignment.inputs[0].hierarchical);
        assert!(matches!(assignment.value, Some(AssignmentValue::ScopedSignal(_, _))));
        let writer = query("write").unwrap();
        assert_eq!(writer.root, assignment.inputs[0].signal);
        assert_eq!(writer.assignments[0].hierarchical_targets.len(), 1);
        assert!(query("hidden").is_none());
        assert_eq!(query("alias").unwrap().root, query("backing").unwrap().root);
        assert!(query("complex").is_none());
        let selected = snapshot
            .trace_interface_member(
                position(file, &markers, "formal"),
                "alias_source",
                TraceDirection::Loads,
                budget,
            )
            .unwrap()
            .unwrap();
        assert_eq!(selected.root, query("backing").unwrap().root);
        assert_eq!(selected.assignments.len(), 1);
        assert!(selected.signals.iter().any(|signal| signal.name == "aliased"));
        assert!(selected.signals.iter().all(|signal| signal.name != "unrelated"));
        assert_eq!(
            selected.assignments[0].inputs[0].interface_operand.as_ref().unwrap().path,
            "link.alias_source",
        );
    }

    #[test]
    fn traces_only_the_selected_interface_array_element() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface channel;
    logic datum;
    modport tx(output .write_data(datum));
    modport rx(input .read_data(datum));
endinterface
module sender(input logic a, b, channel.tx /*marker:sender*/link[7:6]);
    assign link[7].write_data = a;
    assign link[6].write_data = b;
endmodule
module receiver(channel.rx /*marker:receiver*/link[-1:0], output wire /*marker:q*/q, n);
    assign q = link[-1].read_data;
    assign n = link[0].read_data;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let budget = TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 };
        for (marker, direction, path, connected, unrelated) in [
            ("sender", TraceDirection::Drivers, "[7].write_data", "a", "b"),
            ("receiver", TraceDirection::Loads, "[-1].read_data", "q", "n"),
        ] {
            let trace = snapshot
                .trace_interface_member(position(file, &markers, marker), path, direction, budget)
                .unwrap()
                .unwrap();
            assert_eq!(trace.assignments.len(), 1);
            assert!(trace.signals.iter().any(|signal| signal.name == connected));
            assert!(trace.signals.iter().all(|signal| signal.name != unrelated));
        }
        let trace = snapshot
            .trace_file_assignments(position(file, &markers, "q"), TraceDirection::Drivers, budget)
            .unwrap()
            .unwrap();
        let operand = trace.assignments[0].inputs[0].interface_operand.as_ref().unwrap();
        assert_eq!(operand.path, "link[-1].read_data");
    }

    #[test]
    fn retains_signed_interface_indices_for_elaboration() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface channel;
    logic datum;
    modport tx(output .send(datum));
    modport rx(input .read_data(datum));
endinterface
module sender(input logic [1:0] data, channel.tx /*marker:sender*/link[7:6]);
    for (genvar i = 0; i < 2; ++i) begin : drive
        assign link[7-i].send = data[i];
    end
endmodule
module receiver(channel.rx link[-1:0], output wire /*marker:q*/q);
    assign q = link[-(2-1)].read_data;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let budget = TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 };
        let write = snapshot
            .trace_interface_member(
                position(file, &markers, "sender"),
                "[7].send",
                TraceDirection::Drivers,
                budget,
            )
            .unwrap()
            .unwrap();
        let driver = &write.assignments[0];
        let symbolic = driver.hierarchical_targets[0].interface_operand.as_ref().unwrap();
        assert!(matches!(
            symbolic.index_expression.as_ref(),
            Some(AssignmentValue::Binary(ValueBinary::Subtract, lhs, rhs))
                if matches!(lhs.as_ref(), AssignmentValue::Literal(bits, true) if bits.len() == 32)
                && matches!(rhs.as_ref(), AssignmentValue::GenerateIndex(name) if name == "i")
        ));
        assert!(driver.value.is_some());

        let read = snapshot
            .trace_file_assignments(
                position(file, &markers, "q"),
                TraceDirection::Drivers,
                budget,
            )
            .unwrap()
            .unwrap();
        let symbolic = read.assignments[0].inputs[0].interface_operand.as_ref().unwrap();
        assert!(matches!(
            symbolic.index_expression.as_ref(),
            Some(AssignmentValue::Unary(ValueUnary::Negate, operand))
                if matches!(operand.as_ref(),
                    AssignmentValue::Binary(ValueBinary::Subtract, lhs, rhs)
                        if [lhs, rhs].iter().all(|value|
                            matches!(value.as_ref(), AssignmentValue::Literal(bits, true) if bits.len() == 32)))
        ));
    }

    #[test]
    fn keeps_interface_index_parameter_as_a_source_dependency() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface channel;
    logic data;
    modport rx(input .receive(data));
endinterface
module reader #(parameter int BASE = 0)(channel.rx link[-1:0], output wire /*marker:q*/q);
    localparam int INDEX = BASE - 1;
    assign q = link[INDEX].receive;
endmodule
"#,
            "/trace.sv",
        );
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "q"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let index = trace.signals.iter().find(|signal| signal.name == "INDEX").unwrap().def;
        let read = trace.assignments[0]
            .inputs
            .iter()
            .find_map(|input| input.interface_operand.as_ref())
            .unwrap();
        assert_eq!(read.index_expression, Some(AssignmentValue::Signal(index)));
        assert!(trace.assignments[0].inputs.iter().any(|input| input.signal == index));
    }

    #[test]
    fn specializes_generic_interface_members_per_instance() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface /*marker:first*/narrow; logic data; endinterface
interface /*marker:second*/alternate; wire data; endinterface
module sink(interface /*marker:formal*/link, output wire /*marker:output*/q);
    assign q = link.data;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let at = |marker| position(file, &markers, marker);
        let budget = TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 };
        let query = |interface| {
            snapshot.trace_bound_assignments(
                at("output"), TraceDirection::Drivers, budget, None, &[(at("formal"), at(interface), None)]
            ).unwrap().unwrap()
        };
        let first = query("first");
        let second = query("second");
        assert_ne!(first.assignments[0].inputs[0].signal, second.assignments[0].inputs[0].signal);
        assert_eq!(first, query("first"));
        for (name, trace) in [("first", first), ("second", second)] {
            let input = &trace.assignments[0].inputs[0];
            assert!(input.hierarchical);
            assert_eq!(input.interface_operand.as_ref().unwrap().path, "link.data");
            let loads = snapshot.trace_bound_assignments(
                at("formal"), TraceDirection::Loads, budget, Some(("data", None)), &[(at("formal"), at(name), None)]
            ).unwrap().unwrap();
            assert_eq!(loads.root, input.signal);
            assert!(loads.signals.iter().any(|signal| signal.name == "q"));
        }
    }

    #[test]
    fn specializes_a_generic_interface_using_only_the_bound_modport_view() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface /*marker:actual*/channel;
    wire data, hidden;
    modport rx(input .receive(data));
endinterface
module sink(interface /*marker:formal*/link, output wire /*marker:q*/q);
    assign q = link.receive;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let at = |marker| position(file, &markers, marker);
        let budget = TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 };
        let bindings = [(at("formal"), at("actual"), Some("rx".to_owned()))];
        let driver = snapshot
            .trace_bound_assignments(at("q"), TraceDirection::Drivers, budget, None, &bindings)
            .unwrap()
            .unwrap();
        let input = &driver.assignments[0].inputs[0];
        let member = driver.signals.iter().find(|signal| signal.def == input.signal).unwrap();
        assert_eq!(member.name, "data");
        assert_eq!(input.interface_operand.as_ref().unwrap().path, "link.receive");
        assert!(
            snapshot.trace_bound_assignments(
                at("formal"), TraceDirection::Loads, budget, Some(("hidden", None)), &bindings
            ).unwrap().is_none()
        );
    }

    #[test]
    fn hierarchical_writes_are_selected_at_their_own_source_site() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module leaf(output logic /*marker:state*/q);
endmodule
module top(input logic /*marker:input*/a, b);
    leaf left();
    leaf right();
    always_comb left./*marker:write*/q = a;
    always_comb right.q = b;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let budget = TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 };
        let query = |marker, direction| {
            snapshot
                .trace_file_assignments(position(file, &markers, marker), direction, budget)
                .unwrap()
                .unwrap()
        };
        let declaration = query("state", TraceDirection::Drivers);
        assert!(declaration.assignments.is_empty());
        assert!(
            declaration
                .frontier
                .iter()
                .any(|stop| matches!(stop.reason, TraceLimit::HierarchicalWrite(_, _)))
        );
        let source = query("write", TraceDirection::Drivers);
        let [assignment] = source.assignments.as_slice() else {
            panic!("expected only the selected write")
        };
        assert_eq!(assignment.hierarchical_targets.len(), 1);
        assert_eq!(source.signals.iter().filter(|signal| signal.name == "b").count(), 0);
        assert_eq!(
            query("input", TraceDirection::Loads).assignments.as_slice(),
            [assignment.clone()]
        );
    }

    #[test]
    fn traces_hierarchical_references_in_nested_token_pasting_macros() {
        use base_db::{change::Change, source_root::SourceRoot};
        use utils::test_support::TestDir;
        use vfs::{ChangedFile, FileSet, VfsPath};
        let dir = TestDir::new("trace-nested-xmr");
        let mut change = Change::new();
        let mut file_set = FileSet::default();
        let mut roots = Vec::new();
        let mut observation = None;
        for (index, (path, text)) in [
            ("/macros.svh", r#"
`define MID_READ_INNER(which, member) mid_tb.u_``which.member
`define MID_READ(which, member) `MID_READ_INNER(which, member)
"#),
            ("/leaf.sv", r#"
module mid_leaf(input logic stimulus);
    wire middle = stimulus;
endmodule
"#),
            ("/observer.sv", r#"
`include "macros.svh"
module mid_observer;
    wire o/*marker:out*/bserved = `MID_READ(leaf, middle);
endmodule
"#),
            ("/tb.sv", r#"
module mid_tb(input logic stimulus);
    mid_leaf u_leaf(stimulus);
    mid_observer u_observer();
endmodule
"#),
        ].into_iter().enumerate() {
            let path = dir.path().join(path.trim_start_matches('/'));
            let file = FileId::from_raw(index as u32);
            let (text, markers) = strip_markers(text.trim_start().to_owned());
            std::fs::write(&path, &text).unwrap();
            let include = path.extension() == Some("svh");
            file_set.insert(file, VfsPath::from(path));
            change.add_changed_file(ChangedFile::create(file, &text));
            if !include {
                roots.push(file);
            }
            if !markers.is_empty() {
                observation = Some((file, markers));
            }
        }
        let (file, markers) = observation.unwrap();
        change.set_roots(vec![SourceRoot::new_local_with_source_files(file_set, roots)]);
        let mut host = crate::analysis_host::AnalysisHost::default();
        host.apply_change(change);
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 3, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        assert!(trace.assignments.iter().any(|assignment| {
            assignment.inputs.iter().any(|input| {
                input.hierarchical_path.as_deref() == Some(&["mid_tb".to_owned(), "u_leaf".to_owned()])
                    && trace.signals.iter().any(|signal| signal.def == input.signal && signal.name == "middle")
            })
        }), "{trace:#?}");
    }

    #[test]
    fn sibling_references_follow_the_enclosing_instance_and_reject_ambiguous_members() {
        for (extra, resolves) in [
            ("", true),
            ("module other; different peer(); watcher watch(); endmodule", false),
        ] {
            let text = format!(r#"
module leaf;
    wire /*marker:source*/source;
    wire middle = source;
endmodule
module different;
    wire middle;
endmodule
module watcher;
    wire /*marker:out*/out = peer.middle;
endmodule
module top;
    leaf peer();
    watcher watch();
endmodule
{extra}
"#);
            let (host, file, _, markers) = setup_marked_with_path(&text, "/trace.sv");
            let snapshot = host.make_analysis();
            let trace = |marker, direction| {
                snapshot.trace_file_assignments(
                    position(file, &markers, marker), direction,
                    TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
                ).unwrap().unwrap()
            };
            let drivers = trace("out", TraceDirection::Drivers);
            let site = &drivers.assignments[0];
            assert_eq!(site.has_unresolved_operands, !resolves);
            if resolves {
                let [input] = site.inputs.as_slice() else { panic!("expected the sibling read") };
                assert_eq!(input.hierarchical_path.as_deref(), Some(&["peer".to_owned()][..]));
                let loads = trace("source", TraceDirection::Loads);
                let source = loads.signals.iter().find(|signal| signal.name == "source").unwrap();
                let modules = snapshot.hierarchical_reference_modules(
                    source.def, &loads.signals, TraceDirection::Loads,
                ).unwrap();
                assert_eq!(modules[&input.signal].modules.len(), 1);
                assert_eq!(modules[&input.signal].modules[0].name, "watcher");
            } else {
                assert!(site.inputs.is_empty());
            }
        }
    }

    #[test]
    fn keeps_hierarchical_read_sites_at_the_instance_boundary() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module leaf(input logic a);
    logic /*marker:state*/state;
    assign state = a;
endmodule
module top(input logic a, b, output logic /*marker:out*/q);
    leaf left(a);
    leaf right(b);
    assign q = left.state ^ right.state;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let query = |marker, direction| {
            snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    direction,
                    TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
                )
                .unwrap()
                .unwrap()
        };
        let drivers = query("out", TraceDirection::Drivers);
        let [assignment] = drivers.assignments.as_slice() else {
            panic!("expected the local assignment")
        };
        assert_eq!(assignment.inputs.len(), 2);
        assert!(assignment.inputs.iter().all(|input| input.hierarchical));
        assert_eq!(assignment.inputs[0].signal, assignment.inputs[1].signal);
        assert_eq!(assignment.inputs[0].hierarchical_path, Some(vec!["left".to_owned()]));
        assert_eq!(assignment.inputs[1].hierarchical_path, Some(vec!["right".to_owned()]));
        assert_ne!(assignment.inputs[0].location, assignment.inputs[1].location);
        assert!(
            query("state", TraceDirection::Drivers).assignments[0]
                .inputs
                .iter()
                .all(|input| !input.hierarchical)
        );
        let loads = query("state", TraceDirection::Loads);
        assert!(loads.assignments.is_empty());
        assert!(
            loads
                .frontier
                .iter()
                .any(|stop| matches!(stop.reason, TraceLimit::HierarchicalLoad(_, _)))
        );
    }

    #[test]
    fn indexes_generate_assertion_actions_with_unresolved_control() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top(input logic clk, valid, stimulus, output logic /*marker:out*/q);
    for (genvar i = 0; i < 1; i++) begin : g
        assert property (@(posedge clk) valid) else begin
            $error("assertion failed: %b", valid);
            q = stimulus;
        end
    end
endmodule
"#,
            "/trace.sv",
        );
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let [assignment] = trace.assignments.as_slice() else {
            panic!("expected the assignment inside the assertion action");
        };
        assert!(assignment.has_unresolved_operands);
        assert!(assignment.unresolved_control_only);
        assert!(assignment.inputs.iter().any(|input| input.kind == AssignmentInputKind::Control));
        assert!(trace.signals.iter().any(|signal| signal.name == "valid"));
        assert!(trace.signals.iter().any(|signal| signal.name == "stimulus"));
    }

    #[test]
    fn traces_increment_writes_and_keeps_index_side_effects_separate() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top(input bit clk, enable, data, input int seed, limit);
    int /*marker:count*/count, /*marker:cursor*/cursor, /*marker:result*/result;
    int /*marker:index*/index;
    bit [3:0] /*marker:lanes*/lanes;
    always @(posedge clk) if (enable) begin
        count++;
        result = --count;
        lanes[cursor++] = data;
        for (index = seed; index < limit; index++) lanes[1] = data;
    end
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let trace = |marker| {
            snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Drivers,
                    TraceBudget { max_depth: 1, max_signals: 32, max_assignments: 32 },
                )
                .unwrap()
                .unwrap()
        };
        let count = trace("count");
        assert_eq!(count.assignments.len(), 2);
        for assignment in &count.assignments {
            assert!(assignment.has_unresolved_operands);
            assert!(assignment.inputs.iter().any(|input| input.signal == count.root));
        }
        let result = trace("result");
        assert!(result.assignments[0].has_unresolved_operands);
        assert!(!result.assignments[0].unresolved_control_only);
        assert!(
            result
                .frontier
                .iter()
                .any(|stop| matches!(stop.reason, TraceLimit::UpdateEvaluation(_)))
        );
        let cursor = trace("cursor");
        assert_eq!(cursor.assignments.len(), 1);
        assert_eq!(cursor.assignments[0].targets, [cursor.root]);
        let lanes = trace("lanes");
        assert!(lanes.assignments.iter().all(|assignment| assignment.targets == [lanes.root]));
        let index = trace("index");
        assert_eq!(index.assignments.len(), 2);
        assert!(index.signals.iter().any(|signal| signal.name == "seed"));
        assert!(index.signals.iter().any(|signal| signal.name == "limit"));
        assert!(
            index.frontier.iter().any(|stop| matches!(stop.reason, TraceLimit::ProceduralLoop(_)))
        );
    }

    #[test]
    fn initial_schedule_rounds_each_delay_and_stops_at_an_unknown_prefix() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
`timescale 1ns/100ps
module top(input int delay_ticks, input logic ready, data);
    logic /*marker:q*/q;
    initial begin
        $fsdbDumpfile("trace.fsdb");
        $fsdbDumpvars(0, top, "+all");
        #(1.25) q = data;
        #1.25 q = 0;
        #300ps;
        q = 1;
        #0 q <= data;
        #(delay_ticks) q = 0;
        #1 q = data;
    end
    initial #7 q = 1;
    initial begin wait (ready); #2 q = 0; end
    initial begin #1 q = #2 data; #4 q = 0; end
    initial begin if (ready) #2 q = 0; #1 q = data; end
    always #1 q = data;
endmodule
"#,
            "/trace.sv",
        );
        let trace = host.make_analysis()
            .trace_file_assignments(
                position(file, &markers, "q"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let mut writes = trace.assignments.iter().collect::<Vec<_>>();
        writes.sort_by_key(|write| write.location.range.start());
        assert_eq!(
            writes.iter().map(|write| write.initial_offset_fs).collect::<Vec<_>>(),
            [
                Some(1_300_000), Some(2_600_000), Some(2_900_000), Some(2_900_000),
                None, None, Some(7_000_000), None, None, None, None, None, None,
            ]
        );
        assert!(writes[..4].iter().all(|write| !write.has_unresolved_operands));
        assert!(writes[4].has_unresolved_operands && writes[5].has_unresolved_operands);
        assert!(writes[7..].iter().all(|write| write.initial_offset_fs.is_none()));
    }

    #[test]
    fn initial_schedule_continues_after_procedural_overrides() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
`timescale 1ns/1ns
module top(input logic ready);
    wire [4:2] q;
    reg [4:2] /*marker:data*/data;
    reg temp;
    assign q = data;
    initial begin
        #3 force q[3] = 'x;
        #1 data[3] = 0;
        #1 release q[3];
        #1 data = '1;
        assign temp = data[2];
        #1 deassign temp;
        #1 data = '0;
        wait (ready);
        force q = 'x;
        #1 data = '1;
    end
endmodule
"#,
            "/trace.sv",
        );
        let trace = host.make_analysis()
            .trace_file_assignments(
                position(file, &markers, "data"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 16, max_assignments: 16 },
            )
            .unwrap()
            .unwrap();
        let mut writes = trace.assignments.iter().collect::<Vec<_>>();
        writes.sort_by_key(|write| write.location.range.start());
        assert_eq!(
            writes.iter().map(|write| write.initial_offset_fs).collect::<Vec<_>>(),
            [Some(4_000_000), Some(6_000_000), Some(8_000_000), None]
        );
    }

    #[test]
    fn initial_schedule_distinguishes_startup_and_uses_module_time_units() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
`timescale 1ns/1ps
module top(input logic start);
    timeunit 10ps / 1ps;
    logic /*marker:q*/q;
    initial begin
        q = 1;
        #0 q = 0;
        #5 q = 1;
        #0.25 q = 0;
        @(posedge start);
        #5 q = 1;
    end
    initial begin
        #1ns q = 0;
        #18447s q = 1;
        #1 q = 0;
    end
endmodule
"#,
            "/trace.sv",
        );
        let trace = host.make_analysis()
            .trace_file_assignments(
                position(file, &markers, "q"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let mut writes = trace.assignments.iter().collect::<Vec<_>>();
        writes.sort_by_key(|write| write.location.range.start());
        assert_eq!(
            writes.iter().map(|write| write.initial_offset_fs).collect::<Vec<_>>(),
            [Some(0), Some(0), Some(50_000), Some(53_000), None, Some(1_000_000), None, None]
        );
    }

    #[test]
    fn traces_procedural_timing_inputs_and_source_locations() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top(input int delay_ticks, input logic ready, data);
    logic /*marker:delay*/delayed, /*marker:wait*/waited;
    initial #(delay_ticks) delayed = data;
    initial wait (ready) waited = data;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        for (marker, control) in [("delay", "delay_ticks"), ("wait", "ready")] {
            let trace = snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Drivers,
                    TraceBudget { max_depth: 2, max_signals: 32, max_assignments: 32 },
                )
                .unwrap()
                .unwrap();
            let [assignment] = trace.assignments.as_slice() else {
                panic!("expected one assignment for {marker}");
            };
            assert!(assignment.has_unresolved_operands);
            let signal = trace.signals.iter().find(|signal| signal.name == control).unwrap();
            assert!(assignment.inputs.iter().any(|input| input.signal == signal.def
                && input.kind == AssignmentInputKind::Control));
            assert!(trace.frontier.iter().any(|stop| matches!(stop.reason,
                TraceLimit::ProceduralTiming(site)
                    if site.file_id == assignment.location.file_id
                        && site.range.end() <= assignment.location.range.start())));
        }
    }

    #[test]
    fn reports_which_virtual_interface_access_needs_a_runtime_target() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
interface channel;
    logic data;
    modport reader (input .value(data));
endinterface
module top;
    channel source();
    virtual channel.reader view_handle;
    virtual channel writer_handle;
    logic /*marker:q*/q;
    logic /*marker:value*/value;
    initial begin
        view_handle = source.reader;
        writer_handle = source;
        /*marker:write*/writer_handle.data = value;
        q = /*marker:access*/view_handle.value;
    end
endmodule
"#,
            "/trace.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "q"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let access = position(file, &markers, "access");
        assert!(trace.frontier.iter().any(|item| matches!(
            item.reason, TraceLimit::VirtualInterfaceBinding(site)
                if site.file_id == access.file_id && site.range.start() == access.offset
        )));
        assert!(trace.signals.iter().all(|signal| signal.name != "view_handle"));
        let loads = host.make_analysis().trace_file_assignments(
            position(file, &markers, "value"),
            TraceDirection::Loads,
            TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
        ).unwrap().unwrap();
        let [assignment] = loads.assignments.as_slice() else { panic!("expected a virtual write"); };
        assert!(assignment.targets.is_empty());
        let write = position(file, &markers, "write");
        assert!(loads.frontier.iter().any(|item| matches!(
            item.reason, TraceLimit::VirtualInterfaceBinding(site)
                if site.file_id == write.file_id && site.range.start() == write.offset
        )));
    }

    #[test]
    fn traces_procedural_loop_controls_without_assuming_iteration_order() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top(input logic enabled, clk, data, input int count, input logic [1:0] lanes);
    logic /*marker:a*/q_while, /*marker:b*/q_repeat, /*marker:c*/q_do;
    logic /*marker:d*/q_foreach, /*marker:e*/q_forever, /*marker:f*/q_for;
    int /*marker:init*/index;
    always @(posedge clk) begin
        while (enabled) begin q_while = data; break; end
        repeat (count) q_repeat <= data;
        do q_do <= data; while (enabled);
        foreach (lanes[i]) q_foreach <= data;
        for (index = 0; index < count; index++) q_for <= data;
    end
    initial forever @(negedge clk) q_forever = data;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let trace = |marker| {
            snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Drivers,
                    TraceBudget { max_depth: 1, max_signals: 32, max_assignments: 32 },
                )
                .unwrap()
                .unwrap()
        };
        for (marker, condition) in [
            ("a", Some("enabled")),
            ("b", Some("count")),
            ("c", Some("enabled")),
            ("d", Some("lanes")),
            ("e", None),
            ("f", Some("count")),
        ] {
            let trace = trace(marker);
            let [assignment] = trace.assignments.as_slice() else {
                panic!("expected the {marker} assignment")
            };
            assert!(assignment.has_unresolved_operands, "{marker}");
            assert!(assignment.guards.is_empty(), "{marker}");
            assert!(
                trace
                    .frontier
                    .iter()
                    .any(|stop| matches!(stop.reason, TraceLimit::ProceduralLoop(_)))
            );
            if let Some(condition) = condition {
                let signal = trace.signals.iter().find(|signal| signal.name == condition).unwrap();
                assert!(assignment.inputs.iter().any(|input| input.signal == signal.def
                    && input.kind == AssignmentInputKind::Control));
            }
        }
        let index = trace("init");
        let initializer =
            index.assignments.iter().find(|assignment| assignment.value.is_some()).unwrap();
        let count = index.signals.iter().find(|signal| signal.name == "count").unwrap();
        assert!(!initializer.inputs.iter().any(|input| input.signal == count.def));
    }

    #[test]
    fn traces_dpi_call_writes_without_claiming_foreign_execution() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top;
    import "DPI-C" function int adjust(input int source, output int effect);
    int source, /*marker:result*/result, /*marker:effect*/effect;
    initial result = adjust(source, effect);
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        for (marker, expected) in
            [("result", AssignmentKind::Blocking), ("effect", AssignmentKind::SubroutineCall)]
        {
            let trace = snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Drivers,
                    TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
                )
                .unwrap()
                .unwrap();
            let [assignment] = trace.assignments.as_slice() else {
                panic!("expected the {marker} relation")
            };
            assert_eq!(assignment.kind, expected);
            assert!(trace.signals.iter().any(|signal| signal.name == "source"));
            assert!(
                trace
                    .frontier
                    .iter()
                    .any(|stop| matches!(stop.reason, TraceLimit::SubroutineEffects(_)))
            );
        }
    }

    #[test]
    fn registered_pli_call_only_adds_possible_writes_to_direct_arguments() {
        use base_db::{change::Change, source_root::SourceRootId};
        use base_db::project::{
            CompilationProfile, CompilationProfileId, ExplicitCompilationInputs, ProjectConfig,
        };
        let (mut host, file, _, markers) = setup_marked_with_path(
            r#"
module top;
    logic /*marker:target*/target, value, abandoned;
    initial begin
        $registered(target, value + 1);
        $other(target, abandoned);
        $fsdbDumpvars(0, target, abandoned);
    end
endmodule
"#,
            "/trace.sv",
        );
        let mut change = Change::new();
        change.set_project_config(Arc::new(
            ProjectConfig::new(
                vec![Some(CompilationProfileId(0))],
                vec![CompilationProfile {
                    source_roots: vec![SourceRootId(0)],
                    top_modules: Vec::new(),
                    preprocess: Default::default(),
                }],
            )
            .with_explicit_inputs(vec![ExplicitCompilationInputs {
                external_system_calls: vec!["$registered".to_owned(), "$fsdbDumpvars".to_owned()],
                ..ExplicitCompilationInputs::default()
            }]),
        ));
        host.apply_change(change);
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "target"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let [call] = trace.assignments.as_slice() else {
            panic!("expected a single candidate call")
        };
        assert_eq!(call.kind, AssignmentKind::SubroutineCall);
        assert_eq!(call.targets, [trace.root]);
        assert!(call.has_unresolved_operands);
        assert!(trace.signals.iter().any(|signal| signal.name == "value"));
        assert!(!trace.signals.iter().any(|signal| signal.name == "abandoned"));
        assert!(trace.frontier.iter().any(|stop| matches!(
            stop.reason, TraceLimit::SubroutineEffects(_)
        )));
    }

    #[test]
    fn preserves_bitwise_accumulator_inputs_and_iteration_limits() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top(input logic [1:0][4:0] lanes, input logic [1:0] mask);
    logic [4:0] /*marker:status*/status;
    always_comb begin
        status = '0;
        for (int i = 0; i < 2; i++) status |= lanes[i] & {5{mask[i]}};
        status &= lanes[0];
        status ^= lanes[1];
        status[mask[0]] |= mask[1];
    end
endmodule
"#,
            "/trace.sv",
        );
        let trace = host.make_analysis()
            .trace_file_assignments(
                position(file, &markers, "status"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let target = trace.signals.iter().find(|s| s.name == "status").unwrap().def;
        let [_, fold, and, xor, indexed] = trace.assignments.as_slice() else {
            panic!("expected five writes to status")
        };
        for (write, expected) in [
            (fold, ValueBinary::BitOr), (and, ValueBinary::BitAnd), (xor, ValueBinary::BitXor),
        ] {
            assert!(matches!(&write.value, Some(AssignmentValue::Binary(op, lhs, _))
                if *op == expected && **lhs == AssignmentValue::Signal(target)));
            assert!(write.inputs.iter().any(|input| input.signal == target));
        }
        assert!(fold.has_unresolved_operands && fold.unresolved_control_only);
        assert_eq!(fold.inputs.iter().find_map(|input| input.loop_index),
            Some(ProceduralLoopIndex::Fixed { start: 0, end_exclusive: 2 }));
        assert!(indexed.value.is_none());
    }

    #[test]
    fn reports_only_proven_loop_local_index_bounds() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top #(parameter int WIDTH = 4)(input logic [3:0] en, input logic [31:0] data);
    logic [31:0] /*marker:mem*/mem[0:4095];
    logic [2:0] /*marker:out*/data_out;
    initial begin
        for (int i=0; i<4096; i++) mem[i] = 32'h13;
        for (int b=0; b<4; ++b) if (en[b]) mem[0][8*b+:8] <= data[8*b+:8];
        for (int j=1; j<3; j++) begin
            mem[j] = 0;
            j++;
        end
        for (int k=2; k<4; k+=2) mem[k] = 1;
        for (int n=0; n<4; n++) mem[n] = $urandom();
        for (int unsigned u=1; u<WIDTH; u++) mem[u] = 0;
        for (int v=2; v<int'(WIDTH); v++) mem[v] = 1;
        for (int w=0; w<data; w++) mem[w] = 2;
        for (int unsigned s='1; s<3; s++) mem[s] = 3;
        for (int r=0; r<4; r++) if (r==1) mem[r] = 1; else r = 2;
        for (int a=0; a<4; a++) begin mem[a] = data; mem[a] = 0; end
        for (int f=0; f<4; f++) if (en[f]) mem[f] = $urandom(); else mem[f] = 0;
        for (int b=0; b<3; b++) begin
            if (b == 2) begin data_out[b] = en[b]; end
            else begin data_out[b] = ~en[b]; end
        end
    end
endmodule
"#,
            "/trace.sv",
        );
        let trace = host.make_analysis()
            .trace_file_assignments(
                position(file, &markers, "mem"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let bounds: Vec<_> = trace.assignments.iter().filter_map(|assignment| {
            assignment.inputs.iter().find_map(|input| input.loop_index)
        }).collect();
        let named = |name| trace.signals.iter().find(|signal| signal.name == name).unwrap();
        assert!(named("u").procedural_loop_variable);
        assert!(named("j").procedural_loop_variable);
        assert!(!named("mem").procedural_loop_variable);
        let end_parameter = named("WIDTH").def;
        assert_eq!(bounds, [
            ProceduralLoopIndex::Fixed { start: 0, end_exclusive: 4096 },
            ProceduralLoopIndex::Fixed { start: 0, end_exclusive: 4 },
            ProceduralLoopIndex::Parameter { start: 1, end_parameter },
            ProceduralLoopIndex::Parameter { start: 2, end_parameter },
        ]);
        let branches = host.make_analysis()
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 32, max_assignments: 32 },
            ).unwrap().unwrap();
        assert_eq!(branches.assignments.len(), 2);
        assert_ne!(named("b").def, branches.signals.iter().find(|s| s.name == "b").unwrap().def);
        for branch in branches.assignments {
            assert_eq!(branch.inputs.iter().find_map(|input| input.loop_index),
                Some(ProceduralLoopIndex::Fixed { start: 0, end_exclusive: 3 }));
        }
    }

    #[test]
    fn shares_loop_bounds_only_between_independent_indexed_outputs() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module split #(parameter int N = 5)(input logic [N-1:0][2:0] flags);
    logic [N-1:0] /*marker:one*/one, /*marker:other*/other;
    logic [N-1:0][1:0] /*marker:two*/two;
    always_comb begin
        for (int fmt = 0; fmt < N; fmt++) begin
            one[fmt] = flags[fmt][0];
            two[fmt] = flags[fmt][1:0];
        end
        for (int k = 0; k < N; k++) begin
            other[k] = flags[k][2];
            one[k] = other[k];
        end
    end
endmodule
"#,
            "/split.sv",
        );
        for (marker, count) in [("one", 1), ("two", 1), ("other", 0)] {
            let trace = host.make_analysis().trace_file_assignments(
                position(file, &markers, marker),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 32, max_assignments: 32 },
            ).unwrap().unwrap();
            let supported = trace.assignments.iter()
                .filter(|a| a.inputs.iter().any(|input| input.loop_index.is_some()))
                .count();
            assert_eq!(supported, count, "{marker}");
        }
    }

    #[test]
    fn memory_filename_guard_requires_adjacent_sequential_statements() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top;
    string image;
    logic [31:0] /*marker:memory*/memory [0:63];
    initial begin
        if (!$value$plusargs("image=%s", image)) $fatal(1);
        $readmemh(image, memory, 32);
        if (!$value$plusargs("image=%s", image)) $fatal(1);
        image = "alternate";
        $readmemb(image, memory);
        fork
            if (!$value$plusargs("image=%s", image)) $fatal(1);
            $readmemh(image, memory);
        join
    end
endmodule
"#,
            "/trace.sv",
        );
        let trace = host.make_analysis()
            .trace_file_assignments(
                position(file, &markers, "memory"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 32, max_assignments: 32 },
            )
            .unwrap()
            .unwrap();
        let mut loads: Vec<_> = trace.assignments.iter()
            .filter(|relation| relation.kind == AssignmentKind::SubroutineCall)
            .collect();
        loads.sort_by_key(|relation| relation.location.range.start());
        assert_eq!(loads.len(), 3);
        assert!(loads[0].preceding_runtime_guard.is_some());
        assert!(loads[1..].iter().all(|load| load.preceding_runtime_guard.is_none()));
    }

    #[test]
    fn traces_runtime_plusargs_and_memory_file_writes() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top;
    int /*marker:mode*/mode;
    bit /*marker:selected*/selected;
    logic [7:0] /*marker:memory*/memory [0:7];
    initial begin
        if ($value$plusargs("MODE=%d", mode)) selected = $test$plusargs("ENABLE");
        $readmemh("stimulus.hex", memory);
    end
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let trace = |marker| {
            snapshot
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Drivers,
                    TraceBudget { max_depth: 8, max_signals: 32, max_assignments: 32 },
                )
                .unwrap()
                .unwrap()
        };
        for (marker, expected) in [("mode", 1), ("selected", 2), ("memory", 1)] {
            let trace = trace(marker);
            assert_eq!(trace.assignments.len(), 1, "{marker}");
            if marker == "mode" {
                assert!(trace.assignments[0].guards.is_empty());
            }
            assert_eq!(
                trace
                    .frontier
                    .iter()
                    .filter(|stop| matches!(stop.reason, TraceLimit::RuntimeInput(_)))
                    .count(),
                expected,
                "{marker}"
            );
        }
    }

    #[test]
    fn traces_task_call_arguments_and_reports_unresolved_subroutine_effects() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input logic /*marker:data*/data);
    logic /*marker:result*/result, /*marker:named*/named_result;
    logic /*marker:config*/config_bit, /*marker:expression*/expression_result;
    task automatic copy(input logic /*marker:formal*/source, output logic dest);
        dest = source ^ config_bit;
    endtask
    function automatic logic inner(input logic source);
        return source ^ config_bit;
    endfunction
    function automatic logic transform(input logic source);
        return inner(source);
    endfunction
    always_comb begin
        copy(data, result);
        copy(.dest(named_result), .source(data));
        expression_result = transform(data);
    end
endmodule
"#,
            "/trace.sv",
        );
        let analysis = host.make_analysis();
        let budget = TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 };
        let query = |marker, direction| {
            analysis
                .trace_file_assignments(position(file, &markers, marker), direction, budget)
                .unwrap()
                .unwrap()
        };
        for marker in ["result", "named", "expression"] {
            let trace = query(marker, TraceDirection::Drivers);
            let [assignment] = trace.assignments.as_slice() else { panic!("{marker}: {trace:?}") };
            let kind = if marker == "expression" {
                AssignmentKind::Blocking
            } else {
                AssignmentKind::SubroutineCall
            };
            assert_eq!(assignment.kind, kind);
            assert!(assignment.has_unresolved_operands);
            assert_eq!(trace.signals.iter().filter(|signal| signal.name == "data").count(), 1);
            assert!(trace.signals.iter().any(|signal| signal.name == "config_bit"));
            assert!(
                trace
                    .frontier
                    .iter()
                    .any(|stop| matches!(stop.reason, TraceLimit::SubroutineEffects(_)))
            );
        }
        let loads = query("data", TraceDirection::Loads);
        assert_eq!(
            loads
                .assignments
                .iter()
                .filter(|relation| relation.kind == AssignmentKind::SubroutineCall)
                .count(),
            2
        );
        let formal = query("formal", TraceDirection::Drivers);
        assert_eq!(formal.assignments.len(), 2);
        assert!(formal.assignments.iter().all(|assignment| {
            assignment.kind == AssignmentKind::TaskInput
                && assignment.targets == [formal.root]
                && assignment.value.is_some()
        }));
        let captured = query("config", TraceDirection::Loads);
        assert_eq!(
            captured
                .assignments
                .iter()
                .filter(|relation| relation.kind == AssignmentKind::SubroutineCall)
                .count(),
            2
        );
    }

    #[test]
    fn reports_procedural_overrides_with_their_data_and_source() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input logic normal, /*marker:stimulus*/stimulus);
    wire /*marker:net*/out;
    logic /*marker:variable*/temporary;
    assign out = normal;
    initial begin
        force out = stimulus;
        #5 release out;
        assign temporary = stimulus;
        #5 deassign temporary;
    end
endmodule
"#,
            "/trace.sv",
        );
        let analysis = host.make_analysis();
        let budget = TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 };
        let query = |marker, direction| {
            analysis
                .trace_file_assignments(position(file, &markers, marker), direction, budget)
                .unwrap()
                .unwrap()
        };
        let net = query("net", TraceDirection::Drivers);
        assert_eq!(
            net.assignments.iter().map(|item| item.kind).collect::<Vec<_>>(),
            [AssignmentKind::Continuous, AssignmentKind::Force, AssignmentKind::Release]
        );
        assert_eq!(
            net.frontier
                .iter()
                .filter(|stop| matches!(stop.reason, TraceLimit::ProceduralOverride(_)))
                .count(),
            2
        );
        assert!(net.signals.iter().any(|signal| signal.name == "stimulus"));
        let variable = query("variable", TraceDirection::Drivers);
        assert_eq!(
            variable.assignments.iter().map(|item| item.kind).collect::<Vec<_>>(),
            [AssignmentKind::ProceduralAssign, AssignmentKind::Deassign]
        );
        let loads = query("stimulus", TraceDirection::Loads);
        assert!(loads.assignments.iter().any(|item| item.kind == AssignmentKind::Force));
        assert!(loads.assignments.iter().any(|item| item.kind == AssignmentKind::ProceduralAssign));
    }

    #[test]
    fn traces_testbench_wait_and_delay_operands_without_assuming_execution_time() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb;
    time /*marker:delay*/latency = 5;
    bit /*marker:ready*/ready, stimulus, /*marker:out*/out;
    initial #(latency) wait (ready) out = stimulus;
endmodule
"#,
            "/trace.sv",
        );
        let analysis = host.make_analysis();
        let budget = TraceBudget { max_depth: 1, max_signals: 8, max_assignments: 8 };
        let upstream = analysis
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                budget,
            )
            .unwrap()
            .unwrap();
        let [assignment] = upstream.assignments.as_slice() else {
            panic!("expected one assignment")
        };
        assert!(assignment.has_unresolved_operands);
        assert!(assignment.guards.is_empty());
        for (name, kind) in [
            ("latency", AssignmentInputKind::Control),
            ("ready", AssignmentInputKind::Control),
            ("stimulus", AssignmentInputKind::Data),
        ] {
            let signal = upstream.signals.iter().find(|signal| signal.name == name).unwrap();
            assert!(
                assignment
                    .inputs
                    .iter()
                    .any(|input| input.signal == signal.def && input.kind == kind)
            );
        }
        for marker in ["delay", "ready"] {
            let downstream = analysis
                .trace_file_assignments(
                    position(file, &markers, marker),
                    TraceDirection::Loads,
                    budget,
                )
                .unwrap()
                .unwrap();
            assert!(downstream.assignments.contains(assignment));
        }
    }

    #[test]
    fn lowers_a_packed_write_index_and_indexes_its_read() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input logic clk, input logic [1:0] /*marker:index*/idx);
    logic [3:0] /*marker:out*/out;
    logic [3:0][1:0] /*marker:matrix*/matrix;
    logic [1:0] /*marker:mem*/mem[0:3];
    logic [7:0] /*marker:lanes*/lanes[0:3];
    wire [7:0] /*marker:word*/word_data = lanes[idx];
    typedef struct packed { logic [7:0] data; logic valid; } packet_t;
    packet_t /*marker:packet*/packet;
    wire [7:0] /*marker:field*/field_data = packet.data;
    always @(posedge clk) out[idx] <= 1'b1;
    always @(posedge clk) matrix[idx] <= 2'b11;
    always @(posedge clk) mem[idx] <= 2'b11;
    always @(posedge clk) lanes[idx][3:0] <= 4'hb;
    always @(posedge clk) lanes[idx][idx +: 2] <= 2'b10;
endmodule
"#,
            "/trace.sv",
        );
        let analysis = host.make_analysis();
        let budget = TraceBudget { max_depth: 1, max_signals: 8, max_assignments: 8 };
        let upstream = analysis
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                budget,
            )
            .unwrap()
            .unwrap();
        let downstream = analysis
            .trace_file_assignments(
                position(file, &markers, "index"),
                TraceDirection::Loads,
                budget,
            )
            .unwrap()
            .unwrap();
        let assignment = &upstream.assignments[0];
        assert_eq!(assignment.target_index, Some(AssignmentValue::Signal(downstream.root)));
        assert!(assignment.value.is_some());
        assert!(downstream.assignments.contains(assignment));
        let matrix = analysis
            .trace_file_assignments(
                position(file, &markers, "matrix"),
                TraceDirection::Drivers,
                budget,
            )
            .unwrap()
            .unwrap();
        assert_eq!(matrix.assignments.len(), 1);
        assert_eq!(
            matrix.assignments[0].target_index,
            Some(AssignmentValue::PackedIndexedSelect(
                matrix.root,
                vec![AssignmentValue::Signal(downstream.root)],
            )),
        );
        assert!(matrix.assignments[0].target_element_index.is_none());
        assert!(matrix.assignments[0].value.is_some());
        let memory = analysis
            .trace_file_assignments(
                position(file, &markers, "mem"),
                TraceDirection::Drivers,
                budget,
            )
            .unwrap()
            .unwrap();
        let assignment = &memory.assignments[0];
        assert!(assignment.target_index.is_none());
        assert_eq!(assignment.target_element_index, Some(AssignmentValue::Signal(downstream.root)));
        assert!(assignment.value.is_some());
        let lanes = analysis
            .trace_file_assignments(
                position(file, &markers, "lanes"),
                TraceDirection::Drivers,
                budget,
            )
            .unwrap()
            .unwrap();
        assert_eq!(lanes.assignments.len(), 2);
        for assignment in &lanes.assignments {
            assert_eq!(
                assignment.target_element_index,
                Some(AssignmentValue::Signal(downstream.root)),
            );
            assert!(assignment.value.is_some());
        }
        let lane = lanes.assignments.iter().find(|assignment| assignment.target_range.is_some()).unwrap();
        assert_eq!(lane.target_range, Some([3, 0]));
        assert!(lane.target_index.is_none());
        let indexed = lanes.assignments.iter().find(|assignment| assignment.target_index.is_some()).unwrap();
        assert_eq!(indexed.target_index, Some(AssignmentValue::Signal(downstream.root)));
        assert_eq!(
            indexed.target_indexed_part,
            Some(IndexedPartSelect { width: 2, ascending_indices: true }),
        );
        let word = analysis
            .trace_file_assignments(
                position(file, &markers, "word"),
                TraceDirection::Drivers,
                budget,
            )
            .unwrap()
            .unwrap();
        assert_eq!(
            word.assignments[0].word_read,
            Some((lanes.root, AssignmentValue::Signal(downstream.root))),
        );
        let packet = analysis.trace_file_assignments(
            position(file, &markers, "packet"), TraceDirection::Loads, budget,
        ).unwrap().unwrap();
        let field = analysis.trace_file_assignments(
            position(file, &markers, "field"), TraceDirection::Drivers, budget,
        ).unwrap().unwrap();
        assert_eq!(field.assignments[0].field_read, Some((packet.root, "data".into())));
    }

    #[test]
    fn retains_indexed_part_direction_and_width_in_assignment_traces() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input logic clk, input logic [2:0] index, input logic [1:0] data);
    logic [0:7] /*marker:ascending*/ascending;
    logic [7:0] /*marker:descending*/descending;
    always @(posedge clk) begin
        ascending[index +: 2] <= data;
        descending[index -: 2] <= ascending[index +: 2];
    end
endmodule
"#,
            "/trace.sv",
        );
        let analysis = host.make_analysis();
        for (name, ascending_indices) in [("ascending", true), ("descending", false)] {
            let trace = analysis.trace_file_assignments(
                position(file, &markers, name),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 16, max_assignments: 8 },
            ).unwrap().unwrap();
            let write = trace.assignments.iter().find(|write| write.targets == [trace.root]).unwrap();
            assert_eq!(write.target_indexed_part, Some(IndexedPartSelect { width: 2, ascending_indices }));
            assert!(matches!(write.target_index, Some(AssignmentValue::Signal(_))));
            if name == "descending" {
                assert!(matches!(&write.value, Some(AssignmentValue::IndexedPartSelect(_, _, IndexedPartSelect {
                    width: 2, ascending_indices: true,
                }))));
            }
        }
    }

    #[test]
    fn lowers_multidimensional_indexed_part_targets() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input logic clk, input logic row, input logic [1:0] col, input logic [1:0] data);
    logic [1:0][0:3] /*marker:matrix*/matrix;
    always @(posedge clk) matrix[row][col -: 2] <= data;
endmodule
"#,
            "/trace.sv",
        );
        let trace = host.make_analysis().trace_file_assignments(
            position(file, &markers, "matrix"),
            TraceDirection::Drivers,
            TraceBudget { max_depth: 1, max_signals: 16, max_assignments: 8 },
        ).unwrap().unwrap();
        let write = trace.assignments.iter().find(|write| write.targets == [trace.root]).unwrap();
        let signal = |name| trace.signals.iter().find(|signal| signal.name == name).unwrap().def;
        assert_eq!(write.target_index, Some(AssignmentValue::PackedPartSelect(
            trace.root,
            vec![AssignmentValue::Signal(signal("row"))],
            Some(vec![[1, 0], [0, 3]]),
            Box::new(AssignmentValue::Signal(signal("col"))),
            IndexedPartSelect { width: 2, ascending_indices: false },
        )));
        assert_eq!(write.value, Some(AssignmentValue::Signal(signal("data"))));
        assert!(!write.has_unresolved_operands);
    }

    #[test]
    fn lowers_signed_system_calls_in_packed_write_selectors() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input logic clk, input logic [2:0] index, input logic [1:0] data);
    logic [0:9] /*marker:ascending*/ascending;
    logic [9:0] /*marker:descending*/descending;
    always @(posedge clk) begin
        ascending[$signed(index[2:0]) -: 2] <= data;
        descending[$unsigned(index[2:0]) +: 2] <= data;
    end
endmodule
"#,
            "/trace.sv",
        );
        let analysis = host.make_analysis();
        for (name, signed) in [("ascending", true), ("descending", false)] {
            let trace = analysis
                .trace_file_assignments(
                    position(file, &markers, name),
                    TraceDirection::Drivers,
                    TraceBudget { max_depth: 1, max_signals: 16, max_assignments: 8 },
                )
                .unwrap()
                .unwrap();
            let write = trace.assignments.iter().find(|write| write.targets == [trace.root]).unwrap();
            let index = trace.signals.iter().find(|signal| signal.name == "index").unwrap().def;
            assert_eq!(
                write.target_index,
                Some(AssignmentValue::Cast(None, signed, false, Box::new(
                    AssignmentValue::Select(index, 2, 0),
                ))),
            );
            assert_eq!(
                write.target_indexed_part,
                Some(IndexedPartSelect { width: 2, ascending_indices: !signed }),
            );
            assert!(!write.has_unresolved_operands);
        }
    }

    #[test]
    fn lowers_four_state_values_and_maps_selected_signals() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input logic sel, input logic [3:0] grant, input logic signed [3:0] rhs);
    logic [3:0] /*marker:out*/out;
    always_comb
        if (grant[sel] === 1'bx && rhs < 0) out = sel ? {grant[2:1], 2'bxz} : (rhs ^ 4'b1000);
endmodule
"#,
            "/trace.sv",
        );
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 2, max_signals: 8, max_assignments: 8 },
            )
            .unwrap()
            .unwrap();
        let names = trace
            .signals
            .iter()
            .map(|signal| (signal.def, signal.name.as_str()))
            .collect::<FxHashMap<_, _>>();
        use AssignmentValue::{Binary, BitSelect, Concat, Conditional, Literal, Select, Signal};
        assert_eq!(
            trace.signals.iter().find(|signal| signal.name == "rhs").unwrap().signed,
            Some(true)
        );
        assert_eq!(
            trace.signals.iter().find(|signal| signal.name == "grant").unwrap().signed,
            Some(false)
        );
        let identify = |def| names.get(&def).copied();
        assert_eq!(
            trace.assignments[0].guards[0].expression.clone().unwrap().try_map(&identify),
            Some(GuardExpression::And(
                Box::new(GuardExpression::Value(Binary(
                    ValueBinary::CaseEqual,
                    Box::new(BitSelect("grant", Box::new(Signal("sel")))),
                    Box::new(Literal("x".into(), false)),
                ))),
                Box::new(GuardExpression::Value(Binary(
                    ValueBinary::Less,
                    Box::new(Signal("rhs")),
                    Box::new(AssignmentValue::UnsignedBit(false)),
                ))),
            )),
        );
        assert_eq!(
            trace.assignments[0].value.clone().unwrap().try_map(&identify),
            Some(Conditional(
                Box::new(Signal("sel")),
                Box::new(Concat(vec![Select("grant", 2, 1), Literal("xz".into(), false)])),
                Box::new(Binary(
                    ValueBinary::BitXor,
                    Box::new(Signal("rhs")),
                    Box::new(Literal("1000".into(), false)),
                )),
            )),
        );
    }

    #[test]
    fn retains_case_guards_for_wide_instruction_decoders() {
        let labels = (0..48).map(|value| format!("7'd{value}")).collect::<Vec<_>>();
        let source = format!(
            "module top(input logic [6:0] opcode, input logic a, b, output logic /*marker:out*/q);
             always_comb case (opcode)
                 {}: q = a;
                 {}: q = b;
                 default: q = 0;
             endcase
             endmodule",
            labels[..40].join(", "),
            labels[40..].join(", "),
        );
        let (host, file, _, markers) = setup_marked_with_path(&source, "/trace.sv");
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 2, max_signals: 16, max_assignments: 16 },
            )
            .unwrap()
            .unwrap();
        let second = trace.assignments.iter().find(|assignment| {
            assignment.inputs.iter().any(|input| {
                input.kind == AssignmentInputKind::Data
                    && trace.signals.iter().any(|signal| signal.def == input.signal && signal.name == "b")
            })
        }).expect("the second case arm");
        assert!(!second.has_unresolved_operands);
        let [first, second] = second.guards.as_slice() else {
            panic!("expected the priority check and active case arm");
        };
        for (guard, expected, selected) in [(first, [0, 40], false), (second, [40, 48], true)] {
            assert_eq!(guard.taken_when_true, selected);
            assert!(matches!(
                &guard.expression,
                Some(GuardExpression::Value(AssignmentValue::CaseMatch(_, labels, range, CaseMatchKind::Equal)))
                    if labels.len() == 48 && *range == expected
            ));
        }
    }

    #[test]
    fn indexes_declaration_drivers_and_case_dependencies() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input logic select, first, second, data);
    wire net = data;
    logic initial_value = 0;
    logic /*marker:target*/out;
    always_comb begin
        case (select)
            first: out = 0;
            second, 1'bx: out = net;
            default: out = initial_value;
        endcase
    end
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let trace = snapshot
            .trace_file_assignments(
                position(file, &markers, "target"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 4, max_signals: 16, max_assignments: 16 },
            )
            .unwrap()
            .unwrap();
        let names = trace
            .signals
            .iter()
            .map(|signal| (signal.def, signal.name.as_str()))
            .collect::<FxHashMap<_, _>>();
        assert_eq!(trace.assignments.len(), 5);
        let process = trace.assignments[0].process.expect("enclosing always process");
        assert!(trace.assignments[..3].iter().all(|relation| relation.process == Some(process)));
        assert!(trace.assignments[3..].iter().all(|relation| relation.process.is_none()));
        let controls = |relation: &AssignmentRelation| {
            relation
                .inputs
                .iter()
                .filter(|input| input.kind == AssignmentInputKind::Control)
                .map(|input| names[&input.signal])
                .collect::<Vec<_>>()
        };
        assert_eq!(controls(&trace.assignments[0]), ["select", "first"]);
        assert_eq!(controls(&trace.assignments[1]), ["select", "first", "second"]);
        assert_eq!(controls(&trace.assignments[2]), ["select", "first", "second"]);
        assert!(trace.assignments[..3].iter().all(|relation| !relation.has_unresolved_operands));
        for (relation, expected) in
            trace.assignments[..3].iter().zip([vec![true], vec![false, true], vec![false, false]])
        {
            assert_eq!(
                relation.guards.iter().map(|guard| guard.taken_when_true).collect::<Vec<_>>(),
                expected,
            );
        }
        assert!(matches!(
            trace.assignments[0].guards[0].expression,
            Some(GuardExpression::Value(AssignmentValue::CaseMatch(_, ref labels, [0, 1], CaseMatchKind::Equal)))
                if labels[1] == vec![AssignmentValue::TypeShape(1, false)]
        ));
        assert!(matches!(
            trace.assignments[1].guards[1].expression,
            Some(GuardExpression::Value(AssignmentValue::CaseMatch(_, _, [1, 3], CaseMatchKind::Equal)))
        ));
        assert_eq!(trace.assignments[3].kind, AssignmentKind::Continuous);
        assert_eq!(names[&trace.assignments[3].inputs[0].signal], "data");
        assert_eq!(trace.assignments[4].kind, AssignmentKind::Initialization);
    }

    #[test]
    fn indexes_direct_drivers_and_signal_loads() {
        let (host, file, text, markers) = setup_marked_with_path(
            r#"
module top(input logic clk, rst_n, en, source, other);
    logic next, output_q;
    logic [3:0] /*marker:slice*/sliced;
    assign next = source;
    assign sliced[2:1] = {source, other};
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) output_q <= 0;
        else if (en) /*marker:target*/output_q <= /*marker:dependency*/next;
        else output_q <= other;
    end
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let query =
            |name| snapshot.file_signal_relations(position(file, &markers, name)).unwrap().unwrap();
        let output = query("target");
        assert_eq!(output.drivers.len(), 3);
        assert!(output.loads.is_empty());
        let driver = &output.drivers[1];
        assert_eq!(output.drivers[0].value, Some(AssignmentValue::UnsignedBit(false)));
        assert_eq!(driver.location.file_id, file);
        assert_eq!(&text[driver.location.range], "output_q <= next");
        assert_eq!(driver.kind, AssignmentKind::Nonblocking);
        assert_eq!(driver.targets, vec![output.signal]);
        assert!(!driver.has_unresolved_operands);
        assert_eq!(
            driver
                .guards
                .iter()
                .map(|guard| (&text[guard.location.range], guard.taken_when_true))
                .collect::<Vec<_>>(),
            vec![("!rst_n", false), ("en", true)],
        );
        assert!(matches!(driver.guards[0].expression, Some(GuardExpression::Not(_))));
        assert!(matches!(driver.guards[1].expression, Some(GuardExpression::Signal(_))));
        assert_eq!(
            driver
                .inputs
                .iter()
                .map(|input| (input.kind, &text[input.location.range]))
                .collect::<Vec<_>>(),
            vec![
                (AssignmentInputKind::Data, "next"),
                (AssignmentInputKind::Control, "en"),
                (AssignmentInputKind::Control, "rst_n"),
                (AssignmentInputKind::Trigger(TriggerEdge::Rising), "clk"),
                (AssignmentInputKind::Trigger(TriggerEdge::Falling), "rst_n"),
            ],
        );
        let next = query("dependency");
        assert_eq!(driver.value, Some(AssignmentValue::Signal(next.signal)));
        assert_eq!(next.drivers.len(), 1);
        assert_eq!(next.drivers[0].kind, AssignmentKind::Continuous);
        assert_eq!(next.loads, vec![driver.clone()]);
        let sliced = query("slice");
        assert_eq!(sliced.drivers[0].target_range, Some([2, 1]));
        assert!(matches!(sliced.drivers[0].value, Some(AssignmentValue::Concat(_))));
    }

    #[test]
    fn lowers_case_wildcard_labels_without_losing_four_state_bits() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module tb(input logic [1:0] sel);
    logic /*marker:out*/out;
    always_comb begin
        casez (sel)
            2'b1?: out = 1;
            default: out = 0;
        endcase
    end
endmodule
"#,
            "/case.sv",
        );
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 8, max_assignments: 8 },
            )
            .unwrap()
            .unwrap();
        let guard = trace.assignments[0].guards[0].expression.clone().unwrap();
        assert!(matches!(
            guard,
            GuardExpression::Value(AssignmentValue::CaseMatch(_, labels, [0, 1], CaseMatchKind::WildcardZ))
                if labels[0] == vec![AssignmentValue::Literal("1z".into(), false)]
        ));
        assert!(!trace.assignments[1].guards[0].taken_when_true);
    }

    #[test]
    fn preserves_inside_ranges_and_case_item_priority() {
        let (host, file, text, markers) = setup_marked_with_path(
            r#"
module tb(input logic [3:0] sel, input logic a, b, c);
    logic /*marker:out*/out;
    always_comb case (sel) inside
        default: out = c;
        [4'd4:4'd6], 4'b10?1: out = a;
        8'b000010??: out = b;
    endcase
endmodule
"#,
            "/membership.sv",
        );
        let trace = host
            .make_analysis()
            .trace_file_assignments(
                position(file, &markers, "out"),
                TraceDirection::Drivers,
                TraceBudget { max_depth: 1, max_signals: 16, max_assignments: 8 },
            )
            .unwrap()
            .unwrap();
        assert_eq!(trace.assignments.len(), 3);
        for assignment in trace.assignments {
            assert!(!assignment.has_unresolved_operands);
            let taken = assignment
                .guards
                .iter()
                .map(|guard| {
                    let Some(GuardExpression::Value(AssignmentValue::CaseMatch(
                        _,
                        labels,
                        span,
                        CaseMatchKind::Inside,
                    ))) = &guard.expression
                    else {
                        panic!("expected an inside comparison");
                    };
                    assert_eq!(labels.iter().map(Vec::len).collect::<Vec<_>>(), [2, 1, 1]);
                    assert_eq!(labels[1], vec![AssignmentValue::Literal("10z1".into(), false)]);
                    (*span, guard.taken_when_true)
                })
                .collect::<Vec<_>>();
            match &text[assignment.location.range] {
                "out = a" => assert_eq!(taken, [([0, 2], true)]),
                "out = b" => assert_eq!(taken, [([0, 2], false), ([2, 3], true)]),
                "out = c" => assert_eq!(taken, [([0, 2], false), ([2, 3], false)]),
                other => panic!("unexpected assignment {other}"),
            }
        }
    }

    #[test]
    fn walks_both_directions_through_cycles_and_reports_budget_limits() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top(input logic a);
    wire b, c, d;
    assign /*marker:root*/b = a | c;
    assign c = b;
    assign d = c;
endmodule
"#,
            "/trace.sv",
        );
        let snapshot = host.make_analysis();
        let at = position(file, &markers, "root");
        let budget = TraceBudget { max_depth: 8, max_signals: 8, max_assignments: 8 };
        let trace = |direction, budget| {
            snapshot.trace_file_assignments(at, direction, budget).unwrap().unwrap()
        };

        let upstream = trace(TraceDirection::Drivers, budget);
        assert_eq!(upstream.assignments.len(), 2);
        assert!(upstream.frontier.is_empty());
        let downstream = trace(TraceDirection::Loads, budget);
        assert_eq!(downstream.assignments.len(), 3);
        assert!(downstream.frontier.is_empty());

        for (limits, expected) in [
            (TraceBudget { max_depth: 1, ..budget }, TraceLimit::Depth),
            (TraceBudget { max_signals: 2, ..budget }, TraceLimit::Signals),
            (TraceBudget { max_assignments: 1, ..budget }, TraceLimit::Assignments),
        ] {
            let result = trace(TraceDirection::Drivers, limits);
            assert_eq!(result.frontier.len(), 1);
            assert_eq!(result.frontier[0].reason, expected);
        }
    }
}
