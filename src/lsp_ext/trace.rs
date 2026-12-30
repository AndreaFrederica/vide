use lsp_types::{Location, TextDocumentPositionParams, request::Request};
use serde::{Deserialize, Serialize};

pub(crate) const TRACE_VERSION: u32 = 1;

pub(crate) enum TraceDrivers {}
pub(crate) enum TraceLoads {}
pub(crate) enum MacroExpansions {}
pub(crate) enum InactiveBranches {}
pub(crate) enum ConstraintTokens {}

impl Request for ConstraintTokens {
    type Params = ConstraintTokensParams;
    type Result = Option<Vec<ConstraintSourceToken>>;

    const METHOD: &'static str = "vide/constraintTokens";
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct ConstraintTokensParams {
    #[serde(flatten)]
    pub site: MacroExpansionsParams,
    pub name: String,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct ConstraintSourceToken {
    pub text: String,
    pub source: Location,
}

impl Request for MacroExpansions {
    type Params = MacroExpansionsParams;
    type Result = Vec<MacroExpansion>;

    const METHOD: &'static str = "vide/macroExpansions";
}

impl Request for InactiveBranches {
    type Params = MacroExpansionsParams;
    type Result = Option<Vec<lsp_types::Range>>;

    const METHOD: &'static str = "vide/inactiveBranches";
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct MacroExpansionsParams {
    pub text_document: lsp_types::TextDocumentIdentifier,
    pub range: lsp_types::Range,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct MacroExpansion {
    pub range: lsp_types::Range,
    pub text: String,
}

impl Request for TraceDrivers {
    type Params = TraceParams;
    type Result = Option<TraceResult>;

    const METHOD: &'static str = "vide/traceDrivers";
}

impl Request for TraceLoads {
    type Params = TraceParams;
    type Result = Option<TraceResult>;

    const METHOD: &'static str = "vide/traceLoads";
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct TraceParams {
    #[serde(flatten)]
    pub position: TextDocumentPositionParams,
    #[serde(default)]
    pub options: TraceOptions,
}

#[derive(Debug, Default, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct TraceOptions {
    pub module: Option<String>,
    #[serde(default)]
    pub hierarchical_only: bool,
    #[serde(default)]
    pub include_hierarchical_modules: bool,
    pub max_depth: Option<usize>,
    pub max_signals: Option<usize>,
    pub max_assignments: Option<usize>,
    pub include_compilation: Option<bool>,
    pub known_compilation: Option<String>,
    pub interface_member: Option<String>,
    pub interface_backing: Option<String>,
    #[serde(default)]
    pub generic_interfaces: Vec<GenericInterfaceBinding>,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct GenericInterfaceBinding {
    pub formal: TextDocumentPositionParams,
    pub interface: TextDocumentPositionParams,
    #[serde(default)]
    pub modport: Option<String>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct TraceResult {
    pub schema_version: u32,
    pub revision: String,
    pub scope: String,
    pub root: usize,
    pub signals: Vec<Signal>,
    pub assignments: Vec<Assignment>,
    pub frontier: Vec<Frontier>,
    pub diagnostics: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub compilation_key: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub compilation: Option<TraceCompilation>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct TraceCompilation {
    pub roots: Vec<lsp_types::Url>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compilation_units: Option<Vec<Vec<lsp_types::Url>>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compilation_unit_options: Option<Vec<TraceUnitOptions>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub library_files: Vec<lsp_types::Url>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub library_maps: Vec<lsp_types::Url>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub source_libraries: Vec<TraceSourceLibrary>,
    pub files: Vec<lsp_types::Url>,
    pub include_dirs: Vec<String>,
    pub top_modules: Vec<String>,
    pub parameter_overrides: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub default_timescale: Option<String>,
    pub defines: Vec<String>,
    pub complete: bool,
    #[serde(default)]
    pub input_issue_count: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub input_issues: Vec<String>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct TraceUnitOptions {
    pub include_dirs: Vec<String>,
    pub defines: Vec<String>,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct TraceSourceLibrary {
    pub path: lsp_types::Url,
    pub name: String,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct Signal {
    pub id: usize,
    pub name: String,
    pub declaration: Option<Location>,
    #[serde(rename = "portRedeclarations", default, skip_serializing_if = "Vec::is_empty")]
    pub port_redeclarations: Vec<Location>,
    #[serde(rename = "hierarchicalModules", default, skip_serializing_if = "Option::is_none")]
    pub hierarchical_modules: Option<Vec<HierarchicalReferenceModule>>,
    #[serde(rename = "hasMoreHierarchicalModules", default, skip_serializing_if = "Option::is_none")]
    pub has_more_hierarchical_modules: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signed: Option<bool>,
    #[serde(rename = "plainResolvedNet", default, skip_serializing_if = "Option::is_none")]
    pub plain_resolved_net: Option<bool>,
    #[serde(rename = "packedRange", default, skip_serializing_if = "Option::is_none")]
    pub packed_range: Option<[i32; 2]>,
    #[serde(rename = "packedDimensions", default, skip_serializing_if = "Option::is_none")]
    pub packed_dimensions: Option<Vec<[i32; 2]>>,
    #[serde(rename = "packedDimensionCount", default, skip_serializing_if = "Option::is_none")]
    pub packed_dimension_count: Option<usize>,
    #[serde(rename = "packedElementRange", default, skip_serializing_if = "Option::is_none")]
    pub packed_element_range: Option<[i32; 2]>,
    #[serde(rename = "namedPackedArray", default, skip_serializing_if = "std::ops::Not::not")]
    pub named_packed_array: bool,
    #[serde(rename = "packedStruct", skip_serializing_if = "Option::is_none")]
    pub packed_struct: Option<Location>,
    #[serde(rename = "lexicalScope", default, skip_serializing_if = "Vec::is_empty")]
    pub lexical_scope: Vec<String>,
    #[serde(rename = "proceduralLoopVariable", default, skip_serializing_if = "std::ops::Not::not")]
    pub procedural_loop_variable: bool,
    #[serde(rename = "enumValue", default, skip_serializing_if = "Option::is_none")]
    pub enum_value: Option<ide::assignment_trace::TraceEnumValue>,
    #[serde(rename = "enumValueUnavailable", default, skip_serializing_if = "Option::is_none")]
    pub enum_value_unavailable: Option<bool>,
    #[serde(rename = "packageParameterValue", default, skip_serializing_if = "Option::is_none")]
    pub package_parameter_value: Option<ide::assignment_trace::TraceEnumValue>,
    #[serde(
        rename = "packageParameterValueUnavailable",
        default,
        skip_serializing_if = "Option::is_none"
    )]
    pub package_parameter_value_unavailable: Option<bool>,
    #[serde(rename = "instanceParameter", default, skip_serializing_if = "Option::is_none")]
    pub instance_parameter: Option<bool>,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct HierarchicalReferenceModule {
    pub name: String,
    pub declaration: Location,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Assignment {
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub primitive: Option<ide::assignment_trace::PrimitiveTerminal>,
    pub location: Location,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub process: Option<Location>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub preceding_runtime_guard: Option<Location>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub macro_operator: Option<MacroOperator>,
    pub targets: Vec<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hierarchical_targets: Vec<HierarchicalTarget>,
    pub inputs: Vec<Input>,
    pub guards: Vec<Guard>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub case_entries: Vec<CaseEntry>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub wait_entries: Vec<Location>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub standalone_wait_entries: Vec<Location>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub wait_predicates: Vec<WaitPredicate>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub generate_branches: Vec<GenerateBranch>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<ide::assignment_trace::AssignmentValue<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub word_read: Option<WordRead>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub field_read: Option<FieldRead>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_field: Option<FieldRead>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub field_value: Option<ide::assignment_trace::AssignmentValue<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_range: Option<[i32; 2]>,
    #[serde(rename = "targetCoordinates", default, skip_serializing_if = "Option::is_none")]
    pub target_coordinates: Option<Vec<i32>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_index: Option<ide::assignment_trace::AssignmentValue<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_element_index: Option<ide::assignment_trace::AssignmentValue<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub element_value: Option<ide::assignment_trace::AssignmentValue<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_indexed_part: Option<ide::assignment_trace::IndexedPartSelect>,
    pub has_unresolved_operands: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub trigger_resolved: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub latch_process: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub implicit_sensitivity_process: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub delay_free_continuous: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub continuous_drive_strength: Option<[u8; 2]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub continuous_delay_fs: Option<[String; 3]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub continuous_variable_delay: Option<(usize, String)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub continuous_delay_expression: Option<(ide::assignment_trace::AssignmentValue<usize>, String)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub continuous_delay_tuple: Option<(Vec<ide::assignment_trace::AssignmentValue<usize>>, String)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub delayed_nonblocking_value: Option<(ide::assignment_trace::AssignmentValue<usize>, String)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub linear_write_order: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub initial_offset_fs: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub initialization_at_start: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unresolved_control_only: Option<bool>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct MacroOperator {
    pub name: String,
    pub source: Location,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rewrite: Option<ide::assignment_trace::MacroRewrite>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub wrapper_definitions: Vec<Location>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct WordRead {
    pub signal: usize,
    pub index: ide::assignment_trace::AssignmentValue<usize>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct FieldRead {
    pub signal: usize,
    pub field: String,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct HierarchicalTarget {
    pub signal: usize,
    pub location: Location,
    pub byte_column: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hierarchical_path: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hierarchical_indices: Vec<(usize, ide::assignment_trace::AssignmentValue<usize>)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub interface_path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub interface_index: Option<ide::assignment_trace::AssignmentValue<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub interface_range: Option<[i32; 2]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub interface_range_required: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub interface_component: Option<[u32; 2]>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct GenerateLabel {
    pub name: String,
    pub uri: lsp_types::Url,
    pub line: u32,
    pub byte_column: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub block_end: Option<[u32; 2]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unique_line: Option<bool>,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct GenerateParameter {
    pub name: String,
    pub declaration: Location,
    #[serde(rename = "packedDimensions", default, skip_serializing_if = "Option::is_none")]
    pub packed_dimensions: Option<Vec<[i32; 2]>>,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct GenerateBranch {
    pub selected: Option<GenerateLabel>,
    pub alternatives: Vec<GenerateLabel>,
    #[serde(rename = "loopScope", default)]
    pub loop_scope: bool,
    #[serde(rename = "loopVariable", default, skip_serializing_if = "Option::is_none")]
    pub loop_variable: Option<String>,
    #[serde(rename = "loopTest", default, skip_serializing_if = "Option::is_none")]
    pub loop_test: Option<ide::assignment_trace::GenerateLoopTest>,
    #[serde(rename = "loneIfCondition", default, skip_serializing_if = "Option::is_none")]
    pub lone_if_condition: Option<ide::assignment_trace::AssignmentValue<usize>>,
    #[serde(rename = "selectedIfCondition", default, skip_serializing_if = "Option::is_none")]
    pub selected_if_condition: Option<ide::assignment_trace::AssignmentValue<usize>>,
    #[serde(rename = "conditionParameters", default, skip_serializing_if = "Vec::is_empty")]
    pub condition_parameters: Vec<GenerateParameter>,
    #[serde(rename = "caseWithoutDefault", default, skip_serializing_if = "Option::is_none")]
    pub case_without_default: Option<ide::assignment_trace::GenerateCaseMatch>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Guard {
    pub location: Location,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub case_selector: Option<Location>,
    pub taken_when_true: bool,
    pub expression: Option<ide::assignment_trace::GuardExpression<usize>>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct WaitPredicate {
    pub location: Location,
    pub expression: ide::assignment_trace::GuardExpression<usize>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct CaseEntry {
    pub selector: Location,
    pub body: Location,
    pub default_branch: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub wrap_block: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub module_read: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub local_capture_scope: Option<Location>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub local_capture_if_predicates: Vec<Location>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Input {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub loop_index: Option<ide::assignment_trace::ProceduralLoopIndex<usize>>,
    pub signal: usize,
    pub kind: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub read_bits: Vec<i32>,
    pub edge: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trigger_qualifier: Option<Option<ide::assignment_trace::GuardExpression<usize>>>,
    pub location: Location,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub hierarchical: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hierarchical_path: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hierarchical_indices: Vec<(usize, ide::assignment_trace::AssignmentValue<usize>)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub byte_column: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_offset: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub interface_path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub interface_index: Option<ide::assignment_trace::AssignmentValue<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub interface_range: Option<[i32; 2]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub interface_range_required: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub interface_component: Option<[u32; 2]>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Frontier {
    pub signal: usize,
    pub reason: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub location: Option<Location>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub byte_column: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub interface_array_access: Option<InterfaceArrayAccess>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct InterfaceArrayAccess {
    pub formal: Location,
    pub member_path: String,
}
