use ide::assignment_trace::{
    AssignmentInputKind, AssignmentKind, ProceduralLoopIndex, TraceBudget, TraceDirection, TraceLimit, TriggerEdge,
};

use crate::{
    global_state::snapshot::GlobalStateSnapshot,
    lsp_ext::{
        from_proto,
        lsp_error::LspError,
        to_proto,
        trace::{
            Assignment, ConstraintSourceToken, ConstraintTokensParams, Frontier, GenerateBranch, GenerateLabel, GenerateParameter, Guard,
            HierarchicalReferenceModule, HierarchicalTarget, Input,
            InterfaceArrayAccess, MacroExpansion, MacroExpansionsParams, Signal, TRACE_VERSION, TraceCompilation, TraceParams,
            TraceResult,
        },
    },
};

pub(crate) fn handle_macro_expansions(
    snap: GlobalStateSnapshot,
    params: MacroExpansionsParams,
) -> anyhow::Result<Vec<MacroExpansion>> {
    check_project_ready(&snap)?;
    let file = from_proto::file_range(&snap, &params.text_document.uri, params.range)?;
    let info = snap.line_info(file.file_id)?;
    Ok(snap
        .analysis
        .macro_expansions(file.file_id, file.range)?
        .into_iter()
        .map(|expansion| MacroExpansion {
            range: to_proto::range(&info, expansion.range),
            text: expansion.info,
        })
        .collect())
}

pub(crate) fn handle_inactive_branches(
    snap: GlobalStateSnapshot,
    params: MacroExpansionsParams,
) -> anyhow::Result<Option<Vec<lsp_types::Range>>> {
    check_project_ready(&snap)?;
    let file = from_proto::file_range(&snap, &params.text_document.uri, params.range)?;
    let info = snap.line_info(file.file_id)?;
    Ok(snap.analysis.agreed_inactive_ranges(file.file_id, file.range)?.map(|ranges| {
        ranges.into_iter().map(|range| to_proto::range(&info, range)).collect()
    }))
}

pub(crate) fn handle_constraint_tokens(
    snap: GlobalStateSnapshot,
    params: ConstraintTokensParams,
) -> anyhow::Result<Option<Vec<ConstraintSourceToken>>> {
    check_project_ready(&snap)?;
    let file = from_proto::file_range(&snap, &params.site.text_document.uri, params.site.range)?;
    let Some(tokens) = snap.analysis.constraint_tokens(file.file_id, file.range, &params.name)? else {
        return Ok(None);
    };
    tokens.into_iter().map(|token| {
        let info = snap.line_info(token.file_id)?;
        Ok(ConstraintSourceToken {
            text: token.text,
            source: lsp_types::Location {
                uri: snap.url(token.file_id)?,
                range: to_proto::range(&info, token.range),
            },
        })
    }).collect::<anyhow::Result<Vec<_>>>().map(Some)
}

pub(crate) fn handle_trace_drivers(
    snap: GlobalStateSnapshot,
    params: TraceParams,
) -> anyhow::Result<Option<TraceResult>> {
    trace(snap, params, TraceDirection::Drivers)
}

pub(crate) fn handle_trace_loads(
    snap: GlobalStateSnapshot,
    params: TraceParams,
) -> anyhow::Result<Option<TraceResult>> {
    trace(snap, params, TraceDirection::Loads)
}

fn check_project_ready(snap: &GlobalStateSnapshot) -> anyhow::Result<()> {
    if !snap.workspace_ready {
        return Err(LspError::new(
            lsp_server::ErrorCode::ContentModified as i32,
            "VIDE is still indexing the trace project".to_owned(),
        )
        .into());
    }
    Ok(())
}

fn trace(
    snap: GlobalStateSnapshot,
    params: TraceParams,
    direction: TraceDirection,
) -> anyhow::Result<Option<TraceResult>> {
    check_project_ready(&snap)?;
    let position = from_proto::file_position(&snap, params.position)?;
    let budget = TraceBudget {
        max_depth: params.options.max_depth.unwrap_or(32).min(256),
        max_signals: params.options.max_signals.unwrap_or(256).clamp(1, 4096),
        max_assignments: params.options.max_assignments.unwrap_or(512).min(4096),
    };
    let member = params
        .options
        .interface_member
        .as_deref()
        .map(|member| (member, params.options.interface_backing.as_deref()));
    let (root, signals, assignments, frontier, module_truncated) = if let Some(module) =
        &params.options.module
    {
        let Some((signals, assignments, truncated)) =
            snap.analysis.module_assignments(
                position.file_id, module, budget, params.options.hierarchical_only,
            )?
        else {
            return Ok(None);
        };
        (None, signals, assignments, Vec::new(), truncated)
    } else {
        let trace = if !params.options.generic_interfaces.is_empty() {
            let types = params
                .options
                .generic_interfaces
                .into_iter()
                .take(128)
                .map(|site| {
                    Ok::<_, anyhow::Error>((
                        from_proto::file_position(&snap, site.formal)?,
                        from_proto::file_position(&snap, site.interface)?,
                        site.modport,
                    ))
                })
                .collect::<anyhow::Result<Vec<_>>>()?;
            snap.analysis.trace_bound_assignments(position, direction, budget, member, &types)?
        } else if member.is_some() {
            snap.analysis.trace_bound_assignments(position, direction, budget, member, &[])?
        } else {
            snap.analysis.trace_file_assignments(position, direction, budget)?
        };
        let Some(trace) = trace else {
            return Ok(None);
        };
        (Some(trace.root), trace.signals, trace.assignments, trace.frontier, false)
    };
    let ids = signals
        .iter()
        .enumerate()
        .map(|(id, signal)| (signal.def, id))
        .collect::<rustc_hash::FxHashMap<_, _>>();
    let mut reference_modules = match root {
        Some(root) if params.options.include_hierarchical_modules =>
            snap.analysis.hierarchical_reference_modules(root, &signals, direction)?,
        _ => Default::default(),
    };
    let signals = signals
        .into_iter()
        .enumerate()
        .map(|(id, signal)| {
            let (modules, more_modules) = match reference_modules.remove(&signal.def) {
                Some(result) => {
                    let modules = result.modules.into_iter().map(|module| {
                        Ok(HierarchicalReferenceModule {
                            name: module.name,
                            declaration: to_proto::location(&snap, module.declaration)?,
                        })
                    }).collect::<anyhow::Result<_>>()?;
                    (Some(modules), result.truncated)
                }
                _ => (None, false),
            };
            let declaration = signal
                .declaration
                .map(|location| to_proto::location(&snap, location))
                .transpose()?;
            let packed_struct = signal
                .packed_struct
                .map(|location| to_proto::location(&snap, location))
                .transpose()?;
            Ok(Signal {
                id,
                name: signal.name,
                declaration,
                port_redeclarations: signal.port_redeclarations.into_iter()
                    .map(|location| to_proto::location(&snap, location))
                    .collect::<anyhow::Result<_>>()?,
                hierarchical_modules: modules,
                has_more_hierarchical_modules: more_modules.then_some(true),
                signed: signal.signed,
                packed_range: signal.packed_range,
                plain_resolved_net: signal.plain_resolved_net.then_some(true),
                packed_dimensions: signal.packed_dimensions,
                packed_dimension_count: signal.packed_dimension_count,
                packed_element_range: signal.packed_element_range,
                named_packed_array: signal.named_packed_array,
                packed_struct,
                lexical_scope: signal.lexical_scope,
                procedural_loop_variable: signal.procedural_loop_variable,
                enum_value: signal.enum_value,
                enum_value_unavailable: signal.enum_value_unavailable,
                package_parameter_value: signal.package_parameter_value,
                package_parameter_value_unavailable: signal.package_parameter_value_unavailable,
                instance_parameter: signal.instance_parameter,
            })
        })
        .collect::<anyhow::Result<Vec<_>>>()?;
    let assignments = assignments
        .into_iter()
        .map(|assignment| {
            let kind = match assignment.kind {
                AssignmentKind::Continuous => "continuous",
                AssignmentKind::Primitive => "primitive",
                AssignmentKind::Blocking => "blocking",
                AssignmentKind::Nonblocking => "nonblocking",
                AssignmentKind::Initialization => "initialization",
                AssignmentKind::Force => "force",
                AssignmentKind::Release => "release",
                AssignmentKind::ProceduralAssign => "proceduralAssign",
                AssignmentKind::Deassign => "deassign",
                AssignmentKind::SubroutineCall => "subroutineCall",
                AssignmentKind::TaskInput => "taskInput",
            };
            let inputs = assignment
                .inputs
                .into_iter()
                .map(|input| {
                    let (kind, edge) = match input.kind {
                        AssignmentInputKind::Data => ("data", None),
                        AssignmentInputKind::Control => ("control", None),
                        AssignmentInputKind::Trigger(edge) => (
                            "trigger",
                            Some(match edge {
                                TriggerEdge::Rising => "rising",
                                TriggerEdge::Falling => "falling",
                                TriggerEdge::Either => "either",
                                TriggerEdge::Change => "change",
                            }),
                        ),
                    };
                    Ok(Input {
                        loop_index: input.loop_index.and_then(|bounds| Some(match bounds {
                            ProceduralLoopIndex::Fixed { start, end_exclusive } =>
                                ProceduralLoopIndex::Fixed { start, end_exclusive },
                            ProceduralLoopIndex::Parameter { start, end_parameter } =>
                                ProceduralLoopIndex::Parameter { start, end_parameter: *ids.get(&end_parameter)? },
                        })),
                        signal: ids[&input.signal],
                        kind: kind.into(),
                        read_bits: input.read_bit.into_iter().collect(),
                        edge: edge.map(str::to_owned),
                        trigger_qualifier: input.trigger_qualifier.map(|expression| {
                            expression.try_map(&|def| ids.get(&def).copied())
                        }),
                        location: to_proto::location(&snap, input.location)?,
                        hierarchical: input.hierarchical,
                        hierarchical_path: input.hierarchical_path,
                        hierarchical_indices: input.hierarchical_indices.into_iter()
                            .filter_map(|(segment, expr)| Some((segment, expr.try_map(&|def| ids.get(&def).copied())?)))
                            .collect(),
                        interface_range: input
                            .interface_operand
                            .as_ref()
                            .and_then(|operand| operand.selection.fixed()),
                        interface_range_required: input
                            .interface_operand
                            .as_ref()
                            .and_then(|operand| operand.requires_range().then_some(true)),
                        interface_component: input
                            .interface_operand
                            .as_ref()
                            .and_then(|operand| operand.component),
                        interface_index: input
                            .interface_operand
                            .as_ref()
                            .and_then(|operand| operand.index_expression.clone())
                            .and_then(|index| index.try_map(&|def| ids.get(&def).copied())),
                        interface_path: input.interface_operand.map(|operand| operand.path),
                        source_offset: input
                            .hierarchical
                            .then(|| input.location.range.start().into()),
                        byte_column: input
                            .hierarchical
                            .then(|| {
                                snap.line_info(input.location.file_id)
                                    .ok()?
                                    .index
                                    .try_line_col(input.location.range.start())
                                    .map(|position| position.col)
                            })
                            .flatten(),
                    })
                })
                .collect::<anyhow::Result<Vec<_>>>()?;
            let has_target_index = assignment.target_index.is_some();
            let target_index = assignment
                .target_index
                .and_then(|index| index.try_map(&|def| ids.get(&def).copied()));
            let has_element_index = assignment.target_element_index.is_some();
            let has_target_field = assignment.target_field.is_some();
            let value = assignment
                .value
                .filter(|_| !has_target_index || target_index.is_some())
                .and_then(|value| value.try_map(&|def| ids.get(&def).copied()));
            Ok(Assignment {
                kind: kind.into(),
                primitive: assignment.primitive,
                location: to_proto::location(&snap, assignment.location)?,
                process: assignment
                    .process
                    .map(|range| to_proto::location(&snap, range))
                    .transpose()?,
                preceding_runtime_guard: assignment
                    .preceding_runtime_guard
                    .map(|range| to_proto::location(&snap, range))
                    .transpose()?,
                macro_operator: assignment.macro_operator.map(|operator| {
                    Ok::<_, anyhow::Error>(crate::lsp_ext::trace::MacroOperator {
                        name: operator.name,
                        source: to_proto::location(&snap, operator.source)?,
                        rewrite: operator.rewrite,
                        wrapper_definitions: operator.wrapper_definitions.into_iter()
                            .map(|location| to_proto::location(&snap, location))
                            .collect::<anyhow::Result<Vec<_>>>()?,
                    })
                }).transpose()?,
                targets: assignment.targets.into_iter().map(|target| ids[&target]).collect(),
                hierarchical_targets: assignment
                    .hierarchical_targets
                    .into_iter()
                    .map(|target| {
                        let location = target.location;
                        Ok(HierarchicalTarget {
                            signal: ids[&target.signal],
                            location: to_proto::location(&snap, location)?,
                            hierarchical_path: target.hierarchical_path,
                            hierarchical_indices: target.hierarchical_indices.into_iter()
                                .filter_map(|(segment, expr)| Some((segment, expr.try_map(&|def| ids.get(&def).copied())?)))
                                .collect(),
                            byte_column: snap
                                .line_info(location.file_id)
                                .ok()
                                .and_then(|info| info.index.try_line_col(location.range.start()))
                                .map(|position| position.col),
                            interface_range: target
                                .interface_operand
                                .as_ref()
                                .and_then(|operand| operand.selection.fixed()),
                            interface_range_required: target
                                .interface_operand
                                .as_ref()
                                .and_then(|operand| operand.requires_range().then_some(true)),
                            interface_component: target
                                .interface_operand
                                .as_ref()
                                .and_then(|operand| operand.component),
                            interface_index: target
                                .interface_operand
                                .as_ref()
                                .and_then(|operand| operand.index_expression.clone())
                                .and_then(|index| index.try_map(&|def| ids.get(&def).copied())),
                            interface_path: target.interface_operand.map(|operand| operand.path),
                        })
                    })
                    .collect::<anyhow::Result<_>>()?,
                inputs,
                guards: assignment
                    .guards
                    .into_iter()
                    .map(|guard| {
                        Ok(Guard {
                            location: to_proto::location(&snap, guard.location)?,
                            case_selector: guard.case_selector
                                .map(|selector| to_proto::location(&snap, selector))
                                .transpose()?,
                            taken_when_true: guard.taken_when_true,
                            expression: guard.expression.and_then(|expression| {
                                expression.try_map(&|def| ids.get(&def).copied())
                            }),
                        })
                    })
                    .collect::<anyhow::Result<Vec<_>>>()?,
                case_entries: assignment
                    .case_entries
                    .into_iter()
                    .map(|entry| Ok(crate::lsp_ext::trace::CaseEntry {
                        selector: to_proto::location(&snap, entry.selector)?,
                        body: to_proto::location(&snap, entry.body)?,
                        default_branch: entry.default_branch,
                        wrap_block: entry.wrap_block,
                        module_read: entry.module_read,
                        local_capture_scope: entry.local_capture_scope
                            .map(|scope| to_proto::location(&snap, scope)).transpose()?,
                        local_capture_if_predicates: entry.local_capture_if_predicates.into_iter()
                            .map(|predicate| to_proto::location(&snap, predicate))
                            .collect::<anyhow::Result<Vec<_>>>()?,
                    }))
                    .collect::<anyhow::Result<Vec<_>>>()?,
                wait_entries: assignment.wait_entries.into_iter()
                    .map(|entry| to_proto::location(&snap, entry))
                    .collect::<anyhow::Result<Vec<_>>>()?,
                standalone_wait_entries: assignment.standalone_wait_entries.into_iter()
                    .map(|entry| to_proto::location(&snap, entry))
                    .collect::<anyhow::Result<Vec<_>>>()?,
                wait_predicates: assignment
                    .wait_predicates
                    .into_iter()
                    .filter_map(|(location, predicate)| {
                        let expression = predicate.try_map(&|def| ids.get(&def).copied())?;
                        Some(to_proto::location(&snap, location).map(|location| {
                            crate::lsp_ext::trace::WaitPredicate { location, expression }
                        }))
                    })
                    .collect::<anyhow::Result<Vec<_>>>()?,
                generate_branches: assignment
                    .generate_branches
                    .into_iter()
                    .map(|branch| Ok(GenerateBranch {
                        loop_scope: branch.loop_scope,
                        loop_variable: branch.loop_variable,
                        loop_test: branch.loop_test,
                        lone_if_condition: branch.lone_if_condition,
                        selected_if_condition: branch.selected_if_condition,
                        condition_parameters: branch.condition_parameters.into_iter()
                            .map(|parameter| Ok(GenerateParameter {
                                name: parameter.name,
                                declaration: to_proto::location(&snap, parameter.declaration)?,
                                packed_dimensions: parameter.packed_dimensions,
                            }))
                            .collect::<anyhow::Result<_>>()?,
                        case_without_default: branch.case_without_default,
                        selected: branch.selected.and_then(|site| generate_label(&snap, site)),
                        alternatives: branch
                            .alternatives
                            .into_iter()
                            .filter_map(|site| generate_label(&snap, site))
                            .collect(),
                    }))
                    .collect::<anyhow::Result<_>>()?,
                has_unresolved_operands: assignment.has_unresolved_operands,
                trigger_resolved: assignment.trigger_resolved,
                latch_process: assignment.latch_process.then_some(true),
                implicit_sensitivity_process: assignment.implicit_sensitivity_process.then_some(true),
                delay_free_continuous: assignment.delay_free_continuous.then_some(true),
                continuous_drive_strength: assignment.continuous_drive_strength,
                continuous_delay_fs: assignment.continuous_delay_fs.map(|delays| delays.map(|delay| delay.to_string())),
                continuous_variable_delay: assignment.continuous_variable_delay
                    .and_then(|(signal, unit)| Some((ids.get(&signal).copied()?, unit.to_string()))),
                continuous_delay_expression: assignment.continuous_delay_expression
                    .and_then(|(value, unit)| Some((value.try_map(&|def| ids.get(&def).copied())?, unit.to_string()))),
                continuous_delay_tuple: assignment.continuous_delay_tuple.and_then(|(values, unit)| {
                    let values = values.into_iter().map(|value| {
                        value.try_map(&|def| ids.get(&def).copied())
                    }).collect::<Option<Vec<_>>>()?;
                    Some((values, unit.to_string()))
                }),
                delayed_nonblocking_value: assignment.delayed_nonblocking_value
                    .and_then(|(value, delay)| Some((value.try_map(&|def| ids.get(&def).copied())?, delay.to_string()))),
                linear_write_order: assignment.linear_write_order,
                initial_offset_fs: assignment.initial_offset_fs.map(|offset| offset.to_string()),
                initialization_at_start: assignment.initialization_at_start.then_some(true),
                unresolved_control_only: (assignment.unresolved_control_only && value.is_some())
                    .then_some(true),
                target_range: assignment.target_range,
                target_coordinates: assignment.target_coordinates,
                value: if has_element_index || (has_target_field && assignment.target_range.is_none()) {
                    None
                } else {
                    value.clone()
                },
                word_read: assignment.word_read.and_then(|(signal, index)| {
                    Some(crate::lsp_ext::trace::WordRead {
                        signal: *ids.get(&signal)?,
                        index: index.try_map(&|def| ids.get(&def).copied())?,
                    })
                }),
                field_read: assignment.field_read.and_then(|(signal, field)| {
                    Some(crate::lsp_ext::trace::FieldRead { signal: *ids.get(&signal)?, field })
                }),
                target_field: assignment.target_field.and_then(|(signal, field)| {
                    Some(crate::lsp_ext::trace::FieldRead { signal: *ids.get(&signal)?, field })
                }),
                field_value: if has_target_field { value.clone() } else { None },
                element_value: if has_element_index { value } else { None },
                target_indexed_part: assignment
                    .target_indexed_part
                    .filter(|_| target_index.is_some()),
                target_index,
                target_element_index: assignment
                    .target_element_index
                    .and_then(|index| index.try_map(&|def| ids.get(&def).copied())),
            })
        })
        .collect::<anyhow::Result<Vec<_>>>()?;

    let frontier = frontier
        .into_iter()
        .map(|frontier| {
            let array = match &frontier.reason {
                TraceLimit::HierarchicalLoad(_, array)
                | TraceLimit::HierarchicalWrite(_, array) => array.as_ref(),
                _ => None,
            };
            let (reason, site) = match frontier.reason {
                TraceLimit::Depth => ("depth", None),
                TraceLimit::Signals => ("signals", None),
                TraceLimit::Assignments => ("assignments", None),
                TraceLimit::HierarchicalLoad(site, _) => ("unresolvedHierarchicalLoad", Some(site)),
                TraceLimit::HierarchicalWrite(site, _) => {
                    ("unresolvedHierarchicalWrite", Some(site))
                }
                TraceLimit::ProceduralOverride(site) => ("proceduralOverride", Some(site)),
                TraceLimit::SubroutineEffects(site) => ("unresolvedSubroutineEffects", Some(site)),
                TraceLimit::RuntimeInput(site) => ("unresolvedRuntimeInput", Some(site)),
                TraceLimit::ProceduralLoop(site) => ("unresolvedProceduralLoop", Some(site)),
                TraceLimit::ProceduralTiming(site) => ("unresolvedProceduralTiming", Some(site)),
                TraceLimit::VirtualInterfaceBinding(site) => {
                    ("unresolvedVirtualInterfaceBinding", Some(site))
                }
                TraceLimit::UpdateEvaluation(site) => ("unresolvedUpdateEvaluation", Some(site)),
            };
            Ok(Frontier {
                signal: ids[&frontier.signal],
                reason: reason.into(),
                location: site.map(|site| to_proto::location(&snap, site)).transpose()?,
                byte_column: site.and_then(|site| {
                    snap.line_info(site.file_id)
                        .ok()?
                        .index
                        .try_line_col(site.range.start())
                        .map(|pos| pos.col)
                }),
                interface_array_access: array
                    .map(|array| {
                        Ok::<_, anyhow::Error>(InterfaceArrayAccess {
                            formal: to_proto::location(&snap, array.formal)?,
                            member_path: array.member_path.clone(),
                        })
                    })
                    .transpose()?,
            })
        })
        .collect::<anyhow::Result<_>>()?;
    let mut diagnostics = vec!["localAssignmentCoverage".into()];
    if assignments.iter().any(|assignment| assignment.has_unresolved_operands) {
        diagnostics.push("unresolvedOperands".into());
    }
    // A walk across ports can otherwise resend the same multi-megabyte source
    // inventory hundreds of times. A changed profile or snapshot forces a full reply.
    let compilation_key = params
        .options
        .include_compilation
        .unwrap_or(false)
        .then(|| snap.analysis.trace_compilation_key(position.file_id))
        .transpose()?;
    let compilation = if compilation_key.is_some() && compilation_key != params.options.known_compilation {
        let plan = snap.analysis.compilation_plan(position.file_id)?;
        let inputs = snap.analysis.trace_compilation_files(position.file_id, &plan)?;
        let urls = |files: &[vfs::FileId]| {
            files.iter().map(|&file| to_proto::url(&snap, file)).collect::<anyhow::Result<Vec<_>>>()
        };
        Some(TraceCompilation {
            roots: urls(plan.primary_roots())?,
            compilation_units: plan
                .compilation_units
                .as_ref()
                .map(|units| {
                    units.iter().map(|unit| urls(unit)).collect::<anyhow::Result<Vec<_>>>()
                })
                .transpose()?,
            compilation_unit_options: plan.compilation_unit_options.as_ref().map(|units| {
                units
                    .iter()
                    .map(|unit| crate::lsp_ext::trace::TraceUnitOptions {
                        include_dirs: unit.include_dir_strings(),
                        defines: unit.predefine_strings(),
                    })
                    .collect()
            }),
            library_files: urls(plan.library_roots())?,
            library_maps: urls(plan.library_maps())?,
            source_libraries: plan
                .source_libraries
                .iter()
                .map(|(file, name)| {
                    Ok(crate::lsp_ext::trace::TraceSourceLibrary {
                        path: to_proto::url(&snap, *file)?,
                        name: name.clone(),
                    })
                })
                .collect::<anyhow::Result<_>>()?,
            files: urls(&inputs.files)?,
            include_dirs: plan.include_dirs.iter().map(ToString::to_string).collect(),
            top_modules: plan.top_modules.clone(),
            parameter_overrides: plan.parameter_overrides.clone(),
            default_timescale: plan.default_timescale.clone(),
            defines: plan.predefines.clone(),
            complete: inputs.issues.is_empty(),
            input_issue_count: inputs.issues.len(),
            input_issues: inputs.issues.into_iter().take(32).collect(),
        })
    } else {
        None
    };
    if module_truncated {
        diagnostics.push("Module assignment limit reached".into());
    }
    Ok(Some(TraceResult {
        schema_version: TRACE_VERSION,
        revision: snap.analysis.snapshot_id().get().to_string(),
        scope: if root.is_some() { "file" } else { "module" }.into(),
        root: root.map_or(0, |root| ids[&root]),
        signals,
        assignments,
        frontier,
        diagnostics,
        compilation_key,
        compilation,
    }))
}

fn generate_label(
    snap: &GlobalStateSnapshot,
    site: ide::assignment_trace::GenerateLabel,
) -> Option<GenerateLabel> {
    let file = site.source.file_id;
    let lines = snap.line_info(file).ok()?.index;
    let position = lines.try_line_col(site.source.range.start())?;
    let block_end = site.block_end
        .and_then(|offset| lines.try_line_col(offset))
        .map(|end| [end.line, end.col]);
    Some(GenerateLabel {
        name: site.name,
        uri: to_proto::url(snap, file).ok()?,
        line: position.line,
        byte_column: position.col,
        block_end,
        unique_line: site.unique_line.then_some(true),
    })
}
