use access::{PrimitivePin, primitive_pin};

use super::*;

/// One driven terminal of a built-in gate or switch. Output is the zero-based
/// position in the source connection list, even for a bidirectional device.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrimitiveTerminal {
    pub kind: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    pub output: usize,
    pub bidirectional: bool,
    pub delayed: bool,
    /// Literal turn-on and turn-off delays, rounded to the design precision.
    /// Decimal strings preserve the full time range across JSON clients.
    #[serde(rename = "switchDelayFs", skip_serializing_if = "Option::is_none")]
    pub switch_delay_fs: Option<[String; 2]>,
}

fn terminal_expression(connection: ast::PortConnection<'_>) -> Option<ast::Expression<'_>> {
    let ast::PortConnection::OrderedPortConnection(connection) = connection else { return None };
    let sequence = connection.expr().as_simple_property_expr()?.expr().as_simple_sequence_expr()?;
    sequence.repetition().is_none().then(|| sequence.expr())
}

fn selected_range(value: &AssignmentValue<DefId>) -> Option<(DefId, [i32; 2])> {
    match value {
        AssignmentValue::Select(signal, left, right)
        | AssignmentValue::ScopedSelect(signal, _, left, right) => Some((*signal, [*left, *right])),
        _ => None,
    }
}

fn scalar_terminal(types: &TypeSystem<'_>, value: &AssignmentValue<DefId>) -> Option<DefId> {
    match *value {
        AssignmentValue::Signal(signal) => {
            let [first, last] = types.literal_packed_range_of_def(signal)?;
            (first == last).then_some(signal)
        }
        AssignmentValue::Select(signal, first, last) if first == last => {
            let [a, b] = types.literal_packed_range_of_def(signal)?;
            (a.min(b)..=a.max(b)).contains(&first).then_some(signal)
        }
        _ => None,
    }
}

// Built-in logic gates interpret a high-impedance input as X, including
// buf. A one-bit reduction models that conversion using the regular RTL
// evaluator. Tri-state devices drive Z only when their control disables them.
fn logic_drive<'a>(
    types: &TypeSystem<'_>,
    kind: &str,
    inputs: impl Iterator<Item = &'a Option<AssignmentValue<DefId>>>,
) -> Option<AssignmentValue<DefId>> {
    use AssignmentValue::{Concat, Conditional, Literal, Unary};
    let reduction = match kind {
        "and" | "nand" => ValueUnary::ReduceAnd,
        "xor" | "xnor" => ValueUnary::ReduceXor,
        "or" | "nor" | "buf" | "not" | "bufif0" | "bufif1" | "notif0" | "notif1" => {
            ValueUnary::ReduceOr
        }
        _ => return None,
    };
    let mut pins = inputs
        .map(|input| {
            let value = input.as_ref()?;
            Some(match value {
                AssignmentValue::UnsignedBit(bit) | AssignmentValue::FillBit(bit) => {
                    Literal(u8::from(*bit).to_string(), false)
                }
                AssignmentValue::FillUnknown(bit) => Literal(bit.to_string(), false),
                Literal(bits, _) if bits.len() == 1 => value.clone(),
                _ => {
                    scalar_terminal(types, value)?;
                    value.clone()
                }
            })
        })
        .collect::<Option<Vec<_>>>()?;
    let enable = match kind {
        "bufif1" | "notif1" => Some(pins.pop()?),
        "bufif0" | "notif0" => Some(Unary(ValueUnary::BitNot, Box::new(pins.pop()?))),
        _ => None,
    };
    let data = if pins.len() == 1 { pins.pop()? } else { Concat(pins) };
    let mut drive = Unary(reduction, Box::new(data));
    if matches!(kind, "nand" | "nor" | "xnor" | "not" | "notif0" | "notif1") {
        drive = Unary(ValueUnary::BitNot, Box::new(drive));
    }
    if let Some(enable) = enable {
        drive =
            Conditional(Box::new(enable), Box::new(drive), Box::new(Literal("z".into(), false)));
    }
    Some(drive)
}

pub(super) fn index_primitive(
    db: &dyn WorkspaceSymbolIndexDb,
    bindings: &GenericInterfaceTypes,
    file_id: FileId,
    gate: ast::PrimitiveInstantiation<'_>,
    index: &mut FileAssignmentIndex,
) {
    let Some(token) = gate.type_() else { return };
    let kind = token.raw_text();
    let types = TypeSystem::new(db);
    let delay_fs = gate.delay().and_then(continuous_delay_fs);
    let switch_delay_fs = match kind.as_str() {
        "tranif0" | "tranif1" | "rtranif0" | "rtranif1" => {
            delay_fs.map(|[on, off, _]| [on.to_string(), off.to_string()])
        }
        _ => None,
    };
    for instance in gate.instances().children() {
        db.unwind_if_revision_cancelled();
        let count = instance.connections().children().count();
        let terminals = instance
            .connections()
            .children()
            .enumerate()
            .map(|(pin, connection)| {
                let role = primitive_pin(&kind, pin, count)?;
                let expression = terminal_expression(connection)?;
                let value = lower_value(db, bindings, file_id, expression);
                Some((role, expression, value))
            })
            .collect::<Option<Vec<_>>>();
        let Some(terminals) = terminals else { continue };
        let name = instance.decl().and_then(|decl| decl.name()).map(|name| name.raw_text());
        // A multi-output buf/not has only one data pin. Walk its outputs once.
        let inputs: Vec<_> = terminals
            .iter()
            .enumerate()
            .filter(|(_, (role, ..))| *role != PrimitivePin::Output)
            .collect();
        let array =
            instance.decl().is_some_and(|decl| decl.dimensions().children().next().is_some());
        let drive =
            if array || (gate.delay().is_some() && delay_fs.is_none()) || gate.strength().is_some()
            {
                None
            } else {
                logic_drive(&types, &kind, inputs.iter().map(|(_, (_, _, value))| value))
            };

        for (output, (pin, target, target_value)) in terminals.iter().enumerate() {
            if !matches!(pin, PrimitivePin::Output | PrimitivePin::Bidirectional) {
                continue;
            }
            // Use a separate source location per driven terminal. Resolution,
            // strength and switch timing still require simulator evidence.
            let Some(mut relation) = unresolved_effect_relation(
                db,
                bindings,
                file_id,
                target.syntax(),
                AssignmentKind::Primitive,
                *target,
                None,
            ) else {
                continue;
            };
            relation.primitive = Some(PrimitiveTerminal {
                kind: kind.clone(),
                name: name.clone(),
                output,
                bidirectional: *pin == PrimitivePin::Bidirectional,
                delayed: gate.delay().is_some(),
                switch_delay_fs: switch_delay_fs.clone(),
            });
            if let Some((signal, range)) = target_value.as_ref().and_then(selected_range)
                && relation.targets == [signal]
            {
                relation.target_range = Some(range);
            }
            for &(position, (role, input, value)) in &inputs {
                if position == output {
                    continue;
                }
                let kind = if *role == PrimitivePin::Control {
                    AssignmentInputKind::Control
                } else {
                    AssignmentInputKind::Data
                };
                let start = relation.inputs.len();
                collect_operands(db, bindings, file_id, input.syntax(), kind, false, &mut relation);
                if let Some((signal, [left, right])) = value.as_ref().and_then(selected_range)
                    && left == right
                    && let [read] = &mut relation.inputs[start..]
                    && read.signal == signal
                {
                    read.read_bit = Some(left);
                }
            }
            if let Some(delay) = gate.delay() {
                collect_operands(
                    db,
                    bindings,
                    file_id,
                    delay.syntax(),
                    AssignmentInputKind::Control,
                    false,
                    &mut relation,
                );
            }
            if let Some(value) = &drive
                && let Some(signal) =
                    target_value.as_ref().and_then(|value| scalar_terminal(&types, value))
                && relation.targets == [signal]
                && !relation.has_unresolved_operands
                && undelayed_continuous_target(db, signal, true)
            {
                relation.value = Some(value.clone());
                relation.continuous_delay_fs = delay_fs;
                relation.delay_free_continuous = gate.delay().is_none();
            } else {
                relation.has_unresolved_operands = true;
            }
            index.insert(relation);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_utils::{position, setup_marked_with_path};

    #[test]
    fn pass_devices_connect_both_ways_and_read_the_control() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"`timescale 1ns/100ps
module top;
    tri [1:3] /*marker:q*/q;
    wire [5:3] /*marker:d*/d;
    logic [1:0] /*marker:en*/en;
    tranif1 #(2.25, 3.25) route(q[1], d[3], en[0]);
endmodule
"#,
            "/pass.sv",
        );
        let snapshot = host.make_analysis();
        let query =
            |name| snapshot.file_signal_relations(position(file, &markers, name)).unwrap().unwrap();
        let q = query("q");
        let d = query("d");
        let en = query("en");
        assert_eq!(q.drivers.len(), 1);
        assert_eq!(d.drivers.len(), 1);
        assert!(en.drivers.is_empty());
        assert_eq!(en.loads.len(), 2);
        assert_eq!(q.loads, d.drivers);
        assert_eq!(d.loads, q.drivers);
        for (output, drives, target, input, source) in
            [(0, &q.drivers[0], 1, d.signal, 3), (1, &d.drivers[0], 3, q.signal, 1)]
        {
            let primitive = drives.primitive.as_ref().unwrap();
            assert_eq!(primitive.kind, "tranif1");
            assert_eq!(primitive.name.as_deref(), Some("route"));
            assert_eq!(primitive.output, output);
            assert!(primitive.bidirectional && primitive.delayed);
            assert_eq!(primitive.switch_delay_fs.as_ref().unwrap(), &["2300000", "3300000"]);
            assert_eq!(drives.target_range, Some([target, target]));
            assert_eq!(drives.inputs.len(), 2);
            assert_eq!(drives.inputs[0].signal, input);
            assert_eq!(drives.inputs[0].read_bit, Some(source));
            assert_eq!(drives.inputs[1].signal, en.signal);
            assert_eq!(drives.inputs[1].kind, AssignmentInputKind::Control);
            assert_eq!(drives.inputs[1].read_bit, Some(0));
            assert!(drives.has_unresolved_operands && !drives.delay_free_continuous);
        }
    }

    #[test]
    fn primitive_outputs_do_not_read_each_other() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
module top;
    wire /*marker:a*/a, /*marker:b*/b, /*marker:c*/c, /*marker:d*/d;
    logic /*marker:en*/en, /*marker:sel*/sel;
    buf (a, b, d);
    bufif0 gated(c, a, en);
    cmos pair(c, b, en, sel);
    nand n0(c, a, b, d), n1(c, b, d);
    pullup (d);
endmodule
"#,
            "/gates.sv",
        );
        let snapshot = host.make_analysis();
        let query =
            |name| snapshot.file_signal_relations(position(file, &markers, name)).unwrap().unwrap();
        let d = query("d");
        assert_eq!(d.drivers.len(), 1);
        assert!(d.drivers[0].inputs.is_empty());
        assert_eq!(d.loads.len(), 4);
        for output in [query("a"), query("b")] {
            assert_eq!(output.drivers.len(), 1);
            assert_eq!(output.drivers[0].inputs.len(), 1);
            assert_eq!(output.drivers[0].inputs[0].signal, d.signal);
        }
        let c = query("c");
        assert!(c.loads.is_empty());
        assert_eq!(c.drivers.len(), 4);
        assert_eq!(c.drivers[1].inputs[2].kind, AssignmentInputKind::Control);
        assert_eq!(query("en").loads.len(), 2);
        assert_eq!(query("sel").loads.len(), 1);
    }

    #[test]
    fn logic_values_require_scalar_pins_and_resolved_timing() {
        let (host, file, _, markers) = setup_marked_with_path(
            r#"
`timescale 1ns/100ps
module top;
    logic a, b;
    wire [1:3] /*marker:q*/q;
    wire [2:0] /*marker:r*/r;
    wire /*marker:y*/y;
    tri /*marker:timed*/timed;
    parameter DELAY = 2;
    and u0(q[1], a, b);
    bufif0 u1(q[2], b, a);
    xnor u2(q[3], a, b, 1'b1);
    buf bank[2:0](r, q);
    buf #(DELAY) variable_delay(y, a);
    buf #(2) delayed(timed, a);
    bufif1 #(1.25, 2.25, 3.25) tri_delay(timed, 1'b1, b);
    buf (weak1, weak0) weak_drive(y, b);
    and unknown_pin(y, a, missing_signal);
endmodule
"#,
            "/logic.sv",
        );
        let snapshot = host.make_analysis();
        let query =
            |name| snapshot.file_signal_relations(position(file, &markers, name)).unwrap().unwrap();
        let q = query("q");
        assert_eq!(q.drivers.len(), 3);
        assert!(
            q.drivers
                .iter()
                .all(|site| site.delay_free_continuous && !site.has_unresolved_operands)
        );
        assert!(matches!(
            q.drivers[0].value,
            Some(AssignmentValue::Unary(ValueUnary::ReduceAnd, _))
        ));
        assert!(matches!(q.drivers[1].value, Some(AssignmentValue::Conditional(..))));
        assert!(matches!(q.drivers[2].value, Some(AssignmentValue::Unary(ValueUnary::BitNot, _))));
        let timed = query("timed");
        assert_eq!(timed.drivers.len(), 2);
        assert_eq!(timed.drivers[0].continuous_delay_fs, Some([2_000_000; 3]));
        assert_eq!(timed.drivers[1].continuous_delay_fs, Some([1_300_000, 2_300_000, 3_300_000]));
        assert!(timed.drivers.iter().all(|site| site.value.is_some()
            && !site.delay_free_continuous
            && !site.has_unresolved_operands));
        let y = query("y");
        let r = query("r");
        assert_eq!(r.drivers.len(), 1);
        assert_eq!(y.drivers.len(), 3);
        for site in r.drivers.iter().chain(&y.drivers) {
            assert!(
                site.value.is_none() && !site.delay_free_continuous && site.has_unresolved_operands
            );
        }
    }
}
