//! A sufficient condition for conservation. Work with resolved slots, before
//! visiting any states. Failure to prove a rule says nothing about its truth.
use crate::ir::*;
use crate::ty::Ty;
use crate::value::Value;
use qedo_core::ast::{AssignOp, BinaryOp};
use std::collections::BTreeSet;

pub(crate) fn proved(m: &Model, e: &E, property: usize) -> bool {
    let mut slots = BTreeSet::new();
    if bounds(m, e, &mut slots).is_none() {
        return false;
    }
    // Even after an unbounded integer proof, only elide evaluations if
    // every intermediate value is defined in the concrete checker.
    if m.conservation.contains_key(&property) {
        return true;
    }
    m.units.iter().all(|unit| match unit.kind {
        UnitKind::Program { prog, .. } => {
            change(&m.programs[prog as usize], &slots).is_some_and(|(constant, coefficients)| {
                constant == 0 && coefficients.iter().all(|&c| c == 0)
            })
        }
        _ => false,
    })
}

// Check every intermediate sum, even when the final total would fit. Each
// variable must occur just once, so all the coefficients in the sum are one.
fn bounds(m: &Model, e: &E, slots: &mut BTreeSet<Slot>) -> Option<(i64, i64)> {
    match &e.k {
        K::Global(slot) => {
            let var = &m.slots[*slot as usize];
            match var.ty {
                Ty::Range(lo, hi) if var.is_shared() && slots.insert(*slot) => Some((lo, hi)),
                _ => None,
            }
        }
        K::Binary(BinaryOp::Add, a, b) => {
            let (lo, hi) = bounds(m, a, slots)?;
            let (min, max) = bounds(m, b, slots)?;
            Some((lo.checked_add(min)?, hi.checked_add(max)?))
        }
        _ => None,
    }
}

// In a straight-line action the change is a constant plus a linear combination
// of immutable input parameters. Every coefficient must vanish independently.
// Guards can only remove steps. Failed assignments are still runtime errors.
fn change(p: &Program, slots: &BTreeSet<Slot>) -> Option<(i128, Vec<i64>)> {
    let mut constant = 0i128;
    let mut coefficients = vec![0i64; p.params];
    for ins in &p.code[p.params..] {
        match &ins.i {
            I::When(_) | I::End => {}
            I::Assign { target, op, value } => {
                let Root::Global(slot) = target.root else {
                    return None;
                };
                if !slots.contains(&slot) {
                    continue;
                }
                let sign = match op {
                    AssignOp::Add => 1,
                    AssignOp::Sub => -1,
                    AssignOp::Set => return None,
                };
                match value.k {
                    K::Lit(Value::Int(n)) => constant += i128::from(sign) * i128::from(n),
                    K::Local(i) => {
                        *coefficients.get_mut(i as usize)? += sign;
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
    Some((constant, coefficients))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{check, explore, render};

    const MOVE: &str = "var a: 0..5 = 5
var b: 0..5 = 0
action Move(k: 1..2):
    when a >= k
    a -= k
    b += k
done when a == 0
expect \"total\": conserved a + b
";

    fn proof(src: &str) -> bool {
        let report = check(src).unwrap().remove(0);
        render(&report).contains("Proved conservation")
    }

    #[test]
    fn signed_change_keeps_parameters_separate() {
        let src = MOVE
            .replace("k: 1..2", "k: 1..2, j: 1..2")
            .replace("b += k", "b += j\n    b += j\n    b -= 3");
        let m = check(&src).unwrap().remove(0).model;
        let p = &m.programs[0];
        assert_eq!(change(p, &BTreeSet::from([0, 1])), Some((-3, vec![-1, 2])));
        assert_eq!(change(p, &BTreeSet::from([0])), Some((0, vec![-1, 0])));
    }

    #[test]
    fn transfers() {
        assert!(proof(MOVE));
        assert!(proof(&MOVE.replace("= k", "= 1")));
        assert!(proof(
            &MOVE.replace("b += k", "b += k\n    b -= 1\n    b += 1")
        ));
        assert!(proof(&format!(
            "var c: 0..3 = 0\n{}",
            MOVE.replace("a + b", "c + a + b")
        )));
        let src = MOVE.replace("= 5", "= any").replace("0..5", "0..100");
        let mut m = check(&src).unwrap().remove(0).model;
        let run = |m: &Model| {
            explore::explore_with(m, explore::initial_states(m).unwrap(), &Default::default())
                .unwrap()
        };
        let (ex, early) = run(&m);
        assert!(!ex.graph.complete);
        assert!(early[0][0].is_some());
        // A monitor slot can change outside the program for the action.
        m.slots[0].name.push_str(" (monitor)");
        let (ex, early) = run(&m);
        assert!(ex.graph.complete);
        assert!(early[0][0].is_none());
    }

    #[test]
    fn fallback_preserves_traces() {
        for change in [
            "b += 1",
            "b = 0",
            "b += a",
            "b += 0",
            "if k == 1:\n        b += k",
        ] {
            let src = MOVE.replace("b += k", change);
            let r = check(&src).unwrap().remove(0);
            let s = render(&r);
            assert!(!s.contains("Proved conservation"), "{s}");
            assert!(s.contains("changes the value"), "{s}");
        }
        assert!(!proof(
            &MOVE
                .replace("k: 1..2", "k: 1..2, j: 1..2")
                .replace("b += k", "b += j")
        ));
        assert!(!proof(&MOVE.replace("a + b", "a + b + a")));
        assert!(!proof(&MOVE.replace("a + b", "a - b")));
        assert!(!proof(&MOVE.replace("a + b", "a")));
        assert!(!proof(
            &MOVE.replace("a -= k", "a -= 2").replace("b += k", "b += 3")
        ));
        assert!(!proof(
            &MOVE.replace("a -= k", "a -= 1").replace("b += k", "b += 2")
        ));
        assert!(!proof(&MOVE.replace("a -= k", "a -= 1")));
        assert!(!proof(
            &MOVE.replace("a -= k", "a = 0").replace("b += k", "b += 0")
        ));
    }

    #[test]
    fn proof_does_not_suppress_other_checks() {
        for (src, why) in [
            (MOVE.replace("done when a == 0", ""), "deadlock"),
            (MOVE.replace("when a >= k", "when true"), "error"),
            (format!("{MOVE}expect \"total\": always b == 0\n"), "fails"),
        ] {
            let r = check(&src).unwrap().remove(0);
            assert!(r.breaks() && render(&r).contains(why), "{}", render(&r));
            assert!(proof(&src));
        }
        let limited = check(&format!("{MOVE}check:\n    max depth 1\n"))
            .unwrap()
            .remove(0);
        assert!(limited.limits.depth);
        assert!(render(&limited).contains("Proved conservation"));
    }

    #[test]
    fn each_size_needs_its_own_proof() {
        let src = MOVE.replace("a -= k", "a -= 1").replace("b += k", "b += N");
        let reports = check(&format!("const N = 1\n{src}check:\n    N in 1..2\n")).unwrap();
        assert!(render(&reports[0]).contains("Proved conservation"));
        assert!(!render(&reports[1]).contains("Proved conservation"));
        assert!(render(&reports[1]).contains("changes the value"));
    }

    #[test]
    fn undefined_sum_is_not_proved() {
        let src = "var a: 9223372036854775806..9223372036854775807 = 9223372036854775807
var b: 0..1 = 1
action Stay:
    when true
expect \"total\": conserved a + b
";
        assert!(!proof(src));
    }
}
