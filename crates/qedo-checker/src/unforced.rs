//! What a run that repeats forever leaves out, though it could happen: the
//! fairness that a rule with `eventually` may be missing.

use crate::ir::*;
use crate::waiting::list;
use std::collections::BTreeMap;

/// So many names are written out.
const NAMES: usize = 3;

/// Why a step that happens does not keep a promise.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum How {
    /// It changes nothing.
    Unchanged,
    /// The line asks for some values or has a condition, and no step there fits
    /// that and changes something.
    NotAsAsked,
    /// The same line asks for it with several values. With some of them it
    /// happens and changes something.
    NotAll,
}

/// Why a run may leave a step out forever.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Why {
    Unfair,
    /// This actor `may pause`.
    Pauses(u32),
    /// It is not possible all the time. Only some steps can be `(strongly
    /// fair)`.
    NowAndThen {
        hint: bool,
    },
    /// Only a `fair` line is about it, and such a line does not count a step
    /// that changes nothing.
    Changes,
    /// It happens there, but changes nothing, and nothing else keeps this
    /// promise. `hint` is whether some change that would is possible there.
    Idle {
        promise: usize,
        hint: bool,
        how: How,
    },
    /// The `fair` lines name the action, but not for this copy.
    LeftOut,
    /// This promise is kept by another step.
    Kept(usize),
    /// No change that this promise is about is possible all the time. The
    /// action itself may be: `always`.
    Rarely {
        promise: usize,
        always: bool,
    },
    /// It is possible, but a change with the values and conditions of this
    /// promise is so only now and then, or `never`.
    NotAsAsked {
        promise: usize,
        never: bool,
        /// The same line has other promises about the step, of which this says
        /// nothing.
        others: bool,
    },
}

/// A part of a run that repeats forever.
pub(crate) struct Cycle<'a> {
    pub states: usize,
    /// The units that happen there.
    pub taken: &'a [u32],
    /// These and others to say nothing about.
    pub leave_out: &'a [u32],
    /// The units with a step there that changes something.
    pub moves: &'a [bool],
    /// Marks the units, and then the promises, that are kept there.
    pub paid: &'a [bool],
    /// Marks those that are possible in this state.
    pub possible: &'a dyn Fn(usize, &mut [bool]),
    /// Whether a unit is possible in this state as a promise asks.
    pub asked: &'a dyn Fn(usize, u32, usize) -> bool,
    /// Whether a unit keeps a promise there.
    pub pays: &'a dyn Fn(u32, usize) -> bool,
}

/// A line for every reason, with the actions, processes and handlers that are
/// possible in a cycle but do not happen there.
pub(crate) fn unforced(m: &Model, cycle: Cycle) -> Vec<String> {
    let Cycle {
        states,
        taken,
        leave_out,
        moves,
        paid,
        possible,
        asked,
        pays,
    } = cycle;
    let mut often = vec![0; paid.len()];
    let mut flags = vec![false; paid.len()];
    for i in 0..states {
        possible(i, &mut flags);
        for (times, &now) in often.iter_mut().zip(&flags) {
            *times += usize::from(now);
        }
    }
    for &u in leave_out {
        often[u as usize] = 0;
    }
    let mut all: BTreeMap<Why, Vec<&Unit>> = BTreeMap::new();
    for ((u, unit), &times) in m.units.iter().enumerate().zip(&often) {
        // A handler has no event of its own.
        let hint = match unit.kind {
            UnitKind::Process => true,
            UnitKind::Program { event, .. } => event.is_some(),
            _ => continue,
        };
        let pauses = unit.owner.filter(|&(a, _)| m.actors[a as usize].pauses);
        // It is only about some values, or has a condition.
        let part = |promise: &Promise| {
            let mut steps = promise.steps.iter().filter(|step| step.is(unit));
            steps.all(|step| step.only.is_some())
        };
        // Every one of them allows the run. One that is not kept tells more, and
        // one that never asks for this step here tells least.
        let about = m.promises.iter().enumerate();
        let about = about.filter(|(_, promise)| promise.is_about(unit));
        let never = |i: usize| !(0..states).any(|state| asked(state, u as u32, i));
        let promise = about.min_by_key(|&(i, promise)| {
            let due = m.units.len() + i;
            let little = part(promise) && never(i);
            (little, paid[due], often[due] == 0)
        });
        // Those of one line are named together.
        let line_of = |promise: &Promise| {
            let same = |other: &Promise| other.line == promise.line;
            m.promises.iter().position(same).expect("this one")
        };
        let some_paid = |promise: &Promise| {
            let mut all = m.promises.iter().enumerate();
            all.any(|(i, other)| other.line == promise.line && pays(u as u32, i))
        };
        let idle = promise.filter(|(i, _)| !paid[m.units.len() + i] && taken.contains(&(u as u32)));
        let why = match (unit.fairness, pauses) {
            _ if idle.is_some() => {
                let (i, promise) = idle.expect("there is one");
                Why::Idle {
                    promise: line_of(promise),
                    hint: often[m.units.len() + i] > 0,
                    how: match part(promise) {
                        false => How::Unchanged,
                        true if some_paid(promise) => How::NotAll,
                        true => How::NotAsAsked,
                    },
                }
            }
            _ if times == 0 => continue,
            _ if promise.is_some() && !moves[u] => Why::Changes,
            (Fairness::Unfair, None) if promise.is_some() => {
                let (i, promise) = promise.expect("there is one");
                let line = line_of(promise);
                let same = m.promises.iter().filter(|other| other.line == promise.line);
                let same = same.filter(|other| other.is_about(unit)).count();
                let asks_for_part = part(promise);
                let never = asks_for_part && never(i);
                match paid[m.units.len() + i] {
                    true if !never => Why::Kept(line),
                    _ if asks_for_part => Why::NotAsAsked {
                        promise: line,
                        never,
                        others: !never && same > 1,
                    },
                    _ => Why::Rarely {
                        promise: line,
                        always: times == states,
                    },
                }
            }
            (_, Some((actor, _))) => Why::Pauses(actor),
            (Fairness::Unfair, None) => match m.in_promises.iter().any(|step| step.is(unit)) {
                true => Why::LeftOut,
                false => Why::Unfair,
            },
            (Fairness::Weak, None) if times < states => Why::NowAndThen { hint },
            _ => continue,
        };
        all.entry(why).or_default().push(unit);
    }
    all.iter()
        .filter_map(|(why, who)| line(m, *why, who))
        .collect()
}

/// `Kitchen.on Order`, with its line if another handler has the same name.
pub(crate) fn name(m: &Model, unit: &Unit) -> String {
    let equal = m.units.iter().filter(|other| other.name == unit.name);
    let place = match unit.kind {
        UnitKind::Program { prog, .. } if equal.count() > 1 => {
            let prog = &m.programs[prog as usize];
            // The code of a module has the span of its `use`.
            let start = prog.spans.first().unwrap_or(&prog.code[0].span);
            m.sources.read(*start).and_then(|(_, place)| place)
        }
        _ => None,
    };
    match place {
        Some(place) => format!("{} ({place})", unit.name),
        None => unit.name.clone(),
    }
}

fn line(m: &Model, why: Why, who: &[&Unit]) -> Option<String> {
    let mut names = who
        .iter()
        .take(NAMES)
        .map(|unit| name(m, unit))
        .collect::<Vec<_>>();
    if who.len() > NAMES {
        names.push(format!("{} more", who.len() - NAMES));
    }
    let names = list(&names, "and")?;
    let (it, is) = match who.len() {
        1 => ("it", "it is"),
        _ => ("them", "they are"),
    };
    let why = match why {
        Why::Idle { promise, hint, how } => {
            let place = &m.promises[promise].place;
            let happen = if who.len() == 1 { "happens" } else { "happen" };
            let change = if who.len() == 1 {
                "it changes"
            } else {
                "they change"
            };
            let but = match how {
                How::Unchanged => format!("{change} nothing that counts for `fair` in {place}"),
                How::NotAsAsked => format!("not with a change that `fair` in {place} asks for"),
                How::NotAll => format!("not with every change that `fair` in {place} asks for"),
            };
            let hint = match hint {
                true => "; `strongly fair` would not allow this run",
                false => "",
            };
            return Some(format!(
                "{names} {happen} while this repeats, but {but}{hint}"
            ));
        }
        Why::Unfair => format!("{is} `(unfair)`, so nothing forces {it}"),
        Why::Pauses(actor) => {
            let actor = &m.actors[actor as usize].name;
            format!("{actor} `may pause`, so nothing forces {it}")
        }
        Why::Changes => {
            let does = if who.len() == 1 {
                "it changes"
            } else {
                "they change"
            };
            format!("{does} nothing there that counts for `fair`")
        }
        Why::LeftOut => {
            format!("no `fair` line promises anything about {it}, so nothing forces {it}")
        }
        Why::Kept(promise) => {
            let place = &m.promises[promise].place;
            format!("`fair` in {place} asks for only one of its steps, and another one happens")
        }
        Why::Rarely { promise, always } => {
            let place = &m.promises[promise].place;
            let changes = match (always, who.len()) {
                (false, _) => "",
                (true, 1) => "it changes something ",
                (true, _) => "they change something ",
            };
            let it = if always { "that" } else { it };
            format!(
                "{changes}only now and then, so `fair` in {place} does not force {it}; \
                 `strongly fair` would not allow this run"
            )
        }
        Why::NotAsAsked {
            promise,
            never,
            others,
        } => {
            let place = &m.promises[promise].place;
            let (changes, that) = match others {
                true => ("some changes", "them"),
                false => ("a change", it),
            };
            match never {
                true => format!("never with a change that `fair` in {place} asks for"),
                false => format!(
                    "only now and then with {changes} that `fair` in {place} asks for, so that \
                     does not force {that}; `strongly fair` would not allow this run"
                ),
            }
        }
        Why::NowAndThen { hint } => {
            let hint = match hint {
                true => format!("; `(strongly fair)` would force {it}"),
                false => String::new(),
            };
            format!("only now and then, so nothing forces {it}{hint}")
        }
    };
    Some(format!(
        "{names} could happen while this repeats, but {why}"
    ))
}
