//! The runs that are shown when a model has variables to `ignore`.
//!
//! The search takes states that differ only in ignored variables for one state,
//! and keeps the values that it met first. So a path through its graph can join
//! steps that never follow each other. Here all real runs that take the steps
//! of such a path are followed at once, and one of them is shown.
use crate::eval::{self, Env, EvalError, St};
use crate::exec::{successors, Outcome};
use crate::explore::{initial_states, State, Trace, TraceStep};
use crate::ir::*;
use crate::symmetry::found;
use crate::ty::Reach;
use crate::value::{size, Value};
use std::collections::HashSet;
use std::time::{Duration, Instant};

/// At most this many real states are followed for each step.
const WIDTH: usize = 1_000;
/// To see whether a run can repeat forever, it is followed for at most this
/// many rounds.
const ROUNDS: usize = 1_000;
/// Once steps have made this many values, only one more state is followed for
/// each step, and no more rounds.
const WORK: usize = 500_000;
/// A state takes as much memory as this many values, besides its variables.
const STATE: usize = 10;
/// The same happens after this time: choices that no step takes, for example,
/// take time but make no values.
const TIME: Duration = Duration::from_secs(1);
/// In a browser there is no clock. There, each state that is followed counts as
/// this many values more.
const UNTIMED: usize = 250;

/// A step of a real run.
struct Real {
    step: TraceStep,
    /// The position of the step before it, among those before.
    before: usize,
    /// The error that it makes in the rule.
    why: Option<String>,
}

/// A real run with the steps of `t`, a path through the graph of a model
/// without symmetry reduction. The last step does what was found for `rule`,
/// and a run that repeats can do so forever.
///
/// An error if there is none. It says why.
pub fn real_run(m: &Model, t: &Trace, rule: Option<&Instance>) -> Result<Trace, String> {
    // The search stops at some values, but the model does not.
    let mut free = m.clone();
    free.settings.reach = Reach::ALL;
    // Most often the first choice will do, which takes much less time.
    let start = now();
    let run = |width| {
        let work = Work {
            m,
            free: &free,
            t,
            width,
            left: WORK,
            start,
            cut: false,
        };
        work.run(rule)
    };
    run(1).or_else(|_| run(WIDTH))
}

/// The time, where there is a clock.
fn now() -> Option<Instant> {
    (!cfg!(target_family = "wasm")).then(Instant::now)
}

/// Following the real runs of a trace.
struct Work<'a> {
    m: &'a Model,
    /// The model without a bound for `int`.
    free: &'a Model,
    t: &'a Trace,
    /// At most this many real states are followed for each step.
    width: usize,
    /// What is left of [`WORK`].
    left: usize,
    start: Option<Instant>,
    /// Whether some real states were not followed.
    cut: bool,
}

impl Work<'_> {
    fn run(mut self, rule: Option<&Instance>) -> Result<Trace, String> {
        let Work { m, t, width, .. } = self;
        let steps = &t.steps;
        let first = steps.iter().take(1);
        let start = first.flat_map(|step| {
            let mut all = vec![step.state.clone()];
            if width == WIDTH {
                // The search found them, so there is no error.
                let more = initial_states(m).unwrap_or_default().into_iter();
                all.extend(more.map(State::from).filter(|s| same(m, s, &step.state)));
            }
            all.into_iter().map(|state| Real {
                step: TraceStep {
                    state,
                    ..step.clone()
                },
                before: 0,
                why: None,
            })
        });
        // The real states after each step, with the values of the graph first.
        let mut all: Vec<Vec<Real>> = vec![start.collect()];
        self.cut = all[0].get(width).is_some();
        all[0].truncate(width);
        for (i, step) in steps.iter().enumerate().skip(1) {
            let rule = rule.filter(|_| i + 1 == steps.len());
            let next = self.follow(&all[i - 1], step, rule);
            if next.is_empty() {
                let reason = self.reason(&all[i - 1], step);
                return Err(format!("step {i} is not possible with {reason}"));
            }
            all.push(next);
        }
        let mut shown = 0;
        if let Some(start) = t.loop_start {
            // The states where the loop starts again, over and over.
            let again = &steps[start + 1..];
            let mut seen: HashSet<State> = HashSet::new();
            seen.extend(all[start].iter().map(|r| r.step.state.clone()));
            'rounds: for _ in 0..ROUNDS {
                let ends = all.len() - 1;
                let back = |(layer, at): (usize, usize), by: usize| {
                    let up = (0..by).fold(at, |at, k| all[layer - k][at].before);
                    (layer - by, up)
                };
                // Whether the run to this state was in the same state at the start
                // of an earlier round, so that it can repeat what it did since.
                let repeats = |at: &usize| {
                    let state = &all[ends][*at].step.state;
                    let mut place = (ends, *at);
                    seen.contains(state)
                        && (start..ends).step_by(again.len()).any(|_| {
                            place = back(place, again.len());
                            all[place.0][place.1].step.state == *state
                        })
                };
                let found = (0..all[ends].len()).find(repeats);
                shown = found.unwrap_or(0);
                if found.is_some() {
                    break;
                }
                seen.extend(all[ends].iter().map(|r| r.step.state.clone()));
                for step in again {
                    if self.left == 0 {
                        break 'rounds;
                    }
                    let last = &all[all.len() - 1];
                    let next = self.follow(last, step, None);
                    if next.is_empty() {
                        let reason = self.reason(last, step);
                        return Err(format!("it cannot repeat forever with {reason}"));
                    }
                    all.push(next);
                }
            }
            for layer in all[steps.len()..].iter().rev() {
                shown = layer[shown].before;
            }
        }
        let mut run = vec![];
        let mut failure = t.failure.clone();
        for layer in all[..steps.len()].iter().rev() {
            let real = &layer[shown];
            failure = real.why.clone().or(failure);
            run.push(real.step.clone());
            shown = real.before;
        }
        run.reverse();
        Ok(Trace {
            steps: run,
            loop_start: t.loop_start,
            failure,
            waiting: vec![],
        })
    }

    /// The real steps from `from` that are the step `step` of the trace.
    fn follow(&mut self, from: &[Real], step: &TraceStep, rule: Option<&Instance>) -> Vec<Real> {
        let Work { m, free, t, .. } = *self;
        let mut seen: HashSet<State> = HashSet::new();
        let mut next = vec![];
        for (before, real) in from.iter().enumerate() {
            if self.left == 0 && before > 0 {
                self.cut = true;
                break;
            }
            self.left = match self.start {
                Some(start) if TIME.checked_sub(start.elapsed()).is_none() => 0,
                Some(_) => self.left,
                None => self.left.saturating_sub(UNTIMED),
            };
            let here = &real.step.state;
            let Some(unit) = step.unit else {
                // Nothing more happens.
                let state = here.clone();
                let step = TraceStep {
                    state,
                    ..step.clone()
                };
                next.push(Real {
                    step,
                    before,
                    why: None,
                });
                continue;
            };
            for o in successors(free, here, unit as usize) {
                let Outcome::Next {
                    mut state,
                    events,
                    progress,
                } = o
                else {
                    continue;
                };
                let made: usize = here
                    .iter()
                    .zip(&mut state)
                    .map(|(old, new)| {
                        if old == new {
                            // The same value again takes no more memory.
                            *new = old.clone();
                            1
                        } else {
                            size(new)
                        }
                    })
                    .sum();
                self.left = self.left.saturating_sub(STATE).saturating_sub(made);
                if events != step.events || !same(m, &state, &step.state) {
                    continue;
                }
                let Some(why) = found(m, t, rule, here, &state, &events, progress) else {
                    continue;
                };
                let state: State = state.into();
                if seen.insert(state.clone()) {
                    let step = TraceStep {
                        state,
                        ..step.clone()
                    };
                    next.push(Real { step, before, why });
                }
            }
        }
        next.sort_by_key(|r| r.step.state != step.state);
        self.cut |= next.get(self.width).is_some();
        next.truncate(self.width);
        next
    }

    /// Why none of the states `from` allows `step`.
    fn reason(&self, from: &[Real], step: &TraceStep) -> String {
        if self.cut {
            return "those of their values that were tried".into();
        }
        let units = step.unit.into_iter();
        let all = units.flat_map(|u| successors(self.free, &from[0].step.state, u as usize));
        let mut errors: Vec<String> = all
            .filter_map(|o| match o {
                Outcome::Error(e) => Some(e.message),
                _ => None,
            })
            .collect();
        errors.sort();
        errors.dedup();
        // One of several can be about another choice than that of the step.
        match &errors[..] {
            // A long one shows a value that nobody reads.
            [e] if e.get(300..).is_none() => format!("their values: {e}"),
            _ => "their values".into(),
        }
    }
}

/// Whether two states differ only in ignored variables.
pub(crate) fn same(m: &Model, a: &[Value], b: &[Value]) -> bool {
    let ignored = m.settings.ignored();
    let mut both = (0..).zip(a.iter().zip(b));
    both.all(|(i, (x, y))| x == y || ignored.contains(&i))
        && (a == b || key(m, a.into()) == key(m, b.into()))
}

/// The value that `ignore all but` keeps of a state, if the model has that
/// setting.
pub(crate) fn kept(m: &Model, state: St) -> Option<Result<Value, EvalError>> {
    let e = m.settings.all_but.as_ref()?;
    let env = Env {
        state,
        ..Env::new(m, state.base)
    };
    let value = eval::eval(&env, e, &mut Vec::new());
    Some(value.map_err(|err| EvalError {
        message: format!("{}, in `ignore all but`", err.message),
        ..err
    }))
}

/// What tells states apart that have the same values in all other places,
/// with `ignore all but`. A state outside of `explore only where` is never the
/// same as one inside, as nothing is explored from there.
pub(crate) fn key(m: &Model, state: St) -> Option<Value> {
    m.settings.view()?;
    // The step to a state without a value is an error, so nobody asks.
    let kept = kept(m, state)?.unwrap_or(Value::None);
    Some(match &m.settings.constraint {
        None => kept,
        Some(c) => {
            let inside = crate::explore::holds(m, c, 0, state.base, state, &[], false);
            Value::Tuple(vec![kept, Value::Bool(matches!(inside, Ok(true)))].into())
        }
    })
}

#[cfg(test)]
mod tests {
    use crate::value::Value;

    /// The value that `ignore all but` keeps decides.
    #[test]
    fn states_that_are_the_same() {
        let model = |setting: &str| {
            let src = format!("var x: 0..3 = 0\nvar y: 0..3 = 0\ncheck:\n    {setting}\n");
            crate::compile::compile(&src, &qedo_core::parse(&src).model)
                .expect("compiles")
                .remove(0)
        };
        let state = |x, y| [Value::Int(x), Value::Int(y)];
        let same = |setting: &str, to: &[Value]| super::same(&model(setting), &state(1, 1), to);
        for (to, by_part, by_name) in [
            (state(1, 1), true, true),
            (state(3, 1), true, false),
            (state(3, 2), true, false),
            (state(2, 1), false, false),
            (state(1, 2), true, true),
        ] {
            assert_eq!(same("ignore all but x mod 2", &to), by_part);
            assert_eq!(same("ignore y", &to), by_name);
        }
    }

    /// With a clock, the time limits the work and not a guess of it.
    #[test]
    fn work_is_timed() {
        assert!(super::now().is_some());
    }
}
