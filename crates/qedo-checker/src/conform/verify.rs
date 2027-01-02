//! Trace checking: is a logged run a run of the model? (§8.5 of the spec.)
//!
//! The checker keeps every model state that agrees with the events read so
//! far, so steps the model leaves open, variables the log leaves out, and
//! message loss or clock ticks between events need no special handling.

use super::events::{self, Event, Kind, Runs};
use super::jsonv::Json;
use super::values::{decode, Unread};
use crate::exec::{successors, Outcome};
use crate::explore::{self, State, Trace, TraceStep};
use crate::fxhash::FxHashSet;
use crate::ir::*;
use crate::report::describe_step;
use crate::ty::Reach;
use crate::value::{show, Names, Value};
use std::collections::BTreeMap;
use std::ops::Range;

/// How `verify` treats steps the log does not mention.
#[derive(Clone, Debug)]
pub struct Options {
    /// Up to this many unlogged steps of any kind may happen between events.
    pub gap: usize,
    /// Give up when more model states than this agree with the log.
    pub max_states: usize,
    /// A run must show that no event is missing: see [`events::incomplete`].
    pub complete: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            gap: 0,
            max_states: 100_000,
            complete: false,
        }
    }
}

/// The verdict on one run.
#[derive(Clone, Debug, PartialEq)]
pub enum Conformance {
    Conforms,
    /// The first event no model step explains.
    Deviates(Deviation),
    /// Every step fits the model, but the run breaks one of its invariants:
    /// the code really did something the design forbids.
    Breaks(Deviation),
    /// Every event fits the model, but some may be missing.
    Incomplete(String),
    /// An event has a value that can mean two things.
    Unclear(Deviation),
    /// Could not be decided (too many matching states).
    Unknown(String),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Deviation {
    pub file: usize,
    pub line: usize,
    /// The event as a short phrase, e.g. `Transfer[2] send`.
    pub event: String,
    pub reason: String,
}

/// The result for one run of a log.
#[derive(Clone, Debug)]
pub struct RunResult {
    pub run: Option<String>,
    /// Events checked (up to and including a deviation).
    pub events: usize,
    pub outcome: Conformance,
    /// One way the model explains the run, up to where it stopped fitting.
    pub trace: Trace,
    /// Steps that changed shared variables of the model, but were logged
    /// without any of these.
    pub blind: Vec<String>,
}

/// Checks each run of a log. Fails only if the model has no initial state.
pub fn verify(m: &Model, runs: Runs, opts: &Options) -> Result<Vec<RunResult>, String> {
    // How a search tells states apart and where it stops says nothing about a
    // run.
    let mut free = m.clone();
    free.settings.all_but = None;
    free.settings.constraint.clear();
    free.settings.step_limits.clear();
    let init = explore::initial_states(&free).map_err(|e| e.0.message.clone())?;
    // The log says how far a run goes, not the limits of a search. Steps that
    // nobody logs change no value that has such a limit.
    free.settings.reach = Reach::ALL;
    Ok(runs
        .into_iter()
        .map(|(run, events)| Checker::new(&free, opts).run(run, &init, &events))
        .collect())
}

struct Node {
    state: State,
    parent: Option<usize>,
    unit: Option<u32>,
    events: Vec<crate::ir::Event>,
}

/// What an event names, resolved against the model.
struct Target {
    /// Units that may take the step; for a process, the label to match.
    units: Vec<u32>,
    label: Option<u32>,
    observed: Vec<(usize, Value, Json)>,
    /// The first value that can mean two things. It is not in `observed`.
    unclear: Option<String>,
    what: String,
}

type Seen = FxHashSet<State>;

/// An error if too many states fit the log.
type Fits = Result<(), Conformance>;

struct Checker<'a> {
    m: &'a Model,
    opts: &'a Options,
    nodes: Vec<Node>,
    blind: Vec<String>,
}

/// Units that code never logs: message loss and duplication, ignored
/// messages, clock ticks, crashes and restarts.
fn silent(u: &Unit) -> bool {
    !matches!(u.kind, UnitKind::Program { .. } | UnitKind::Process)
}

/// A unit's name without its copy, e.g. `send` for `Transfer[1].send`.
pub(crate) fn short_name(m: &Model, u: &Unit) -> String {
    match u.owner {
        Some((a, c)) => {
            let prefix = format!("{}.", m.actor_copy(a, c));
            u.name.strip_prefix(&prefix).unwrap_or(&u.name).to_string()
        }
        None => u.name.clone(),
    }
}

/// The joint edge belongs to its sender. Only an unpaired log in a
/// synchronous model can name a receiver instead of that sender.
fn candidates<'a>(m: &Model, event: &Event, named: &'a [u32]) -> std::borrow::Cow<'a, [u32]> {
    if event.receiver.is_none() && m.channels.iter().any(|c| c.sync) {
        (0..m.units.len() as u32).collect()
    } else {
        named.into()
    }
}

impl<'a> Checker<'a> {
    fn new(m: &'a Model, opts: &'a Options) -> Self {
        Checker {
            m,
            opts,
            nodes: Vec::new(),
            blind: Vec::new(),
        }
    }

    fn run(mut self, run: Option<String>, init: &[Vec<Value>], events: &[Event]) -> RunResult {
        let mut layer: Vec<usize> = init
            .iter()
            .map(|s| self.push(s.as_slice().into(), None, None, vec![]))
            .collect();
        let mut checked = 0;
        let mut outcome = Conformance::Conforms;
        for (i, e) in events.iter().enumerate() {
            checked = i + 1;
            let unclear;
            match self.event(&layer, e, i.checked_sub(1).map(|p| &events[p])) {
                Ok(next) => (layer, unclear) = next,
                Err(o) => {
                    outcome = o;
                    break;
                }
            }
            if outcome == Conformance::Conforms {
                if let Some(name) = self.broken_invariant(&layer) {
                    outcome = Conformance::Breaks(Deviation {
                        file: e.file,
                        line: e.line,
                        event: describe_event(e),
                        reason: format!("it breaks \"{name}\""),
                    });
                }
            }
            if let Some(reason) = unclear {
                if outcome == Conformance::Conforms {
                    outcome = Conformance::Unclear(Deviation {
                        file: e.file,
                        line: e.line,
                        event: describe_event(e),
                        reason,
                    });
                }
                break;
            }
        }
        if self.opts.complete && outcome == Conformance::Conforms {
            if let Some(why) = events::incomplete(events) {
                outcome = Conformance::Incomplete(why);
            }
        }
        let trace = self.trace(layer[0], &outcome);
        RunResult {
            run,
            events: checked,
            outcome,
            trace,
            blind: self.blind,
        }
    }

    /// Whether the step to a state changed shared variables of the model, and
    /// none of them was logged. Threads can overwrite each other's work there.
    fn hides_change(&self, node: usize, observed: &[(usize, Value, Json)]) -> bool {
        let node = &self.nodes[node];
        let Some(parent) = node.parent else {
            return false;
        };
        let before = &self.nodes[parent].state;
        let mut changed = (0..self.m.slots.len())
            .filter(|&i| self.m.slots[i].is_shared() && before[i] != node.state[i])
            .peekable();
        changed.peek().is_some() && changed.all(|i| observed.iter().all(|(slot, ..)| *slot != i))
    }

    fn push(
        &mut self,
        state: State,
        parent: Option<usize>,
        unit: Option<u32>,
        events: Vec<crate::ir::Event>,
    ) -> usize {
        self.nodes.push(Node {
            state,
            parent,
            unit,
            events,
        });
        self.nodes.len() - 1
    }

    fn trace(&self, last: usize, outcome: &Conformance) -> Trace {
        let mut steps = Vec::new();
        let mut cur = Some(last);
        while let Some(n) = cur {
            let node = &self.nodes[n];
            steps.push(TraceStep {
                unit: node.unit,
                events: node.events.clone(),
                state: node.state.clone(),
                at: None,
            });
            cur = node.parent;
        }
        steps.reverse();
        let failure = match outcome {
            Conformance::Conforms => None,
            Conformance::Deviates(d) => {
                Some(format!("then the log has {}, but {}", d.event, d.reason))
            }
            Conformance::Breaks(d) => Some(format!(
                "the run follows the model, but at {} {}",
                d.event, d.reason
            )),
            Conformance::Unclear(d) => Some(d.reason.clone()),
            Conformance::Incomplete(why) | Conformance::Unknown(why) => Some(why.clone()),
        };
        Trace {
            steps,
            loop_start: None,
            failure,
            wait_cycle: vec![],
            waiting: vec![],
        }
    }

    /// Checks one event; returns the states that agree with it, and what is
    /// unclear about it. That counts only if nothing is wrong for sure.
    fn event(
        &mut self,
        layer: &[usize],
        e: &Event,
        before: Option<&Event>,
    ) -> Result<(Vec<usize>, Option<String>), Conformance> {
        let deviate = |what: &str, reason: String| {
            Conformance::Deviates(Deviation {
                file: e.file,
                line: e.line,
                event: what.to_string(),
                reason,
            })
        };
        let t = self.target(e).map_err(|r| deviate(&describe_event(e), r))?;
        if before.is_some_and(|b| b.kind == Kind::End) {
            return Err(deviate(
                &t.what,
                "the run was over: the event before is an `end`".into(),
            ));
        }
        if e.kind == Kind::Init {
            if before.is_some() {
                return Err(deviate(
                    &t.what,
                    "an initial state can only come first in a run".into(),
                ));
            }
            let kept: Vec<usize> = layer
                .iter()
                .copied()
                .filter(|n| agrees(&self.nodes[*n].state, &t.observed))
                .collect();
            if kept.is_empty() {
                let diff = self.differences(layer, &t.observed);
                return Err(deviate(
                    &t.what,
                    format!("no initial state of the model fits: {diff}"),
                ));
            }
            return Ok((kept, t.unclear));
        }
        let layer = self.unlogged(layer)?;
        if e.kind == Kind::End {
            let kept: Vec<usize> = layer
                .iter()
                .copied()
                .filter(|n| agrees(&self.nodes[*n].state, &t.observed))
                .collect();
            if kept.is_empty() {
                let diff = self.differences(&layer, &t.observed);
                return Err(deviate(
                    &t.what,
                    format!("no logged step explains the last state: {diff}"),
                ));
            }
            return Ok((kept, t.unclear));
        }
        // Every way the named step can happen from a matching state.
        let mut next = Vec::new();
        let mut error = None;
        let senders = candidates(self.m, e, &t.units);
        for &n in &layer {
            let state = self.nodes[n].state.clone();
            for &u in senders.iter() {
                for o in successors(self.m, &state, u as usize) {
                    match o {
                        Outcome::Next {
                            state: s, events, ..
                        } => {
                            let label = |ev: &crate::ir::Event| match ev {
                                crate::ir::Event::Step { name, .. } => Some(*name),
                                _ => None,
                            };
                            let sender = t.units.contains(&u)
                                && t.label
                                    .is_none_or(|l| events.iter().find_map(label) == Some(l));
                            let fits = match &e.receiver {
                                Some(expected) => {
                                    sender
                                        && super::joint::receiver(self.m, &events).is_some_and(
                                            |actual| super::joint::same(&actual, expected),
                                        )
                                }
                                None if sender => true,
                                None => {
                                    events
                                        .iter()
                                        .filter_map(crate::ir::Event::receiver)
                                        .any(|r| t.units.contains(&r))
                                        && t.label.is_none_or(|l| {
                                            events.iter().rev().find_map(label) == Some(l)
                                        })
                                }
                            };
                            if fits {
                                next.push(self.push(s.into(), Some(n), Some(u), events));
                            }
                        }
                        Outcome::Error(err) => {
                            if t.units.contains(&u) {
                                error = error.or(Some(err.message));
                            }
                        }
                        Outcome::Beyond(_) => {}
                    }
                }
            }
        }
        if next.is_empty() {
            let reason = match error {
                Some(msg) => format!("taking it fails in the model: {msg}"),
                None => match self.possible_steps(&self.nodes[layer[0]].state) {
                    None => "the model allows no step here".to_string(),
                    Some(p) => format!("the model does not allow it here (possible steps: {p})"),
                },
            };
            return Err(deviate(&t.what, reason));
        }
        let kept: Vec<usize> = next
            .iter()
            .copied()
            .filter(|n| agrees(&self.nodes[*n].state, &t.observed))
            .collect();
        if kept.is_empty() {
            let diff = self.differences(&next, &t.observed);
            return Err(deviate(&t.what, format!("after this step {diff}")));
        }
        if let Some(step) = e.step() {
            let hides = |n: &usize| self.hides_change(*n, &t.observed);
            if t.unclear.is_none() && kept.iter().all(hides) {
                self.blind.push(step.to_string());
            }
        }
        Ok((self.dedupe(kept), t.unclear))
    }

    /// An invariant that every state in the layer breaks.
    fn broken_invariant(&self, layer: &[usize]) -> Option<String> {
        for p in &self.m.properties {
            for inst in &p.instances {
                let Check::Invariant(cond) = &inst.check else {
                    continue;
                };
                let broken = layer.iter().all(|&n| {
                    let node = &self.nodes[n];
                    let prev = node.parent.map_or(&node.state, |p| &self.nodes[p].state);
                    matches!(
                        explore::holds(
                            self.m,
                            cond,
                            inst.frame,
                            prev,
                            &node.state,
                            &node.events,
                            false
                        ),
                        Ok(false)
                    )
                });
                if broken {
                    return Some(p.name.clone());
                }
            }
        }
        None
    }

    /// Keeps the first node of each distinct state.
    fn dedupe(&self, layer: Vec<usize>) -> Vec<usize> {
        let mut seen = Seen::default();
        layer
            .into_iter()
            .filter(|&n| seen.insert(self.nodes[n].state.clone()))
            .collect()
    }

    /// The states of a layer, and those after steps that nobody logs.
    fn unlogged(&mut self, layer: &[usize]) -> Result<Vec<usize>, Conformance> {
        let mut all = self.dedupe(layer.to_vec());
        let mut seen = all.iter().map(|&n| self.nodes[n].state.clone()).collect();
        self.silently(&mut all, &mut seen, 0)?;
        let mut from = 0;
        for _ in 0..self.opts.gap {
            // The steps from the states before these are there already.
            let end = all.len();
            self.expand(&mut all, &mut seen, from..end, |_| true)?;
            self.silently(&mut all, &mut seen, end)?;
            from = end;
        }
        Ok(all)
    }

    /// Adds every state that silent steps lead to from those after `from`.
    fn silently(&mut self, all: &mut Vec<usize>, seen: &mut Seen, mut from: usize) -> Fits {
        while from < all.len() {
            let end = all.len();
            self.expand(all, seen, from..end, silent)?;
            from = end;
        }
        Ok(())
    }

    /// Adds the states after one step of the allowed units from some of `all`,
    /// each once.
    fn expand(
        &mut self,
        all: &mut Vec<usize>,
        seen: &mut Seen,
        from: Range<usize>,
        allow: impl Fn(&Unit) -> bool,
    ) -> Fits {
        for i in from {
            let n = all[i];
            let state = self.nodes[n].state.clone();
            for (u, unit) in self.m.units.iter().enumerate() {
                if !allow(unit) {
                    continue;
                }
                for o in successors(self.m, &state, u) {
                    let Outcome::Next { state, events, .. } = o else {
                        continue;
                    };
                    let state: State = state.into();
                    if seen.insert(state.clone()) {
                        all.push(self.push(state, Some(n), Some(u as u32), events));
                    }
                }
            }
            if all.len() > self.opts.max_states {
                return Err(Conformance::Unknown(format!(
                    "more than {} model states fit the log here, so the check stopped; log more of the state or allow a smaller gap",
                    self.opts.max_states
                )));
            }
        }
        Ok(())
    }

    fn possible_steps(&self, state: &[Value]) -> Option<String> {
        let mut names: Vec<String> = Vec::new();
        for u in 0..self.m.units.len() {
            for o in successors(self.m, state, u) {
                if let Outcome::Next { events, .. } = o {
                    let d = describe_step(self.m, Some(u as u32), &events);
                    if !names.contains(&d) {
                        names.push(d);
                    }
                }
            }
        }
        (!names.is_empty()).then(|| names.join("; "))
    }

    /// Why no state in `nodes` fits the observed values: the variables that no
    /// state has as logged, with the value of the first state.
    fn differences(&self, nodes: &[usize], observed: &[(usize, Value, Json)]) -> String {
        let first = &self.nodes[nodes[0]].state;
        let diffs: Vec<String> = observed
            .iter()
            .filter(|(slot, v, _)| nodes.iter().all(|&n| self.nodes[n].state[*slot] != *v))
            .map(|(slot, _, j)| {
                format!(
                    "the model has {} = {}, the log has {}",
                    self.m.slots[*slot].name,
                    show(&first[*slot], self.m),
                    j.text()
                )
            })
            .collect();
        if diffs.is_empty() {
            // Each variable fits some state, but no single state fits them all.
            "no single model state has all the logged values".into()
        } else {
            diffs.join("; ")
        }
    }

    fn target(&self, e: &Event) -> Result<Target, String> {
        let m = self.m;
        let owner = match &e.actor {
            None => None,
            Some(name) => Some(find_copy(m, name, e.id.as_ref())?),
        };
        let who = owner.map(|(a, c)| m.actor_copy(a, c));
        let mut observed = Vec::new();
        let mut unclear = None;
        for (key, j) in &e.state {
            let slot = m
                .slots
                .iter()
                .position(|s| s.name == *key)
                .or_else(|| {
                    let own = format!("{}.{key}", who.as_ref()?);
                    m.slots.iter().position(|s| s.name == own)
                })
                .ok_or_else(|| format!("the model has no variable `{key}`"))?;
            let v = match decode(m, &m.slots[slot].ty, j) {
                Ok(v) => v,
                Err(Unread::Other(why)) => return Err(format!("`{key}`: {why}")),
                Err(Unread::Several(why)) => {
                    unclear = unclear.or(Some(format!("`{key}`: {why}")));
                    continue;
                }
            };
            observed.push((slot, v, j.clone()));
        }
        let what = describe_event(e);
        let Some(step) = e.step() else {
            return Ok(Target {
                units: vec![],
                label: None,
                observed,
                unclear,
                what,
            });
        };
        let mut units = Vec::new();
        let mut label = None;
        let mut known = Vec::new();
        for (u, unit) in m.units.iter().enumerate() {
            if unit.owner != owner {
                continue;
            }
            if let UnitKind::Process = unit.kind {
                let (a, _) = unit.owner.expect("a process belongs to an actor");
                let p = m.actors[a as usize]
                    .process
                    .as_ref()
                    .expect("a process unit has a process");
                let mut labels: Vec<&str> = p.labels.keys().map(|l| m.syms.name(*l)).collect();
                labels.sort_unstable();
                known.extend(labels.iter().map(|l| l.to_string()));
                if let Some(l) = m.syms.get(step).filter(|l| p.labels.contains_key(l)) {
                    units.push(u as u32);
                    label = Some(l);
                }
            } else {
                let short = short_name(m, unit);
                if short == step || short.strip_prefix("on ") == Some(step) {
                    units.push(u as u32);
                }
                known.push(short);
            }
        }
        if units.is_empty() {
            let whose = who.map_or("the model".to_string(), |w| w.to_string());
            return Err(format!(
                "{whose} has no step called `{step}` (its steps: {})",
                if known.is_empty() {
                    "none".to_string()
                } else {
                    known.join(", ")
                }
            ));
        }
        Ok(Target {
            units,
            label,
            observed,
            unclear,
            what,
        })
    }
}

fn agrees(state: &[Value], observed: &[(usize, Value, Json)]) -> bool {
    observed.iter().all(|(slot, v, _)| state[*slot] == *v)
}

/// The actor copy an event names: `"Client"` with `"id": 2`, or `"Client[2]"`.
fn find_copy(m: &Model, name: &str, id: Option<&Json>) -> Result<(u32, u32), String> {
    for (a, actor) in m.actors.iter().enumerate() {
        let a = a as u32;
        for c in 0..actor.copies {
            let hit = match id {
                None => m.actor_copy(a, c) == name,
                Some(id) => {
                    actor.name == name
                        && match &actor.keys {
                            Some(keys) => super::values::encode(m, &keys[c as usize]) == *id,
                            None => *id == Json::Int(i64::from(c) + 1),
                        }
                }
            };
            if hit {
                return Ok((a, c));
            }
        }
    }
    let full = match id {
        Some(id) => format!("{name}[{}]", id.text()),
        None => name.to_string(),
    };
    Err(format!("the model has no actor copy `{full}`"))
}

/// An event as a short phrase: `Transfer[2] send`, `the initial state`.
pub fn describe_event(e: &Event) -> String {
    let step = match &e.kind {
        Kind::Init => return "the initial state".into(),
        Kind::End => return "the end".into(),
        Kind::Step(name) => name.clone(),
    };
    match (&e.actor, &e.id) {
        (None, _) => step,
        (Some(a), None) => format!("{a} {step}"),
        (Some(a), Some(Json::Str(s))) => format!("{a}[{s}] {step}"),
        (Some(a), Some(id)) => format!("{a}[{}] {step}", id.text()),
    }
}

/// Which steps the logs do not show in full, and how often: "`send` was logged
/// 2 times". See [`RunResult::blind`].
pub fn blind_steps(results: &[RunResult]) -> Option<String> {
    let mut counts = BTreeMap::new();
    for step in results.iter().flat_map(|r| &r.blind) {
        *counts.entry(step).or_insert(0) += 1;
    }
    let steps: Vec<_> = counts
        .iter()
        .map(|(step, n)| match n {
            1 => format!("`{step}` was logged once"),
            n => format!("`{step}` was logged {n} times"),
        })
        .collect();
    (!steps.is_empty()).then(|| steps.join(" and "))
}

/// The results in plain language. `files` names the inputs, by index.
pub fn render(m: &Model, files: &[String], results: &[RunResult]) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let (mut failed, mut open) = (0, 0);
    for r in results {
        match r.outcome {
            Conformance::Conforms => {}
            Conformance::Unclear(_) | Conformance::Unknown(_) => open += 1,
            Conformance::Deviates(_) | Conformance::Breaks(_) | Conformance::Incomplete(_) => {
                failed += 1;
            }
        }
    }
    let says = match (failed, open) {
        (0, 0) => "all conform to the model".to_string(),
        (_, 0) => format!("{failed} failed"),
        (0, _) => format!("{open} not to the end"),
        _ => format!("{failed} failed, {open} not to the end"),
    };
    let runs = if results.len() == 1 { "run" } else { "runs" };
    let _ = writeln!(
        out,
        "{}: {} {runs} checked, {}",
        m.name,
        results.len(),
        says
    );
    for r in results {
        let name = match &r.run {
            Some(run) => format!("run \"{run}\""),
            None => "the run".to_string(),
        };
        let events = if r.events == 1 { "event" } else { "events" };
        match &r.outcome {
            Conformance::Conforms => {
                let _ = writeln!(out, "  ✓ {name} conforms ({} {events})", r.events);
            }
            Conformance::Deviates(d) => {
                let _ = writeln!(
                    out,
                    "  ✗ {name} does not conform at {} line {}: {}",
                    files.get(d.file).map_or("?", String::as_str),
                    d.line,
                    d.event
                );
                let _ = writeln!(out, "    How the model explains the run up to there:");
                crate::report::render_trace(m, &r.trace, &mut out);
            }
            Conformance::Breaks(d) => {
                let _ = writeln!(
                    out,
                    "  ✗ {name} follows the model but breaks a property at {} line {}: {}",
                    files.get(d.file).map_or("?", String::as_str),
                    d.line,
                    d.event
                );
                crate::report::render_trace(m, &r.trace, &mut out);
            }
            Conformance::Incomplete(why) => {
                let _ = writeln!(
                    out,
                    "  ✗ {name} may lack events, though the {} it has fit the model: {why}",
                    r.events
                );
            }
            Conformance::Unclear(d) => {
                let (file, line) = (&files[d.file], d.line);
                let _ = writeln!(
                    out,
                    "  ? {name} could not be checked beyond {file} line {line}: {}",
                    d.reason
                );
            }
            Conformance::Unknown(why) => {
                let _ = writeln!(
                    out,
                    "  ? {name} could not be checked after {} {events}: {why}",
                    r.events
                );
            }
        }
    }
    out
}

/// The results as a report, for Qedo View JSON: one result per run.
pub fn report(m: &Model, results: &[RunResult]) -> crate::Report {
    use crate::explore::{PropResult, Verdict};
    crate::Report {
        model: m.clone(),
        results: results
            .iter()
            .map(|r| PropResult {
                conservation: None,
                relies: None,
                name: match &r.run {
                    Some(run) => format!("run \"{run}\" conforms to the model"),
                    None => "the run conforms to the model".into(),
                },
                binding: String::new(),
                verdict: match &r.outcome {
                    Conformance::Conforms => Verdict::Witnessed(r.trace.clone()),
                    Conformance::Deviates(_) | Conformance::Breaks(_) => {
                        Verdict::Fails(r.trace.clone())
                    }
                    Conformance::Unclear(d) => Verdict::Unknown(d.reason.clone()),
                    Conformance::Incomplete(why) | Conformance::Unknown(why) => {
                        Verdict::Unknown(why.clone())
                    }
                },
            })
            .collect(),
        states: 0,
        steps: results.iter().map(|r| r.events).sum(),
        depth: 0,
        limits: Default::default(),
        fired: vec![],
        coverage: vec![],
        error: None,
        skipped_orders: false,
        graph: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// There are many more ways to a state than states, also past the limits of
    /// a search.
    #[test]
    fn only_unpaired_synchronous_events_need_other_senders() {
        let src = "channel c: bool max 1 (sync)\nactor A:\n    process:\n        send true on c\nactor B:\n    process:\n        receive b from c\n";
        let log = r#"{"qedo":{"step":"start","actor":"A","receiver":{"step":"start","actor":"B","message":true}}}"#;
        let mut event = events::scan(0, log).unwrap().remove(0);
        let compile = |s: &str| {
            crate::compile::compile(s, &qedo_core::parse(s).model)
                .unwrap()
                .remove(0)
        };
        let m = compile(src);
        assert_eq!(&*candidates(&m, &event, &[0]), &[0]);
        event.receiver = None;
        assert_eq!(&*candidates(&m, &event, &[1]), &[0, 1]);
        let buffered = compile(&src.replace("(sync)", ""));
        assert_eq!(&*candidates(&buffered, &event, &[1]), &[1]);
    }

    #[test]
    fn looks_at_each_state_once() {
        let src = "var x: int = 0\nvar y: int = 0\nvar z: int = 0\naction X:\n    x += 1\n\
                   action Y:\n    y += 1\naction Z:\n    z += 1\n";
        let parsed = qedo_core::parse(src);
        let mut m = crate::compile::compile(src, &parsed.model)
            .unwrap()
            .remove(0);
        m.settings.reach = Reach::ALL;
        let init = explore::initial_states(&m).unwrap();
        // The sums of three numbers up to 20.
        let states = 21 * 22 * 23 / 6;
        for (max_states, fits) in [(states, true), (states - 1, false)] {
            let opts = Options {
                gap: 20,
                max_states,
                ..Options::default()
            };
            let mut checker = Checker::new(&m, &opts);
            let start = checker.push(init[0].as_slice().into(), None, None, vec![]);
            let found = checker.unlogged(&[start, start]);
            assert_eq!(found.is_ok(), fits);
            assert_eq!(checker.nodes.len(), states);
        }
    }
}
