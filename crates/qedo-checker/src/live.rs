//! Temporal properties under fairness.
//!
//! The negation of the property becomes a generalized Büchi automaton (the
//! tableau construction of Gerth, Peled, Vardi and Wolper). Its product with
//! the state graph is searched for a strongly connected component that is
//! accepting and fair: such a component holds a run that breaks the property
//! while giving every fairness unit its due. The run is returned as a lasso.

use crate::eval::{eval_const, EvalError};
use crate::exec::{narrowed_successors, Outcome};
use crate::explore::{holds, Exploration, Graph, Trace, TraceStep, Verdict, STAY_EVENTS, STUTTER};
use crate::fxhash::FxHashMap;
use crate::ignored::kept;
use crate::ir::*;
use crate::unforced::{unforced, Cycle};
use crate::value::{self, Value};
use qedo_core::ast::BinaryOp;
use std::collections::{BTreeSet, VecDeque};

/// A formula in negation normal form, stored in an arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum F {
    True,
    False,
    Atom(u32),
    NotAtom(u32),
    And(u32, u32),
    Or(u32, u32),
    Next(u32),
    U(u32, u32),
    R(u32, u32),
}

#[derive(Default)]
struct Arena {
    nodes: Vec<F>,
    index: FxHashMap<F, u32>,
}

impl Arena {
    fn add(&mut self, f: F) -> u32 {
        if let Some(&i) = self.index.get(&f) {
            return i;
        }
        let i = self.nodes.len() as u32;
        self.nodes.push(f);
        self.index.insert(f, i);
        i
    }

    /// Whether every run fits formula `i`, as is plain from how it is built.
    fn always_true(&self, i: u32) -> bool {
        match self.nodes[i as usize] {
            F::True => true,
            F::False | F::Atom(_) | F::NotAtom(_) => false,
            F::And(x, y) => self.always_true(x) && self.always_true(y),
            F::Or(x, y) => self.always_true(x) || self.always_true(y),
            F::Next(x) | F::U(_, x) | F::R(_, x) => self.always_true(x),
        }
    }
}

/// Converts `f` (negated when `neg`) to negation normal form.
fn nnf(a: &mut Arena, atoms: &mut Vec<E>, f: &Formula, neg: bool) -> u32 {
    match f {
        Formula::Atom(e) => {
            if let K::Lit(crate::value::Value::Bool(b)) = e.k {
                return a.add(if b != neg { F::True } else { F::False });
            }
            let i = atoms.len() as u32;
            atoms.push(e.clone());
            a.add(if neg { F::NotAtom(i) } else { F::Atom(i) })
        }
        Formula::Not(x) => nnf(a, atoms, x, !neg),
        Formula::And(x, y) => {
            let l = nnf(a, atoms, x, neg);
            let r = nnf(a, atoms, y, neg);
            a.add(if neg { F::Or(l, r) } else { F::And(l, r) })
        }
        Formula::Or(x, y) => {
            let l = nnf(a, atoms, x, neg);
            let r = nnf(a, atoms, y, neg);
            a.add(if neg { F::And(l, r) } else { F::Or(l, r) })
        }
        Formula::Next(x) => {
            let i = nnf(a, atoms, x, neg);
            a.add(F::Next(i))
        }
        Formula::Always(x) => {
            // always x = false R x; not always x = true U not x
            let i = nnf(a, atoms, x, neg);
            if neg {
                let t = a.add(F::True);
                a.add(F::U(t, i))
            } else {
                let fl = a.add(F::False);
                a.add(F::R(fl, i))
            }
        }
        Formula::Eventually(x) => {
            let i = nnf(a, atoms, x, neg);
            if neg {
                let fl = a.add(F::False);
                a.add(F::R(fl, i))
            } else {
                let t = a.add(F::True);
                a.add(F::U(t, i))
            }
        }
        Formula::Until(x, y) => {
            let l = nnf(a, atoms, x, neg);
            let r = nnf(a, atoms, y, neg);
            // not (x U y) = (not x) R (not y)
            a.add(if neg { F::R(l, r) } else { F::U(l, r) })
        }
    }
}

/// A state of the Büchi automaton: the literals its incoming letter must
/// satisfy, and its predecessors.
#[derive(Clone, Debug)]
pub struct BNode {
    pub pos: Vec<u32>,
    pub neg: Vec<u32>,
    pub incoming: BTreeSet<u32>,
    /// Whether it asks nothing of what comes later: every way to go on is
    /// accepted.
    settled: bool,
    old: BTreeSet<u32>,
    next: BTreeSet<u32>,
}

pub struct Buchi {
    pub nodes: Vec<BNode>,
    /// For each acceptance set, membership per node.
    pub accept: Vec<Vec<bool>>,
    pub atoms: Vec<E>,
}

const INIT: u32 = u32::MAX;

/// Builds an automaton accepting the runs that violate `f`.
pub fn negated_automaton(f: &Formula) -> Buchi {
    let mut a = Arena::default();
    let mut atoms = Vec::new();
    let root = nnf(&mut a, &mut atoms, f, true);
    let mut nodes: Vec<BNode> = Vec::new();
    // Work list of (incoming, new, old, next).
    struct Pending {
        incoming: BTreeSet<u32>,
        new: BTreeSet<u32>,
        old: BTreeSet<u32>,
        next: BTreeSet<u32>,
    }
    let mut stack = vec![Pending {
        incoming: [INIT].into_iter().collect(),
        new: [root].into_iter().collect(),
        old: BTreeSet::new(),
        next: BTreeSet::new(),
    }];
    while let Some(mut p) = stack.pop() {
        let Some(&eta) = p.new.iter().next() else {
            if let Some(q) = nodes
                .iter_mut()
                .find(|q| q.old == p.old && q.next == p.next)
            {
                q.incoming.extend(p.incoming);
                continue;
            }
            let id = nodes.len() as u32;
            let mut pos = Vec::new();
            let mut neg = Vec::new();
            for &f in &p.old {
                match a.nodes[f as usize] {
                    F::Atom(i) => pos.push(i),
                    F::NotAtom(i) => neg.push(i),
                    _ => {}
                }
            }
            nodes.push(BNode {
                pos,
                neg,
                incoming: p.incoming,
                settled: p.next.iter().all(|&f| a.always_true(f)),
                old: p.old,
                next: p.next.clone(),
            });
            stack.push(Pending {
                incoming: [id].into_iter().collect(),
                new: p.next,
                old: BTreeSet::new(),
                next: BTreeSet::new(),
            });
            continue;
        };
        p.new.remove(&eta);
        if p.old.contains(&eta) {
            stack.push(p);
            continue;
        }
        let f = a.nodes[eta as usize];
        match f {
            F::False => {}
            F::True => {
                p.old.insert(eta);
                stack.push(p);
            }
            F::Atom(i) | F::NotAtom(i) => {
                let opposite = if matches!(f, F::Atom(_)) {
                    F::NotAtom(i)
                } else {
                    F::Atom(i)
                };
                let clash = a.index.get(&opposite).is_some_and(|o| p.old.contains(o));
                if !clash {
                    p.old.insert(eta);
                    stack.push(p);
                }
            }
            F::And(x, y) => {
                for c in [x, y] {
                    if !p.old.contains(&c) {
                        p.new.insert(c);
                    }
                }
                p.old.insert(eta);
                stack.push(p);
            }
            F::Next(x) => {
                p.next.insert(x);
                p.old.insert(eta);
                stack.push(p);
            }
            F::Or(x, y) | F::U(x, y) | F::R(x, y) => {
                // Two ways to satisfy eta.
                let (new1, next1, new2): (Vec<u32>, Vec<u32>, Vec<u32>) = match f {
                    F::Or(..) => (vec![x], vec![], vec![y]),
                    F::U(..) => (vec![x], vec![eta], vec![y]),
                    _ => (vec![y], vec![eta], vec![x, y]),
                };
                let mut old = p.old.clone();
                old.insert(eta);
                let mut n1 = p.new.clone();
                n1.extend(new1.into_iter().filter(|c| !old.contains(c)));
                let mut nx1 = p.next.clone();
                nx1.extend(next1);
                let mut n2 = p.new;
                n2.extend(new2.into_iter().filter(|c| !old.contains(c)));
                stack.push(Pending {
                    incoming: p.incoming.clone(),
                    new: n1,
                    old: old.clone(),
                    next: nx1,
                });
                stack.push(Pending {
                    incoming: p.incoming,
                    new: n2,
                    old,
                    next: p.next,
                });
            }
        }
    }
    let mut accept = Vec::new();
    for (i, f) in a.nodes.iter().enumerate() {
        if let F::U(_, y) = f {
            accept.push(
                nodes
                    .iter()
                    .map(|n| !n.old.contains(&(i as u32)) || n.old.contains(y))
                    .collect(),
            );
        }
    }
    Buchi {
        nodes,
        accept,
        atoms,
    }
}

/// Product node numbers for one automaton node. A sparse row only pays for
/// graph states it reaches. Once it reaches a quarter of the graph, a flat
/// array costs at most 16 bytes per reached state and avoids hashing.
enum ProductRow {
    Sparse(FxHashMap<u32, u32>),
    Dense(Vec<u32>),
}

impl ProductRow {
    fn intern(&mut self, state: u32, next: u32, states: usize) -> u32 {
        if let Self::Sparse(ids) = self {
            if ids.len() < states.div_ceil(4) {
                return *ids.entry(state).or_insert(next);
            }
            let mut row = vec![u32::MAX; states];
            for (&s, &id) in ids.iter() {
                row[s as usize] = id;
            }
            *self = Self::Dense(row);
        }
        let Self::Dense(row) = self else {
            unreachable!()
        };
        let id = &mut row[state as usize];
        if *id == u32::MAX {
            *id = next;
        }
        *id
    }
}

/// Whether each step changes the model, if a `fair` line is about it. A step
/// that only a monitor sees does not.
fn changes(m: &Model, g: &Graph) -> Vec<bool> {
    if m.promises.is_empty() {
        return vec![];
    }
    let named = m.units.iter();
    let named: Vec<bool> = named
        .map(|unit| m.promises.iter().any(|p| p.is_about(unit)))
        .collect();
    // Also in a simulation, which tells the states apart that differ there.
    let ignored = &m.settings.ignore;
    let slots = (0..).zip(&m.slots);
    let own = slots.filter(|(i, slot)| !slot.is_monitor() && !ignored.contains(i));
    let own: Vec<usize> = own.map(|(i, _)| i as usize).collect();
    let mut all = Vec::with_capacity(g.edges.len());
    for s in 0..g.states.len() as u32 {
        let mut from = None;
        all.extend(g.out(s).iter().map(|e| {
            if e.unit == STUTTER || !named[e.unit as usize] || e.to == s {
                return false;
            }
            own.len() == m.slots.len() || {
                let from = from.get_or_insert_with(|| g.state(s));
                let to = g.state(e.to);
                own.iter().any(|&i| from[i] != to[i])
                    || kept(m, (&from[..]).into()) != kept(m, (&to[..]).into())
            }
        }));
    }
    all
}

/// What the `fair` lines of a model ask of its steps.
#[derive(Default)]
pub struct Changes {
    /// See [`changes`].
    all: Vec<bool>,
    narrowed: Narrow,
}

/// The promises of [`Model::promises`] that ask for some values or have a
/// condition, by number, where a step would keep them.
#[derive(Default)]
struct Narrow {
    /// The different lists of promises, first the empty one.
    lists: Vec<Vec<u32>>,
    /// For each edge, which of `lists` it keeps. An edge that does not change
    /// the model keeps none. Empty if the model has no such promise.
    edges: Vec<u32>,
    /// By state and unit, for a step that has no edge because of an error or a
    /// limit.
    cut: FxHashMap<(u32, u32), Vec<u32>>,
    /// Those of `cut` where a limit is a reason, and not only an error.
    limited: FxHashMap<(u32, u32), Vec<u32>>,
}

impl Narrow {
    fn of_edge(&self, ei: u32) -> &[u32] {
        let list = self.edges.get(ei as usize);
        list.map_or(&[], |&list| &self.lists[list as usize])
    }

    fn of_cut(&self, s: u32, unit: u32) -> &[u32] {
        self.cut.get(&(s, unit)).map_or(&[], Vec::as_slice)
    }
}

/// Compares the steps of each state with those that the `fair` lines name. They
/// are the same if they lead to the same state with the same events. An error is
/// one in a value or condition, in words.
fn narrow(m: &Model, g: &Graph, changes: &[bool], workers: usize) -> Result<Narrow, String> {
    let mut all = Narrow::default();
    if m.narrowed.is_empty() {
        return Ok(all);
    }
    let of_unit = m.units.iter().map(|unit| {
        let steps = (0..).zip(&m.promises);
        let steps = steps.flat_map(|(i, p)| p.steps.iter().map(move |step| (i, step)));
        let about = steps.filter(|(_, step)| step.is(unit));
        about
            .filter_map(|(i, step)| Some((i, step.only?)))
            .collect()
    });
    let of_unit: Vec<Vec<(u32, u32)>> = of_unit.collect();
    let of_state = |s: usize| fits_in(m, g, &of_unit, s as u32);
    let found = crate::explore::par_map(workers, g.states.len(), 256, of_state);
    let mut numbers = FxHashMap::from_iter([(vec![], 0)]);
    all.edges = vec![0; g.edges.len()];
    for (s, found) in (0..).zip(found) {
        let mut found = found?;
        found.sort_unstable();
        found.dedup();
        for same in found.chunk_by(|a, b| a.0 == b.0) {
            let promises = same.iter().map(|(_, promise)| *promise).collect();
            match same[0].0 {
                Fit::Cut(unit) => drop(all.cut.insert((s, unit), promises)),
                Fit::Limited(unit) => drop(all.limited.insert((s, unit), promises)),
                Fit::Edge(ei) if changes[ei as usize] => {
                    let next = numbers.len() as u32;
                    all.edges[ei as usize] = *numbers.entry(promises).or_insert(next);
                }
                Fit::Edge(_) => {}
            }
        }
    }
    all.lists = vec![vec![]; numbers.len()];
    for (promises, number) in numbers {
        all.lists[number as usize] = promises;
    }
    Ok(all)
}

/// Where a step fits what a promise asks for.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Fit {
    Edge(u32),
    /// A step of this unit without an edge.
    Cut(u32),
    /// The same, because of a limit.
    Limited(u32),
}

/// The steps from state `s` that a promise asks for, with its number. For each
/// unit, `of_unit` has the promises about it, and which of [`Model::narrowed`]
/// they ask for.
fn fits_in(
    m: &Model,
    g: &Graph,
    of_unit: &[Vec<(u32, u32)>],
    s: u32,
) -> Result<Vec<(Fit, u32)>, String> {
    let mut found = vec![];
    let taken = g.out(s).iter().map(|e| e.unit).filter(|&u| u != STUTTER);
    let mut units: Vec<u32> = taken.chain(g.cut_units(s).map(|cut| cut.0)).collect();
    units.retain(|&u| !of_unit[u as usize].is_empty());
    units.sort_unstable();
    units.dedup();
    if units.is_empty() {
        return Ok(found);
    }
    let state = g.state(s);
    for u in units {
        // The edges by where they lead, as there can be many.
        let mut edges: FxHashMap<Vec<Value>, Vec<u32>> = FxHashMap::default();
        for ei in g.out_range(s).filter(|&ei| g.edges[ei as usize].unit == u) {
            let to = g.state(g.edges[ei as usize].to);
            let to = without(m, to.to_vec());
            edges.entry(to).or_default().push(ei);
        }
        for &(promise, only) in &of_unit[u as usize] {
            let narrowed = &m.narrowed[only as usize];
            let steps = narrowed_successors(m, &state, u as usize, narrowed);
            let steps = steps.map_err(|e| {
                let place = &m.promises[promise as usize].place;
                format!("`fair` in {place} could not be evaluated: {}", e.message)
            })?;
            for outcome in steps {
                let (to, events) = match outcome {
                    Outcome::Next { state, events, .. } => (state, events),
                    Outcome::Error(_) => {
                        found.push((Fit::Cut(u), promise));
                        continue;
                    }
                    Outcome::Beyond(_) => {
                        found.extend([Fit::Cut(u), Fit::Limited(u)].map(|fit| (fit, promise)));
                        continue;
                    }
                };
                for &ei in edges.get(&without(m, to)).into_iter().flatten() {
                    if g.events[g.edges[ei as usize].ev as usize].0 == events {
                        found.push((Fit::Edge(ei), promise));
                    }
                }
            }
        }
    }
    Ok(found)
}

/// The state without the values of ignored variables, and with what
/// `ignore all but` keeps of them. Also in a simulation, which tells the states
/// apart that differ there.
fn without(m: &Model, mut state: Vec<Value>) -> Vec<Value> {
    let kept = kept(m, (&state[..]).into());
    for &slot in &m.settings.ignore {
        state[slot as usize] = Value::None;
    }
    // Every state of the graph has a value there.
    state.extend(kept.and_then(Result::ok));
    state
}

/// What a run owes: a step of each unit, and of each promise of the model.
/// The numbers after those of the units are promises.
struct Dues<'a> {
    g: &'a Graph,
    /// The promises about all steps of each unit that change the model, by
    /// number. The others are in `changes`.
    about: Vec<Vec<u32>>,
    fairness: Vec<Fairness>,
    changes: &'a Changes,
}

impl<'a> Dues<'a> {
    /// An error is one in a value or condition of a `fair` line, in words.
    fn new(m: &Model, ex: &'a Exploration, workers: usize) -> Result<Dues<'a>, String> {
        let units = m.units.len();
        let about = m.units.iter().map(|unit| {
            let promises = (units as u32..).zip(&m.promises);
            let steps = promises.flat_map(|(i, p)| p.steps.iter().map(move |step| (i, step)));
            let about = steps.filter(|(_, step)| step.is(unit) && step.only.is_none());
            about.map(|(i, _)| i).collect()
        });
        let own = m.units.iter().map(|unit| unit.fairness);
        let changes = ex.changes.get_or_init(|| {
            let all = changes(m, &ex.graph);
            let narrowed = narrow(m, &ex.graph, &all, workers)?;
            Ok(Changes { all, narrowed })
        });
        Ok(Dues {
            g: &ex.graph,
            about: about.collect(),
            fairness: own.chain(m.promises.iter().map(|p| p.fairness)).collect(),
            changes: changes.as_ref().map_err(Clone::clone)?,
        })
    }

    /// Whether step `ei` changes the model, and is one that a promise is about.
    fn changing(&self, ei: u32) -> bool {
        self.changes.all.get(ei as usize) == Some(&true)
    }

    /// The promises that step `ei` of `unit` pays.
    fn paid(&self, unit: u32, ei: u32) -> impl Iterator<Item = u32> + '_ {
        let about: &[u32] = match self.changing(ei) {
            true => &self.about[unit as usize],
            false => &[],
        };
        let ev = self.g.edges[ei as usize].ev;
        let receiver = self.g.events[ev as usize]
            .0
            .iter()
            .filter_map(Event::receiver);
        self.and_narrowed(about, self.changes.narrowed.of_edge(ei))
            .chain(receiver)
    }

    /// The promises that `unit` would pay in state `s` with a step that has no
    /// edge.
    fn cut(&self, unit: u32, s: u32) -> impl Iterator<Item = u32> + '_ {
        let about = &self.about[unit as usize];
        self.and_narrowed(about, self.changes.narrowed.of_cut(s, unit))
    }

    fn and_narrowed<'b>(
        &self,
        about: &'b [u32],
        narrowed: &'b [u32],
    ) -> impl Iterator<Item = u32> + 'b {
        let units = self.about.len() as u32;
        about
            .iter()
            .copied()
            .chain(narrowed.iter().map(move |i| units + i))
    }

    /// Marks what edge `ei` pays.
    fn pay_edge(&self, ei: u32, flags: &mut [bool]) {
        let (unit, _) = step_of(self.g, ei);
        if unit != STUTTER {
            flags[unit as usize] = true;
            for due in self.paid(unit, ei) {
                flags[due as usize] = true;
            }
        }
    }

    /// Marks what is possible in state `s`, using graph edges, including those
    /// leaving the component, and the steps that have no edge.
    fn enabled(&self, s: u32, flags: &mut [bool]) {
        flags.fill(false);
        for ei in self.g.out_range(s) {
            self.pay_edge(ei, flags);
        }
        for (unit, _) in self.g.cut_units(s) {
            flags[unit as usize] = true;
            for due in self.cut(unit, s) {
                flags[due as usize] = true;
            }
        }
    }

    /// Whether edge `ei` pays `due`.
    fn pays(&self, ei: u32, due: u32) -> bool {
        let (unit, _) = step_of(self.g, ei);
        unit == due || unit != STUTTER && self.paid(unit, ei).any(|paid| paid == due)
    }

    /// Whether `unit` would keep this promise in state `s`, and not only with an
    /// error. It asks for just a part of the steps of `unit`.
    fn asked(&self, s: u32, unit: u32, promise: u32) -> bool {
        let own = |ei: &u32| self.g.edges[*ei as usize].unit == unit;
        let mut own = self.g.out_range(s).filter(own);
        let limited = self.changes.narrowed.limited.get(&(s, unit));
        let due = self.about.len() as u32 + promise;
        own.any(|ei| self.pays(ei, due)) || limited.is_some_and(|all| all.contains(&promise))
    }

    /// Whether something in state `s` would pay `due`.
    fn possible(&self, s: u32, due: u32) -> bool {
        self.g.out_range(s).any(|ei| self.pays(ei, due))
            || (self.g.cut_units(s)).any(|(u, _)| u == due || self.cut(u, s).any(|d| d == due))
    }
}

/// The edge number of a step that stays in a state where something can
/// happen but nothing has to. The graph has no such edge: it is not a step of
/// the model, only a choice that a run has.
const STAY: u32 = 0xFFFF_FFFE;

/// Whether a run may stay in state `s` forever although steps are possible:
/// as `stay` says.
fn may_stay(dues: &Dues, stay: &Stay, flags: &mut [bool], s: u32) -> bool {
    let g = dues.g;
    let out = g.out(s);
    if out.is_empty() || out.iter().any(|e| e.unit == STUTTER) {
        return false;
    }
    if matches!(stay, Stay::Anywhere(_)) {
        return true;
    }
    dues.enabled(s, flags);
    let mut owed = flags.iter().zip(&dues.fairness);
    owed.all(|(&possible, &fair)| !possible || fair == Fairness::Unfair)
}

/// Where the runs of a product may stay.
enum Stay<'a> {
    /// Where nothing fair is possible.
    Fair,
    /// Everywhere. The search for a fair cycle finds out whether it is fair to
    /// stay, so one product will do for every fairness. To build it takes from
    /// this number, and ends early when that is 0.
    Anywhere(&'a mut u64),
}

/// The product of the state graph and an automaton.
struct Product {
    /// (graph state, automaton node)
    nodes: Vec<(u32, u32)>,
    /// Edges: target product node and graph edge index, those of node `x`
    /// at `succ[succ_start[x]..succ_start[x + 1]]` (one flat array, so the
    /// component searches walk memory in order).
    succ: Vec<(u32, u32)>,
    succ_start: Vec<u32>,
    /// Breadth-first parent, for the shortest prefix.
    parent: Vec<(u32, u32)>,
    init_count: usize,
}

/// The unit and kind of step of edge `ei`.
fn step_of(g: &Graph, ei: u32) -> (u32, u32) {
    if ei == STAY {
        return (STUTTER, STAY_EVENTS);
    }
    let e = g.edges[ei as usize];
    (e.unit, e.ev)
}

impl Product {
    #[inline]
    fn out(&self, x: u32) -> &[(u32, u32)] {
        let x = x as usize;
        &self.succ[self.succ_start[x] as usize..self.succ_start[x + 1] as usize]
    }
}

/// The way to node `x`, each with the edge that leads to it. `parent` has the
/// node and edge before each node.
fn path_to(parent: &[(u32, u32)], x: u32) -> Vec<(u32, Option<u32>)> {
    let mut path = vec![];
    let mut cur = x;
    loop {
        let (before, ei) = parent[cur as usize];
        path.push((cur, (ei != u32::MAX).then_some(ei)));
        if before == u32::MAX {
            break;
        }
        cur = before;
    }
    path.reverse();
    path
}

/// The shortest way to a node that accepts every way to go on. Only steps of
/// the model lead there: that a run stays in a state is no step, and the graph
/// also says so where a limit or an error left out what comes next. A run that
/// can really stay repeats its state, so it is found as a cycle.
fn settled(g: &Graph, b: &Buchi, p: &Product) -> Option<Vec<(u32, Option<u32>)>> {
    let done = |x: u32| b.nodes[p.nodes[x as usize].1 as usize].settled;
    if !b.nodes.iter().any(|n| n.settled) {
        return None;
    }
    let mut parent = vec![(u32::MAX, u32::MAX); p.nodes.len()];
    let mut seen = vec![false; p.nodes.len()];
    let mut queue: VecDeque<u32> = (0..p.init_count as u32).collect();
    seen[..p.init_count].fill(true);
    while let Some(x) = queue.pop_front() {
        if done(x) {
            return Some(path_to(&parent, x));
        }
        for &(t, ei) in p.out(x) {
            if step_of(g, ei).0 != STUTTER && !seen[t as usize] {
                seen[t as usize] = true;
                parent[t as usize] = (x, ei);
                queue.push_back(t);
            }
        }
    }
    None
}

fn letter_ok(b: &Buchi, node: u32, mask: u64) -> bool {
    let n = &b.nodes[node as usize];
    n.pos.iter().all(|&i| mask & (1 << i) != 0) && n.neg.iter().all(|&i| mask & (1 << i) == 0)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Letters {
    Progress,
    State,
    CachedEdges,
}

fn letters(atoms: &[E], conds: &[Option<usize>]) -> Letters {
    // The generated progress formula reads just the progress bit on each
    // edge. It needs neither endpoint decoded nor a mask stored per edge.
    match atoms {
        [E {
            k: K::LastStep(pat),
            ..
        }] if matches!(**pat, EventPat::Progress) => Letters::Progress,
        _ if conds.iter().any(Option::is_none) => Letters::CachedEdges,
        _ => Letters::State,
    }
}

fn build_product(
    m: &Model,
    mut stay: Stay,
    ex: &Exploration,
    dues: &Dues,
    (b, frame, key): Rule,
    workers: usize,
) -> Result<Product, EvalError> {
    let g = &ex.graph;
    let conds = &ex.conds.of[&key];
    let mut flags = vec![false; dues.fairness.len()];
    let mut index: Vec<_> = b
        .nodes
        .iter()
        .map(|_| ProductRow::Sparse(FxHashMap::default()))
        .collect();
    let mut p = Product {
        nodes: vec![],
        succ: vec![],
        succ_start: vec![],
        parent: vec![],
        init_count: 0,
    };
    // Atoms are evaluated once per edge (letters are read on edges). Those that
    // look only at the state `id`, which is `s`, were evaluated before.
    let eval_mask = |prev: &[crate::value::Value],
                     s: &[crate::value::Value],
                     id: u32,
                     ev: u32|
     -> Result<u64, EvalError> {
        let (events, progress) = &g.events[ev as usize];
        let mut mask = 0u64;
        for (i, a) in b.atoms.iter().enumerate() {
            let bit = match conds[i] {
                None => holds(m, a, frame, prev, s, events, *progress)?,
                Some(c) => ex.conds.value(c, id).map_err(Clone::clone)?,
            };
            if bit {
                mask |= 1 << i;
            }
        }
        Ok(mask)
    };
    // The same from the packed bits, if every atom looks only at states.
    let state_mask = |s: u32| -> Result<u64, EvalError> {
        let mut mask = 0u64;
        for (i, c) in conds.iter().enumerate() {
            let c = c.expect("state atom");
            if ex.conds.value(c, s).map_err(Clone::clone)? {
                mask |= 1 << i;
            }
        }
        Ok(mask)
    };
    let successors_of = |q: u32| -> Vec<u32> {
        b.nodes
            .iter()
            .enumerate()
            .filter(|(_, n)| n.incoming.contains(&q))
            .map(|(i, _)| i as u32)
            .collect()
    };
    // Letters of every edge, computed in parallel, one state at a time.
    // Conditions that look only at states were evaluated during the
    // exploration (`conds`); the others are evaluated here, once per edge.
    // As in a sequential search, the conditions of an edge are taken in
    // order and the first error is kept; it is reported only if the search
    // reaches that edge, and the edges after it in the same state are never
    // reached.
    // For state-only formulas, read the packed condition bits on demand.
    // This also avoids evaluating unreachable edges in the product.
    let source = letters(&b.atoms, conds);
    let cache_masks = source == Letters::CachedEdges;
    let count = if cache_masks { g.states.len() } else { 0 };
    let per_state = crate::explore::par_map(workers, count, 64, |s| {
        let from = g.state(s as u32);
        let mut masks = Vec::with_capacity(g.out(s as u32).len());
        for e in g.out(s as u32) {
            let to = g.state(e.to);
            match eval_mask(&from, &to, e.to, e.ev) {
                Ok(mask) => masks.push(mask),
                Err(err) => return (masks, Some(err)),
            }
        }
        (masks, None)
    });
    let mut edge_mask = Vec::with_capacity(if cache_masks { g.edges.len() } else { 0 });
    let mut edge_error: FxHashMap<usize, EvalError> = FxHashMap::default();
    for (s, (masks, err)) in per_state.into_iter().enumerate() {
        // The masks of state `s` start at its first edge; an error belongs
        // to the edge after the last mask computed.
        debug_assert_eq!(edge_mask.len(), g.edge_start[s] as usize);
        edge_mask.extend(masks);
        if let Some(e) = err {
            edge_error.insert(edge_mask.len(), e);
        }
        edge_mask.resize(g.edge_start[s + 1] as usize, 0);
    }
    // The same for staying, if that is looked at in every state.
    let mut count = 0;
    if cache_masks {
        if let Stay::Anywhere(_) = stay {
            count = g.states.len();
        }
    }
    let stay_mask = crate::explore::par_map(workers, count, 64, |s| {
        let st = g.state(s as u32);
        eval_mask(&st, &st, s as u32, STAY_EVENTS)
    });
    let init_nodes = successors_of(INIT);
    for &s in &g.init {
        let st = g.state(s);
        let mask = eval_mask(&st, &st, s, 0)?;
        for &q in &init_nodes {
            let id = p.nodes.len() as u32;
            if letter_ok(b, q, mask) && index[q as usize].intern(s, id, g.states.len()) == id {
                p.nodes.push((s, q));
                p.parent.push((u32::MAX, u32::MAX));
            }
        }
    }
    p.init_count = p.nodes.len();
    let next_of: Vec<Vec<u32>> = (0..b.nodes.len() as u32).map(successors_of).collect();
    // Nodes are appended in BFS order, so the unexpanded suffix is the queue.
    // A run that stays does so forever, so it goes on in nodes of its own:
    // graph state and automaton node of each.
    let mut stopped: FxHashMap<(u32, u32), u32> = FxHashMap::default();
    while p.succ_start.len() < p.nodes.len() {
        let id = p.succ_start.len() as u32;
        p.succ_start.push(p.succ.len() as u32);
        let (s, q) = p.nodes[id as usize];
        let start = g.edge_start[s as usize] as usize;
        let stays = stopped.get(&(s, q)) == Some(&id);
        let edges = if stays { &[] } else { g.out(s) };
        for (k, e) in edges.iter().enumerate() {
            let ei = start + k;
            let mask = if source == Letters::Progress {
                u64::from(g.events[e.ev as usize].1)
            } else if cache_masks {
                if let Some(err) = edge_error.remove(&ei) {
                    return Err(err);
                }
                edge_mask[ei]
            } else {
                state_mask(e.to)?
            };
            for &q2 in &next_of[q as usize] {
                if !letter_ok(b, q2, mask) {
                    continue;
                }
                let next = p.nodes.len() as u32;
                let t = index[q2 as usize].intern(e.to, next, g.states.len());
                if t == next {
                    p.nodes.push((e.to, q2));
                    p.parent.push((id, ei as u32));
                }
                p.succ.push((t, ei as u32));
            }
        }
        // Staying counts as progress, so it never breaks a progress rule.
        if source != Letters::Progress && (stays || may_stay(dues, &stay, &mut flags, s)) {
            let mask = if let Some(mask) = stay_mask.get(s as usize) {
                mask.clone()?
            } else if cache_masks {
                let st = g.state(s);
                eval_mask(&st, &st, s, STAY_EVENTS)?
            } else {
                state_mask(s)?
            };
            for &q2 in &next_of[q as usize] {
                if !letter_ok(b, q2, mask) {
                    continue;
                }
                let next = p.nodes.len() as u32;
                let t = *stopped.entry((s, q2)).or_insert(next);
                if t == next {
                    p.nodes.push((s, q2));
                    p.parent.push((id, STAY));
                }
                p.succ.push((t, STAY));
            }
        }
        if let Stay::Anywhere(left) = &mut stay {
            let steps = p.succ.len() - p.succ_start[id as usize] as usize;
            **left = left.saturating_sub(BUILD * (1 + steps as u64));
            if **left == 0 {
                break;
            }
        }
    }
    p.succ_start.push(p.succ.len() as u32);
    Ok(p)
}

/// Iterative Tarjan in product order, or restricted to an ascending subset.
/// Only components with an internal edge can contain a cycle.
fn sccs(p: &Product, subset: Option<&[u32]>, pos: &mut Vec<u32>) -> Vec<Vec<u32>> {
    // The full search already uses dense product IDs. Allocate local numbers
    // only if fairness removes nodes and we revisit a smaller subgraph.
    let n = subset.map_or(p.nodes.len(), |nodes| nodes.len());
    if let Some(nodes) = subset {
        pos.resize(p.nodes.len(), u32::MAX);
        for (i, &x) in nodes.iter().enumerate() {
            pos[x as usize] = i as u32;
        }
    }
    let global = |v: u32| subset.map_or(v, |nodes| nodes[v as usize]);
    // `index` is `NEW` for a node not reached yet and `DONE` once its
    // component is found; otherwise the node is on the stack.
    const NEW: u32 = u32::MAX;
    const DONE: u32 = u32::MAX - 1;
    let mut index = vec![NEW; n];
    let mut low = vec![0u32; n];
    let mut stack: Vec<u32> = Vec::new();
    let mut out = Vec::new();
    let mut counter = 0u32;
    // Call frames: local node, and the rest of its edges (`p.succ[at..end]`).
    let mut call: Vec<(u32, u32, u32)> = Vec::new();
    let frame = |v: usize| {
        let x = global(v as u32) as usize;
        (v as u32, p.succ_start[x], p.succ_start[x + 1])
    };
    for root in 0..n {
        if index[root] != NEW {
            continue;
        }
        call.push(frame(root));
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root as u32);
        while let Some(&mut (v, ref mut at, end)) = call.last_mut() {
            if *at < end {
                let (w, _) = p.succ[*at as usize];
                *at += 1;
                let w = if subset.is_some() { pos[w as usize] } else { w };
                if w == u32::MAX {
                    continue;
                }
                let w = w as usize;
                match index[w] {
                    NEW => {
                        index[w] = counter;
                        low[w] = counter;
                        counter += 1;
                        stack.push(w as u32);
                        call.push(frame(w));
                    }
                    DONE => {}
                    iw => low[v as usize] = low[v as usize].min(iw),
                }
            } else {
                call.pop();
                if let Some(&(parent, _, _)) = call.last() {
                    low[parent as usize] = low[parent as usize].min(low[v as usize]);
                }
                if low[v as usize] == index[v as usize] {
                    // A singleton without a self-loop needs no output buffer.
                    if stack.last() == Some(&v) {
                        let x = global(v);
                        if !p.out(x).iter().any(|(w, _)| *w == x) {
                            stack.pop();
                            index[v as usize] = DONE;
                            continue;
                        }
                    }
                    let mut comp = Vec::new();
                    loop {
                        let w = stack.pop().expect("tarjan stack");
                        index[w as usize] = DONE;
                        comp.push(global(w));
                        if w == v {
                            break;
                        }
                    }
                    out.push(comp);
                }
            }
        }
    }
    if let Some(nodes) = subset {
        for &x in nodes {
            pos[x as usize] = u32::MAX;
        }
    }
    out
}

/// Buffers as large as the product, shared by the nested searches.
struct Scratch {
    pos: Vec<u32>,
    in_comp: Vec<bool>,
}

impl Scratch {
    fn new(p: &Product) -> Scratch {
        Scratch {
            pos: Vec::new(),
            in_comp: vec![false; p.nodes.len()],
        }
    }
}

/// What a fair accepting cycle must visit.
struct Need {
    accept: Vec<usize>,
    /// Units and promises that must take a step on the cycle.
    take: Vec<u32>,
    /// Those for which the cycle must pass a state where they are disabled.
    disabled_at: Vec<u32>,
}

/// What it takes to look at the nodes of `subset`, or at all, once: their steps
/// and, 8 at a time, the units that are possible there.
fn effort(p: &Product, subset: Option<&[u32]>, units: usize) -> u64 {
    let (nodes, steps) = match subset {
        Some(nodes) => (nodes.len(), nodes.iter().map(|&x| p.out(x).len()).sum()),
        None => (p.nodes.len(), p.succ.len()),
    };
    steps as u64 + nodes as u64 * (1 + units as u64 / 8)
}

/// Looks for a fair accepting component among the nodes of `subset`, or all.
/// Takes the [`effort`] from `left`, and gives up when that is 0.
fn fair_component(
    fair: &[Fairness],
    dues: &Dues,
    b: &Buchi,
    p: &Product,
    subset: Option<&[u32]>,
    scratch: &mut Scratch,
    left: &mut u64,
) -> Option<(Vec<u32>, Need)> {
    let units = fair.len();
    *left = left.saturating_sub(effort(p, subset, units));
    if *left == 0 {
        return None;
    }
    for comp in sccs(p, subset, &mut scratch.pos) {
        // Acceptance: every set meets the component.
        let accept_ok = b
            .accept
            .iter()
            .all(|set| comp.iter().any(|&x| set[p.nodes[x as usize].1 as usize]));
        if !accept_ok {
            continue;
        }
        for &x in &comp {
            scratch.in_comp[x as usize] = true;
        }
        let in_comp = &scratch.in_comp;
        let mut taken = vec![false; units];
        for &x in &comp {
            for &(t, ei) in p.out(x) {
                if in_comp[t as usize] {
                    dues.pay_edge(ei, &mut taken);
                }
            }
        }
        for &x in &comp {
            scratch.in_comp[x as usize] = false;
        }
        let mut everywhere = vec![true; units];
        let mut somewhere = vec![false; units];
        // Intersections and unions are unchanged by repeated graph states
        // paired with different automaton nodes. No need to sort or deduplicate.
        let mut en = vec![false; units];
        for &x in &comp {
            dues.enabled(p.nodes[x as usize].0, &mut en);
            for u in 0..units {
                everywhere[u] &= en[u];
                somewhere[u] |= en[u];
            }
        }
        let weak_bad = (0..units).any(|u| fair[u] == Fairness::Weak && everywhere[u] && !taken[u]);
        if weak_bad {
            continue;
        }
        let strong_bad: Vec<usize> = (0..units)
            .filter(|&u| fair[u] == Fairness::Strong && somewhere[u] && !taken[u])
            .collect();
        if strong_bad.is_empty() {
            let need = Need {
                accept: (0..b.accept.len()).collect(),
                take: (0..units as u32)
                    .filter(|&u| {
                        let f = fair[u as usize];
                        (f == Fairness::Weak && everywhere[u as usize])
                            || (f == Fairness::Strong && somewhere[u as usize])
                    })
                    .collect(),
                disabled_at: (0..units as u32)
                    .filter(|&u| {
                        fair[u as usize] == Fairness::Weak
                            && !everywhere[u as usize]
                            && somewhere[u as usize]
                    })
                    .collect(),
            };
            return Some((comp, need));
        }
        // Drop states where a starved strongly fair unit is enabled, and look
        // again inside what remains.
        let mut sub: Vec<u32> = comp
            .iter()
            .copied()
            .filter(|&x| {
                dues.enabled(p.nodes[x as usize].0, &mut en);
                !strong_bad.iter().any(|&u| en[u])
            })
            .collect();
        sub.sort_unstable();
        if let Some(found) = fair_component(fair, dues, b, p, Some(&sub), scratch, left) {
            return Some(found);
        }
    }
    None
}

/// Shortest path inside `comp` from `from` to a node satisfying `goal`,
/// as (node, edge) steps (not including `from`).
fn path_within(
    p: &Product,
    in_comp: &[bool],
    from: u32,
    goal: &dyn Fn(u32, Option<u32>) -> bool,
) -> Option<Vec<(u32, u32)>> {
    let mut prev: FxHashMap<u32, (u32, u32)> = FxHashMap::default();
    let mut queue = VecDeque::new();
    queue.push_back(from);
    let mut seen = FxHashMap::default();
    seen.insert(from, ());
    while let Some(x) = queue.pop_front() {
        for &(t, ei) in p.out(x) {
            if !in_comp[t as usize] {
                continue;
            }
            if goal(t, Some(ei)) {
                let mut path = vec![(t, ei)];
                let mut cur = x;
                while cur != from {
                    let (pp, pe) = prev[&cur];
                    path.push((cur, pe));
                    cur = pp;
                }
                path.reverse();
                return Some(path);
            }
            if seen.insert(t, ()).is_none() {
                prev.insert(t, (x, ei));
                queue.push_back(t);
            }
        }
    }
    None
}

/// What a trace says that ends before its run does.
const BROKEN: &str = "from here, the rule is broken whatever comes next";

/// Checks one temporal formula, given the automaton of the runs that violate it
/// (see [`negated_automaton`]). `frame` is the number of locals its atoms use.
/// `workers` threads evaluate the conditions.
pub fn check_ltl(
    m: &Model,
    ex: &Exploration,
    b: &Buchi,
    frame: usize,
    workers: usize,
    key: (usize, usize),
) -> Verdict {
    let g = &ex.graph;
    if b.atoms.len() > 63 {
        return Verdict::Unknown("this formula has too many conditions (at most 63)".into());
    }
    let dues = match Dues::new(m, ex, workers) {
        Ok(dues) => dues,
        Err(why) => return Verdict::Unknown(why),
    };
    let p = match build_product(m, Stay::Fair, ex, &dues, (b, frame, key), workers) {
        Ok(p) => p,
        Err(e) => {
            return Verdict::Unknown(format!("a condition could not be evaluated: {}", e.message))
        }
    };
    let mut scratch = Scratch::new(&p);
    let mut left = u64::MAX;
    let found = fair_component(&dues.fairness, &dues, b, &p, None, &mut scratch, &mut left);
    // Turns a product node into a step of a trace.
    let step = |node: u32, ei: Option<u32>| -> TraceStep {
        let s = p.nodes[node as usize].0;
        let (unit, events) = match ei {
            Some(ei) => {
                let (unit, ev) = step_of(g, ei);
                (
                    (unit != STUTTER).then_some(unit),
                    g.events[ev as usize].0.clone(),
                )
            }
            None => (None, vec![]),
        };
        TraceStep {
            unit,
            events,
            state: g.state(s),
            at: Some(s),
        }
    };
    let Some((comp, need)) = found else {
        // The search does not follow every run to its end. One can break the
        // rule before that, whatever comes next.
        return match settled(g, b, &p) {
            None => Verdict::Holds,
            Some(path) => Verdict::Fails(Trace {
                steps: path.iter().map(|&(x, ei)| step(x, ei)).collect(),
                loop_start: None,
                failure: Some(BROKEN.into()),
                wait_cycle: vec![],
                waiting: vec![],
            }),
        };
    };
    let mut in_comp = scratch.in_comp;
    for &x in &comp {
        in_comp[x as usize] = true;
    }
    // Prefix: the closest node of the component.
    let entry = *comp.iter().min().expect("non-empty component");
    let prefix = path_to(&p.parent, entry);
    // Cycle: visit every requirement, then come back.
    let mut cycle: Vec<(u32, u32)> = Vec::new();
    let mut at = entry;
    for set in &need.accept {
        let set = &b.accept[*set];
        let visited = |n: u32| set[p.nodes[n as usize].1 as usize];
        // Already visited by the cycle so far (which ends at `at`)?
        if cycle.iter().any(|&(n, _)| visited(n)) {
            continue;
        }
        if let Some(path) = path_within(&p, &in_comp, at, &|t, _| {
            set[p.nodes[t as usize].1 as usize]
        }) {
            at = path.last().expect("non-empty").0;
            cycle.extend(path);
        }
    }
    for &u in &need.take {
        if cycle.iter().any(|&(_, ei)| dues.pays(ei, u)) {
            continue;
        }
        let goal = |_: u32, e: Option<u32>| e.is_some_and(|ei| dues.pays(ei, u));
        if let Some(path) = path_within(&p, &in_comp, at, &goal) {
            at = path.last().expect("non-empty").0;
            cycle.extend(path);
        }
    }
    for &u in &need.disabled_at {
        let goal = |t: u32, _: Option<u32>| !dues.possible(p.nodes[t as usize].0, u);
        if !goal(at, None) {
            if let Some(path) = path_within(&p, &in_comp, at, &goal) {
                at = path.last().expect("non-empty").0;
                cycle.extend(path);
            }
        }
    }
    if at != entry || cycle.is_empty() {
        if let Some(path) = path_within(&p, &in_comp, at, &|t, _| t == entry) {
            cycle.extend(path);
        }
    }
    let mut steps = Vec::new();
    for (node, ei) in &prefix {
        steps.push(step(*node, *ei));
    }
    let mut loop_start = steps.len() - 1;
    let mut paid = vec![false; dues.fairness.len()];
    let repeated: Vec<u32> = cycle.iter().map(|&(_, ei)| ei).collect();
    for &ei in &repeated {
        dues.pay_edge(ei, &mut paid);
    }
    // The cycle ends at `entry`, the step `loop_start` points back to.
    let mut around: Vec<u32> = Vec::new();
    for (node, ei) in cycle {
        steps.push(step(node, Some(ei)));
        around.push(p.nodes[node as usize].0);
    }
    // A run that stays does so forever: one such step says it all.
    if let Some(first) = (1..steps.len()).find(|&i| steps[i].unit.is_none()) {
        // It can come before the cycle. All of the cycle is in its state.
        steps.truncate(first + 1);
        loop_start = first - 1;
        around.truncate(1);
    }
    let mut leave_out: Vec<u32> = steps[loop_start + 1..]
        .iter()
        .filter_map(|step| step.unit)
        .collect();
    let taken = leave_out.clone();
    if ex.runtime_error.is_some() {
        // No line for a step that can only hit an error here.
        let mut works = vec![false; m.units.len()];
        for &s in &around {
            let cut = g.cut_units(s).filter(|&(_, fails)| !fails);
            let steps = g.out(s).iter().map(|e| e.unit).chain(cut.map(|cut| cut.0));
            for u in steps.filter(|&u| u != STUTTER) {
                works[u as usize] = true;
            }
        }
        leave_out.extend((0..).zip(works).filter(|(_, works)| !works).map(|(u, _)| u));
    }
    // Units with a step that changes something.
    let mut moves = vec![false; m.units.len()];
    for &s in &around {
        let steps = g.out_range(s).filter(|&ei| dues.changing(ei));
        let steps = steps.map(|ei| g.edges[ei as usize].unit);
        for u in steps.chain(g.cut_units(s).map(|cut| cut.0)) {
            moves[u as usize] = true;
        }
    }
    let waiting = unforced(
        m,
        Cycle {
            states: around.len(),
            taken: &taken,
            leave_out: &leave_out,
            moves: &moves,
            paid: &paid,
            possible: &|i, possible| dues.enabled(around[i], possible),
            asked: &|i, unit, promise| dues.asked(around[i], unit, promise as u32),
            pays: &|unit, promise| {
                let due = (m.units.len() + promise) as u32;
                let mut own = repeated.iter().filter(|&&ei| step_of(g, ei).0 == unit);
                own.any(|&ei| dues.pays(ei, due))
            },
        },
    );
    Verdict::Fails(Trace {
        steps,
        loop_start: Some(loop_start),
        failure: None,
        waiting,
        wait_cycle: vec![],
    })
}

/// What [`check_ltl`] takes for a formula: automaton, frame and key.
pub(crate) type Rule<'a> = (&'a Buchi, usize, (usize, usize));

/// What it takes to build a product, for each node and step, and to evaluate a
/// very simple condition that needs both ends of a step (see [`effort`]).
const BUILD: u64 = 4;
const EVALUATE: u64 = 100;

/// What it takes to evaluate the conditions of some automata in a graph of this
/// `size`, and for all: also to build each product and to search it once for
/// each group. An automaton has a number of nodes, and the [`cost`] of each of
/// its conditions that needs both ends of a step. The rest can take more.
fn estimate(size: u64, automata: &[(u64, Vec<u64>)], groups: u64) -> (u64, u64) {
    let (mut conditions, mut rest) = (0u64, 0);
    for (nodes, costs) in automata {
        for &cost in costs {
            conditions = conditions.saturating_add(size.saturating_mul(cost));
        }
        rest += size * nodes * (BUILD + groups);
    }
    (conditions, conditions.saturating_add(rest))
}

/// How many values a set has that does not depend on the state, such as
/// `1..N - 1`. `None` if that is not clear at once.
fn items(m: &Model, set: &E) -> Option<u64> {
    // Only what is quick to evaluate: no large sets on the way.
    let constant = |e: &E| {
        let mut simple = true;
        crate::visit::walk(e, &mut |e| {
            simple &= match &e.k {
                K::Lit(_) | K::Set(_) | K::List(_) | K::Tuple(_) | K::Neg(_) => true,
                K::Binary(op, ..) => *op != BinaryOp::Range,
                _ => false,
            }
        });
        simple.then(|| eval_const(m, e, &mut vec![]).ok()).flatten()
    };
    // A constant definition consists of its value.
    let set = match &set.k {
        K::Call(def, _) => &m.defs[*def as usize].body,
        _ => set,
    };
    if let K::Binary(BinaryOp::Range, first, last) = &set.k {
        return match (constant(first)?, constant(last)?) {
            (Value::Int(a), Value::Int(b)) => {
                Some(b.saturating_sub(a).saturating_add(1).max(0) as u64)
            }
            _ => None,
        };
    }
    match constant(set)? {
        Value::Set(items) => Some(items.len() as u64),
        Value::List(items) => Some(items.len() as u64),
        _ => None,
    }
}

/// So many definitions may call each other in a condition.
const CALLS: usize = 5;

/// What a condition consists of, with the definitions that it calls.
#[derive(Clone, Copy)]
struct Parts {
    /// How many expressions there are.
    count: u64,
    /// How many values the constants and ranges in it have.
    values: u64,
    /// How often each is evaluated at most: as if each set was gone through
    /// inside of all the others, and none was empty.
    times: u64,
}

/// `None` if it is not clear from the text, because it goes through a set that
/// depends on the state, for example.
fn parts(m: &Model, condition: &E, calls: usize) -> Option<Parts> {
    let part = |values, times| Parts {
        count: 0,
        values,
        times,
    };
    // A range after `in` is not built, so it has no values.
    let mut compared: Vec<*const E> = vec![];
    let mut all = Some(part(0, 1));
    crate::visit::walk(condition, &mut |e| {
        if let K::Binary(BinaryOp::In | BinaryOp::NotIn, _, set) = &e.k {
            if matches!(set.k, K::Binary(BinaryOp::Range, ..)) {
                compared.push(&**set);
            }
        }
        let more = match &e.k {
            _ if compared.contains(&(e as *const E)) => Some(part(0, 1)),
            K::Quant { domain, binds, .. } | K::Comprehension { domain, binds, .. } => {
                items(m, domain)
                    .map(|items| part(0, items.max(1).saturating_pow(binds.len() as u32)))
            }
            K::Binary(BinaryOp::Range, ..) => items(m, e).map(|items| part(items, 1)),
            K::Lit(value) => Some(part(value::size(value) as u64, 1)),
            K::Call(def, _) => {
                let body = &m.defs[*def as usize].body;
                calls.checked_sub(1).and_then(|calls| parts(m, body, calls))
            }
            // The result of a fold can grow with each item.
            K::Fold { .. }
            | K::Enabled(..)
            | K::Builtin(
                Builtin::Range
                | Builtin::Powerset
                | Builtin::Maps
                | Builtin::Closure
                | Builtin::Reachable
                | Builtin::JoinSets
                | Builtin::JoinLists
                | Builtin::JoinMaps,
                _,
            ) => None,
            _ => Some(part(0, 1)),
        };
        all = all.zip(more).map(|(all, more)| Parts {
            count: all.count.saturating_add(more.count).saturating_add(1),
            values: all.values.saturating_add(more.values),
            times: all.times.saturating_mul(more.times),
        });
    });
    all
}

/// What it takes to evaluate a condition (see [`effort`]) in states with so
/// many `values`: as if each part of it read all that there are.
fn cost(m: &Model, condition: &E, values: u64) -> Option<u64> {
    let parts = parts(m, condition, CALLS)?;
    let each = parts.values.saturating_add(values);
    let all = parts.count.saturating_mul(parts.times).saturating_mul(each);
    Some(all.saturating_add(EVALUATE))
}

/// So many states show how large they are.
const SAMPLES: usize = 100;

/// The fairness of each unit and promise without which some of `rules`, which
/// all hold, would fail: each of `groups` in turn gets as little as possible.
/// The others keep theirs. Takes the steps that it looks at from `left`, and is `None` if
/// there are more, or if it is not clear how long a condition takes that needs
/// both ends of a step: it is evaluated again, also where the check did not
/// need it.
pub(crate) fn needed_fairness(
    m: &Model,
    ex: &Exploration,
    rules: &[Rule<'_>],
    groups: &[Vec<usize>],
    workers: usize,
    left: &mut u64,
) -> Option<Vec<Fairness>> {
    let g = &ex.graph;
    let size = g.states.len() + g.edges.len();
    // Some states, from the first to the last ones, stand for all of them.
    let some = (0..g.states.len()).step_by(g.states.len().div_ceil(SAMPLES).max(1));
    let sizes = some.map(|s| g.state(s as u32).iter().map(value::size).sum::<usize>());
    let values = sizes.max().unwrap_or(0) as u64;
    // What is too much is not even started.
    let mut automata = Vec::new();
    for (b, _, key) in rules {
        let conds = &ex.conds.of[key];
        let costs: Option<Vec<u64>> = match letters(&b.atoms, conds) {
            Letters::Progress => Some(vec![]),
            _ => {
                let atoms = b.atoms.iter().zip(conds);
                let again = atoms.filter(|(_, cond)| cond.is_none());
                again.map(|(atom, _)| cost(m, atom, values)).collect()
            }
        };
        automata.push((b.nodes.len() as u64, costs?));
    }
    let (conditions, all) = estimate(size as u64, &automata, groups.len() as u64);
    left.checked_sub(all)?;
    *left -= conditions;
    let dues = Dues::new(m, ex, workers).ok()?;
    let mut all = Vec::new();
    for &(b, frame, key) in rules {
        let p = build_product(m, Stay::Anywhere(left), ex, &dues, (b, frame, key), workers).ok()?;
        let scratch = Scratch::new(&p);
        all.push((b, p, scratch));
    }
    // `None` if nothing is left.
    let mut hold = |fair: &[Fairness]| {
        let found = all.iter_mut().any(|(b, p, scratch)| {
            fair_component(fair, &dues, b, p, None, scratch, left).is_some()
        });
        (*left != 0).then_some(!found)
    };
    let mut fair = dues.fairness.clone();
    for group in groups {
        for less in [Fairness::Unfair, Fairness::Weak] {
            let mut with = fair.clone();
            for &u in group {
                with[u] = less;
            }
            if with == fair {
                break;
            }
            if hold(&with)? {
                fair = with;
                break;
            }
        }
    }
    Some(fair)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn some_formulas_are_plainly_always_true() {
        let mut a = Arena::default();
        let [t, f, x, y] = [F::True, F::False, F::Atom(0), F::NotAtom(0)].map(|x| a.add(x));
        let all = [
            (F::And(t, t), true),
            (F::And(t, x), false),
            (F::And(y, t), false),
            (F::Or(x, t), true),
            (F::Or(t, y), true),
            (F::Or(x, f), false),
            (F::Next(t), true),
            (F::Next(x), false),
            (F::U(f, t), true),
            (F::U(t, x), false),
            (F::R(f, t), true),
            (F::R(t, y), false),
        ];
        for (formula, expected) in all {
            let i = a.add(formula);
            assert_eq!(a.always_true(i), expected, "{formula:?}");
        }
        assert!(a.always_true(t) && ![f, x, y].iter().any(|&i| a.always_true(i)));
    }

    /// A rule that a run has broken for good fails at every limit of a search.
    #[test]
    fn a_run_can_break_a_rule_before_the_search_ends() {
        for limit in ["explore only where x < 2", "max depth 2", "int in 0..2"] {
            let src = format!(
                "var x: int = 0\naction Up:\n    x += 1\n\
                 expect \"r\": (eventually (x == 5)) and (always (x < 2))\n\
                 expect \"open\": (eventually (x == 5)) and (always (x < 3))\n\
                 check:\n    {limit}\n"
            );
            let report = crate::check(&src).unwrap().remove(0);
            let Verdict::Fails(t) = &report.results[0].verdict else {
                panic!("{limit}");
            };
            assert_eq!((t.steps.len(), t.loop_start), (3, None), "{limit}");
            assert_eq!(t.failure.as_deref(), Some(BROKEN), "{limit}");
            let open = &report.results[1].verdict;
            assert!(matches!(open, Verdict::Holds), "{limit}");
        }
    }

    /// Nothing says what comes after a step that a limit or an error leaves out.
    #[test]
    fn no_run_stays_where_a_step_is_left_out() {
        let steps = "action Up:\n    x += 1\n";
        let list = "action Up:\n    l = append(l, 0)\n    x = 2\n";
        for (var, steps, end) in [
            ("x: int = 0", steps, "check:\n    int in 0..2\n"),
            ("x: 0..2 = 0", steps, ""),
            (
                "x: 0..2 = 2\nvar l: list of 0..0 = [0 for i in 0..999]",
                list,
                "",
            ),
        ] {
            let src = format!(
                "var {var}\n{steps}\
                 expect \"a\": always (x == 2 implies next (last step is Up))\n\
                 expect \"b\": always (x == 2 implies next (x != 2 or last step is Up))\n\
                 expect \"c\": next (next (next (next (last step is Up))))\n{end}"
            );
            let report = crate::check(&src).unwrap().remove(0);
            for r in &report.results[..3] {
                assert!(matches!(r.verdict, Verdict::Holds), "{var}: {}", r.name);
            }
        }
    }

    #[test]
    fn what_breaks_a_rule_can_be_inside_of_it() {
        let src = "var x: 0..5 = 0\naction Up:\n    when x < 5\n    x += 1\n\
            expect \"0\": always (x == 1 implies (eventually (x == 5)) and (always (x < 2)))\n\
            expect \"1\": always ((not (was x == 1)) or (eventually (always false)) or x == 1)\n\
            check:\n    deadlock off\n    explore only where x < 2\n";
        let report = crate::check(src).unwrap().remove(0);
        for r in &report.results[..2] {
            let Verdict::Fails(t) = &r.verdict else {
                panic!("{}", r.name);
            };
            assert_eq!((t.steps.len(), t.loop_start), (3, None), "{}", r.name);
        }
    }

    #[test]
    fn the_estimate_adds_up_the_automata() {
        assert_eq!(estimate(10, &[(3, vec![])], 5), (0, 30 * 9));
        let two = [(3, vec![]), (2, vec![100, 7])];
        assert_eq!(estimate(10, &two, 5), (1070, 1070 + 50 * 9));
        assert_eq!(estimate(10, &[(1, vec![u64::MAX])], 5).1, u64::MAX);
    }

    #[test]
    fn a_condition_costs_as_much_as_it_goes_through() {
        let of = |condition: &str| {
            let mut src = "const Few = {1, 2, 3}\nvar x: 0..2 = 0\n\
                def twice(a: int) = a + x\ndef d1 = x\n\
                def Two = 1..2\ndef upto(a: int) = 1..a\n"
                .to_string();
            for i in 2..=6 {
                src += &format!("def d{i} = d{}\n", i - 1);
            }
            src += &format!("action Up:\n    x = 1\nexpect \"r\": eventually ({condition})\n");
            let parsed = qedo_core::parse(&src).model;
            let m = crate::compile::compile(&src, &parsed).unwrap().remove(0);
            let Check::Ltl(f) = &m.properties[0].instances[0].check else {
                panic!("a temporal rule");
            };
            cost(&m, &negated_automaton(f).atoms[0], 7)
        };
        let of = |condition: &str| of(condition).map(|cost| cost - EVALUATE);
        // Each part reads the seven values of a state.
        assert_eq!(of("x != was x"), Some(4 * 7));
        // `Few` and what is in it are four more.
        assert_eq!(of("some i in Few: i == was x"), Some(6 * 3 * 11));
        assert_eq!(of("some i, j in Few: i == j + was x"), Some(8 * 9 * 11));
        let nested = "some i in Few: some j in Few: i == j + was x";
        assert_eq!(of(nested), Some(10 * 9 * 15));
        assert_eq!(of("some i in {1, 2, 2}: i == was x"), Some(9 * 2 * 10));
        assert_eq!(of("some i in [1, 2, 2]: i == was x"), Some(9 * 3 * 10));
        // Two numbers and the five of the range.
        assert_eq!(of("some i in 2..6: i == was x"), Some(8 * 5 * 14));
        assert_eq!(of("some i in 2..7 - 1: i == was x"), Some(10 * 5 * 15));
        assert_eq!(of("was x in 2..1"), Some(6 * 9));
        assert_eq!(of("was x in 1..9000000000000000000"), Some(6 * 9));
        assert_eq!(of("was x not in 1..x"), Some(6 * 8));
        assert_eq!(of("was x in Two"), Some((4 + 1) * 10));
        let empty = "(some i in 2..1: i == 1) or (some i in Few: i == was x)";
        assert_eq!(of(empty), Some(14 * 3 * 14));
        // With the parts of the definition.
        assert_eq!(of("was x == twice(1)"), Some((5 + 3) * 8));
        assert_eq!(of("was x == d5"), Some((4 + 5) * 7));
        assert_eq!(of("some i in Two: i == was x"), Some((6 + 1) * 2 * 10));
        for unclear in [
            "some i in 0..x: i == was x",
            "some i in {x, 1}: i == was x",
            "some i in {1} | (1..3): i == was x",
            "some i in upto(2): i == was x",
            "was x == d6",
            "was x == 1 and enabled Up",
            "{was x} in powerset({1, 2})",
            "{1: was x} in maps({1}, Few)",
            "(fold s from 0 for i in Few: s + i) == was x",
            "was x in {i + j for i in Few for j in Few}",
        ] {
            assert_eq!(of(unclear), None);
        }
    }

    #[test]
    fn effort_counts_nodes_steps_and_units() {
        // Three steps of node 0, none of node 1, two of node 2.
        let p = Product {
            nodes: vec![(0, 0), (1, 0), (2, 0)],
            succ: vec![(0, 0), (1, 1), (2, 2), (0, 3), (2, 4)],
            succ_start: vec![0, 3, 3, 5],
            parent: vec![],
            init_count: 1,
        };
        assert_eq!(effort(&p, None, 7), 5 + 3);
        assert_eq!(effort(&p, None, 24), 5 + 3 * 4);
        assert_eq!(effort(&p, Some(&[1, 2]), 16), 2 + 2 * 3);
    }

    #[test]
    fn only_mixed_or_other_step_atoms_need_cached_masks() {
        let progress = E {
            k: K::LastStep(Box::new(EventPat::Progress)),
            span: Default::default(),
        };
        let state = E {
            k: K::Global(0),
            span: Default::default(),
        };
        let action = E {
            k: K::LastStep(Box::new(EventPat::Step {
                who: Who::Top,
                name: 0,
            })),
            span: Default::default(),
        };
        assert_eq!(letters(&[action], &[None]), Letters::CachedEdges);
        assert_eq!(
            letters(std::slice::from_ref(&progress), &[None]),
            Letters::Progress
        );
        assert_eq!(
            letters(std::slice::from_ref(&state), &[Some(0)]),
            Letters::State
        );
        assert_eq!(
            letters(&[state, progress], &[Some(0), None]),
            Letters::CachedEdges
        );
    }

    #[test]
    fn full_and_restricted_searches_keep_cycle_order() {
        // 0 leads to a cycle 1 <-> 3, then to a self-loop at 2 and a sink 4.
        let p = Product {
            nodes: vec![(0, 0); 5],
            succ: vec![(1, 0), (3, 0), (2, 0), (4, 0), (1, 0), (2, 0)],
            succ_start: vec![0, 1, 2, 4, 6, 6],
            parent: Vec::new(),
            init_count: 1,
        };
        let mut pos = Vec::new();
        let full = sccs(&p, None, &mut pos);
        assert_eq!(full, vec![vec![2], vec![3, 1]]);
        assert!(pos.is_empty());
        assert_eq!(sccs(&p, Some(&[1, 2, 3]), &mut pos), full);
        assert_eq!(sccs(&p, Some(&[1, 3]), &mut pos), vec![vec![3, 1]]);
        assert!(sccs(&p, Some(&[0, 1, 4]), &mut pos).is_empty());
        assert!(pos.iter().all(|&i| i == u32::MAX));
    }

    #[test]
    fn dense_product_row_preserves_first_discovery_order() {
        let mut row = ProductRow::Sparse(FxHashMap::default());
        assert_eq!(row.intern(7, 0, 8), 0);
        assert!(matches!(row, ProductRow::Sparse(_)));
        assert_eq!(row.intern(7, 1, 8), 0);
        assert_eq!(row.intern(3, 4, 8), 4);
        assert_eq!(row.intern(7, 5, 8), 0);
        assert!(matches!(row, ProductRow::Dense(_)));
        assert_eq!(row.intern(3, 5, 8), 4);
        assert_eq!(row.intern(0, 5, 8), 5);
        assert_eq!(row.intern(0, 6, 8), 5);
    }
}
