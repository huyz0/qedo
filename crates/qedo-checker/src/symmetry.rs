//! Symmetry reduction: copies of an actor, and names such as `red` and
//! `green`, that nothing in the model tells apart are interchangeable, so
//! states that differ only in which one is which behave the same. Each state
//! is replaced by one representative of its class (its canonical form), which
//! can cut the number of states by up to N! for N copies.
//!
//! The analysis is conservative. A group of copies is used only when:
//!
//! - the actor has two or more copies, written `A[i]` (not `actor A in S`,
//!   not a pool, not a single actor);
//! - nothing names one copy (`A[1]`, a literal copy, `for each p in A` in a
//!   property), reads a copy's `id` outside the direct ring successor
//!   `A[me.id mod N + 1]`, or binds one in an event pattern;
//! - nothing depends on the order of copies: comparisons (`<`), `min`,
//!   `max`, `first`, `last`, `values`, list comprehensions and `for` loops
//!   are fine only where the values involved cannot hold copies, or where a
//!   comprehension goes through a list that is written there (`[a, b]`);
//! - every copy has the same steps, and the initial states are closed under
//!   swapping copies or, for a ring, rotating them;
//! - temporal rules observe only state labels and fairness obligations
//!   that stay fixed under every permutation. Event patterns are excluded.
//!
//! Names form a group when swapping any two of them changes no type, constant
//! or initial state. So a name that the model writes by itself (`light == red`)
//! is in no group, and neither is one whose order counts or one that is the
//! key of an actor (`actor A in {ana, ben}`).
//!
//! Safety results (invariants, `possible`, `always possible`, `conserved`,
//! deadlock, runtime errors) are the same with and without reduction, since
//! they hold of a state exactly when they hold of every state in its class.
//! Traces are turned back into real runs by replaying them (see
//! [`real_run`]).

use crate::exec::{successors, Outcome};
use crate::explore::{self, Hit, Trace, TraceStep};
use crate::ignored::same;
use crate::infer;
use crate::ir::*;
use crate::ty::Ty;
use crate::value::{Sym, Value};
use qedo_core::ast::{BinaryOp, QuantKind};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// The most permutations tried when looking for the smallest form of a
/// state; beyond this the copies are only sorted, which still reduces (each
/// state stays in its class) but may keep more than one form of a class.
const MAX_CANDIDATES: usize = 720;

/// What the members of a group are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Of {
    /// The copies of this actor.
    Copies(u32),
    /// These names, sorted.
    Names(Vec<Sym>),
}

impl Of {
    /// The number of `v` in the group, if it is a member.
    fn member(&self, v: &Value) -> Option<usize> {
        match (self, v) {
            (Of::Copies(a), Value::Actor(b, c)) if a == b => Some(*c as usize),
            (Of::Names(all), Value::Sym(s)) => all.binary_search(s).ok(),
            _ => None,
        }
    }

    /// Member number `i`.
    fn value(&self, i: u32) -> Value {
        match self {
            Of::Copies(a) => Value::Actor(*a, i),
            Of::Names(all) => Value::Sym(all[i as usize]),
        }
    }
}

/// One set of interchangeable copies or names.
#[derive(Clone, Debug)]
pub struct Group {
    /// Only cyclic shifts preserve the successor relation.
    ring: bool,
    pub of: Of,
    /// How many members it has.
    pub size: u32,
    /// Runs of slots owned by each copy: copy `c` owns
    /// `base + c * stride .. base + c * stride + len`.
    segs: Vec<(u32, u32, u32)>,
    /// Units that are the same step of different copies.
    orbits: Vec<Vec<u32>>,
    /// Other slots that may hold members (e.g. a global `holder: A`).
    refs: Vec<u32>,
}

/// The symmetry used to reduce a model.
#[derive(Clone, Debug)]
pub struct Symmetry {
    pub groups: Vec<Group>,
    /// Slots that hold lists kept sorted (channels that reorder).
    sorted: Vec<bool>,
    /// Slots that are not part of a state's identity (`ignore x`). The last
    /// one is that of [`with_kept`].
    ignored: Vec<bool>,
}

/// What the analysis found: the symmetry to use, and what to tell the user.
pub struct Found {
    pub symmetry: Option<Symmetry>,
    pub note: Option<String>,
}

/// Finds the copies of actors and the names that are interchangeable in `m`,
/// given its initial states.
pub fn detect(m: &Model, init: &[Vec<Value>]) -> Found {
    let mut cands: Vec<u32> = (0..m.actors.len() as u32)
        .filter(|&a| {
            let x = &m.actors[a as usize];
            x.copies >= 2 && x.keys.is_none() && !x.single && !x.pool
        })
        .collect();
    // Names that no variable can hold make no states that are alike.
    let mut held = Held::default();
    m.slots.iter().for_each(|slot| held.of_type(&slot.ty));
    if cands.is_empty() && held.names.len() < 2 {
        return Found {
            symmetry: None,
            note: None,
        };
    }
    let mut scan = Scan::new(m);
    scan.model();
    cands.retain(|a| !scan.all && !scan.broken.contains(a));
    let copies = cands.into_iter().map(|a| {
        let mut g = group(m, a);
        g.ring = scan.rings.contains(&a);
        g
    });
    let names = scan.names.classes(held.names).into_iter();
    let groups: Vec<Group> = copies
        .chain(names.map(|all| group_of_names(m, all)))
        .collect();
    let sorted = (0..=m.slots.len())
        .map(|s| {
            m.channels.iter().any(|ch| {
                ch.delivery == Delivery::Reorder
                    && (ch.base as usize..(ch.base + ch.instances) as usize).contains(&s)
            })
        })
        .collect();
    let ignored = m.settings.ignored();
    let ignored = (0..=m.slots.len() as Slot).map(|s| ignored.contains(&s));
    let mut sym = Symmetry {
        groups,
        sorted,
        ignored: ignored.collect(),
    };
    if m.settings.view().is_some() {
        for g in &mut sym.groups {
            g.refs.push(m.slots.len() as u32);
        }
    }
    // Rotation generates a cyclic group. Adding a swap generates all permutations.
    let set: HashSet<&[Value]> = init.iter().map(|s| s.as_slice()).collect();
    let mut gi = 0;
    while gi < sym.groups.len() {
        let n = sym.groups[gi].size;
        let swap: Vec<u32> = (0..n)
            .map(|c| [1, 0].get(c as usize).copied().unwrap_or(c))
            .collect();
        let rot: Vec<u32> = (0..n).map(|c| (c + 1) % n).collect();
        let closed = init.iter().all(|s| {
            let stays = |p: &[u32]| set.contains(sym.permute(gi, s, p).as_slice());
            stays(&rot) && (sym.groups[gi].ring || stays(&swap))
        });
        if closed {
            gi += 1;
        } else {
            sym.groups.remove(gi);
        }
    }
    if sym.groups.is_empty() {
        return Found {
            symmetry: None,
            note: None,
        };
    }
    let mut temporal = false;
    let unsupported = m
        .properties
        .iter()
        .flat_map(|p| &p.instances)
        .any(|i| match &i.check {
            Check::Never(_) | Check::Witness(_) => true,
            Check::Ltl(_) => {
                temporal = true;
                let mut step = false;
                crate::visit::check(&i.check, &mut |e| {
                    step |= explore::step_sensitive(&m.defs, e)
                });
                step || !m.promises.is_empty()
                    || m.settings.ignores()
                    || m.settings.engine != Engine::Explore
            }
            _ => false,
        });
    // A path through classes can be lifted one edge at a time. For the
    // lifted path to be fair, each fair unit must keep its identity, even
    // when the permutation changes at every step.
    let eligible = |g: &Group| {
        !temporal
            || g.orbits
                .iter()
                .flatten()
                .all(|&u| m.units[u as usize].fairness == Fairness::Unfair)
    };
    if unsupported || !sym.groups.iter().any(eligible) {
        let names = describe(m, &sym.groups);
        return Found {
            symmetry: None,
            note: Some(format!(
                "symmetry: {names} are interchangeable, but symmetry reduction was not used because the model has properties about runs (liveness or event patterns). `symmetry off` checks the same and drops this note."
            )),
        };
    }
    sym.groups.retain(eligible);
    let names = describe(m, &sym.groups);
    if sym.groups.iter().any(|g| g.ring) {
        return Found {
            note: Some(format!("symmetry: {names} are interchangeable. The checker uses rotational symmetry for rings (`symmetry off` checks every state).")),
            symmetry: Some(sym),
        };
    }
    let of_names = |g: &Group| matches!(g.of, Of::Names(_));
    let one = match (
        sym.groups.iter().any(of_names),
        sym.groups.iter().all(of_names),
    ) {
        (false, _) => "copy",
        (true, true) => "name",
        (true, false) => "one",
    };
    // With more, `canon` can keep more than one state of a class.
    let few = |g: &Group| {
        let members: Vec<_> = (0..g.size).map(|c| vec![c]).collect();
        orders_of(&members) <= MAX_CANDIDATES
    };
    let once = sym.groups.len() == 1 && few(&sym.groups[0]);
    let checked = if once {
        "were checked once"
    } else {
        "were not all checked"
    };
    Found {
        note: Some(format!(
            "symmetry: {names} are interchangeable, so states that differ only in which {one} is which {checked} (`symmetry off` checks every one)."
        )),
        symmetry: Some(sym),
    }
}

/// At most this many names of a group are written out.
const SHOWN: usize = 4;

/// `a, b and c`.
pub(crate) fn list(all: &[String]) -> String {
    match all {
        [one] => one.clone(),
        [first @ .., last] => format!("{} and {last}", first.join(", ")),
        [] => String::new(),
    }
}

/// The members of the groups, for people: ``the copies of `A`, and the names
/// `red` and `green` ``.
fn describe(m: &Model, groups: &[Group]) -> String {
    let mut actors = vec![];
    let mut parts = vec![];
    for g in groups {
        match &g.of {
            Of::Copies(a) if g.ring => {
                parts.push(format!("the rotations of `{}`", m.actors[*a as usize].name))
            }
            Of::Copies(a) => actors.push(format!("`{}`", m.actors[*a as usize].name)),
            Of::Names(all) => {
                let shown = if all.len() > SHOWN { SHOWN - 1 } else { SHOWN };
                let names = all.iter().take(shown);
                let mut names: Vec<_> = names.map(|s| format!("`{}`", m.syms.name(*s))).collect();
                if all.len() > shown {
                    names.push(format!("{} more", all.len() - shown));
                }
                parts.push(format!("the names {}", list(&names)));
            }
        }
    }
    if !actors.is_empty() {
        parts.insert(0, format!("the copies of {}", actors.join(", ")));
    }
    parts.join(", and ")
}

/// A group of names, and the slots that may hold them.
fn group_of_names(m: &Model, names: Vec<Sym>) -> Group {
    // No local of a process holds one in a state: a `pick` or `let` is gone at
    // the next `then`, and a `for` through names tells them apart.
    let refs = (0..m.slots.len() as u32)
        .filter(|s| {
            let mut held = Held::default();
            held.of_type(&m.slots[*s as usize].ty);
            names.iter().any(|n| held.names.contains(n))
        })
        .collect();
    Group {
        ring: false,
        size: names.len() as u32,
        of: Of::Names(names),
        segs: vec![],
        orbits: vec![],
        refs,
    }
}

/// The slots and steps of each copy of actor `a`.
fn group(m: &Model, a: u32) -> Group {
    let x = &m.actors[a as usize];
    let mut segs = vec![(x.base, x.stride, x.stride)];
    if let Some((base, n)) = x.frame {
        segs.push((base, n, n));
    }
    for ch in &m.channels {
        if ch.per == Some(a) {
            segs.push((ch.base, 1, 1));
        }
    }
    let per_copy: Vec<Vec<u32>> = (0..x.copies)
        .map(|c| {
            (0..m.units.len() as u32)
                .filter(|&u| m.units[u as usize].owner == Some((a, c)))
                .collect()
        })
        .collect();
    // Copies of one actor are compiled from the same declaration, so they
    // have the same steps in the same order.
    let k = per_copy[0].len();
    debug_assert!(per_copy.iter().all(|us| us.len() == k));
    let orbits = (0..k)
        .map(|i| per_copy.iter().map(|us| us[i]).collect())
        .collect();
    let owned: HashSet<u32> = (0..x.copies).flat_map(|c| copy_slots(&segs, c)).collect();
    let refs = (0..m.slots.len() as u32)
        .filter(|s| !owned.contains(s))
        .filter(|&s| {
            let mut held = Held::default();
            held.of_type(&m.slots[s as usize].ty);
            held.actors.contains(&a)
        })
        .collect();
    Group {
        ring: false,
        of: Of::Copies(a),
        size: x.copies,
        segs,
        orbits,
        refs,
    }
}

/// The slots copy `c` owns, segment by segment, in the same order for
/// every copy.
fn copy_slots(segs: &[(u32, u32, u32)], c: u32) -> impl Iterator<Item = u32> + '_ {
    segs.iter()
        .flat_map(move |&(base, stride, len)| (0..len).map(move |k| base + c * stride + k))
}

/// How the model uses names.
#[derive(Default)]
struct NameUse {
    /// Those that are told apart from all others.
    apart: HashSet<Sym>,
    /// Something may tell any of them apart.
    all: bool,
    /// The constants and types that hold names. Swapping two names that are
    /// alike changes none of them.
    values: HashSet<Value>,
}

impl NameUse {
    /// The groups of two or more of `names` that are alike. If swapping `a`
    /// and `b` changes nothing, and neither does swapping `b` and `c`, then
    /// this is true of `a` and `c` too. So comparing with one of each is enough.
    fn classes(&self, names: HashSet<Sym>) -> Vec<Vec<Sym>> {
        if self.all {
            return vec![];
        }
        let mut names: Vec<Sym> = names.difference(&self.apart).copied().collect();
        names.sort_unstable();
        // Where each name is used.
        let mut used: HashMap<Sym, Vec<&Value>> = HashMap::new();
        for v in &self.values {
            let mut held = Held::default();
            held.of(v);
            for name in held.names {
                used.entry(name).or_default().push(v);
            }
        }
        let alike = |a: Sym, b: Sym| {
            let of = Of::Names(vec![a, b]);
            let uses = [a, b].into_iter().filter_map(|s| used.get(&s));
            let mut uses = uses.flatten();
            uses.all(|v| rename(v, &of, &[1, 0], false).is_none_or(|w| w == **v))
        };
        let mut classes: Vec<Vec<Sym>> = vec![];
        for name in names {
            match classes.iter_mut().find(|c| alike(c[0], name)) {
                Some(class) => class.push(name),
                None => classes.push(vec![name]),
            }
        }
        classes.retain(|c| c.len() > 1);
        classes
    }
}

/// The actors whose copies something may hold, and the names.
#[derive(Default)]
struct Held {
    actors: HashSet<u32>,
    names: HashSet<Sym>,
    /// Nobody knows, so it may be any.
    any: bool,
}

/// The type of what a set, list or map of type `t` goes through. A variable
/// may have one of several constant collections: then what any of them holds.
/// What an empty one goes through does not exist, so any type is true of it.
fn members(t: Ty) -> Option<Ty> {
    let Ty::OneOf(all) = &t else {
        return infer::element_ty(t);
    };
    let mut held: Vec<Value> = vec![];
    for v in all.iter() {
        match v {
            Value::Set(s) => held.extend(s.iter().cloned()),
            Value::List(l) => held.extend(l.iter().cloned()),
            Value::Map(m) => held.extend(m.keys().cloned()),
            _ => return None,
        }
    }
    Some(match held.is_empty() {
        true => Ty::Int,
        false => Ty::OneOf(Arc::new(held.into_iter().collect())),
    })
}

/// Walks the model, marking actors whose copies it tells apart, and names.
struct Scan<'a> {
    m: &'a Model,
    broken: HashSet<u32>,
    rings: HashSet<u32>,
    program: Option<u32>,
    names: NameUse,
    /// Something tells copies of every actor apart (e.g. `.id`).
    all: bool,
    /// The types of locals, where they are plain to see.
    types: HashMap<Local, Ty>,
    /// The calls of each definition, by the types of their arguments. A body is
    /// looked at once for each.
    calls: Vec<Vec<Vec<Option<Ty>>>>,
    /// Those that wait for that.
    waiting: Vec<(u32, Vec<Option<Ty>>)>,
    /// If somebody asks for them, see [`owners`].
    owners: Option<Owners>,
    /// The actor whose program is looked at, for that.
    me: Option<u32>,
    /// What was looked at, for that.
    seen: HashSet<*const E>,
}

/// The types of `q` for each `q.x` in a model, by its address: one for each way
/// that the definition around it is called.
pub(crate) type Owners = HashMap<*const E, Vec<Option<Ty>>>;

/// The actor that program `i` belongs to.
fn actor_of(m: &Model, i: u32) -> Option<u32> {
    let mut units = m.units.iter();
    let unit = units.find(|u| matches!(u.kind, UnitKind::Program { prog, .. } if prog == i));
    let of = |a: &Actor| a.process.as_ref().is_some_and(|p| p.prog == i);
    match unit {
        Some(unit) => Some(unit.owner?.0),
        None => (0..).zip(&m.actors).find(|(_, a)| of(a)).map(|(a, _)| a),
    }
}

pub(crate) fn owners(m: &Model) -> Owners {
    let mut scan = Scan::new(m);
    scan.owners = Some(Owners::new());
    scan.model();
    // Whatever else reads variables, such as the conditions of `fair` lines: a
    // place that is left out would hide what it calls a definition with.
    scan.types.clear();
    let defs: HashSet<*const E> = m.defs.iter().map(|d| &d.body as _).collect();
    crate::visit::model(m, &mut |e, _| {
        if !scan.seen.contains(&(e as *const E)) && !defs.contains(&(e as *const E)) {
            scan.expr(e);
        }
    });
    scan.bodies();
    scan.owners.unwrap_or_default()
}

/// Whether a value of type `t` can be or have a copy of an actor.
pub(crate) fn may_have_copies(t: &Ty) -> bool {
    let mut held = Held::default();
    held.of_type(t);
    held.copies()
}

/// After this many different calls of one definition, nothing is known of its
/// arguments. One that calls itself could go on forever.
const MOST_CALLS: usize = 8;

/// Nor of an argument or a `let` whose type has more parts: `f((x, x))` in
/// `f(x)` doubles them each time, and so does `let b = (a, a)` after `let a = (x, x)`.
const MOST_PARTS: usize = 200;

/// Whether `t` has at most `left` parts, which it takes away from there.
fn few_parts(t: &Ty, left: &mut usize) -> bool {
    let Some(rest) = left.checked_sub(1) else {
        return false;
    };
    *left = rest;
    match t {
        Ty::Bool | Ty::Int | Ty::Range(..) | Ty::Actor { .. } => true,
        Ty::OneOf(all) => all.iter().all(|v| few_values(v, left)),
        Ty::Set(t) | Ty::List(t, _) | Ty::Optional(t) => few_parts(t, left),
        Ty::Map(k, v, _) => few_parts(k, left) && few_parts(v, left),
        Ty::Tuple(ts) => ts.iter().all(|t| few_parts(t, left)),
        Ty::Either(e) => e.types.iter().all(|t| few_parts(t, left)),
        Ty::Record(fs) => fs.iter().all(|(_, t)| few_parts(t, left)),
        Ty::Union(vs) => {
            let mut fields = vs.iter().flat_map(|(_, fs)| fs.iter());
            fields.all(|(_, t)| few_parts(t, left))
        }
    }
}

/// The same for the parts of a value.
fn few_values(v: &Value, left: &mut usize) -> bool {
    let Some(rest) = left.checked_sub(1) else {
        return false;
    };
    *left = rest;
    match v {
        Value::Variant(_, xs) | Value::Tuple(xs) | Value::List(xs) => {
            xs.iter().all(|x| few_values(x, left))
        }
        Value::Record(fs) => fs.iter().all(|(_, x)| few_values(x, left)),
        Value::Set(s) => s.iter().all(|x| few_values(x, left)),
        Value::Map(m) => m
            .iter()
            .all(|(k, x)| few_values(k, left) && few_values(x, left)),
        Value::Bool(_) | Value::Int(_) | Value::None | Value::Sym(_) | Value::Actor(..) => true,
    }
}

impl<'a> Scan<'a> {
    fn new(m: &'a Model) -> Scan<'a> {
        Scan {
            m,
            broken: HashSet::new(),
            rings: HashSet::new(),
            program: None,
            names: NameUse::default(),
            all: false,
            types: HashMap::new(),
            calls: vec![vec![]; m.defs.len()],
            waiting: vec![],
            owners: None,
            me: None,
            seen: HashSet::new(),
        }
    }

    /// Notes a call of definition `id`. Which numbers they are makes no
    /// difference.
    fn call(&mut self, id: u32, args: &[E]) {
        let ty = |e: &E| {
            let ty = self.small_ty_of(e)?;
            let number = match &ty {
                Ty::OneOf(all) => all.iter().all(|v| matches!(v, Value::Int(_))),
                Ty::Range(..) => true,
                _ => false,
            };
            Some(if number { Ty::Int } else { ty })
        };
        let mut types: Vec<_> = args.iter().map(ty).collect();
        let known = &mut self.calls[id as usize];
        if known.len() >= MOST_CALLS {
            types.fill(None);
        }
        if !known.contains(&types) {
            known.push(types.clone());
            self.waiting.push((id, types));
        }
    }

    /// Looks at the bodies of the definitions that something calls.
    fn bodies(&mut self) {
        while let Some((id, types)) = self.waiting.pop() {
            let types = (0..).zip(types);
            self.types = types.filter_map(|(l, t)| Some((l, t?))).collect();
            self.expr(&self.m.defs[id as usize].body);
        }
    }

    fn model(&mut self) {
        let m = self.m;
        // Swapping the copies would need to swap those that they are keys of.
        for key in m.actors.iter().flat_map(|a| &a.keys).flatten() {
            let mut held = Held::default();
            held.of(key);
            self.apart(held);
        }
        for unit in &m.units {
            if let UnitKind::Ignore { names, .. } = &unit.kind {
                self.names.apart.extend(names);
            }
        }
        for (i, p) in (0..).zip(&m.programs) {
            self.types.clear();
            self.program = Some(i);
            if self.owners.is_some() {
                self.me = actor_of(m, i);
            }
            for ins in &p.code {
                match &ins.i {
                    I::ForInit(_, dom) => self.order(dom),
                    I::Send { chan, .. } => self.queue(chan.chan, chan.index.as_ref()),
                    I::Receive { chan, pat } => {
                        self.queue(chan.chan, chan.index.as_ref());
                        self.named(pat);
                    }
                    I::Match { pat, .. } => self.named(pat),
                    _ => {}
                }
                // A simulation takes a copy as often as its weight says.
                if let (I::Pick(_, _, Some(weights)), Engine::Simulate) =
                    (&ins.i, m.settings.engine)
                {
                    self.expr(weights);
                }
                self.binds(&ins.i);
                if self.owners.is_some() {
                    self.goes_through(&ins.i);
                }
                if let I::Assign { target, .. } = &ins.i {
                    if let Root::ActorVar(q, _) = &target.root {
                        self.owner(q);
                    }
                }
                crate::visit::instruction(&ins.i, &mut |e, _| self.expr(e));
            }
        }
        // Each expression from here on counts its locals from 0.
        self.types.clear();
        self.me = None;
        self.program = None;
        for slot in &m.slots {
            self.ty(&slot.ty);
            if let SlotInit::Var(Init::Value(e) | Init::AnyOf(e), _) = &slot.init {
                self.expr(e);
            }
        }
        for ch in &m.channels {
            self.ty(&ch.msg_ty);
        }
        for e in m
            .assumes
            .iter()
            .chain(&m.done_when)
            .chain(&m.pauses)
            .chain(&m.settings.constraint)
            .chain(&m.settings.step_limits)
            .chain(&m.settings.all_but)
        {
            self.expr(e);
        }
        for mon in &m.monitors {
            for h in &mon.handlers {
                self.event(&h.event);
            }
        }
        for p in &m.properties {
            for inst in &p.instances {
                crate::visit::check(&inst.check, &mut |e| self.expr(e));
                // Swapping copies keeps every condition true or false, but it
                // changes a value that names a copy.
                if let Check::Conserved(e) = &inst.check {
                    self.order(self.unfold(e));
                }
                if let Check::Never(p) | Check::Witness(p) = &inst.check {
                    for ev in &p.events {
                        self.event(ev);
                    }
                }
            }
        }
        self.bodies();
    }

    fn event(&mut self, p: &EventPat) {
        if let EventPat::Step { who, .. }
        | EventPat::Send { who, .. }
        | EventPat::Receive { who, .. } = p
        {
            if let Who::Bind(a, _) = who {
                self.broken.insert(*a);
            }
        }
        if let EventPat::Send { pat, .. } | EventPat::Receive { pat, .. } = p {
            self.named(pat);
        }
        crate::visit::event_pat(p, &mut |e| self.expr(e));
    }

    /// The names that a pattern writes by themselves.
    fn named(&mut self, p: &Pat) {
        if let Pat::Variant(name, parts) = p {
            if parts.is_empty() {
                self.names.apart.insert(*name);
            }
            parts.iter().for_each(|(_, p)| self.named(p));
        }
    }

    /// Tells all of these apart.
    fn apart(&mut self, held: Held) {
        if held.any {
            self.broken.extend(0..self.m.actors.len() as u32);
            self.names.all = true;
        }
        self.broken.extend(held.actors);
        self.names.apart.extend(held.names);
    }

    /// Types that single out some copies (`one of {A[1], A[2]}`).
    fn ty(&mut self, t: &Ty) {
        match t {
            Ty::OneOf(s) => self.lit(&Value::Set(Arc::new(s.as_ref().clone()))),
            Ty::Union(vs) => {
                let plain = vs.iter().filter(|(_, fs)| fs.is_empty());
                self.lit(&Value::set(plain.map(|(name, _)| Value::Sym(*name))));
                vs.iter()
                    .for_each(|(_, fs)| fs.iter().for_each(|(_, t)| self.ty(t)));
            }
            Ty::Record(fs) => fs.iter().for_each(|(_, t)| self.ty(t)),
            Ty::Tuple(ts) => ts.iter().for_each(|t| self.ty(t)),
            Ty::Either(e) => e.types.iter().for_each(|t| self.ty(t)),
            Ty::Set(t) | Ty::List(t, _) | Ty::Optional(t) => self.ty(t),
            Ty::Map(k, v, _) => {
                self.ty(k);
                self.ty(v);
            }
            Ty::Bool | Ty::Int | Ty::Range(..) | Ty::Actor { .. } => {}
        }
    }

    /// A constant that names some copies but not all breaks their group.
    fn lit(&mut self, v: &Value) {
        if let Value::Sym(name) = v {
            self.names.apart.insert(*name);
            return;
        }
        let mut held = Held::default();
        held.of(v);
        if !held.names.is_empty() {
            self.names.values.insert(v.clone());
        }
        for a in held.actors {
            let n = self.m.actors[a as usize].copies;
            if n < 2 {
                continue;
            }
            let swap: Vec<u32> = (0..n)
                .map(|c| [1, 0].get(c as usize).copied().unwrap_or(c))
                .collect();
            let rot: Vec<u32> = (0..n).map(|c| (c + 1) % n).collect();
            let same = |p: &[u32]| rename(v, &Of::Copies(a), p, false).is_none_or(|w| w == *v);
            if !(same(&swap) && same(&rot)) {
                self.broken.insert(a);
            }
        }
    }

    /// Something whose result depends on the order of the values of `e`.
    fn order(&mut self, e: &E) {
        let held = self.may_hold(e);
        self.apart(held);
    }

    /// Something that goes through `domain` one after the other. The items of a list that is
    /// written there (`for h in [f(x)]`) stand in the same order whatever their names are.
    fn one_by_one(&mut self, domain: &E) {
        match &domain.k {
            K::List(_) => {}
            K::Cond(_, yes, no) => {
                self.one_by_one(yes);
                self.one_by_one(no);
            }
            _ => self.order(domain),
        }
    }

    /// Something whose result depends on which of two values is larger. A copy
    /// compared with a number compares by kind of value, the same for every
    /// copy, and so does a name.
    fn compared(&mut self, a: &E, b: &E) {
        let (a, b) = (self.may_hold(a), self.may_hold(b));
        if a.copies() && b.copies() {
            self.broken.extend(a.actors.iter().chain(&b.actors));
            if a.any || b.any {
                self.broken.extend(0..self.m.actors.len() as u32);
            }
        }
        if a.some_names() && b.some_names() {
            self.names.all |= a.any || b.any;
            self.names.apart.extend(a.names.into_iter().chain(b.names));
        }
    }

    /// The body behind a definition. Its parameters have no plain type there.
    fn unfold(&self, mut e: &'a E) -> &'a E {
        // No deeper than there are definitions: one may call itself.
        for _ in &self.m.defs {
            let K::Call(id, _) = &e.k else { break };
            e = &self.m.defs[*id as usize].body;
        }
        e
    }

    /// The copies and names that the value of `e` may hold.
    fn may_hold(&self, e: &E) -> Held {
        let mut held = Held::default();
        match self.ty_of(e) {
            Some(t) => held.of_type(&t),
            None => held.any = true,
        }
        held
    }

    /// The same, unless it has very many parts.
    fn small_ty_of(&self, e: &E) -> Option<Ty> {
        let few = |t: &Ty| few_parts(t, &mut MOST_PARTS.clone());
        self.ty_of(e).filter(few)
    }

    /// The type of `e`, where it is plain to see.
    fn ty_of(&self, e: &E) -> Option<Ty> {
        if let (K::Me, Some(actor)) = (&e.k, self.me) {
            let copies = self.m.actors[actor as usize].copies;
            return Some(Ty::Actor { actor, copies });
        }
        infer::wide_ty_of(self.m, e, &|l| self.types.get(&l).cloned())
    }

    /// Notes the types of the locals that an instruction binds. Each local
    /// has one place that binds it. A `for` over copies already tells them
    /// apart, by its order.
    fn binds(&mut self, i: &I) {
        let (local, ty) = match i {
            I::Let(l, e) => (*l, self.small_ty_of(e)),
            I::Pick(l, e, _) => (*l, self.ty_of(e).and_then(members)),
            I::LetTuple(vars, e) => {
                let parts = self.ty_of(e).and_then(infer::part_types);
                return self
                    .types
                    .extend(vars.iter().copied().zip(parts.unwrap_or_default()));
            }
            I::Receive { chan, pat } => {
                let message = self.m.channels[chan.chan as usize].msg_ty.clone();
                return self.pattern(pat, message);
            }
            I::Match { value, pat, .. } => {
                if let Some(t) = self.ty_of(value) {
                    self.pattern(pat, t);
                }
                return;
            }
            _ => return,
        };
        self.types.extend(ty.map(|t| (local, t)));
    }

    /// Notes the types of the names of a `for`.
    fn goes_through(&mut self, i: &I) {
        match i {
            I::ForInit(iter, domain) => {
                let ty = self.small_ty_of(domain);
                self.know(*iter, ty);
            }
            I::ForNext { iter, vars, .. } => {
                let item = self.types.get(iter).cloned().and_then(members);
                let types = match vars.len() {
                    1 => item.map(|t| vec![t]),
                    _ => item.and_then(infer::part_types),
                };
                let types = types.into_iter().flatten();
                self.types.extend(vars.iter().copied().zip(types));
            }
            _ => {}
        }
    }

    fn pattern(&mut self, p: &Pat, t: Ty) {
        match (p, t) {
            (Pat::Bind(l), t) => {
                self.types.insert(*l, t);
            }
            (Pat::Variant(..), Ty::Optional(t)) => self.pattern(p, *t),
            (Pat::Variant(..), Ty::Either(e)) => {
                // With two of them, nothing is known of the parts.
                let mut some = e.types.iter().filter(|t| infer::may_match(self.m, t, p));
                if let (Some(t), None) = (some.next(), some.next()) {
                    self.pattern(p, t.clone());
                }
            }
            (Pat::Variant(name, parts), Ty::Union(variants)) => {
                let Some((_, fields)) = variants.iter().find(|(v, _)| v == name) else {
                    return;
                };
                for (i, p) in parts {
                    if let Some((_, t)) = fields.get(*i) {
                        self.pattern(p, t.clone());
                    }
                }
            }
            _ => {}
        }
    }

    /// A number for a copy (`inbox[1]`) means another copy after a swap.
    fn queue(&mut self, channel: u32, copy: Option<&E>) {
        let (Some(e), Some(a)) = (copy, self.m.channels[channel as usize].per) else {
            return;
        };
        let mut ty = self.ty_of(e);
        if let Some(Ty::Optional(t)) = ty {
            ty = Some(*t);
        }
        let is_copy = match ty {
            Some(Ty::Actor { .. }) => true,
            Some(Ty::OneOf(all)) => all.iter().all(|v| matches!(v, Value::Actor(..))),
            _ => matches!(self.unfold(e).k, K::Me),
        };
        if !is_copy {
            self.broken.insert(a);
        }
    }

    /// Notes the types of the names of a quantifier or comprehension; returns
    /// what was known of them before, to go back to when leaving their scope.
    fn go_through(&mut self, binds: &[Local], domain: &E) -> Vec<(Local, Option<Ty>)> {
        let ty = self.ty_of(domain).and_then(members);
        binds
            .iter()
            .map(|l| (*l, self.know(*l, ty.clone())))
            .collect()
    }

    /// Sets what is known of a local, and returns what was known before.
    fn know(&mut self, l: Local, ty: Option<Ty>) -> Option<Ty> {
        match ty {
            Some(ty) => self.types.insert(l, ty),
            None => self.types.remove(&l),
        }
    }

    /// Notes the type of `q` in `q.x`.
    fn owner(&mut self, q: &E) {
        if self.owners.is_some() {
            let ty = self.ty_of(q);
            let owners = self.owners.get_or_insert_default();
            owners.entry(q).or_default().push(ty);
        }
    }

    // Recognize the direct next-neighbor lookup on the current actor.
    // A numeric id used on its own still distinguishes the copies.
    fn successor(&self, actor: u32, index: &E) -> bool {
        let K::Binary(BinaryOp::Add, rem, one) = &index.k else {
            return false;
        };
        let K::Binary(BinaryOp::Mod, id, size) = &rem.k else {
            return false;
        };
        let K::Field(base, field) = &id.k else {
            return false;
        };
        self.program.and_then(|i| actor_of(self.m, i)) == Some(actor)
            && matches!(base.k, K::Me)
            && self.m.syms.name(*field) == "id"
            && matches!(size.k, K::Lit(Value::Int(n)) if n == i64::from(self.m.actors[actor as usize].copies))
            && matches!(one.k, K::Lit(Value::Int(1)))
    }

    fn expr(&mut self, e: &E) {
        if self.owners.is_some() {
            self.seen.insert(e);
        }
        if let K::Field(q, _) = &e.k {
            self.owner(q);
        }
        if let Some(v) = written_out(e) {
            return self.lit(&v);
        }
        match &e.k {
            K::Lit(v) => self.lit(v),
            K::ActorIndex(a, index) if self.owners.is_none() && self.successor(*a, index) => {
                self.rings.insert(*a);
                return;
            }
            K::ActorIndex(a, _) => {
                self.broken.insert(*a);
            }
            K::Field(_, f) if self.m.syms.name(*f) == "id" => self.all = true,
            K::Binary(BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge, a, b) => {
                self.compared(a, b)
            }
            K::Builtin(Builtin::Min | Builtin::Max, args) if args.len() == 2 => {
                self.compared(&args[0], &args[1])
            }
            K::Builtin(
                Builtin::Min | Builtin::Max | Builtin::First | Builtin::Last | Builtin::Values,
                args,
            ) => {
                if let Some(x) = args.first() {
                    let listy = matches!(self.ty_of(x), Some(Ty::List(..)))
                        && matches!(e.k, K::Builtin(Builtin::First | Builtin::Last, _));
                    if !listy {
                        self.order(x);
                    }
                }
            }
            K::Comprehension {
                kind: Comp::List,
                domain,
                ..
            } => self.one_by_one(domain),
            // The last of several values for a key counts.
            K::Comprehension {
                kind: Comp::Map,
                element,
                binds,
                domain,
                ..
            } if !matches!((&element.k, &binds[..]), (K::Local(key), [l]) if key == l)
                && !has_all(element, binds) =>
            {
                self.one_by_one(domain)
            }
            K::Queue(c, copy) => self.queue(*c, copy.as_deref()),
            // The order of the copies decides the result.
            K::Quant {
                kind: QuantKind::Choose,
                domain,
                ..
            }
            | K::Fold { domain, .. } => self.one_by_one(domain),
            // The first name is the key, so the last value of the others counts.
            K::Quant {
                kind: QuantKind::Map,
                binds,
                domain,
                ..
            } if binds.len() > 1 => self.one_by_one(domain),
            K::LastStep(p) | K::Enabled(p, _) => self.event(p),
            K::Call(id, args) => self.call(*id, args),
            _ => {}
        }
        let scoped = match &e.k {
            K::Quant { binds, domain, .. }
            | K::Comprehension { binds, domain, .. }
            | K::Fold { binds, domain, .. } => self.go_through(binds, domain),
            _ => vec![],
        };
        // Subexpressions, without `visit::walk` so binders are seen first.
        let mut subs: Vec<&E> = Vec::new();
        match &e.k {
            K::Lit(_) | K::Global(_) | K::Own { .. } | K::Local(_) | K::Me => {}
            K::LastStep(_) => {}
            K::Enabled(_, values) => subs.extend(values.iter().flatten()),
            K::Field(a, _)
            | K::Neg(a)
            | K::Not(a)
            | K::IsAt(a, _)
            | K::IsDone(a)
            | K::Expired(a)
            | K::Was(a)
            | K::ActorIndex(_, a) => subs.push(a),
            K::Index(a, b) | K::Binary(_, a, b) => subs.extend([&**a, &**b]),
            K::Queue(_, copy) => subs.extend(copy.as_deref()),
            K::Cond(a, b, c) => subs.extend([&**a, &**b, &**c]),
            K::Call(_, xs) | K::Builtin(_, xs) | K::Tuple(xs) | K::List(xs) | K::Set(xs) => {
                subs.extend(xs.iter())
            }
            K::Variant(_, xs) => {
                for (x, t) in xs {
                    subs.push(x);
                    self.ty(t);
                }
            }
            K::Record(xs) => {
                for (_, x, t) in xs {
                    subs.push(x);
                    self.ty(t);
                }
            }
            K::MapLit(kvs) => kvs.iter().for_each(|(k, v)| subs.extend([k, v])),
            K::Comprehension {
                element,
                value,
                domain,
                filter,
                ..
            } => {
                subs.extend([&**element, &**domain]);
                subs.extend(value.as_deref());
                subs.extend(filter.as_deref());
            }
            K::Quant {
                domain,
                filter,
                body,
                ..
            } => {
                subs.extend([&**domain, &**body]);
                subs.extend(filter.as_deref());
            }
            K::Fold {
                first,
                domain,
                filter,
                body,
                ..
            } => {
                subs.extend([&**first, &**domain, &**body]);
                subs.extend(filter.as_deref());
            }
        }
        for s in subs {
            self.expr(s);
        }
        for (l, before) in scoped {
            self.know(l, before);
        }
    }
}

/// The value of a set, list, tuple or map that is written out, such as
/// `{red, green}`. It can treat all names alike, though each part names one.
fn written_out(e: &E) -> Option<Value> {
    let part = |e: &E| match &e.k {
        K::Lit(v) => Some(v.clone()),
        _ => written_out(e),
    };
    let all = |parts: &[E]| parts.iter().map(part).collect::<Option<Vec<_>>>();
    match &e.k {
        K::Set(parts) => all(parts).map(Value::set),
        K::List(parts) => all(parts).map(Value::list),
        K::Tuple(parts) => all(parts).map(Value::tuple),
        K::MapLit(parts) => {
            let pairs = parts.iter().map(|(k, v)| part(k).zip(part(v)));
            pairs.collect::<Option<Vec<_>>>().map(Value::map)
        }
        _ => None,
    }
}

/// The actors some of whose copies appear in `v`.
pub(crate) fn actors_in(v: &Value, out: &mut HashSet<u32>) {
    leaves(v, &mut |x| {
        if let Value::Actor(a, _) = x {
            out.insert(*a);
        }
    });
}

/// Calls `f` with every value in `v` that has no parts.
fn leaves(v: &Value, f: &mut impl FnMut(&Value)) {
    match v {
        Value::Variant(_, xs) | Value::Tuple(xs) | Value::List(xs) => {
            xs.iter().for_each(|x| leaves(x, f))
        }
        Value::Record(fs) => fs.iter().for_each(|(_, x)| leaves(x, f)),
        Value::Set(s) => s.iter().for_each(|x| leaves(x, f)),
        Value::Map(m) => m.iter().for_each(|(k, x)| {
            leaves(k, f);
            leaves(x, f);
        }),
        Value::Bool(_) | Value::Int(_) | Value::None | Value::Sym(_) | Value::Actor(..) => f(v),
    }
}

impl Held {
    /// Adds what `v` holds.
    fn of(&mut self, v: &Value) {
        leaves(v, &mut |x| match x {
            Value::Actor(a, _) => {
                self.actors.insert(*a);
            }
            Value::Sym(s) => {
                self.names.insert(*s);
            }
            _ => {}
        });
    }

    /// Adds what a value of type `t` may hold.
    fn of_type(&mut self, t: &Ty) {
        match t {
            Ty::Actor { actor, .. } => {
                self.actors.insert(*actor);
            }
            Ty::OneOf(s) => s.iter().for_each(|x| self.of(x)),
            Ty::Union(vs) => {
                for (name, fields) in vs.iter() {
                    if fields.is_empty() {
                        self.names.insert(*name);
                    }
                    fields.iter().for_each(|(_, t)| self.of_type(t));
                }
            }
            Ty::Record(fs) => fs.iter().for_each(|(_, t)| self.of_type(t)),
            Ty::Tuple(ts) => ts.iter().for_each(|t| self.of_type(t)),
            Ty::Either(e) => e.types.iter().for_each(|t| self.of_type(t)),
            Ty::Set(t) | Ty::List(t, _) | Ty::Optional(t) => self.of_type(t),
            Ty::Map(k, v, _) => {
                self.of_type(k);
                self.of_type(v);
            }
            Ty::Bool | Ty::Int | Ty::Range(..) => {}
        }
    }

    fn copies(&self) -> bool {
        self.any || !self.actors.is_empty()
    }

    fn some_names(&self) -> bool {
        self.any || !self.names.is_empty()
    }
}

/// `v` with member `c` of a group renamed to `p[c]`; `None` when nothing
/// changes. `sort` re-sorts a list (a channel that reorders).
fn rename(v: &Value, of: &Of, p: &[u32], sort: bool) -> Option<Value> {
    match v {
        Value::Sym(_) | Value::Actor(..) => {
            let c = of.member(v)?;
            (p[c] as usize != c).then(|| of.value(p[c]))
        }
        Value::Bool(_) | Value::Int(_) | Value::None => None,
        Value::Variant(s, xs) => rename_all(xs, of, p).map(|xs| Value::Variant(*s, Arc::new(xs))),
        Value::Tuple(xs) => rename_all(xs, of, p).map(|xs| Value::Tuple(Arc::new(xs))),
        Value::List(xs) => rename_all(xs, of, p).map(|mut xs| {
            if sort {
                xs.sort();
            }
            Value::List(Arc::new(xs))
        }),
        Value::Record(fs) => {
            let i = fs
                .iter()
                .position(|(_, x)| rename(x, of, p, false).is_some())?;
            let mut out = fs.as_ref().clone();
            for (_, x) in &mut out[i..] {
                if let Some(y) = rename(x, of, p, false) {
                    *x = y;
                }
            }
            Some(Value::Record(Arc::new(out)))
        }
        Value::Set(s) => {
            let mut changed = false;
            let out: Vec<Value> = s
                .iter()
                .map(|x| match rename(x, of, p, false) {
                    Some(y) => {
                        changed = true;
                        y
                    }
                    None => x.clone(),
                })
                .collect();
            changed.then(|| Value::set(out))
        }
        Value::Map(m) => {
            let mut changed = false;
            let mut out: Vec<(Value, Value)> = m
                .iter()
                .map(|(k, x)| {
                    let k2 = rename(k, of, p, false);
                    let x2 = rename(x, of, p, false);
                    changed |= k2.is_some() || x2.is_some();
                    (
                        k2.unwrap_or_else(|| k.clone()),
                        x2.unwrap_or_else(|| x.clone()),
                    )
                })
                .collect();
            // A signature gives several copies one name. Which of their values
            // is kept must not depend on their order.
            out.sort();
            changed.then(|| Value::map(out))
        }
    }
}

fn rename_all(xs: &[Value], of: &Of, p: &[u32]) -> Option<Vec<Value>> {
    let i = xs.iter().position(|x| rename(x, of, p, false).is_some())?;
    let mut out = xs.to_vec();
    for x in &mut out[i..] {
        if let Some(y) = rename(x, of, p, false) {
            *x = y;
        }
    }
    Some(out)
}

impl Symmetry {
    /// Which copies and names are alike.
    pub(crate) fn members(&self) -> String {
        let groups = self.groups.iter().map(|g| (&g.of, g.size, g.ring));
        format!("{:?}", groups.collect::<Vec<_>>())
    }

    /// State `s` with the members of group `gi` renamed: copy `c` becomes
    /// copy `p[c]`, taking its slots along.
    pub fn permute(&self, gi: usize, s: &[Value], p: &[u32]) -> Vec<Value> {
        let g = &self.groups[gi];
        let mut out: Vec<Value> = Vec::with_capacity(s.len());
        for (i, v) in s.iter().enumerate() {
            out.push(rename(v, &g.of, p, self.sorted[i]).unwrap_or_else(|| v.clone()));
        }
        for c in 0..g.size {
            let to = p[c as usize];
            if to == c {
                continue;
            }
            for (from, into) in copy_slots(&g.segs, c).zip(copy_slots(&g.segs, to)) {
                let v = &s[from as usize];
                out[into as usize] =
                    rename(v, &g.of, p, self.sorted[from as usize]).unwrap_or_else(|| v.clone());
            }
        }
        out
    }

    /// What member `c` of group `gi` looks like in `s`, with itself renamed
    /// to member 0 and every other one to member 1: the same for a member and
    /// its image under any renaming.
    fn signature(&self, gi: usize, s: &[Value], c: u32) -> Vec<Value> {
        let g = &self.groups[gi];
        let p: Vec<u32> = (0..g.size).map(|x| u32::from(x != c)).collect();
        let mut out = Vec::new();
        let slots = copy_slots(&g.segs, c).chain(g.refs.iter().copied());
        for i in slots.filter(|&i| !self.ignored[i as usize]) {
            let v = &s[i as usize];
            out.push(rename(v, &g.of, &p, self.sorted[i as usize]).unwrap_or_else(|| v.clone()));
        }
        out
    }

    /// The values that are part of the identity of a state.
    fn seen<'a>(&'a self, s: &'a [Value]) -> impl Iterator<Item = &'a Value> {
        let all = s.iter().zip(&self.ignored);
        all.filter(|(_, &ignored)| !ignored).map(|(v, _)| v)
    }

    /// The representative of the class of `s`.
    pub fn canon(&self, m: &Model, s: Vec<Value>) -> Vec<Value> {
        let mut s = with_kept(m, s);
        for gi in 0..self.groups.len() {
            if let Some((_, t)) = self.canon_group(gi, &s) {
                s = t;
            }
        }
        s.truncate(m.slots.len());
        s
    }

    /// The same, and what each copy of each group is called there.
    fn canon_names(&self, m: &Model, s: Vec<Value>) -> (Vec<Value>, Names) {
        let mut s = with_kept(m, s);
        let mut names = self.same_names();
        for (gi, own) in names.iter_mut().enumerate() {
            if let Some((p, t)) = self.canon_group(gi, &s) {
                (*own, s) = (p, t);
            }
        }
        s.truncate(m.slots.len());
        (s, names)
    }

    fn same_names(&self) -> Names {
        self.groups.iter().map(|g| (0..g.size).collect()).collect()
    }

    /// The representative as far as group `gi` goes, and the names of its
    /// copies there. `None` if that is `s` itself.
    fn canon_group(&self, gi: usize, s: &[Value]) -> Option<(Vec<u32>, Vec<Value>)> {
        let n = self.groups[gi].size;
        if self.groups[gi].ring {
            // Compare only rotations, never reflections or arbitrary swaps.
            // Keep the winning permutation for replay in the original names.
            let mut p: Vec<_> = (0..n).collect();
            let mut best: Option<(Vec<u32>, Vec<Value>)> = None;
            for _ in 1..n {
                p.rotate_left(1);
                let t = self.permute(gi, s, &p);
                let current = best.as_ref().map_or(s, |(_, state)| state.as_slice());
                if self.seen(&t).lt(self.seen(current)) {
                    best = Some((p.clone(), t));
                }
            }
            return best;
        }
        let (mut order, unused) = self.used(gi, s);
        let sigs = order.iter().map(|&c| (c, self.signature(gi, s, c)));
        let sigs: HashMap<u32, Vec<Value>> = sigs.collect();
        order.sort_by(|x, y| sigs.get(x).cmp(&sigs.get(y)));
        // Runs of members that look alike: every order of each run is tried,
        // but no order twice of those that can change places in `s`.
        let mut runs: Vec<Vec<Vec<u32>>> = Vec::new();
        let mut count = 1usize;
        for run in order.chunk_by(|x, y| sigs.get(x) == sigs.get(y)) {
            let twins = self.twins(gi, s, run);
            count = count.saturating_mul(orders_of(&twins));
            runs.push(twins);
        }
        let place = |order: &[u32]| -> Vec<u32> {
            let mut p = vec![0; n as usize];
            for (pos, &c) in order.iter().chain(&unused).enumerate() {
                p[c as usize] = pos as u32;
            }
            p
        };
        if count == 1 || count > MAX_CANDIDATES {
            if order.iter().chain(&unused).copied().eq(0..n) {
                return None;
            }
            let p = place(&order);
            let t = self.permute(gi, s, &p);
            return Some((p, t));
        }
        let mut best: Option<(Vec<u32>, Vec<Value>)> = None;
        orders_of_runs(
            &mut runs,
            0,
            &mut Vec::with_capacity(order.len()),
            &mut |o| {
                let p = place(o);
                let t = self.permute(gi, s, &p);
                if best
                    .as_ref()
                    .is_none_or(|(_, b)| self.seen(&t).lt(self.seen(b)))
                {
                    best = Some((p, t));
                }
            },
        );
        best
    }

    /// The members that `s` tells something about, and those that it does not:
    /// names that no variable holds now. These are all alike.
    fn used(&self, gi: usize, s: &[Value]) -> (Vec<u32>, Vec<u32>) {
        let g = &self.groups[gi];
        if let Of::Copies(_) = g.of {
            return ((0..g.size).collect(), vec![]);
        }
        let mut found = vec![false; g.size as usize];
        for &slot in g.refs.iter().filter(|&&i| !self.ignored[i as usize]) {
            leaves(&s[slot as usize], &mut |v| {
                if let Some(c) = g.of.member(v) {
                    found[c] = true;
                }
            });
        }
        (0..g.size).partition(|&c| found[c as usize])
    }

    /// Splits members into those that can change places without any change to
    /// the identity of `s`.
    fn twins(&self, gi: usize, s: &[Value], run: &[u32]) -> Vec<Vec<u32>> {
        let mut twins: Vec<Vec<u32>> = vec![];
        for &x in run {
            let same = |y: u32| {
                let mut p: Vec<u32> = (0..self.groups[gi].size).collect();
                p.swap(x as usize, y as usize);
                self.seen(&self.permute(gi, s, &p)).eq(self.seen(s))
            };
            match twins.iter_mut().find(|t| same(t[0])) {
                Some(all) => all.push(x),
                None => twins.push(vec![x]),
            }
        }
        twins
    }

    /// Fired counts shared out over the copies of each step: a step taken by
    /// one copy stands for the same step of every copy, so each copy gets an
    /// equal share (at least one, if the step happened at all).
    pub fn share_fired(&self, fired: &mut [u64]) {
        for g in &self.groups {
            for orbit in &g.orbits {
                let total: u64 = orbit.iter().map(|&u| fired[u as usize]).sum();
                let n = orbit.len() as u64;
                for (i, &u) in orbit.iter().enumerate() {
                    let share = total / n + u64::from((i as u64) < total % n);
                    fired[u as usize] = if total > 0 { share.max(1) } else { 0 };
                }
            }
        }
    }
}

/// The state with what `ignore all but` keeps of it as one more value, as that
/// is what tells it apart. It is renamed like the others.
fn with_kept(m: &Model, mut s: Vec<Value>) -> Vec<Value> {
    if m.settings.view().is_some() {
        let kept = crate::ignored::kept(m, (&s[..]).into());
        // The step to a state without a value is an error.
        s.push(kept.and_then(Result::ok).unwrap_or(Value::None));
    }
    s
}

/// For each group, the new name of each copy.
type Names = Vec<Vec<u32>>;

/// Turns a trace through the graph of a model with symmetry reduction into a
/// real run. A state of the graph stands for all those with other names for the
/// copies. Of the last steps that lead to the same state, some may do nothing
/// that `rule` is about, so it is one that does. And some may be past a limit
/// of `explore only where`, so it is one within it, if there is one: the search
/// went on only after those.
///
/// Only that step can lead to a state with other values of ignored variables:
/// the search met the states before it by these steps.
pub fn real_run(m: &Model, sym: &Symmetry, t: &Trace, rule: Option<&Instance>) -> Trace {
    let rename = |names: &Names, s: &[Value]| {
        let all = names.iter().enumerate();
        all.fold(s.to_vec(), |s, (gi, p)| sym.permute(gi, &s, p))
    };
    let mut steps: Vec<TraceStep> = Vec::with_capacity(t.steps.len());
    let mut failure = t.failure.clone();
    // The state of the graph, and the names of its copies in the real run.
    let mut at: Vec<Value> = vec![];
    let mut names = sym.same_names();
    for (i, step) in t.steps.iter().enumerate() {
        if i == 0 {
            at = step.state.to_vec();
            steps.push(step.clone());
            continue;
        }
        let rule = rule.filter(|_| i + 1 == t.steps.len());
        let steps_from = |state: &[Value], units: std::ops::Range<usize>| {
            let mut all = vec![];
            for u in units {
                for o in successors(m, state, u) {
                    let Outcome::Next {
                        state: after,
                        events,
                        progress,
                    } = o
                    else {
                        continue;
                    };
                    if let Some(why) = found(m, t, rule, state, &after, &events, progress) {
                        let within = explore::followed_to(m, state, &after, &events, progress);
                        let step = TraceStep {
                            unit: Some(u as u32),
                            events,
                            state: after.into(),
                            at: step.at,
                        };
                        all.push((step, why, within));
                    }
                }
            }
            all
        };
        let real = steps_from(&steps[i - 1].state, 0..m.units.len());
        // The step that the search took, with the names here. It is needed
        // where the state of the graph depends on the names of the copies.
        let taken = |limited: bool| {
            let units = step.unit.map_or(0..0, |u| u as usize..u as usize + 1);
            let all = steps_from(&at, units).into_iter();
            let all = all.filter(move |(.., within)| *within || !limited);
            all.map(|(x, ..)| (rename(&names, &x.state), x.state))
        };
        // The step, what its state is in the graph, and the names there before
        // and after it.
        let next = |limited: bool, same: &dyn Fn(&[Value], &[Value]) -> bool| {
            let leads = |state: &[Value]| {
                let (stored, new) = sym.canon_names(m, state.to_vec());
                same(&stored, &step.state).then_some((stored, new))
            };
            let real = || real.iter().filter(|x| x.2 || !limited);
            let first =
                real().find_map(|x| Some((x.clone(), leads(&x.0.state)?, sym.same_names())));
            first.or_else(|| {
                taken(limited).find_map(|(here, there)| {
                    let x = real().find(|x| *x.0.state == *here)?;
                    Some((x.clone(), leads(&there)?, names.clone()))
                })
            })
        };
        // The other values of ignored variables count where they can.
        let either = |limited| {
            next(limited, &|a, b| a == b).or_else(|| next(limited, &|a, b| same(m, a, b)))
        };
        // Every step is found, since the search took it.
        let Some(((step, why, _), (stored, new), before)) = either(true).or_else(|| either(false))
        else {
            return t.clone();
        };
        failure = why.or(failure);
        steps.push(step);
        at = stored;
        for ((names, new), old) in names.iter_mut().zip(new).zip(before) {
            for (c, name) in new.into_iter().zip(old) {
                names[c as usize] = name;
            }
        }
    }
    Trace {
        steps,
        loop_start: t.loop_start,
        failure,
        wait_cycle: vec![],
        waiting: vec![],
    }
}

/// The error that a step makes in `rule`, if any. `None` if the step does not
/// do what `t` shows. Without a rule, every step will do.
pub(crate) fn found(
    m: &Model,
    t: &Trace,
    rule: Option<&Instance>,
    before: &[Value],
    after: &[Value],
    events: &[Event],
    progress: bool,
) -> Option<Option<String>> {
    let watched = rule.and_then(|r| Some((explore::watched(&r.check)?, r.frame)));
    let Some((cond, frame)) = watched else {
        return Some(None);
    };
    match explore::hit(m, cond, frame, before, after.into(), events, progress)? {
        Hit::Error(why) if t.failure.is_some() => Some(Some(why)),
        Hit::Triggered if t.failure.is_none() => Some(None),
        _ => None,
    }
}

/// In how many orders the members of these sets can stand, if those of one set
/// always stand in the same order.
fn orders_of(sets: &[Vec<u32>]) -> usize {
    let mut placed = 0;
    let mut count = 1usize;
    for set in sets {
        for k in 1..=set.len() {
            placed += 1;
            // Always a whole number: `placed` over `k`, so far.
            count = match count.checked_mul(placed) {
                Some(n) => n / k,
                None => return usize::MAX,
            };
        }
    }
    count
}

/// Calls `f` with every order of all members that keeps each run together, and
/// each set of a run in its order. `o` holds those that have a place.
fn orders_of_runs(
    runs: &mut Vec<Vec<Vec<u32>>>,
    r: usize,
    o: &mut Vec<u32>,
    f: &mut dyn FnMut(&[u32]),
) {
    let Some(run) = runs.get(r) else {
        return f(o);
    };
    if run.iter().all(|set| set.is_empty()) {
        return orders_of_runs(runs, r + 1, o, f);
    }
    for k in 0..run.len() {
        // The last one of a set first: any order will do.
        let Some(x) = runs[r][k].pop() else { continue };
        o.push(x);
        orders_of_runs(runs, r, o, f);
        o.pop();
        runs[r][k].push(x);
    }
}

/// Whether a key is a tuple with each of these names, so that different values
/// for them give different keys.
pub fn has_all(key: &E, names: &[Local]) -> bool {
    let K::Tuple(parts) = &key.k else {
        return false;
    };
    let is = |name: &Local| {
        parts
            .iter()
            .any(|p| matches!(p.k, K::Local(l) if l == *name))
    };
    names.iter().all(is)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ty::Keys;
    use qedo_core::ast::QuantKind;

    fn a(c: u32) -> Value {
        Value::Actor(0, c)
    }

    #[test]
    fn renaming_reaches_into_every_kind_of_value() {
        let p = [1, 0, 2];
        let other = Value::Actor(1, 0);
        let plain = [
            Value::Bool(true),
            Value::Int(3),
            Value::None,
            Value::Sym(4),
            other.clone(),
            a(2),
            Value::list(vec![a(2), other.clone()]),
            Value::set([a(2)]),
            Value::map([(a(2), Value::Int(1))]),
            Value::Record(Arc::new(vec![(1, a(2))])),
        ];
        for v in &plain {
            assert_eq!(rename(v, &Of::Copies(0), &p, false), None, "{v:?}");
        }
        let cases = [
            (a(0), a(1)),
            (
                Value::Variant(7, Arc::new(vec![Value::Int(1), a(1)])),
                Value::Variant(7, Arc::new(vec![Value::Int(1), a(0)])),
            ),
            (
                Value::tuple(vec![a(2), a(0)]),
                Value::tuple(vec![a(2), a(1)]),
            ),
            (
                Value::Record(Arc::new(vec![(1, Value::Int(0)), (2, a(0)), (3, a(1))])),
                Value::Record(Arc::new(vec![(1, Value::Int(0)), (2, a(1)), (3, a(0))])),
            ),
            (Value::set([a(0), a(2)]), Value::set([a(1), a(2)])),
            (
                Value::map([(a(0), Value::Int(5)), (Value::Int(9), a(1))]),
                Value::map([(a(1), Value::Int(5)), (Value::Int(9), a(0))]),
            ),
        ];
        for (v, want) in cases {
            assert_eq!(
                rename(&v, &Of::Copies(0), &p, false),
                Some(want.clone()),
                "{v:?}"
            );
            let mut seen = HashSet::new();
            actors_in(&v, &mut seen);
            assert_eq!(seen, HashSet::from([0]));
        }
        // A channel that reorders stays sorted.
        let q = Value::list(vec![a(0), a(1), a(2)]);
        assert_eq!(
            rename(&q, &Of::Copies(0), &p, false),
            Some(Value::list(vec![a(1), a(0), a(2)]))
        );
        assert_eq!(
            rename(&q, &Of::Copies(0), &p, true),
            Some(Value::list(vec![a(0), a(1), a(2)]))
        );
    }

    #[test]
    fn types_that_may_hold_copies() {
        let actor = Ty::Actor {
            actor: 2,
            copies: 3,
        };
        let holds = |t: Ty| {
            let mut held = Held::default();
            held.of_type(&t);
            held.actors.contains(&2)
        };
        assert!(holds(actor.clone()));
        assert!(holds(Ty::OneOf(Arc::new([Value::Actor(2, 0)].into()))));
        assert!(holds(Ty::Union(Arc::new(vec![(
            1,
            vec![(2, actor.clone())]
        )]))));
        assert!(holds(Ty::Record(Arc::new(vec![(1, actor.clone())]))));
        assert!(holds(Ty::Tuple(vec![Ty::Int, actor.clone()])));
        assert!(holds(Ty::either(vec![Ty::Int, actor.clone()])));
        assert!(holds(Ty::Set(Box::new(actor.clone()))));
        assert!(holds(Ty::List(Box::new(actor.clone()), 2)));
        assert!(holds(Ty::Optional(Box::new(actor.clone()))));
        assert!(holds(Ty::Map(
            Box::new(actor.clone()),
            Box::new(Ty::Int),
            Keys::All
        )));
        assert!(holds(Ty::Map(
            Box::new(Ty::Int),
            Box::new(actor),
            Keys::All
        )));
        for t in [
            Ty::Bool,
            Ty::Int,
            Ty::Range(0, 3),
            Ty::Set(Box::new(Ty::Int)),
        ] {
            assert!(!holds(t));
        }
    }

    const BASE: &str = "type Pt = { x: 0..3, y: 0..3 }
var n: 0..3 = 0
var pt: Pt = Pt { x: 0, y: 0 }
var holder: Client or none = none
var order: list of Client max 3 = []
var votes: map Client to 0..3 = map c in Client: 0

actor Client count 3:
    var v: 0..3 = 0
    action Go:
        when holder == none
        holder = me
";

    fn base() -> Model {
        model(BASE)
    }

    fn model(src: &str) -> Model {
        let parsed = qedo_core::parse(src);
        assert!(!parsed.has_errors(), "{:?}", parsed.diagnostics);
        crate::compile::compile(src, &parsed.model)
            .expect("compiles")
            .remove(0)
    }

    fn e(k: K) -> E {
        E::new(k, qedo_core::Span { start: 0, end: 0 })
    }

    fn b(k: K) -> Box<E> {
        Box::new(e(k))
    }

    fn global(m: &Model, name: &str) -> K {
        K::Global(m.slots.iter().position(|s| s.name == name).expect("a slot") as Slot)
    }

    #[test]
    fn plain_types_of_expressions() {
        let m = base();
        let mut scan = Scan::new(&m);
        scan.types.insert(7, Ty::Int);
        let int = Some(Ty::Int);
        let boolean = Some(Ty::Bool);
        let n = || global(&m, "n");
        let holder = || global(&m, "holder");
        let range = Some(Ty::Range(0, 3));
        let client = Some(Ty::Actor {
            actor: 0,
            copies: 3,
        });
        let bin = |op, x: K, y: K| K::Binary(op, b(x), b(y));
        let lit = |i| K::Lit(Value::Int(i));
        let list_of = |n| Value::list(vec![Value::Int(n)]);
        let cases: Vec<(K, Option<Ty>)> = vec![
            (n(), range.clone()),
            (K::Own { actor: 0, var: 0 }, range.clone()),
            (K::Local(7), int.clone()),
            (K::Local(8), None),
            (lit(1), Some(Ty::OneOf(Arc::new([Value::Int(1)].into())))),
            (K::Neg(b(holder())), int.clone()),
            (K::Not(b(holder())), boolean.clone()),
            (K::IsDone(b(holder())), boolean.clone()),
            (bin(BinaryOp::Mul, holder(), holder()), int.clone()),
            (bin(BinaryOp::Div, holder(), holder()), int.clone()),
            (bin(BinaryOp::Mod, holder(), holder()), int.clone()),
            (bin(BinaryOp::Sub, n(), holder()), int.clone()),
            (bin(BinaryOp::Sub, holder(), n()), int.clone()),
            // Taking the members of one set out of another.
            (bin(BinaryOp::Sub, holder(), holder()), None),
            (bin(BinaryOp::Add, n(), holder()), int.clone()),
            (bin(BinaryOp::Add, holder(), n()), int.clone()),
            (bin(BinaryOp::Add, holder(), holder()), None),
            (
                bin(BinaryOp::Range, holder(), holder()),
                Some(Ty::Set(Box::new(Ty::Int))),
            ),
            (bin(BinaryOp::Union, n(), n()), None),
            (bin(BinaryOp::Intersect, n(), n()), None),
            (bin(BinaryOp::Lt, holder(), holder()), boolean.clone()),
            (K::Builtin(Builtin::Len, vec![e(holder())]), int.clone()),
            (K::Builtin(Builtin::Abs, vec![e(holder())]), int.clone()),
            (
                K::Builtin(Builtin::Range, vec![e(n()), e(n())]),
                Some(Ty::List(Box::new(Ty::Int), usize::MAX)),
            ),
            (K::Builtin(Builtin::First, vec![e(n())]), None),
            (
                K::Field(b(global(&m, "pt")), m.syms.get("x").expect("x")),
                range.clone(),
            ),
            (
                K::Field(b(global(&m, "pt")), m.syms.get("v").expect("v")),
                None,
            ),
            (
                K::Field(b(holder()), m.syms.get("v").expect("v")),
                range.clone(),
            ),
            (K::ActorIndex(0, b(n())), client.clone()),
            (K::Index(b(global(&m, "votes")), b(holder())), range.clone()),
            (K::Index(b(global(&m, "order")), b(n())), client.clone()),
            (K::Index(b(n()), b(n())), None),
            (K::Was(b(n())), range.clone()),
            (K::Cond(b(holder()), b(n()), b(n())), range.clone()),
            (K::Cond(b(holder()), b(n()), b(lit(2))), int.clone()),
            (K::Cond(b(n()), b(holder()), b(n())), None),
            (K::Cond(b(n()), b(n()), b(K::Local(8))), None),
            (
                K::Quant {
                    kind: QuantKind::Count,
                    binds: vec![],
                    domain: b(holder()),
                    filter: None,
                    body: b(holder()),
                },
                int.clone(),
            ),
            (
                K::Quant {
                    kind: QuantKind::Sum,
                    binds: vec![],
                    domain: b(holder()),
                    filter: None,
                    body: b(holder()),
                },
                int.clone(),
            ),
            (
                K::Quant {
                    kind: QuantKind::Map,
                    binds: vec![],
                    domain: b(holder()),
                    filter: None,
                    body: b(holder()),
                },
                None,
            ),
            (
                K::Quant {
                    kind: QuantKind::All,
                    binds: vec![],
                    domain: b(holder()),
                    filter: None,
                    body: b(holder()),
                },
                boolean.clone(),
            ),
            (
                K::Quant {
                    kind: QuantKind::Choose,
                    binds: vec![],
                    domain: b(K::Binary(BinaryOp::Range, b(n()), b(n()))),
                    filter: None,
                    body: b(holder()),
                },
                int.clone(),
            ),
            // Lists that are written out make a list, not a set.
            (
                K::Binary(BinaryOp::Add, b(K::Lit(list_of(1))), b(K::Lit(list_of(2)))),
                Some(Ty::List(
                    Box::new(Ty::OneOf(Arc::new([Value::Int(1), Value::Int(2)].into()))),
                    usize::MAX,
                )),
            ),
        ];
        for (k, want) in cases {
            let x = e(k);
            assert_eq!(scan.ty_of(&x), want, "{x:?}");
        }
        let nothing = |held: Held| !held.copies() && !held.some_names();
        assert!(nothing(scan.may_hold(&e(K::Lit(Value::Int(1))))));
        let ones = Value::set([Value::Int(1)]);
        assert!(nothing(scan.may_hold(&e(K::Lit(ones)))));
        for one in [Value::Actor(0, 1), Value::Sym(4)] {
            assert!(!nothing(scan.may_hold(&e(K::Lit(one)))));
        }
        let copies = |k| {
            let held = scan.may_hold(&e(k));
            assert!(!held.any);
            held.actors
        };
        assert_eq!(copies(K::Lit(Value::Actor(0, 1))), HashSet::from([0]));
        assert!(nothing(scan.may_hold(&e(K::Local(7)))));
        assert_eq!(copies(holder()), HashSet::from([0]));
        assert!(scan.may_hold(&e(K::Local(8))).any);
        // Nothing above names a copy.
        scan.expr(&e(n()));
        assert!(!scan.all && scan.broken.is_empty());
    }

    /// Every part counts, of types and of values.
    #[test]
    fn parts_are_counted() {
        let parts = |t: &Ty| (1..50).find(|n| few_parts(t, &mut { *n }));
        let int = || Box::new(Ty::Int);
        let one = |v| Ty::OneOf(Arc::new([v].into()));
        let number = || Value::Int(1);
        let actor = Ty::Actor {
            actor: 0,
            copies: 2,
        };
        for (t, want) in [
            (Ty::Int, 1),
            (actor, 1),
            (Ty::Set(int()), 2),
            (Ty::List(int(), 3), 2),
            (Ty::Optional(int()), 2),
            (Ty::Map(int(), Box::new(Ty::Set(int())), Keys::All), 4),
            (Ty::Tuple(vec![Ty::Int, Ty::Bool, Ty::Int]), 4),
            (Ty::either(vec![Ty::Bool, Ty::Set(int())]), 4),
            (
                Ty::Record(Arc::new(vec![(1, Ty::Int), (2, Ty::Set(int()))])),
                4,
            ),
            (
                Ty::Union(Arc::new(vec![
                    (1, vec![(2, Ty::Int)]),
                    (3, vec![(4, Ty::Set(int()))]),
                ])),
                4,
            ),
            (one(Value::None), 2),
            (one(Value::set([number(), Value::Int(2)])), 4),
            (one(Value::list(vec![number(), number()])), 4),
            (one(Value::tuple(vec![number(), number()])), 4),
            (
                one(Value::Map(Arc::new(
                    [(number(), number())].into_iter().collect(),
                ))),
                4,
            ),
            (one(Value::Record(Arc::new(vec![(1, number())]))), 3),
        ] {
            assert_eq!(parts(&t), Some(want), "{t:?}");
        }
    }

    /// A name for a part of a message has the type from the kind of message that
    /// fits. If several do, nothing is known of it.
    #[test]
    fn a_pattern_for_one_of_several_types() {
        let m = model("actor P count 2:\n    var x: 0..1 = 0\n");
        let kind = |name, t| Ty::Union(Arc::new(vec![(name, vec![(9, t)])]));
        let dot = |t| kind(1, t);
        let several = Ty::either(vec![dot(Ty::Int), kind(2, Ty::Bool), Ty::Int]);
        let found = |name, t: Ty| {
            let mut scan = Scan::new(&m);
            scan.pattern(&Pat::Variant(name, vec![(0, Pat::Bind(5))]), t);
            scan.types.remove(&5)
        };
        assert_eq!(found(1, several.clone()), Some(Ty::Int));
        assert_eq!(found(2, several.clone()), Some(Ty::Bool));
        assert_eq!(found(3, several), None);
        let copy = Value::Variant(1, Arc::new(vec![Value::Actor(0, 1)]));
        let set = Ty::OneOf(Arc::new([copy].into()));
        for both in [vec![dot(Ty::Int), set.clone()], vec![set, dot(Ty::Int)]] {
            assert_eq!(found(1, Ty::either(both)), None);
        }
    }

    /// A value of unknown type may be a name or a copy, on either side.
    #[test]
    fn comparisons_with_an_unknown_value() {
        let m =
            model("actor P count 2:\n    var x: 0..1 = 0\nactor Q count 2:\n    var x: 0..1 = 0\n");
        let unknown = || e(K::Local(9));
        let compared = |a: &E, b: &E| {
            let mut scan = Scan::new(&m);
            scan.compared(a, b);
            (scan.names.all, scan.names.apart, scan.broken.len())
        };
        let copy = e(K::Lit(Value::Actor(0, 1)));
        let name = e(K::Lit(Value::Sym(4)));
        let named = (true, HashSet::from([4]), 0);
        assert_eq!(compared(&unknown(), &name), named);
        assert_eq!(compared(&name, &unknown()), named);
        assert_eq!(compared(&name, &name), (false, HashSet::from([4]), 0));
        let copied = (false, HashSet::new(), 2);
        assert_eq!(compared(&unknown(), &copy), copied);
        assert_eq!(compared(&copy, &unknown()), copied);
        assert_eq!(compared(&copy, &copy), (false, HashSet::new(), 1));
        assert_eq!(compared(&copy, &name), (false, HashSet::new(), 0));
        // What is known stays so when more is compared.
        let mut scan = Scan::new(&m);
        scan.compared(&unknown(), &name);
        scan.compared(&name, &name);
        assert!(scan.names.all);
    }

    /// Runs the analysis on one expression of the base model.
    fn breaks(k: K) -> (bool, HashSet<u32>) {
        let m = base();
        let mut scan = Scan::new(&m);
        scan.expr(&e(k));
        (scan.all, scan.broken)
    }

    #[test]
    fn what_tells_copies_apart() {
        let m = base();
        let holder = || global(&m, "holder");
        let n = || global(&m, "n");
        let two = |x: K, y: K| vec![e(x), e(y)];
        let none = (false, HashSet::new());
        let client = (false, HashSet::from([0]));
        assert_eq!(
            breaks(K::Builtin(Builtin::Max, two(holder(), holder()))),
            client
        );
        assert_eq!(breaks(K::Builtin(Builtin::Max, two(holder(), n()))), none);
        assert_eq!(breaks(K::Builtin(Builtin::Max, two(n(), holder()))), none);
        assert_eq!(
            breaks(K::Builtin(Builtin::Max, vec![e(global(&m, "order"))])),
            client
        );
        assert_eq!(
            breaks(K::Builtin(Builtin::First, vec![e(global(&m, "order"))])),
            none
        );
        assert_eq!(
            breaks(K::Builtin(Builtin::Min, vec![e(global(&m, "votes"))])),
            client
        );
        assert_eq!(
            breaks(K::Binary(BinaryOp::Lt, b(holder()), b(holder()))),
            client
        );
        assert_eq!(breaks(K::Binary(BinaryOp::Lt, b(holder()), b(n()))), none);
        assert_eq!(breaks(K::Binary(BinaryOp::Ge, b(n()), b(holder()))), none);
        let bind = EventPat::Step {
            who: Who::Bind(0, 3),
            name: 0,
        };
        assert_eq!(breaks(K::LastStep(Box::new(bind))), client);
        let any = EventPat::Step {
            who: Who::AnyCopy(0),
            name: 0,
        };
        assert_eq!(breaks(K::LastStep(Box::new(any))), none);
        let named = EventPat::Send {
            who: Who::Top,
            pat: Pat::Eq(e(K::ActorIndex(0, b(K::Lit(Value::Int(1)))))),
        };
        assert_eq!(breaks(K::Enabled(Box::new(named.clone()), vec![])), client);
        let take = |value: K| {
            let who = Who::Top;
            let step = EventPat::Step { who, name: 0 };
            let values = vec![None, Some(e(value))];
            breaks(K::Enabled(Box::new(step), values))
        };
        let first = K::ActorIndex(0, b(K::Lit(Value::Int(1))));
        assert_eq!((take(first), take(n())), (client.clone(), none.clone()));
        assert_eq!(breaks(K::LastStep(Box::new(named))), client);
        // The first copy that fits, and the order of a fold.
        let choose = |domain: E| K::Quant {
            kind: QuantKind::Choose,
            binds: vec![5],
            domain: b(domain.k),
            filter: None,
            body: b(K::Lit(Value::Bool(true))),
        };
        let fold = |first: K, domain: K, filter: K, body: K| K::Fold {
            result: 4,
            first: b(first),
            binds: vec![5],
            domain: b(domain),
            filter: Some(b(filter)),
            body: b(body),
        };
        let copies = || K::Set(vec![e(holder())]);
        let one = || K::ActorIndex(0, b(n()));
        assert_eq!(breaks(choose(e(copies()))), client);
        let numbers = K::Binary(BinaryOp::Range, b(n()), b(n()));
        assert_eq!(breaks(choose(e(numbers))), none);
        assert_eq!(breaks(fold(n(), copies(), n(), n())), client);
        assert_eq!(breaks(fold(n(), n(), n(), n())), none);
        assert_eq!(breaks(fold(one(), n(), n(), n())), client);
        assert_eq!(breaks(fold(n(), n(), one(), n())), client);
        assert_eq!(breaks(fold(n(), n(), n(), one())), client);
        // A binder over numbers is a number only inside its scope.
        let over_numbers = K::Quant {
            kind: QuantKind::All,
            binds: vec![5],
            domain: b(K::Builtin(Builtin::Range, vec![e(n()), e(n())])),
            filter: None,
            body: b(K::Binary(BinaryOp::Lt, b(K::Local(5)), b(K::Local(5)))),
        };
        assert_eq!(breaks(over_numbers.clone()), none);
        let after = K::Binary(
            BinaryOp::And,
            b(over_numbers),
            b(K::Binary(BinaryOp::Lt, b(K::Local(5)), b(K::Local(5)))),
        );
        assert_eq!(breaks(after).1.len(), 1);
    }

    #[test]
    fn types_and_constants_that_name_some_copies() {
        let m = base();
        let mut scan = Scan::new(&m);
        let all3 = Value::set([Value::Actor(0, 0), Value::Actor(0, 1), Value::Actor(0, 2)]);
        scan.lit(&all3);
        scan.ty(&Ty::OneOf(Arc::new(
            [Value::Actor(0, 0), Value::Actor(0, 1), Value::Actor(0, 2)].into(),
        )));
        assert!(scan.broken.is_empty());
        // Swapping the first two copies keeps {1, 2}, but rotating does not.
        scan.lit(&Value::set([Value::Actor(0, 0), Value::Actor(0, 1)]));
        assert_eq!(scan.broken, HashSet::from([0]));
        scan.broken.clear();
        // Rotating keeps a ring order, but swapping does not.
        let ring = Value::map([
            (Value::Actor(0, 0), Value::Actor(0, 1)),
            (Value::Actor(0, 1), Value::Actor(0, 2)),
            (Value::Actor(0, 2), Value::Actor(0, 0)),
        ]);
        scan.lit(&ring);
        assert_eq!(scan.broken, HashSet::from([0]));
        scan.broken.clear();
        let one = Ty::OneOf(Arc::new([Value::Actor(0, 1)].into()));
        for t in [
            Ty::Union(Arc::new(vec![(1, vec![(2, one.clone())])])),
            Ty::Record(Arc::new(vec![(1, one.clone())])),
            Ty::Tuple(vec![Ty::Int, one.clone()]),
            Ty::either(vec![Ty::Int, one.clone()]),
            Ty::Set(Box::new(one.clone())),
            Ty::Map(Box::new(one.clone()), Box::new(Ty::Int), Keys::All),
            Ty::Map(Box::new(Ty::Int), Box::new(one.clone()), Keys::All),
        ] {
            scan.ty(&t);
            assert_eq!(scan.broken, HashSet::from([0]), "{t:?}");
            scan.broken.clear();
        }
        // An actor with one copy has nothing to swap.
        let mut m1 = base();
        m1.actors[0].copies = 1;
        let mut scan = Scan::new(&m1);
        scan.lit(&Value::Actor(0, 0));
        assert!(scan.broken.is_empty());
    }

    #[test]
    fn every_order_within_runs_is_tried() {
        let tried = |mut runs: Vec<Vec<Vec<u32>>>| {
            let before = runs.clone();
            let mut seen = Vec::new();
            orders_of_runs(&mut runs, 0, &mut vec![], &mut |x| seen.push(x.to_vec()));
            assert_eq!(runs, before);
            let count = before.iter().map(|run| orders_of(run)).product::<usize>();
            assert_eq!(seen.len(), count);
            let distinct: HashSet<Vec<u32>> = seen.iter().cloned().collect();
            assert_eq!(distinct.len(), count);
            seen
        };
        let one = |x| vec![x];
        let seen = tried(vec![vec![one(0), one(1)], vec![one(2), one(3), one(4)]]);
        assert_eq!(seen.len(), 12);
        assert!(seen
            .iter()
            .all(|x| x[..2].contains(&0) && x[..2].contains(&1)));
        // Those of one set keep their order.
        let seen = tried(vec![vec![vec![0, 1, 2], vec![3, 4]]]);
        assert_eq!(seen.len(), 10);
        let place = |x: &[u32], c| x.iter().position(|&y| y == c);
        assert!(seen.iter().all(|x| place(x, 3) > place(x, 4)));
        assert_eq!(
            orders_of(&[(0..40).collect(), (40..80).collect()]),
            usize::MAX
        );
    }

    /// A saved search goes on only with the same groups.
    #[test]
    fn members_tell_groups_apart() {
        let of = |groups: Vec<(Of, u32)>| {
            let groups = groups.into_iter().map(|(of, size)| Group {
                ring: false,
                of,
                size,
                segs: vec![],
                orbits: vec![],
                refs: vec![],
            });
            let sym = Symmetry {
                groups: groups.collect(),
                sorted: vec![],
                ignored: vec![],
            };
            sym.members()
        };
        let names = |all: &[Sym]| (Of::Names(all.to_vec()), all.len() as u32);
        let all = [
            of(vec![names(&[1, 2])]),
            of(vec![names(&[1, 3])]),
            of(vec![names(&[1, 2]), names(&[3, 4])]),
            of(vec![(Of::Copies(1), 2)]),
            of(vec![(Of::Copies(1), 3)]),
        ];
        assert_eq!(HashSet::from(all.clone()).len(), all.len());
    }
}
