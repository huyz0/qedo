//! Running steps: every way a unit can move from one state to the next.
//!
//! A step writes only the slots it changes: its result is the state before
//! it plus a short list of replaced slots ([`Change`]), so trying a step
//! copies nothing, and storing the state after it copies the unchanged
//! slots' bytes in runs.

use crate::eval::{
    self, as_bool, as_int, elements, eval, match_event, set_local, Env, EvalError, St, R,
};
use crate::ir::*;
use crate::reads::{Part, Read, Reads};
use crate::ty::{needs_coercion, stands_for, Beyond, Keys, Misfit, Reach, Ty};
use crate::value::{Sym, Value};
use qedo_core::ast::AssignOp;
use qedo_core::Span;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::Arc;

/// One result of trying a unit in a state.
#[derive(Clone, Debug)]
pub enum Outcome {
    Next {
        state: Vec<Value>,
        events: Vec<Event>,
        progress: bool,
    },
    /// A runtime error, `fail` or failed `assert`.
    Error(EvalError),
    /// A value is beyond those that are explored; the step is skipped.
    Beyond(Beyond),
}

/// A slot replaced by a step, with its new value.
pub type Change = (u32, Value);

/// What a step did. A step that only has its own event (no messages)
/// needs no allocation.
#[derive(Clone, Debug, Default)]
pub(crate) struct Events {
    writes: Option<Box<Writes>>,
    own: Option<Event>,
    /// Every event, when there is more than the step's own.
    all: Vec<Event>,
}

impl Events {
    pub(crate) fn received(all: Vec<Event>) -> Self {
        Self {
            all,
            ..Self::default()
        }
    }

    pub fn as_slice(&self) -> &[Event] {
        if self.all.is_empty() {
            self.own.as_slice()
        } else {
            &self.all
        }
    }

    pub fn into_vec(self) -> Vec<Event> {
        if self.all.is_empty() {
            self.own.into_iter().collect()
        } else {
            self.all
        }
    }
}

/// [`Outcome`], with the state after the step given as the slots it changed
/// (each once).
#[derive(Clone, Debug)]
pub(crate) enum Step {
    Next {
        changes: Vec<Change>,
        events: Events,
        progress: bool,
        /// How often a simulation takes it: 1, unless a `pick` is weighted.
        share: f64,
        /// It goes past a limit on steps (`explore only where`), so nothing
        /// is followed after it.
        past: bool,
    },
    Error(EvalError),
    Beyond(Beyond),
}

/// Reused buffers, one set per thread, so trying a step does not ask the
/// allocator for memory each time.
pub(crate) mod pool {
    use super::Change;
    use crate::value::Value;
    use std::cell::RefCell;

    /// How many spare buffers of each kind a thread keeps.
    const KEEP: usize = 64;

    thread_local! {
        static VALUES: RefCell<Vec<Vec<Value>>> = const { RefCell::new(Vec::new()) };
        static CHANGES: RefCell<Vec<Vec<Change>>> = const { RefCell::new(Vec::new()) };
    }

    /// An empty buffer, reused when one is spare.
    pub fn take() -> Vec<Value> {
        VALUES.with(|f| f.borrow_mut().pop()).unwrap_or_default()
    }

    /// A buffer holding a copy of `s`.
    pub fn copy(s: &[Value]) -> Vec<Value> {
        let mut v = take();
        v.extend_from_slice(s);
        v
    }

    /// Hands a buffer back for reuse.
    pub fn give(mut v: Vec<Value>) {
        if v.capacity() == 0 {
            return;
        }
        v.clear();
        VALUES.with(|f| {
            let mut f = f.borrow_mut();
            if f.len() < KEEP {
                f.push(v);
            }
        });
    }

    /// A copy of `s` in a reused buffer.
    pub fn copy_changes(s: &[Change]) -> Vec<Change> {
        let mut v = CHANGES.with(|f| f.borrow_mut().pop()).unwrap_or_default();
        v.extend_from_slice(s);
        v
    }

    /// Hands a list of changes back for reuse.
    pub fn give_changes(mut v: Vec<Change>) {
        if v.capacity() == 0 {
            return;
        }
        v.clear();
        CHANGES.with(|f| {
            let mut f = f.borrow_mut();
            if f.len() < KEEP {
                f.push(v);
            }
        });
    }
}

/// Replaces slot `slot` in `changes` (adding it the first time).
fn put(changes: &mut Vec<Change>, slot: usize, v: Value) {
    match changes.iter_mut().find(|(s, _)| *s as usize == slot) {
        Some(c) => c.1 = v,
        None => changes.push((slot as u32, v)),
    }
}

/// The state `w` works on: its start with the changes so far. (A macro, so
/// it borrows only those two fields and the frame stays free to change.)
macro_rules! st {
    ($w:expr) => {
        St {
            base: $w.base,
            over: &$w.changes,
        }
    };
}

fn snapshot(
    m: &Model,
    writes: &Writes,
    state: St,
    notes: Reads,
    direct: bool,
    output: Value,
) -> Update {
    let mut inputs = vec![];
    let state = state.to_vec();
    let reads = notes.dependencies();
    let direct = match (direct, reads.first()) {
        (true, Some(Read::Slot(slot, _))) => m.slots[*slot].is_shared(),
        (true, Some(Read::Local(l, ..))) => {
            writes.locals.get(l).is_some_and(|source| source.direct)
        }
        _ => false,
    };
    for read in reads {
        match read {
            Read::Slot(slot, path) if m.slots[slot].is_shared() => {
                if let Some(value) = crate::waiting::part(m, &state, slot, &path) {
                    inputs.push(Snapshot { slot, path, value });
                }
            }
            Read::Local(l, v, path) => {
                if let Some(source) = writes.locals.get(&l) {
                    let mut alias = source.clone();
                    if let Some(part) = crate::waiting::project(m, &state, v, &path) {
                        alias.select(&path, part);
                    }
                    inputs.extend(alias.inputs);
                }
            }
            _ => {}
        }
    }
    let mut seen = std::collections::HashSet::new();
    inputs.retain(|input| seen.insert(input.clone()));
    Update {
        target: vec![],
        output,
        direct,
        inputs,
    }
}

// Only allocated for replay. The search does not store source locations on edges.
#[derive(Default, Clone, Debug)]
pub(crate) struct Writes {
    locals: BTreeMap<Local, Update>,
    pub lines: BTreeMap<usize, u32>,
    pub inputs: BTreeMap<usize, Vec<Update>>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Update {
    pub target: Vec<Part>,
    output: Value,
    direct: bool,
    pub inputs: Vec<Snapshot>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Snapshot {
    pub slot: usize,
    pub path: Vec<Part>,
    pub value: Value,
}

// Only a direct alias can narrow its source to a selected field or key.
// A computed value retains all the reads that actually contributed to it.
impl Update {
    fn select(&mut self, path: &[Part], value: Value) {
        if self.direct {
            if let Some(input) = self.inputs.first_mut() {
                input.path.extend_from_slice(path);
                input.value = value.clone();
            }
        }
        self.output = value;
    }

    /// Keep the parts of this assignment that the new target does not cover.
    /// Split only ancestors of a partial write, so whole copies remain cheap.
    pub fn keep(self, target: &[Part], out: &mut Vec<Self>) {
        if self.target.starts_with(target) {
            return;
        }
        if !target.starts_with(&self.target) {
            out.push(self);
            return;
        }
        let mut child = |part: Part, value: &Value| {
            let mut branch = self.clone();
            branch.target.push(part.clone());
            branch.output = value.clone();
            if self.direct {
                if let Some(source) = branch.inputs.first_mut() {
                    if source.value == self.output {
                        source.path.push(part);
                        source.value = value.clone();
                    }
                }
            }
            branch.keep(target, out);
        };
        match &self.output {
            Value::Map(map) => {
                for (key, value) in map.iter() {
                    child(Part::Index(key.clone()), value);
                }
            }
            Value::Record(fields) => {
                for (name, value) in fields.iter() {
                    child(Part::Field(*name), value);
                }
            }
            Value::List(items) | Value::Tuple(items) => {
                for (i, value) in items.iter().enumerate() {
                    child(Part::Index(Value::Int(i as i64)), value);
                }
            }
            _ => {}
        }
    }
}

struct Work<'s> {
    writes: Option<Box<Writes>>,
    /// The state before the step.
    base: &'s [Value],
    /// The slots written so far, each once.
    changes: Vec<Change>,
    frame: Vec<Value>,
    /// Events after the step's own (which [`Run::step`] holds).
    events: Vec<Event>,
    /// How many times `pick` has chosen so far.
    picks: usize,
    /// For [`Halt::late`]: `None` before a change that a local can come from.
    /// Only the step's own messages count, and only once it takes one.
    late: Option<Vec<Local>>,
}

impl<'s> Work<'s> {
    fn new(base: &'s [Value], frame: Vec<Value>) -> Work<'s> {
        Work {
            writes: None,
            base,
            changes: Vec::new(),
            frame,
            events: Vec::new(),
            picks: 0,
            late: None,
        }
    }

    fn replay(mut self, record: bool) -> Self {
        self.writes = record.then(Box::default);
        self
    }

    /// Sets slot `slot` to `v`.
    fn set(&mut self, slot: usize, v: Value) {
        put(&mut self.changes, slot, v);
    }

    /// Slot `slot`, to change in place.
    fn slot_mut(&mut self, slot: usize) -> &mut Value {
        let at = match self.changes.iter().position(|(s, _)| *s as usize == slot) {
            Some(p) => p,
            None => {
                self.changes.push((slot as u32, self.base[slot].clone()));
                self.changes.len() - 1
            }
        };
        &mut self.changes[at].1
    }

    /// A copy to explore one choice of a `pick` with.
    fn fork(&self) -> Work<'s> {
        Work {
            writes: self.writes.clone(),
            base: self.base,
            changes: pool::copy_changes(&self.changes),
            frame: pool::copy(&self.frame),
            events: self.events.clone(),
            picks: self.picks,
            late: self.late.clone(),
        }
    }
}

impl Drop for Work<'_> {
    fn drop(&mut self) {
        pool::give(std::mem::take(&mut self.frame));
        pool::give_changes(std::mem::take(&mut self.changes));
    }
}

/// A frame of `n` empty locals, in a reused buffer.
fn new_frame(n: usize) -> Vec<Value> {
    let mut f = pool::take();
    f.resize(n, Value::None);
    f
}

/// Where the path of an assignment starts.
enum Start<'a> {
    /// A slot and its name.
    Slot(usize, &'a str),
    /// What a name stands for: a copy may come later.
    Value(Value),
}

/// A synchronous message is visible only to the receiver being tried.
/// It never occupies a queue or becomes part of a reachable state.
#[derive(Clone, Copy)]
struct Offer<'a> {
    slot: usize,
    message: &'a Value,
    receiver: u32,
}

enum Sent {
    Blocked,
    Buffered,
    Rendezvous(usize, Value),
}

struct Run<'a> {
    offer: Option<Offer<'a>>,
    m: &'a Model,
    start: &'a [Value],
    me: Option<(u32, u32)>,
    prog: &'a Program,
    out: Vec<Step>,
    /// The step's own event, first in the events of every outcome.
    step: Option<Event>,
    progress: bool,
    /// Running a process step (so the end of the body ends the process).
    process: bool,
    /// Running a handler of a monitor, which may not change the model.
    monitor: bool,
    /// The events of the step, for monitor handlers (`last step is`).
    events: &'a [Event],
    reach: Reach,
    /// See [`Bounds::depth`].
    depth: u32,
    /// See [`Bounds::given`].
    given: &'a [Option<Value>],
    only: Option<Only<'a>>,
    patience: Option<&'a Patience<'a>>,
    /// Takes the places where the step stops, if somebody asks for them.
    halts: Option<&'a RefCell<Halts>>,
}

/// Which values a `pick` takes, when that is fewer than all.
#[derive(Clone, Copy)]
pub struct Only<'a> {
    /// Those to try, out of all, with how many choices the step made before.
    pub of: &'a dyn Fn(usize, Vec<Value>) -> Vec<Value>,
    /// Whether to try one more, after this many results of the step.
    pub more: &'a dyn Fn(usize) -> bool,
}

/// Says between the choices of a step whether to give up. Then the steps found
/// for the state are not all there are, and some may be wrong.
pub(crate) struct Patience<'a> {
    stop: &'a dyn Fn() -> bool,
    /// How many choices go by without a question.
    left: Cell<u32>,
    pub gave_up: Cell<bool>,
}

impl<'a> Patience<'a> {
    /// Asking costs about as much as a small choice, so most do not.
    const EVERY: u32 = 64;

    pub fn new(stop: &'a dyn Fn() -> bool) -> Self {
        Patience {
            stop,
            left: Cell::new(Self::EVERY),
            gave_up: Cell::new(false),
        }
    }

    /// Counts one more choice. Once true, it stays so.
    pub fn ends(&self) -> bool {
        let left = self.left.get();
        if left > 0 {
            self.left.set(left - 1);
            return false;
        }
        if !self.gave_up.get() {
            if !(self.stop)() {
                self.left.set(Self::EVERY);
                return false;
            }
            self.gave_up.set(true);
        }
        true
    }
}

/// Where a step stops because it is not possible: the instruction, with the
/// state so far and the locals.
#[derive(Clone, Debug)]
pub(crate) struct Halt {
    pub at: usize,
    pub state: Vec<Value>,
    pub frame: Vec<Value>,
    /// The slots that the step has written so far, also with the same value.
    pub wrote: Vec<u32>,
    /// The locals that it has set after it changed something they can come
    /// from.
    pub late: Vec<Local>,
}

/// Where the choices of a step stop.
#[derive(Default)]
pub(crate) struct Halts {
    pub all: Vec<Halt>,
    /// More choices stop at the places in `all`.
    pub more: bool,
}

/// So many choices of a step are kept.
const HALTS: usize = 100;

/// Every place where unit `u` stops in `state`.
pub(crate) fn halts(m: &Model, state: &[Value], u: usize) -> Halts {
    let halts = RefCell::default();
    let bounds = Bounds {
        halts: Some(&halts),
        ..Bounds::new(m)
    };
    unit_steps(m, state, u, bounds, &mut Vec::new());
    halts.into_inner()
}

/// What a step may do that differs between those who ask for it.
#[derive(Clone, Copy)]
struct Bounds<'a> {
    replay: bool,
    offer: Option<Offer<'a>>,
    reach: Reach,
    /// How many definitions and questions the one is in that asks for the step.
    depth: u32,
    /// An action runs this code instead of its own, from these locals.
    program: Option<(&'a Program, &'a [Value])>,
    /// An action takes these for its parameters, or every choice of them if
    /// there are none.
    args: &'a [Value],
    /// Of its first parameters, an action tries only what equals these.
    given: &'a [Option<Value>],
    only: Option<Only<'a>>,
    patience: Option<&'a Patience<'a>>,
    halts: Option<&'a RefCell<Halts>>,
}

impl<'a> Bounds<'a> {
    fn new(m: &Model) -> Self {
        Self::with_limits(m.settings.reach, None)
    }

    fn with_limits(reach: Reach, patience: Option<&'a Patience<'a>>) -> Self {
        Bounds {
            replay: false,
            offer: None,
            reach,
            depth: 0,
            program: None,
            args: &[],
            given: &[],
            only: None,
            patience,
            halts: None,
        }
    }

    fn ends(&self) -> bool {
        self.patience.is_some_and(Patience::ends)
    }
}

fn env<'a>(r: &'a Run<'a>, state: St<'a>) -> Env<'a> {
    Env {
        state,
        me: r.me,
        events: r.events,
        depth: Cell::new(r.depth),
        patience: r.patience,
        ..Env::new(r.m, r.start)
    }
}

/// The name of a message, for a copy of an `actor A in S` that of its element.
fn message_name(m: &Model, v: &Value) -> Option<Sym> {
    let key = match v {
        Value::Actor(a, c) => key_fn(m)(*a, *c),
        _ => None,
    };
    match key.as_ref().unwrap_or(v) {
        Value::Sym(s) | Value::Variant(s, _) => Some(*s),
        _ => None,
    }
}

/// The part of a variable that a path leads to.
fn part_at(
    en: &Env,
    slot: usize,
    path: &[PathStep],
    keys: &[Option<Value>],
    span: Span,
) -> R<Value> {
    let mut cur = en.state[slot].clone();
    for (p, k) in path.iter().zip(keys) {
        cur = match (p, k) {
            (PathStep::Index(_), Some(k)) => eval::index(en, &cur, k, span)?,
            (PathStep::Field(f), _) => eval::field(en, &cur, *f, span)?,
            _ => cur,
        };
    }
    Ok(cur)
}

/// Whether a map has another key that would be `k` if copies of an
/// `actor A in S` inside of `k` were their elements of `S`.
fn has_element_for(m: &Model, map: &Value, k: Option<&Value>) -> bool {
    let (Value::Map(map), Some(k)) = (map, k) else {
        return false;
    };
    map.iter()
        .any(|(x, _)| x != k && stands_for(k, x, &key_fn(m)))
}

fn key_fn(m: &Model) -> impl Fn(u32, u32) -> Option<Value> + '_ {
    move |a, c| {
        m.actors[a as usize]
            .keys
            .as_ref()
            .map(|k| k[c as usize].clone())
    }
}

/// Every outcome of unit `u` in `state`, after monitors have seen it.
pub fn successors(m: &Model, state: &[Value], u: usize) -> Vec<Outcome> {
    some_successors(m, state, u, None)
}

/// The same for some values of each `pick`.
pub fn some_successors(m: &Model, state: &[Value], u: usize, only: Option<Only>) -> Vec<Outcome> {
    let mut out = Vec::new();
    let bounds = Bounds {
        only,
        ..Bounds::new(m)
    };
    bounded_steps(m, state, u, bounds, &mut out);
    keep(m, state, &mut out);
    outcomes(state, out)
}

/// Makes an error of each step after which `ignore all but` or `explore only
/// where` has no value, and marks those past a limit.
fn keep(m: &Model, state: &[Value], steps: &mut [Step]) {
    let settings = &m.settings;
    if settings.all_but.is_none()
        && settings.constraint.is_empty()
        && settings.step_limits.is_empty()
    {
        return;
    }
    for step in steps {
        let Step::Next {
            changes,
            events,
            progress,
            past,
            ..
        } = step
        else {
            continue;
        };
        let after = St {
            base: state,
            over: changes,
        };
        let kept = crate::ignored::kept(m, after).unwrap_or(Ok(Value::None));
        let within = kept.and_then(|_| {
            crate::explore::within_limits(m, state, changes, events.as_slice(), *progress)
        });
        match within {
            Ok(within) => *past = !within,
            Err(e) => *step = Step::Error(e),
        }
    }
}

/// Every outcome of the action `u` as `only` narrows it, after monitors have
/// seen it. The conditions and values are looked at first, so that an error in
/// them is not taken for one of the step.
pub(crate) fn narrowed_successors(
    m: &Model,
    state: &[Value],
    u: usize,
    only: &Narrowed,
) -> R<Vec<Outcome>> {
    let size = only.program.frame;
    for condition in &only.conditions {
        if !crate::explore::holds(m, condition, size, state, state, &[], false)? {
            return Ok(vec![]);
        }
    }
    let env = Env::new(m, state);
    let mut frame = new_frame(size);
    for (local, value) in &only.values {
        let value = eval::eval(&env, value, &mut frame)?;
        set_local(&mut frame, *local, value);
    }
    let bounds = Bounds {
        program: Some((&only.program, &frame)),
        ..Bounds::new(m)
    };
    let mut out = Vec::new();
    bounded_steps(m, state, u, bounds, &mut out);
    keep(m, state, &mut out);
    Ok(outcomes(state, out))
}

/// Every outcome of the action `u` with these arguments for its parameters,
/// after monitors have seen it. Together, the arguments that the types of the
/// parameters allow have the outcomes of [`successors`].
pub fn call(m: &Model, state: &[Value], u: usize, args: &[Value]) -> Vec<Outcome> {
    let mut out = Vec::new();
    let bounds = Bounds {
        args,
        ..Bounds::new(m)
    };
    bounded_steps(m, state, u, bounds, &mut out);
    keep(m, state, &mut out);
    outcomes(state, out)
}

fn outcomes(state: &[Value], steps: Vec<Step>) -> Vec<Outcome> {
    steps
        .into_iter()
        .map(|s| match s {
            Step::Next {
                changes,
                events,
                progress,
                ..
            } => Outcome::Next {
                state: St {
                    base: state,
                    over: &changes,
                }
                .to_vec(),
                events: events.into_vec(),
                progress,
            },
            Step::Error(e) => Outcome::Error(e),
            Step::Beyond(what) => Outcome::Beyond(what),
        })
        .collect()
}

/// A step that changes one slot.
fn one_change(slot: usize, v: Value) -> Step {
    Step::Next {
        changes: vec![(slot as u32, v)],
        events: Events::default(),
        progress: false,
        share: 1.0,
        past: false,
    }
}

/// Whether some step from the state of `env` fits `pat`, whose expressions
/// speak of that state. With `given`, it is one of an action with these values
/// of its parameters.
pub(crate) fn can_step(
    env: &Env,
    pat: &EventPat,
    given: &[Option<Value>],
    frame: &mut Vec<Value>,
) -> R<bool> {
    let m = env.m;
    let state = env.state.to_vec();
    let mut out = Vec::new();
    let bounds = Bounds {
        depth: env.depth.get() + 1,
        given,
        ..Bounds::with_limits(Reach::ALL, env.patience)
    };
    let env = &Env {
        m,
        state: env.state,
        prev: env.prev,
        me: env.me,
        events: env.events,
        progress: env.progress,
        start: false,
        depth: Cell::new(env.depth.get()),
        reads: None,
        patience: env.patience,
    };
    // A step may ask about others itself, so only those of the right copy are
    // tried: no other has to have an answer.
    let copy = match pat.who() {
        Some(Who::Expr(e)) => Some(eval(env, e, frame)?),
        _ => None,
    };
    let whose = |owner: Option<(u32, u32)>| match (pat.who(), owner) {
        (Some(Who::Top), owner) => owner.is_none(),
        (Some(Who::AnyCopy(a) | Who::Bind(a, _)), Some((b, _))) => *a == b,
        (Some(Who::Expr(_)), Some(owner)) => {
            let copy = copy.as_ref().expect("worked out above");
            eval::is_copy(env, copy, owner)
        }
        _ => false,
    };
    // Whether a step is possible that is nested too deeply is not known. This
    // counts only if no other is possible, whatever comes first.
    let mut deep = None;
    for (u, unit) in m.units.iter().enumerate() {
        let joint = given.is_empty() && m.channels.iter().any(|c| c.sync);
        if !joint && (!m.asks_about(pat, given.len(), unit) || !whose(unit.owner)) {
            continue;
        }
        // These steps may ask about others in turn, without any choice of theirs.
        if env.patience.is_some_and(Patience::ends) {
            break;
        }
        if let (EventPat::Step { name, .. }, UnitKind::Process) = (pat, &unit.kind) {
            if !joint && label(m, &state, unit) != Some(*name) {
                continue;
            }
        }
        unit_steps(m, &state, u, bounds, &mut out);
        for step in out.drain(..) {
            let events = match step {
                Step::Next { events, .. } => events,
                Step::Error(e) if e.deep => {
                    deep.get_or_insert(e);
                    continue;
                }
                Step::Error(_) | Step::Beyond(_) => continue,
            };
            for event in events.as_slice() {
                if match_event(env, pat, event, frame)? {
                    return Ok(true);
                }
            }
        }
    }
    deep.map_or(Ok(false), Err)
}

/// The label of the step that the process `unit` takes next.
fn label(m: &Model, state: &[Value], unit: &Unit) -> Option<Sym> {
    let (a, c) = unit.owner?;
    let actor = &m.actors[a as usize];
    let Value::Int(pc) = state[actor.slot(c, actor.pc?)] else {
        return None;
    };
    let labels = &actor.process.as_ref()?.label_at;
    labels.get(&usize::try_from(pc).ok()?).copied()
}

/// [`successors`], as changes to `state`, appended to `out`, unless the
/// `patience` ends.
pub(crate) fn steps(
    m: &Model,
    state: &[Value],
    u: usize,
    patience: &Patience,
    out: &mut Vec<Step>,
) {
    let bounds = Bounds {
        patience: Some(patience),
        ..Bounds::new(m)
    };
    let first = out.len();
    bounded_steps(m, state, u, bounds, out);
    keep(m, state, &mut out[first..]);
}

/// Replay just the recorded unit. Choices with identical events and state
/// can still disagree about the writer. Keep only unambiguous locations.
pub(crate) fn writes(
    m: &Model,
    before: &[Value],
    after: &crate::explore::TraceStep,
) -> Option<Writes> {
    let unit = after.unit? as usize;
    let mut steps = Vec::new();
    bounded_steps(
        m,
        before,
        unit,
        Bounds {
            replay: true,
            ..Bounds::new(m)
        },
        &mut steps,
    );
    let mut matching = steps.into_iter().filter_map(|step| {
        let Step::Next {
            changes, events, ..
        } = step
        else {
            return None;
        };
        let state = St {
            base: before,
            over: &changes,
        };
        if events.as_slice() != after.events {
            return None;
        }
        if after
            .state
            .iter()
            .enumerate()
            .any(|(slot, v)| state[slot] != *v)
        {
            return None;
        }
        let mut recorded = *events.writes.unwrap_or_default();
        // Restarts and other implicit writes have no assignment instruction.
        // Invalidate only the slots actually reset, including equal values.
        for (slot, _) in changes {
            recorded.inputs.entry(slot as usize).or_default();
        }
        Some(recorded)
    });
    let mut common = matching.next()?;
    for other in matching {
        common
            .lines
            .retain(|slot, offset| other.lines.get(slot) == Some(offset));
        // A possible overwrite invalidates the prior snapshot even if the
        // trace cannot tell which branch performed it.
        for (&slot, inputs) in &mut common.inputs {
            if other.inputs.get(&slot) != Some(inputs) {
                inputs.clear();
            }
        }
        for slot in other.inputs.into_keys() {
            common.inputs.entry(slot).or_default();
        }
    }
    Some(common)
}

fn bounded_steps(m: &Model, state: &[Value], u: usize, bounds: Bounds, out: &mut Vec<Step>) {
    let first = out.len();
    unit_steps(m, state, u, bounds, out);
    if !m.monitors.is_empty() {
        for step in out.split_off(first) {
            if bounds.ends() {
                return;
            }
            run_monitors(m, state, step, bounds.patience, out);
        }
    }
}

// Urgency constrains the clock only. Test the complete step, including
// queue capacity, guards, process position and the actor's availability.
fn urgent_enabled(m: &Model, state: &[Value], bounds: Bounds) -> bool {
    let urgent = |u: usize| {
        let unit = &m.units[u];
        let Some(prog) = m.program(unit) else {
            return false;
        };
        let pc = if let (UnitKind::Process, Some((a, c))) = (&unit.kind, unit.owner) {
            let actor = &m.actors[a as usize];
            let Value::Int(pc) = state[actor.slot(c, actor.pc.unwrap())] else {
                return false;
            };
            pc as usize
        } else {
            0
        };
        m.urgent.contains(&(prog, pc))
    };
    let joint = m.channels.iter().any(|c| c.sync);
    m.units.iter().enumerate().any(|(u, unit)| {
        if m.program(unit).is_none() || (!joint && !urgent(u)) {
            return false;
        }
        let mut steps = Vec::new();
        unit_steps(
            m,
            state,
            u,
            Bounds::with_limits(Reach::ALL, bounds.patience),
            &mut steps,
        );
        steps.iter().any(|step| {
            let Step::Next { events, .. } = step else {
                return false;
            };
            let peer = events.as_slice().iter().find_map(Event::receiver);
            urgent(u) || peer.is_some_and(|r| urgent(r as usize))
        })
    })
}

/// The steps of unit `u`, before the monitors see them.
fn unit_steps(m: &Model, state: &[Value], u: usize, bounds: Bounds, out: &mut Vec<Step>) {
    let unit = &m.units[u];
    if let Some((a, c)) = unit.owner {
        let actor = &m.actors[a as usize];
        if !eval::alive(m, state, a, c) {
            return;
        }
        let crashed = actor
            .crashed
            .is_some_and(|off| state[actor.slot(c, off)] == Value::Bool(true));
        if crashed != matches!(unit.kind, UnitKind::Restart { .. }) {
            return;
        }
    }
    match &unit.kind {
        UnitKind::Program {
            prog,
            event,
            progress,
        } => {
            let own = (&m.programs[*prog as usize], &[][..]);
            let (p, given) = bounds.program.unwrap_or(own);
            let mut r = Run {
                m,
                start: state,
                me: unit.owner,
                prog: p,
                out: std::mem::take(out),
                step: event.map(|name| Event::Step {
                    who: unit.owner,
                    name,
                    at: ACTION,
                }),
                progress: *progress,
                process: false,
                monitor: false,
                offer: bounds.offer,
                events: &[],
                reach: bounds.reach,
                depth: bounds.depth,
                given: bounds.given,
                only: bounds.only,
                patience: bounds.patience,
                halts: bounds.halts,
            };
            let mut frame = match given {
                [] => new_frame(p.frame),
                given => given.to_vec(),
            };
            for (ins, v) in p.code.iter().zip(bounds.args) {
                let I::Pick(l, ..) = &ins.i else {
                    unreachable!("an action starts with its parameters")
                };
                set_local(&mut frame, *l, v.clone());
            }
            r.exec(
                bounds.args.len(),
                Work::new(state, frame).replay(bounds.replay),
            );
            *out = r.out;
        }
        UnitKind::Process => process_step(m, state, unit, bounds, out),
        UnitKind::Ignore {
            chan,
            instance,
            names,
        } => {
            let ch = &m.channels[*chan as usize];
            let slot = (ch.base + instance) as usize;
            let Value::List(q) = &state[slot] else {
                return;
            };
            for p in deliverable(m, unit.owner, q, ch.delivery) {
                if message_name(m, &q[p]).is_some_and(|n| names.contains(&n)) {
                    let mut l = q.as_ref().clone();
                    l.remove(p);
                    out.push(one_change(slot, Value::list(l)));
                }
            }
        }
        UnitKind::Lose { chan, instance } => {
            let ch = &m.channels[*chan as usize];
            let slot = (ch.base + instance) as usize;
            let Value::List(q) = &state[slot] else {
                return;
            };
            for p in fault_positions(q, ch.delivery) {
                let mut l = q.as_ref().clone();
                l.remove(p);
                out.push(one_change(slot, Value::list(l)));
            }
        }
        UnitKind::Duplicate { chan, instance } => {
            let ch = &m.channels[*chan as usize];
            let slot = (ch.base + instance) as usize;
            let Value::List(q) = &state[slot] else {
                return;
            };
            if q.len() >= ch.capacity {
                return;
            }
            for p in fault_positions(q, ch.delivery) {
                let mut l = q.as_ref().clone();
                l.insert(p, q[p].clone());
                if ch.delivery == Delivery::Reorder {
                    l.sort();
                }
                out.push(one_change(slot, Value::list(l)));
            }
        }
        UnitKind::Crash => {
            let (a, c) = unit.owner.expect("crash belongs to a copy");
            let actor = &m.actors[a as usize];
            let slot = actor.slot(c, actor.crashed.expect("crash needs a crashed flag"));
            out.push(one_change(slot, Value::Bool(true)));
        }
        UnitKind::Restart { reset } => {
            let (a, c) = unit.owner.expect("restart belongs to a copy");
            let actor = &m.actors[a as usize];
            let mut s = Vec::new();
            put(
                &mut s,
                actor.slot(c, actor.crashed.expect("restart needs a crashed flag")),
                Value::Bool(false),
            );
            if let (Some(pc), Some(p)) = (actor.pc, &actor.process) {
                put(&mut s, actor.slot(c, pc), Value::Int(p.entry as i64));
            }
            if let Some((base, n)) = actor.frame {
                for l in 0..n {
                    put(&mut s, (base + c * n + l) as usize, Value::None);
                }
            }
            for t in &actor.timers {
                put(&mut s, actor.slot(c, *t), Value::None);
            }
            let mut states = vec![s];
            for &var in reset {
                let choices = match initial_values(m, a, c, var) {
                    Ok(v) => v,
                    Err(e) => {
                        out.push(Step::Error(e));
                        return;
                    }
                };
                let mut next = Vec::new();
                for st in &states {
                    for v in &choices {
                        if bounds.ends() {
                            return;
                        }
                        let mut st2 = st.clone();
                        put(&mut st2, actor.slot(c, var), v.clone());
                        next.push(st2);
                    }
                }
                states = next;
            }
            out.extend(states.into_iter().map(|changes| Step::Next {
                changes,
                events: Events::default(),
                progress: false,
                share: 1.0,
                past: false,
            }));
        }
        UnitKind::Tick => {
            if !m.urgent.is_empty() && urgent_enabled(m, state, bounds) {
                return;
            }
            let mut changes = Vec::new();
            for actor in &m.actors {
                for c in 0..actor.copies {
                    for t in &actor.timers {
                        let slot = actor.slot(c, *t);
                        if let Value::Int(v) = state[slot] {
                            if v > 0 {
                                changes.push((slot as u32, Value::Int(v - 1)));
                            }
                        }
                    }
                }
            }
            if !changes.is_empty() {
                out.push(Step::Next {
                    changes,
                    events: Events::default(),
                    progress: false,
                    share: 1.0,
                    past: false,
                });
            }
        }
    }
}

/// The possible initial values of a copy's variable (for restarts and
/// pools). Initial values cannot read variables, so no state is needed.
fn initial_values(m: &Model, a: u32, c: u32, var: u32) -> R<Vec<Value>> {
    let actor = &m.actors[a as usize];
    let v = &actor.vars[var as usize];
    let env = Env {
        me: Some((a, c)),
        ..Env::new(m, &[])
    };
    let mut frame = Vec::new();
    match &v.init {
        Init::Value(e) => {
            let x = eval(&env, e, &mut frame)?;
            Ok(vec![v.ty.coerce(x, &key_fn(m), m.either.is_some())])
        }
        Init::Any => {
            v.ty.values()
                .map_err(|e| EvalError::new(Span::default(), e))
        }
        Init::AnyOf(e) => {
            let x = eval(&env, e, &mut frame)?;
            let all = elements(&env, &x, e.span)?;
            Ok(all
                .into_iter()
                .map(|x| v.ty.coerce(x, &key_fn(m), m.either.is_some()))
                .collect())
        }
    }
}

/// Positions of distinct messages (removing any copy of an equal message gives
/// the same result on a reordering channel).
fn distinct_positions(q: &[Value]) -> impl Iterator<Item = usize> + '_ {
    (0..q.len()).filter(|&i| !q[..i].contains(&q[i]))
}

// Keep the head available to a matching handler. Only a contiguous
// deferred prefix can be passed, without moving anything in the queue.
fn deliverable<'a>(
    m: &Model,
    owner: Option<(u32, u32)>,
    q: &'a [Value],
    delivery: Delivery,
) -> impl Iterator<Item = usize> + 'a {
    let later = owner.and_then(|(a, _)| {
        let names = &m.actors[a as usize].deferred;
        // Reordering already offers every distinct message.
        if let Delivery::Reorder = delivery {
            return None;
        }
        q.iter()
            .position(|v| !message_name(m, v).is_some_and(|n| names.contains(&n)))
            .filter(|&i| i > 0)
    });
    delivery_positions(q, delivery).chain(later)
}

fn delivery_positions(q: &[Value], delivery: Delivery) -> impl Iterator<Item = usize> + '_ {
    distinct_positions(match delivery {
        Delivery::Fifo => &q[..q.len().min(1)],
        Delivery::Reorder => q,
    })
}

/// Positions where losing or repeating the message gives different results.
fn fault_positions(q: &[Value], delivery: Delivery) -> Vec<usize> {
    match delivery {
        // Only equal neighbours are the same: `[A, B, A]` can lose either `A`.
        Delivery::Fifo => (0..q.len())
            .filter(|&i| i == 0 || q[i] != q[i - 1])
            .collect(),
        Delivery::Reorder => distinct_positions(q).collect(),
    }
}

#[test]
fn faults_visit_each_message_that_makes_a_difference() {
    let q = [3, 3, 1, 3].map(Value::Int);
    assert_eq!(fault_positions(&q, Delivery::Fifo), [0, 2, 3]);
    assert_eq!(fault_positions(&q, Delivery::Reorder), [0, 2]);
}

#[test]
fn delivery_visits_only_the_first_copy_in_queue_order() {
    let q = [3, 2, 3, 1, 2].map(Value::Int);
    assert!(delivery_positions(&[], Delivery::Fifo).next().is_none());
    assert!(delivery_positions(&q, Delivery::Fifo).eq([0]));
    assert!(delivery_positions(&q, Delivery::Reorder).eq([0, 1, 3]));
}

fn process_step(m: &Model, state: &[Value], unit: &Unit, bounds: Bounds, out: &mut Vec<Step>) {
    let (a, c) = unit.owner.expect("a process belongs to a copy");
    let actor = &m.actors[a as usize];
    let p = actor
        .process
        .as_ref()
        .expect("a process unit has a process");
    let pc_slot = actor.slot(c, actor.pc.expect("a process has a pc"));
    let Value::Int(pc) = state[pc_slot] else {
        return;
    };
    if pc < 0 {
        return;
    }
    let pc = pc as usize;
    let prog = &m.programs[p.prog as usize];
    let mut frame = new_frame(prog.frame);
    if let Some((base, n)) = actor.frame {
        for l in 0..n {
            frame[l as usize] = state[(base + c * n + l) as usize].clone();
        }
    }
    let name = p.label_at.get(&pc).copied().unwrap_or(0);
    let mut r = Run {
        m,
        start: state,
        me: Some((a, c)),
        prog,
        out: std::mem::take(out),
        step: Some(Event::Step {
            who: Some((a, c)),
            name,
            at: pc as u32,
        }),
        progress: p.progress.contains(&pc),
        process: true,
        monitor: false,
        offer: bounds.offer,
        events: &[],
        reach: bounds.reach,
        depth: bounds.depth,
        given: &[],
        only: bounds.only,
        patience: bounds.patience,
        halts: bounds.halts,
    };
    r.exec(pc, Work::new(state, frame).replay(bounds.replay));
    *out = r.out;
}

/// Runs the monitors' handlers after step `o` and appends every result to
/// `out`: usually one, more when a handler makes a `pick`.
fn run_monitors(
    m: &Model,
    start: &[Value],
    o: Step,
    patience: Option<&Patience>,
    out: &mut Vec<Step>,
) {
    let Step::Next {
        changes,
        events,
        progress,
        share,
        ..
    } = o
    else {
        return out.push(o);
    };
    let evs = events.as_slice();
    // What the model may look like so far, one entry per choice made.
    let mut alts = vec![(changes, share)];
    for h in m.monitors.iter().flat_map(|mon| &mon.handlers) {
        // A `[condition]` handler runs at most once a step, not once per event.
        let watched = match h.event {
            EventPat::State(_) => &evs[..evs.len().min(1)],
            _ => evs,
        };
        for ev in watched {
            // Only prepare locals for event kinds this handler can match.
            // Actor expressions and bindings still run in match_event.
            if !matches!(
                (&h.event, ev),
                (EventPat::State(_), _)
                    | (EventPat::Step { .. }, Event::Step { .. })
                    | (EventPat::Send { .. }, Event::Send { .. })
                    | (EventPat::Receive { .. }, Event::Receive { .. })
            ) {
                continue;
            }
            let mut next = Vec::with_capacity(alts.len());
            for alt in alts {
                if patience.is_some_and(Patience::ends) {
                    return;
                }
                run_handler(m, start, h, ev, evs, alt, patience, &mut next, out);
            }
            alts = next;
        }
    }
    // The last result takes the events, so the usual single one copies nothing.
    let Some(last) = alts.pop() else { return };
    out.extend(alts.into_iter().map(|(changes, share)| Step::Next {
        changes,
        events: events.clone(),
        progress,
        share,
        past: false,
    }));
    out.push(Step::Next {
        changes: last.0,
        events,
        progress,
        share: last.1,
        past: false,
    });
}

/// Runs handler `h` for event `ev` in the state `changes` leads to: adds each
/// state it may end in to `next`, with its share, and each error to `out`.
#[allow(clippy::too_many_arguments)]
fn run_handler(
    m: &Model,
    start: &[Value],
    h: &MonitorHandler,
    ev: &Event,
    evs: &[Event],
    (changes, share): (Vec<Change>, f64),
    patience: Option<&Patience>,
    next: &mut Vec<(Vec<Change>, f64)>,
    out: &mut Vec<Step>,
) {
    let prog = &m.programs[h.prog as usize];
    let mut frame = new_frame(prog.frame);
    let env = Env {
        state: St {
            base: start,
            over: &changes,
        },
        events: evs,
        ..Env::new(m, start)
    };
    match eval::match_event(&env, &h.event, ev, &mut frame) {
        Ok(true) => {}
        Ok(false) => {
            pool::give(frame);
            return next.push((changes, share));
        }
        Err(e) => return out.push(Step::Error(e)),
    }
    let mut r = Run {
        m,
        start,
        me: None,
        prog,
        depth: 0,
        out: vec![],
        step: None,
        progress: false,
        process: false,
        monitor: true,
        offer: None,
        events: evs,
        reach: m.settings.reach,
        given: &[],
        only: None,
        patience,
        halts: None,
    };
    let mut w = Work::new(start, frame);
    w.changes = pool::copy_changes(&changes);
    r.exec(0, w);
    // A blocked handler leaves the previous changes intact.
    if r.out.is_empty() {
        return next.push((changes, share));
    }
    pool::give_changes(changes);
    for s in r.out {
        match s {
            Step::Next {
                changes, share: of, ..
            } => next.push((changes, share * of)),
            other => out.push(other),
        }
    }
}

/// The shares of those of `steps` that a simulation can take.
fn shares(steps: &mut [Step]) -> impl Iterator<Item = &mut f64> {
    steps.iter_mut().filter_map(|step| match step {
        Step::Next { share, .. } => Some(share),
        _ => None,
    })
}

/// Makes the shares of `steps` add up to `sum`.
fn scale(steps: &mut [Step], sum: f64) {
    let now: f64 = shares(steps).map(|s| *s).sum();
    shares(steps).for_each(|s| *s *= sum / now);
}

impl Run<'_> {
    fn ends(&self) -> bool {
        self.patience.is_some_and(Patience::ends)
    }

    /// The step is not possible: it stops at `at`.
    #[cold]
    fn halt(&self, at: usize, w: &Work<'_>) {
        let Some(halts) = self.halts else { return };
        let mut halts = halts.borrow_mut();
        if halts.all.len() < HALTS || halts.all.iter().all(|h| h.at != at) {
            halts.all.push(Halt {
                at,
                state: st!(w).to_vec(),
                frame: w.frame.clone(),
                wrote: w.changes.iter().map(|(slot, _)| *slot).collect(),
                late: w.late.clone().unwrap_or_default(),
            });
        } else {
            halts.more = true;
        }
    }

    fn error(&mut self, e: EvalError) {
        // A candidate branch that did not take the offer is unrelated.
        if self.offer.is_some() {
            return;
        }
        self.out.push(match e.beyond {
            Some(what) => Step::Beyond(what),
            None => Step::Error(e),
        });
    }

    fn finish(&mut self, mut w: Work<'_>) {
        if self.offer.is_some() {
            return;
        }
        let mut all = std::mem::take(&mut w.events);
        let own = if all.is_empty() {
            self.step.clone()
        } else {
            if let Some(e) = &self.step {
                all.insert(0, e.clone());
            }
            None
        };
        let events = Events {
            own,
            all,
            writes: w.writes.take(),
        };
        self.out.push(Step::Next {
            changes: std::mem::take(&mut w.changes),
            events,
            progress: self.progress,
            share: 1.0,
            past: false,
        });
    }

    /// Runs instructions from `pc`, forking at every `pick`.
    fn exec(&mut self, mut pc: usize, mut w: Work<'_>) {
        // Every loop inside a step is a bounded `for`, and every process loop
        // ends a step, so this always finishes.
        loop {
            let ins = &self.prog.code[pc];
            let span = ins.span;
            if self.halts.is_some() {
                let sent = || w.events.iter().any(|e| matches!(e, Event::Send { .. }));
                let own = match ins.i {
                    I::Assign { .. } | I::Spawn { .. } | I::StartTimer { .. } => true,
                    // It can take its own message.
                    I::Receive { .. } => sent(),
                    _ => false,
                };
                if own && w.late.is_none() {
                    w.late = Some(Vec::new());
                }
                if let Some(late) = &mut w.late {
                    ins.i.sets(late);
                }
            }
            match &ins.i {
                I::Assign { target, op, value } => {
                    let res = self.assign(&mut w, target, *op, value);
                    if let Err(e) = res {
                        return self.error(e);
                    }
                    pc += 1;
                }
                I::Let(l, e) => {
                    let v = self.binding(&mut w, *l, e);
                    match v {
                        Ok(v) => set_local(&mut w.frame, *l, v),
                        Err(e) => return self.error(e),
                    }
                    pc += 1;
                }
                I::LetTuple(ls, e) => {
                    let v = self.tuple_binding(&mut w, ls, e);
                    match v {
                        Ok(Value::Tuple(t)) if t.len() == ls.len() => {
                            for (l, x) in ls.iter().zip(t.iter()) {
                                set_local(&mut w.frame, *l, x.clone());
                            }
                        }
                        Ok(v) => {
                            let shown = self.m.show(&v);
                            return self.error(EvalError::new(
                                span,
                                format!("expected a tuple of {} values, got {shown}", ls.len()),
                            ));
                        }
                        Err(e) => return self.error(e),
                    }
                    pc += 1;
                }
                I::When(c) => {
                    let r = {
                        let en = env(self, st!(w));
                        eval(&en, c, &mut w.frame).and_then(|v| as_bool(&en, &v, c.span))
                    };
                    match r {
                        Ok(true) => pc += 1,
                        Ok(false) => return self.halt(pc, &w),
                        Err(e) => return self.error(e),
                    }
                }
                I::Pick(l, d, weights) => {
                    let r = {
                        let en = env(self, st!(w));
                        eval::eval_ref(&en, d, &mut w.frame).and_then(|v| elements(&en, &v, d.span))
                    };
                    let mut vals = match r {
                        Ok(v) => v,
                        Err(e) => return self.error(e),
                    };
                    // Only a simulation looks at the shares.
                    let weights = match (weights, self.m.settings.engine) {
                        (
                            Some(E {
                                k: K::Lit(Value::Map(of)),
                                ..
                            }),
                            Engine::Simulate,
                        ) => Some(eval::Weights::new(&env(self, st!(w)), of)),
                        _ => None,
                    };
                    // An action starts with its parameters.
                    if let Some(Some(given)) = self.given.get(pc) {
                        let en = env(self, st!(w));
                        vals.retain(|v| eval::settled(&en, v, given));
                    }
                    let first = self.out.len();
                    let only = self.only;
                    if let Some(only) = only {
                        vals = (only.of)(w.picks, vals);
                        w.picks += 1;
                    }
                    if vals.is_empty() {
                        return self.halt(pc, &w);
                    }
                    // The last choice reuses `w`; the others work on copies.
                    let mut vals = vals.into_iter().peekable();
                    while let Some(v) = vals.next() {
                        if only.is_some_and(|only| !(only.more)(self.out.len())) {
                            return;
                        }
                        if self.ends() {
                            return;
                        }
                        let mut w2 = if vals.peek().is_none() {
                            std::mem::replace(&mut w, Work::new(&[], Vec::new()))
                        } else {
                            w.fork()
                        };
                        let weight = weights
                            .as_ref()
                            .map(|weights| weights.get(&env(self, st!(w2)), &v));
                        set_local(&mut w2.frame, *l, v);
                        let start = self.out.len();
                        self.exec(pc + 1, w2);
                        // The steps with this value share its weight.
                        if let Some(weight) = weight {
                            scale(&mut self.out[start..], weight);
                        }
                    }
                    // Only steps that are possible count, and together they
                    // are taken as often as without weights.
                    if weights.is_some() {
                        let steps = &mut self.out[first..];
                        let n = shares(steps).count();
                        scale(steps, n as f64);
                    }
                    return;
                }
                I::JumpIfNot(c, t) => {
                    let r = {
                        let en = env(self, st!(w));
                        eval(&en, c, &mut w.frame).and_then(|v| as_bool(&en, &v, c.span))
                    };
                    match r {
                        Ok(true) => pc += 1,
                        Ok(false) => pc = *t,
                        Err(e) => return self.error(e),
                    }
                }
                I::Jump(t) => pc = *t,
                I::Match {
                    value,
                    pat,
                    otherwise,
                } => {
                    let r = {
                        let en = env(self, st!(w));
                        eval(&en, value, &mut w.frame)
                            .and_then(|v| eval::match_pat(&en, pat, &v, &mut w.frame))
                    };
                    match r {
                        Ok(true) => pc += 1,
                        Ok(false) => pc = *otherwise,
                        Err(e) => return self.error(e),
                    }
                }
                I::ForInit(iter, d) => {
                    let r = {
                        let en = env(self, st!(w));
                        eval::eval_ref(&en, d, &mut w.frame).and_then(|v| elements(&en, &v, d.span))
                    };
                    match r {
                        Ok(v) => set_local(&mut w.frame, *iter, Value::list(v)),
                        Err(e) => return self.error(e),
                    }
                    pc += 1;
                }
                I::ForNext { iter, vars, exit } => {
                    if self.ends() {
                        return;
                    }
                    // Keep the remaining list in execution order for process
                    // checkpoints. Forked frames copy only on mutation.
                    let first = match w.frame.get_mut(*iter as usize) {
                        Some(Value::List(rest)) if !rest.is_empty() => {
                            Arc::make_mut(rest).remove(0)
                        }
                        _ => {
                            pc = *exit;
                            continue;
                        }
                    };
                    if vars.len() == 1 {
                        set_local(&mut w.frame, vars[0], first);
                    } else {
                        match first {
                            Value::Tuple(t) if t.len() == vars.len() => {
                                for (l, x) in vars.iter().zip(t.iter()) {
                                    set_local(&mut w.frame, *l, x.clone());
                                }
                            }
                            v => {
                                let shown = self.m.show(&v);
                                return self.error(EvalError::new(
                                    span,
                                    format!(
                                        "expected a tuple of {} values, got {shown}",
                                        vars.len()
                                    ),
                                ));
                            }
                        }
                    }
                    pc += 1;
                }
                I::Then { next, clear } => {
                    let (a, c) = self.me.expect("then runs in a process");
                    let actor = &self.m.actors[a as usize];
                    w.set(
                        actor.slot(c, actor.pc.expect("pc")),
                        Value::Int(*next as i64),
                    );
                    for l in clear {
                        set_local(&mut w.frame, *l, Value::None);
                    }
                    if let Some((base, n)) = actor.frame {
                        for l in 0..n {
                            let v = w.frame.get(l as usize).cloned().unwrap_or(Value::None);
                            w.set((base + c * n + l) as usize, v);
                        }
                    }
                    return self.finish(w);
                }
                I::Stop | I::End => {
                    if self.process {
                        let (a, c) = self.me.expect("a process runs in a copy");
                        return match self.end_process(w, a, c) {
                            Ok(ends) => ends.into_iter().for_each(|w| self.finish(w)),
                            Err(e) => self.error(e),
                        };
                    }
                    return self.finish(w);
                }
                I::Fail(msg) => {
                    return self.error(EvalError::new(span, msg.clone()));
                }
                I::Assert(c, msg) => {
                    let r = {
                        let en = env(self, st!(w));
                        eval(&en, c, &mut w.frame).and_then(|v| as_bool(&en, &v, c.span))
                    };
                    match r {
                        Ok(true) => pc += 1,
                        Ok(false) => return self.error(EvalError::new(span, msg.clone())),
                        Err(e) => return self.error(e),
                    }
                }
                I::Send { chan, .. }
                    if self.halts.is_some() && self.m.channels[chan.chan as usize].sync =>
                {
                    return self.halt(pc, &w)
                }
                I::Send {
                    chan,
                    msg,
                    broadcast,
                } => match self.send(&mut w, chan, msg, *broadcast, span) {
                    Ok(Sent::Buffered) => pc += 1,
                    Ok(Sent::Blocked) => return self.halt(pc, &w),
                    Ok(Sent::Rendezvous(slot, message)) => {
                        return self.rendezvous(pc, w, chan.chan, slot, message)
                    }
                    Err(e) => return self.error(e),
                },
                I::Receive { chan, pat } => {
                    let r = self.receive(&w, chan, pat, span);
                    let choices = match r {
                        Ok(c) => c,
                        Err(e) => return self.error(e),
                    };
                    if choices.is_empty() {
                        return self.halt(pc, &w);
                    }
                    for w2 in choices {
                        if self.ends() {
                            return;
                        }
                        let pending = self.offer;
                        if self.m.channels[chan.chan as usize].sync {
                            self.offer = None;
                        }
                        self.exec(pc + 1, w2);
                        self.offer = pending;
                    }
                    return;
                }
                I::Spawn { actor, args } => match self.spawn(&mut w, *actor, args, span) {
                    Ok(true) => pc += 1,
                    Ok(false) => return self.halt(pc, &w),
                    Err(e) => return self.error(e),
                },
                I::StartTimer { target, duration } => {
                    let d = {
                        let en = env(self, st!(w));
                        eval(&en, duration, &mut w.frame)
                            .and_then(|v| as_int(&en, &v, duration.span))
                    };
                    let res = match d {
                        Ok(d) => {
                            let value = E::new(K::Lit(Value::Int(d)), duration.span);
                            self.assign(&mut w, target, AssignOp::Set, &value)
                        }
                        Err(e) => Err(e),
                    };
                    if let Err(e) = res {
                        return self.error(e);
                    }
                    pc += 1;
                }
            }
        }
    }

    /// A process finished: mark it done, or return a pool copy to its pool.
    fn end_process<'s>(&self, mut w: Work<'s>, a: u32, c: u32) -> R<Vec<Work<'s>>> {
        let actor = &self.m.actors[a as usize];
        let pc = actor.slot(c, actor.pc.expect("pc"));
        if let Some((base, n)) = actor.frame {
            for l in 0..n {
                w.set((base + c * n + l) as usize, Value::None);
            }
        }
        w.frame.iter_mut().for_each(|v| *v = Value::None);
        let Some(alive) = actor.alive else {
            w.set(pc, Value::Int(-1));
            return Ok(vec![w]);
        };
        w.set(actor.slot(c, alive), Value::Bool(false));
        w.set(
            pc,
            Value::Int(actor.process.as_ref().map_or(0, |p| p.entry as i64)),
        );
        let mut ends = vec![w];
        for var in 0..actor.vars.len() as u32 {
            let vals = initial_values(self.m, a, c, var)?;
            let mut next = Vec::with_capacity(ends.len() * vals.len());
            for w in &ends {
                for v in &vals {
                    if self.ends() {
                        return Ok(vec![]);
                    }
                    let mut w = w.fork();
                    w.set(actor.slot(c, var), v.clone());
                    next.push(w);
                }
            }
            ends = next;
        }
        Ok(ends)
    }

    /// Finds the slot a target's root refers to, or a value that leads to one.
    fn root(&self, w: &mut Work, root: &Root, span: Span) -> R<Start<'_>> {
        Ok(match root {
            Root::Global(s) => Start::Slot(*s as usize, &self.m.slots[*s as usize].name),
            Root::Own { actor, var } => {
                let (_, c) = self
                    .me
                    .ok_or_else(|| EvalError::new(span, "no actor is taking this step"))?;
                let a = &self.m.actors[*actor as usize];
                let slot = a.slot(c, *var);
                Start::Slot(slot, self.m.syms.name(a.vars[*var as usize].name))
            }
            Root::Local(l) => Start::Value(w.frame[*l as usize].clone()),
            Root::ActorVar(e, f) => {
                let v = { eval(&env(self, st!(w)), e, &mut w.frame)? };
                match v {
                    Value::Actor(a, c) => {
                        let slot = self.copy_slot(a, c, *f, span)?;
                        Start::Slot(slot, &self.m.slots[slot].name)
                    }
                    v => Start::Value(eval::field(&env(self, st!(w)), &v, *f, span)?),
                }
            }
        })
    }

    /// The slot of variable `f` of copy `c` of actor `a`.
    fn copy_slot(&self, a: u32, c: u32, f: Sym, span: Span) -> R<usize> {
        let actor = &self.m.actors[a as usize];
        // A target reached through a stored copy may only be known at runtime.
        if actor.state_position == Some(f) {
            return Err(EvalError::new(
                span,
                "change state with a final `state = Target` inside a state block",
            ));
        }
        match actor.var_index.get(&f) {
            Some(&var) => Ok(actor.slot(c, var)),
            None => {
                let var = self.m.syms.name(f);
                let message = format!("`{}` has no variable `{var}`", actor.name);
                Err(EvalError::new(span, message))
            }
        }
    }

    /// Where a path really leads: what comes after a copy of an actor is a
    /// variable of that copy. Gives the last such slot and how many steps come
    /// before.
    fn through_copies(
        &self,
        en: &Env,
        start: Start,
        path: &[PathStep],
        keys: &[Option<Value>],
        span: Span,
    ) -> R<Option<(usize, usize)>> {
        let mut found = None;
        let direct = matches!(start, Start::Slot(..));
        let mut cur = match start {
            Start::Slot(slot, _) => en.state[slot].clone(),
            Start::Value(v) => v,
        };
        for (i, step) in path.iter().enumerate() {
            let last = i + 1 == path.len();
            let next = match (step, &keys[i], &cur) {
                (PathStep::Field(f), _, Value::Actor(a, c)) => {
                    let slot = self.copy_slot(*a, *c, *f, span)?;
                    found = Some((slot, i + 1));
                    Ok(en.state[slot].clone())
                }
                (PathStep::Field(f), ..) => eval::field(en, &cur, *f, span),
                (PathStep::Index(_), k, _) => {
                    eval::index(en, &cur, k.as_ref().expect("an index has a key"), span)
                }
            };
            cur = match next {
                Ok(v) => v,
                // The assignment itself says what is wrong with its last step,
                // but it cannot tell that a value has no fields at all.
                Err(_)
                    if last
                        && (direct || found.is_some())
                        && matches!(
                            (step, &cur),
                            (PathStep::Index(_), _) | (_, Value::Record(_))
                        ) =>
                {
                    break
                }
                Err(e) => return Err(e),
            };
        }
        Ok(found)
    }

    /// The part of a variable that a path leads to, to change it. If the last
    /// step is a key that a map lacks, `new` is the key to add, if any.
    #[allow(clippy::too_many_arguments)]
    fn place<'w>(
        &self,
        w: &'w mut Work,
        slot: usize,
        path: &[PathStep],
        keys: &[Option<Value>],
        new: Option<Value>,
        span: Span,
        mut target: Option<&mut Vec<Part>>,
    ) -> R<&'w mut Value> {
        let mut place = w.slot_mut(slot);
        for (i, (p, k)) in path.iter().zip(keys).enumerate() {
            let kind = eval::sequence(place);
            let new = new.as_ref().filter(|_| i + 1 == path.len());
            if let (Value::Set(s), Some(new)) = (&*place, new) {
                if s.is_empty() {
                    *place = Value::map([(new.clone(), Value::None)]);
                }
            }
            place = match (p, k, place) {
                (PathStep::Index(_), Some(k), Value::Map(m)) => {
                    let m = Arc::make_mut(m);
                    let element = || match k {
                        Value::Actor(a, c) => key_fn(self.m)(*a, *c),
                        _ => None,
                    };
                    let there = match m.contains_key(k) {
                        true => Some(k.clone()),
                        false => element().filter(|k| m.contains_key(k)),
                    };
                    let Some(key) = there.or_else(|| new.cloned()) else {
                        return Err(EvalError::new(
                            span,
                            format!("{} is not a key of this map", self.m.show(k)),
                        ));
                    };
                    // Record the key used for the write, including actor-to-ID coercion.
                    if let Some(parts) = &mut target {
                        parts.push(Part::Index(key.clone()));
                    }
                    if !m.contains_key(&key) {
                        m.insert(key.clone(), Value::None);
                    }
                    m.get_mut(&key).expect("the key is there now")
                }
                (PathStep::Index(_), Some(k), Value::List(l))
                | (PathStep::Index(_), Some(k), Value::Tuple(l)) => {
                    let n = match k {
                        Value::Int(n) => *n,
                        _ => {
                            return Err(EvalError::new(
                                span,
                                format!("a list position must be a number, not {}", self.m.show(k)),
                            ))
                        }
                    };
                    if n < 0 || n as usize >= l.len() {
                        return Err(EvalError::new(
                            span,
                            format!("position {n} is outside a {kind} of length {}", l.len()),
                        ));
                    }
                    if let Some(parts) = &mut target {
                        parts.push(Part::Index(k.clone()));
                    }
                    &mut Arc::make_mut(l)[n as usize]
                }
                (PathStep::Field(f), _, Value::Record(fs)) => {
                    if let Some(parts) = &mut target {
                        parts.push(Part::Field(*f));
                    }
                    let fs = Arc::make_mut(fs);
                    match fs.iter_mut().find(|(s, _)| s == f) {
                        Some((_, x)) => x,
                        None => {
                            return Err(EvalError::new(
                                span,
                                format!("no field `{}`", self.m.syms.name(*f)),
                            ))
                        }
                    }
                }
                (PathStep::Index(_), Some(k), Value::Set(s)) if s.is_empty() => {
                    let shown = self.m.show(k);
                    let message = format!("{shown} is not a key of this map");
                    return Err(EvalError::new(span, message));
                }
                (_, _, other) => {
                    let shown = self.m.show(other);
                    return Err(EvalError::new(
                        span,
                        format!("{shown} cannot be updated this way"),
                    ));
                }
            };
        }
        Ok(place)
    }

    fn binding(&self, w: &mut Work, l: Local, e: &E) -> R<Value> {
        let Some(writes) = &mut w.writes else {
            return eval(&env(self, st!(w)), e, &mut w.frame);
        };
        let notes = Reads::replay(e);
        let mut en = env(self, st!(w));
        en.reads = Some(&notes);
        let (v, direct) = crate::reads::noted(&en, &notes, e, &mut w.frame)?;
        let update = snapshot(self.m, writes, st!(w), notes, direct, v.clone());
        writes.locals.insert(l, update);
        Ok(v)
    }

    fn tuple_binding(&self, w: &mut Work, ls: &[Local], e: &E) -> R<Value> {
        if w.writes.is_none() {
            return eval(&env(self, st!(w)), e, &mut w.frame);
        }
        if let K::Tuple(items) = &e.k {
            if items.len() == ls.len() {
                return ls
                    .iter()
                    .zip(items)
                    .map(|(&l, item)| self.binding(w, l, item))
                    .collect::<R<Vec<_>>>()
                    .map(Value::tuple);
            }
        }
        let Some(&first) = ls.first() else {
            return eval(&env(self, st!(w)), e, &mut w.frame);
        };
        let v = self.binding(w, first, e)?;
        if let (Some(writes), Value::Tuple(items)) = (&mut w.writes, &v) {
            let source = writes.locals[&first].clone();
            for (i, (&l, item)) in ls.iter().zip(items.iter()).enumerate() {
                let mut part = source.clone();
                part.select(&[Part::Index(Value::Int(i as i64))], item.clone());
                writes.locals.insert(l, part);
            }
        }
        Ok(v)
    }

    fn assign(&self, w: &mut Work, target: &LVal, op: AssignOp, value: &E) -> R<()> {
        let span = target.span;
        let start = self.root(w, &target.root, span)?;
        // Keys along the path are evaluated before anything changes.
        let mut keys = Vec::with_capacity(target.path.len());
        for p in &target.path {
            keys.push(match p {
                PathStep::Index(e) => Some(eval(&env(self, st!(w)), e, &mut w.frame)?),
                PathStep::Field(_) => None,
            });
        }
        // Only replay collects the reads that actually happen, including
        // short-circuit decisions and the selected keys of maps.
        let notes = w.writes.as_ref().map(|_| Reads::replay(value));
        let (mut v, direct) = {
            let mut en = env(self, st!(w));
            en.reads = notes.as_ref();
            match &notes {
                Some(reads) => crate::reads::noted(&en, reads, value, &mut w.frame)?,
                None => (eval(&en, value, &mut w.frame)?, false),
            }
        };
        let (mut path, mut keys) = (target.path.as_slice(), keys.as_slice());
        let mut found = match start {
            Start::Slot(slot, name) => Some((slot, name)),
            Start::Value(_) => None,
        };
        let mut through = matches!(target.root, Root::ActorVar(..)) && found.is_some();
        if path.iter().any(|p| matches!(p, PathStep::Field(_))) {
            let en = env(self, st!(w));
            if let Some((slot, n)) = self.through_copies(&en, start, path, keys, span)? {
                through = true;
                found = Some((slot, &self.m.slots[slot].name));
                (path, keys) = (&path[n..], &keys[n..]);
            }
        }
        if self.monitor && through {
            return Err(EvalError::new(
                span,
                "a monitor may read the model's variables but not change them",
            ));
        }
        let Some((slot, name)) = found else {
            return Err(EvalError::new(span, "only variables can be assigned"));
        };
        let mut ty: &Ty = &self.m.slots[slot].ty;
        // Render only the path leading up to a diagnostic.
        let shown_name = |len| {
            use std::fmt::Write;
            let mut text = name.to_owned();
            for (p, k) in path.iter().zip(keys).take(len) {
                match (p, k) {
                    (PathStep::Index(_), Some(k)) => write!(text, "[{}]", self.m.show(k)).unwrap(),
                    (PathStep::Field(f), _) => write!(text, ".{}", self.m.syms.name(*f)).unwrap(),
                    _ => {}
                }
            }
            text
        };
        // A part of a value from a constant set, or of a type like
        // `A or B`, has no type of its own: the whole value, found after this
        // many steps, must be one of the set or type.
        let mut whole = None;
        // Setting the value for a key that a `partial map` lacks adds the key.
        let mut new = None;
        for (i, (p, k)) in path.iter().zip(keys).enumerate() {
            while let Ty::Optional(t) = ty {
                ty = t;
            }
            if let Ty::OneOf(_) | Ty::Either(_) = ty {
                whole = Some(i);
                break;
            }
            match (p, k) {
                (PathStep::Index(_), Some(k)) => {
                    if let (Ty::Map(of, _, Keys::Some), true) = (ty, i + 1 == path.len()) {
                        new = Some((&**of, k));
                    }
                    ty = match ty {
                        Ty::Map(_, t, _) | Ty::List(t, _) => t,
                        Ty::Tuple(ts) => match k {
                            Value::Int(i) if *i >= 0 && (*i as usize) < ts.len() => {
                                &ts[*i as usize]
                            }
                            _ => {
                                return Err(EvalError::new(
                                    span,
                                    format!(
                                        "position {} is outside a tuple of length {}",
                                        self.m.show(k),
                                        ts.len()
                                    ),
                                ))
                            }
                        },
                        _ => ty,
                    };
                }
                (PathStep::Field(f), _) => {
                    ty = match ty {
                        Ty::Record(fs) => match fs.iter().find(|(s, _)| s == f) {
                            Some((_, t)) => t,
                            None => {
                                return Err(EvalError::new(
                                    span,
                                    format!(
                                        "`{}` has no field `{}`",
                                        shown_name(i),
                                        self.m.syms.name(*f)
                                    ),
                                ))
                            }
                        },
                        _ => {
                            return Err(EvalError::new(
                                span,
                                format!(
                                    "`{}` has no field that can be changed on its own",
                                    shown_name(i)
                                ),
                            ))
                        }
                    };
                }
                _ => {}
            }
        }
        if op != AssignOp::Set {
            let en = env(self, st!(w));
            let cur = part_at(&en, slot, path, keys, span)?;
            let a = as_int(&en, &cur, span)?;
            let b = as_int(&en, &v, value.span)?;
            let r = if op == AssignOp::Add {
                a.checked_add(b)
            } else {
                a.checked_sub(b)
            };
            v = Value::Int(r.ok_or_else(|| EvalError::new(span, "the number is too large"))?);
        }
        let new = match (new, whole, keys.last()) {
            (Some((of, k)), ..) => {
                let k = of.coerce(k.clone(), &key_fn(self.m), self.m.either.is_some());
                of.check(&k, self.reach).map_err(|e| {
                    EvalError::misfit(span, e, || {
                        format!(
                            "`{}` would get the key {}; its keys are of type {}",
                            shown_name(path.len() - 1),
                            self.m.show(&k),
                            of.show(self.m)
                        )
                    })
                })?;
                Some(k)
            }
            // The whole value is checked, also this key.
            (None, Some(_), Some(k)) if ty.may_lack_keys() => k.clone(),
            _ => None,
        };
        // A new key with copies of an `actor A in S` in it, as it was given.
        let given = keys.last().and_then(|k| k.as_ref());
        let given = new.as_ref().and(given);
        let given = given.filter(|k| needs_coercion(k, true));
        let lost = || {
            let message = format!(
                "`{}` would get the key {} with a copy inside, but its keys have the \
                 copy’s `id` there: write the `id`, such as `me.id`",
                shown_name(path.len() - 1),
                given.map_or_else(String::new, |k| self.m.show(k))
            );
            EvalError::new(span, message)
        };
        let misfit = |v: &Value, misfit, len| {
            EvalError::misfit(span, misfit, || {
                format!(
                    "`{}` would become {}; its type is {}",
                    shown_name(len),
                    self.m.show(v),
                    ty.show(self.m)
                )
            })
        };
        if whole.is_none() {
            v = ty.coerce(v, &key_fn(self.m), self.m.either.is_some());
            ty.check(&v, self.reach)
                .map_err(|e| misfit(&v, e, path.len()))?;
        }
        let mut update = None;
        if let (Some(writes), Some(notes)) = (&mut w.writes, notes) {
            writes.lines.insert(slot, span.start);
            if matches!(self.m.slots[slot].init, SlotInit::Var(_, Some(_))) {
                update = Some(snapshot(self.m, writes, st!(w), notes, direct, v.clone()));
            }
        }
        *self.place(
            w,
            slot,
            path,
            keys,
            new,
            span,
            update.as_mut().map(|u| &mut u.target),
        )? = v;
        if let (Some(writes), Some(update)) = (&mut w.writes, update) {
            writes.inputs.entry(slot).or_default().push(update);
        }
        if let Some(n) = whole {
            let (full, all) = (path, keys);
            let (path, keys) = (&path[..n], &keys[..n]);
            let v = part_at(&env(self, st!(w)), slot, path, keys, span)?;
            let v = ty.coerce(v, &key_fn(self.m), self.m.either.is_some());
            if let Err(e) = ty.check(&v, self.reach) {
                let map = &full[..full.len() - 1];
                let map = part_at(&env(self, st!(w)), slot, map, all, span)?;
                return Err(match (has_element_for(self.m, &map, given), e) {
                    (true, Misfit::Outside) => lost(),
                    (_, e) => misfit(&v, e, n),
                });
            }
            *self.place(w, slot, path, keys, None, span, None)? = v;
        }
        // The map keeps the element of `S` where the key had a copy of an
        // `actor A in S` inside, so nothing would find the key that was given.
        if given.is_some() && self.place(w, slot, path, keys, None, span, None).is_err() {
            return Err(lost());
        }
        Ok(())
    }

    /// The channel instance (slot) a reference names.
    fn chan_slot(&self, state: St, frame: &mut Vec<Value>, c: &ChanRef, span: Span) -> R<usize> {
        let ch = &self.m.channels[c.chan as usize];
        let inst = match (&c.index, ch.per) {
            (None, _) => 0,
            (Some(e), Some(a)) => {
                let v = { eval(&env(self, state), e, frame)? };
                match eval::actor_index(&env(self, state), a, &v, span)? {
                    Value::Actor(_, c) => c,
                    _ => unreachable!("actor_index returns a copy"),
                }
            }
            (Some(_), None) => 0,
        };
        Ok((ch.base + inst) as usize)
    }

    /// Suspend at the send. Only a completed receiver can resume this
    /// branch. Monitors, watches and fairness see one combined step.
    fn rendezvous(
        &mut self,
        pc: usize,
        mut w: Work<'_>,
        channel: u32,
        slot: usize,
        message: Value,
    ) {
        let state = st!(w).to_vec();
        w.events.push(Event::Send {
            who: self.me,
            msg: message.clone(),
        });
        for (r, unit) in self.m.units.iter().enumerate() {
            if self.ends() {
                return;
            }
            let Some(prog) = self.m.program(unit) else {
                continue;
            };
            if self.process && unit.owner == self.me && matches!(unit.kind, UnitKind::Process) {
                continue;
            }
            let reads = |ins: &Ins| matches!(&ins.i,I::Receive{chan,..} if chan.chan==channel);
            if !self.m.programs[prog as usize].code.iter().any(reads) {
                continue;
            }
            // The receiver inherits the caller's evaluation limits but starts
            // its own program with fresh locals and argument choices.
            let mut bounds = Bounds::with_limits(self.reach, self.patience);
            bounds.replay = w.writes.is_some();
            bounds.depth = self.depth;
            bounds.offer = Some(Offer {
                slot,
                message: &message,
                receiver: r as u32,
            });
            let mut replies = vec![];
            unit_steps(self.m, &state, r, bounds, &mut replies);
            for reply in replies {
                let Step::Next {
                    changes,
                    events,
                    progress,
                    share,
                    ..
                } = reply
                else {
                    self.out.push(reply);
                    continue;
                };
                let mut branch = w.fork();
                for (slot, v) in changes {
                    branch.set(slot as usize, v);
                }
                if let (Some(sender), Some(receiver)) = (&mut branch.writes, &events.writes) {
                    sender.lines.extend(&receiver.lines);
                    for (&slot, updates) in &receiver.inputs {
                        sender
                            .inputs
                            .entry(slot)
                            .or_default()
                            .extend_from_slice(updates);
                    }
                }
                branch.events.extend(events.into_vec());
                let sender_progress = self.progress;
                self.progress |= progress;
                let first = self.out.len();
                self.exec(pc + 1, branch);
                self.progress = sender_progress;
                for weight in shares(&mut self.out[first..]) {
                    *weight *= share;
                }
            }
        }
    }

    fn send(&self, w: &mut Work, c: &ChanRef, msg: &E, broadcast: bool, span: Span) -> R<Sent> {
        let ch = &self.m.channels[c.chan as usize];
        let v = { eval(&env(self, st!(w)), msg, &mut w.frame)? };
        let v = ch
            .msg_ty
            .coerce(v, &key_fn(self.m), self.m.either.is_some());
        let misfit = |misfit| {
            EvalError::misfit(span, misfit, || {
                format!(
                    "{} is not a message of `{}`, whose type is {}",
                    self.m.show(&v),
                    ch.name,
                    ch.msg_ty.show(self.m)
                )
            })
        };
        let fits = ch.msg_ty.check(&v, self.reach);
        if let Err(Misfit::Outside) = fits {
            return Err(misfit(Misfit::Outside));
        }
        let slots = if broadcast {
            ch.base as usize..ch.base as usize + ch.instances as usize
        } else {
            let slot = self.chan_slot(st!(w), &mut w.frame, c, span)?;
            slot..slot + 1
        };
        if ch.sync {
            if self.offer.is_some() {
                return Ok(Sent::Blocked);
            }
            if w.events.iter().any(|e| e.receiver().is_some()) {
                return Err(EvalError::new(
                    span,
                    "only one rendezvous is allowed in a step",
                ));
            }
            fits.map_err(misfit)?;
            return Ok(Sent::Rendezvous(slots.start, v));
        }
        let is_full = |s: usize| matches!(&st!(w)[s], Value::List(q) if q.len() >= ch.capacity);
        if !ch.drop_when_full && slots.clone().any(is_full) {
            return Ok(Sent::Blocked);
        }
        // Only a message that some queue takes is kept.
        if !slots.clone().all(is_full) {
            fits.map_err(misfit)?;
        }
        for s in slots {
            if let Value::List(q) = w.slot_mut(s) {
                if q.len() >= ch.capacity {
                    continue;
                }
                let q = Arc::make_mut(q);
                q.push(v.clone());
                if ch.delivery == Delivery::Reorder {
                    q.sort();
                }
                if let Some(writes) = &mut w.writes {
                    writes.lines.insert(s, span.start);
                }
            }
        }
        w.events.push(Event::Send {
            who: self.me,
            msg: v,
        });
        Ok(Sent::Buffered)
    }

    fn receive<'w>(&self, w: &Work<'w>, c: &ChanRef, pat: &Pat, span: Span) -> R<Vec<Work<'w>>> {
        let ch = &self.m.channels[c.chan as usize];
        let mut probe = pool::copy(&w.frame);
        let slot = self.chan_slot(st!(w), &mut probe, c, span);
        pool::give(probe);
        let slot = slot?;
        let offer = self.offer.filter(|o| o.slot == slot);
        let state = st!(w);
        let q: &[Value] = match offer {
            Some(o) => std::slice::from_ref(o.message),
            None => match &state[slot] {
                Value::List(q) => q,
                _ => return Ok(vec![]),
            },
        };
        let mut out = Vec::new();
        for p in deliverable(self.m, self.me, q, ch.delivery) {
            let mut frame = pool::copy(&w.frame);
            let ok = {
                let en = env(self, st!(w));
                eval::match_pat(&en, pat, &q[p], &mut frame)?
            };
            if !ok {
                pool::give(frame);
                continue;
            }
            let mut changes = pool::copy_changes(&w.changes);
            let msg = if let Some(o) = offer {
                o.message.clone()
            } else {
                let mut l = q.to_vec();
                let msg = l.remove(p);
                put(&mut changes, slot, Value::list(l));
                msg
            };
            let mut events = w.events.clone();
            events.push(Event::Receive {
                who: self.me,
                msg,
                receiver: offer.map(|o| o.receiver),
            });
            let mut writes = w.writes.clone();
            if offer.is_none() {
                if let Some(notes) = &mut writes {
                    notes.lines.insert(slot, span.start);
                }
            }
            out.push(Work {
                writes,
                base: w.base,
                changes,
                frame,
                events,
                picks: w.picks,
                late: w.late.clone(),
            });
        }
        Ok(out)
    }

    fn spawn(&self, w: &mut Work, a: u32, args: &[(u32, E)], span: Span) -> R<bool> {
        let actor = &self.m.actors[a as usize];
        let alive = actor.alive.expect("spawn needs a pool");
        let Some(c) =
            (0..actor.copies).find(|&c| st!(w)[actor.slot(c, alive)] == Value::Bool(false))
        else {
            return Ok(false);
        };
        let mut vals = Vec::new();
        // A value outside of its type counts before one that is only beyond.
        let mut beyond = Ok(());
        for (var, e) in args {
            let v = { eval(&env(self, st!(w)), e, &mut w.frame)? };
            let ty = &actor.vars[*var as usize].ty;
            let v = ty.coerce(v, &key_fn(self.m), self.m.either.is_some());
            if let Err(misfit) = ty.check(&v, self.reach) {
                let error = EvalError::misfit(span, misfit, || {
                    format!(
                        "`{}` of a new `{}` would be {}; its type is {}",
                        self.m.syms.name(actor.vars[*var as usize].name),
                        actor.name,
                        self.m.show(&v),
                        ty.show(self.m)
                    )
                });
                match misfit {
                    Misfit::Outside => return Err(error),
                    Misfit::Beyond(_) => beyond = beyond.and(Err(error)),
                }
            }
            vals.push((*var, v));
        }
        beyond?;
        w.set(actor.slot(c, alive), Value::Bool(true));
        for (var, v) in vals {
            w.set(actor.slot(c, var), v);
        }
        Ok(true)
    }
}
