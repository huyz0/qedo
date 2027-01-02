//! The compiled model: a flat transition system over slots of state.
//!
//! Names are resolved, processes are split into steps, and channels, faults,
//! timers and pools have become ordinary state slots plus extra units. The
//! checker only ever sees this form.

use crate::ty::{Reach, Ty};
use crate::value::{Sym, Value};
use qedo_core::ast::{AssignOp, BinaryOp, QuantKind};
use qedo_core::Span;
use std::collections::{HashMap, HashSet};

pub type Slot = u32;
pub type Local = u32;

/// A resolved expression.
#[derive(Clone, Debug)]
pub struct E {
    pub k: K,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    Len,
    Min,
    Max,
    Abs,
    First,
    Last,
    Rest,
    Append,
    With,
    Without,
    Keys,
    Values,
    Range,
    Powerset,
    Maps,
    Closure,
    Reachable,
    /// The members of the sets in a set.
    JoinSets,
    /// The items of the lists in a list.
    JoinLists,
    /// The pairs of the maps in a list, of which the last for a key counts, or
    /// in a set, if no key is in two of them.
    JoinMaps,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comp {
    List,
    Set,
    Map,
}

#[derive(Clone, Debug)]
pub enum K {
    Lit(Value),
    /// A global (or monitor) variable.
    Global(Slot),
    /// Variable `var` of the copy taking the step (`me`).
    Own {
        actor: u32,
        var: u32,
    },
    Local(Local),
    Me,
    /// `x.f`: record or variant field, actor variable, or `id`.
    Field(Box<E>, Sym),
    /// `x[i]` on a map, list or tuple.
    Index(Box<E>, Box<E>),
    /// `A[i]`: the copy of actor `actor` with id (or key) `i`.
    ActorIndex(u32, Box<E>),
    /// The messages waiting in a channel, of the copy it is indexed with.
    Queue(u32, Option<Box<E>>),
    Neg(Box<E>),
    Not(Box<E>),
    Binary(BinaryOp, Box<E>, Box<E>),
    Cond(Box<E>, Box<E>, Box<E>),
    Call(u32, Vec<E>),
    Builtin(Builtin, Vec<E>),
    /// A variant with fields; each value is coerced to the field type.
    Variant(Sym, Vec<(E, Ty)>),
    /// A record, fields sorted by name.
    Record(Vec<(Sym, E, Ty)>),
    Tuple(Vec<E>),
    List(Vec<E>),
    Set(Vec<E>),
    MapLit(Vec<(E, E)>),
    Comprehension {
        kind: Comp,
        element: Box<E>,
        value: Option<Box<E>>,
        binds: Vec<Local>,
        domain: Box<E>,
        filter: Option<Box<E>>,
    },
    Quant {
        kind: QuantKind,
        binds: Vec<Local>,
        domain: Box<E>,
        filter: Option<Box<E>>,
        body: Box<E>,
    },
    /// `fold t from e for x in S: e`; `result` holds the result so far.
    Fold {
        result: Local,
        first: Box<E>,
        binds: Vec<Local>,
        domain: Box<E>,
        filter: Option<Box<E>>,
        body: Box<E>,
    },
    /// `x is at label`
    IsAt(Box<E>, Sym),
    /// `x is done`
    IsDone(Box<E>),
    /// `t expired`
    Expired(Box<E>),
    /// `was e`
    Was(Box<E>),
    /// `last step is E`
    LastStep(Box<EventPat>),
    /// `enabled A(1, _)`: some step from this state fits the pattern. With
    /// values, it is one of an action with that many parameters. `None` is any.
    Enabled(Box<EventPat>, Vec<Option<E>>),
}

impl E {
    pub fn new(k: K, span: Span) -> E {
        E { k, span }
    }
}

/// A pattern in `match`, a handler or `receive`.
#[derive(Clone, Debug)]
pub enum Pat {
    /// `_`
    Any,
    Bind(Local),
    Eq(E),
    /// `Name` or `Name(field: p, …)`: field index and sub-pattern.
    Variant(Sym, Vec<(usize, Pat)>),
}

/// The target of an assignment.
#[derive(Clone, Debug)]
pub struct LVal {
    pub root: Root,
    pub path: Vec<PathStep>,
    /// Only the running step shows whether the path goes through a copy of an
    /// actor. If so, this changes a variable of that copy, not the root.
    pub open: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Root {
    Global(Slot),
    Own {
        actor: u32,
        var: u32,
    },
    Local(Local),
    /// `q.x = …` where `q` is a copy of an actor.
    ActorVar(E, Sym),
}

#[derive(Clone, Debug)]
pub enum PathStep {
    Index(E),
    Field(Sym),
}

/// A channel named in `send`, `receive` or a handler: `net` or `inbox[s]`.
#[derive(Clone, Debug)]
pub struct ChanRef {
    pub chan: u32,
    pub index: Option<E>,
}

#[derive(Clone, Debug)]
pub struct Ins {
    pub i: I,
    pub span: Span,
}

/// One instruction of a step program.
#[derive(Clone, Debug)]
pub enum I {
    Assign {
        target: LVal,
        op: AssignOp,
        value: E,
    },
    Let(Local, E),
    LetTuple(Vec<Local>, E),
    When(E),
    /// One value of the collection, for each of them. With `weighted`, a
    /// literal map says how often a simulation takes a value.
    Pick(Local, E, Option<E>),
    JumpIfNot(E, usize),
    Jump(usize),
    /// Matches `value`; binds and continues, or jumps to `otherwise`.
    Match {
        value: E,
        pat: Pat,
        otherwise: usize,
    },
    ForInit(Local, E),
    /// Takes the next element into `vars` (destructuring a tuple when there are
    /// several), or jumps to `exit` when none are left.
    ForNext {
        iter: Local,
        vars: Vec<Local>,
        exit: usize,
    },
    /// Ends a process step; the next one starts at `next`. Locals in `clear`
    /// go out of scope.
    Then {
        next: usize,
        clear: Vec<Local>,
    },
    Stop,
    Fail(String),
    Assert(E, String),
    Send {
        chan: ChanRef,
        msg: E,
        broadcast: bool,
    },
    Receive {
        chan: ChanRef,
        pat: Pat,
    },
    Spawn {
        actor: u32,
        args: Vec<(u32, E)>,
    },
    StartTimer {
        target: LVal,
        duration: E,
    },
    /// End of the body.
    End,
}

impl I {
    /// The locals that it sets.
    pub fn sets(&self, out: &mut Vec<Local>) {
        match self {
            I::Let(l, _) | I::Pick(l, ..) | I::ForInit(l, _) => out.push(*l),
            I::LetTuple(all, _) => out.extend(all),
            I::ForNext { iter, vars, .. } => {
                out.push(*iter);
                out.extend(vars);
            }
            I::Receive { pat, .. } | I::Match { pat, .. } => pat.sets(out),
            _ => {}
        }
    }
}

impl Pat {
    fn sets(&self, out: &mut Vec<Local>) {
        match self {
            Pat::Any | Pat::Eq(_) => {}
            Pat::Bind(l) => out.push(*l),
            Pat::Variant(_, fields) => fields.iter().for_each(|(_, pat)| pat.sets(out)),
        }
    }
}

/// Where a step starting at `at` begins to do something: one with a name of
/// its own may start at a jump to code that others share.
pub(crate) fn lands(code: &[Ins], mut at: usize) -> usize {
    // Every way round has an instruction other than these.
    while let I::Jump(to) = code[at].i {
        at = to;
    }
    at
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub code: Vec<Ins>,
    /// Where the instructions stand, if `code` says for each only where the
    /// module is named that it comes from. Otherwise empty.
    pub spans: Vec<Span>,
    /// Number of locals.
    pub frame: usize,
    /// The names of the locals, as written in the model.
    pub names: Vec<String>,
    /// How many of the first instructions choose a parameter of an action.
    pub params: usize,
}

#[derive(Clone, Debug)]
pub struct Def {
    pub name: String,
    pub params: usize,
    pub frame: usize,
    /// The names of the locals, as written in the model.
    pub names: Vec<String>,
    pub body: E,
    /// The value, if it is always the same set of all maps. Another value that
    /// is always the same stands in `body`.
    pub value: Option<crate::eval::AllMaps>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fairness {
    Unfair,
    Weak,
    Strong,
}

#[derive(Clone, Debug)]
pub enum UnitKind {
    /// A top-level action, an actor action or a message handler.
    Program {
        prog: u32,
        event: Option<Sym>,
        progress: bool,
    },
    /// An actor's process; its position is in the copy's `pc` slot.
    Process,
    /// Drops messages the actor ignores from the head of a channel instance.
    Ignore {
        chan: u32,
        instance: u32,
        names: Vec<Sym>,
    },
    Lose {
        chan: u32,
        instance: u32,
    },
    Duplicate {
        chan: u32,
        instance: u32,
    },
    Crash,
    Restart {
        reset: Vec<u32>,
    },
    Tick,
}

/// A fairness unit: one action, process or handler of one actor copy, or one
/// of the extra steps added by channels, faults and timers.
#[derive(Clone, Debug)]
pub struct Unit {
    pub name: String,
    pub kind: UnitKind,
    /// The actor copy the unit belongs to.
    pub owner: Option<(u32, u32)>,
    pub fairness: Fairness,
}

/// One `fair` line, for one choice of the values of its `for each`: some step
/// of these actions that changes the state happens again and again, as long as
/// one stays possible.
#[derive(Clone, Debug)]
pub struct Promise {
    /// Which line it comes from: promises of one line have the same number.
    pub line: usize,
    /// `line 3`, for people.
    pub place: String,
    /// Never [`Fairness::Unfair`].
    pub fairness: Fairness,
    pub steps: Vec<PromisedStep>,
}

/// An action that a [`Promise`] is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PromisedStep {
    /// The actor and its copy, or any copy. `None` for a top-level action.
    pub who: Option<(u32, Option<u32>)>,
    pub name: Sym,
    /// Only with some values or under a condition: see [`Model::narrowed`].
    pub only: Option<u32>,
}

/// An action with some values, and under some conditions, as in
/// `Return(c, held[c]) when held[c] != {}`. All is about the state before the
/// step.
#[derive(Clone, Debug)]
pub struct Narrowed {
    pub conditions: Vec<E>,
    /// The values that are given, and the locals of `program` that hold them.
    pub values: Vec<(Local, E)>,
    /// The code of the action, which chooses only these values.
    pub program: Program,
}

impl PromisedStep {
    /// The same action of all copies.
    pub fn of_any_copy(self) -> PromisedStep {
        let who = self.who.map(|(actor, _)| (actor, None));
        PromisedStep { who, ..self }
    }

    pub fn is(&self, unit: &Unit) -> bool {
        let UnitKind::Program { event, .. } = unit.kind else {
            return false;
        };
        let owner = match (self.who, unit.owner) {
            (None, None) => true,
            (Some((a, c)), Some((b, d))) => a == b && c.is_none_or(|c| c == d),
            _ => false,
        };
        owner && event == Some(self.name)
    }
}

impl Promise {
    pub fn is_about(&self, unit: &Unit) -> bool {
        self.steps.iter().any(|step| step.is(unit))
    }
}

#[derive(Clone, Debug)]
pub struct Process {
    pub prog: u32,
    pub entry: usize,
    /// Step labels and the positions they name.
    pub labels: HashMap<Sym, Vec<usize>>,
    /// The label shown for the step starting at a position.
    pub label_at: HashMap<usize, Sym>,
    /// Positions of steps marked `(progress)`.
    pub progress: Vec<usize>,
    pub fairness: Fairness,
}

#[derive(Clone, Debug)]
pub struct ActorVar {
    pub name: Sym,
    pub ty: Ty,
    pub init: Init,
}

#[derive(Clone, Debug)]
pub enum Init {
    Value(E),
    Any,
    AnyOf(E),
}

#[derive(Clone, Debug)]
pub struct Actor {
    pub name: String,
    pub copies: u32,
    /// For `actor A in S`: the element of `S` for each copy.
    pub keys: Option<Vec<Value>>,
    /// `actor A` without `count`/`in`/`pool`: written `A`, not `A[1]`.
    pub single: bool,
    pub pool: bool,
    /// It `may pause`: none of its steps is ever forced.
    pub pauses: bool,
    pub deferred: Vec<Sym>,
    /// Only lowered transitions may assign this actor variable.
    pub state_position: Option<Sym>,
    pub base: Slot,
    pub stride: u32,
    pub vars: Vec<ActorVar>,
    pub var_index: HashMap<Sym, u32>,
    pub process: Option<Process>,
    /// Offsets inside a copy's block.
    pub pc: Option<u32>,
    pub frame: Option<(u32, u32)>,
    pub alive: Option<u32>,
    pub crashed: Option<u32>,
    /// Var indices of timers.
    pub timers: Vec<u32>,
    /// Names of actions, handlers' messages and labels usable as events.
    pub step_names: Vec<Sym>,
}

impl Actor {
    pub fn slot(&self, copy: u32, offset: u32) -> usize {
        (self.base + copy * self.stride + offset) as usize
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Delivery {
    Fifo,
    Reorder,
}

#[derive(Clone, Debug)]
pub struct Channel {
    pub name: String,
    pub per: Option<u32>,
    pub instances: u32,
    pub capacity: usize,
    pub base: Slot,
    pub msg_ty: Ty,
    pub delivery: Delivery,
    pub sync: bool,
    pub lossy: bool,
    pub duplicate: bool,
    pub drop_when_full: bool,
    pub fair_loss: bool,
}

/// The place of an action in [`Event::Step`]: none in a process.
pub const ACTION: u32 = u32::MAX;

/// What happened in a step, for event patterns, monitors and `last step is`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Event {
    /// An action or process step: who took it and its name.
    Step {
        who: Option<(u32, u32)>,
        name: Sym,
        /// Where a process step starts in its program, as labels can repeat;
        /// `ACTION` for an action.
        at: u32,
    },
    Send {
        who: Option<(u32, u32)>,
        msg: Value,
    },
    Receive {
        /// The second fairness unit of a rendezvous.
        receiver: Option<u32>,
        who: Option<(u32, u32)>,
        msg: Value,
    },
}

impl Event {
    pub(crate) fn receiver(&self) -> Option<u32> {
        match self {
            Event::Receive { receiver, .. } => *receiver,
            _ => None,
        }
    }
}

/// Who an event pattern is about.
#[derive(Clone, Debug)]
pub enum Who {
    /// A top-level action.
    Top,
    /// The copy this expression evaluates to.
    Expr(E),
    /// Any copy of the actor.
    AnyCopy(u32),
    /// Any copy; its id (or key) is bound to the local.
    Bind(u32, Local),
}

/// One event in a pattern, `last step is`, or a monitor handler.
#[derive(Clone, Debug)]
pub enum EventPat {
    Step {
        who: Who,
        name: Sym,
    },
    Send {
        who: Who,
        pat: Pat,
    },
    Receive {
        who: Who,
        pat: Pat,
    },
    /// `[condition]`, true in the state after the step.
    State(E),
    /// `any progress step`
    Progress,
}

impl EventPat {
    pub fn who(&self) -> Option<&Who> {
        match self {
            EventPat::Step { who, .. }
            | EventPat::Send { who, .. }
            | EventPat::Receive { who, .. } => Some(who),
            EventPat::State(_) | EventPat::Progress => None,
        }
    }
}

#[derive(Clone, Debug)]
pub enum Link {
    Then,
    Immediately,
    /// With the place where the event is written.
    Without(EventPat, Span),
}

/// `A then B then, without C, D`.
#[derive(Clone, Debug)]
pub struct Pattern {
    pub events: Vec<EventPat>,
    /// Where each event is written.
    pub spans: Vec<Span>,
    /// `links[i]` joins `events[i]` and `events[i + 1]`.
    pub links: Vec<Link>,
    pub frame: usize,
}

/// A temporal formula before conversion to an automaton.
#[derive(Clone, Debug)]
pub enum Formula {
    Atom(E),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Always(Box<Formula>),
    Eventually(Box<Formula>),
    Next(Box<Formula>),
    Until(Box<Formula>, Box<Formula>),
}

#[derive(Clone, Debug)]
pub enum Check {
    /// Holds in every reachable state and after every step.
    Invariant(E),
    /// Holds in every initial state.
    Start(E),
    Possible(E),
    AlwaysPossible(E),
    /// No step changes the value.
    Conserved(E),
    /// No run contains the pattern.
    Never(Pattern),
    /// Some run contains the pattern.
    Witness(Pattern),
    /// Every fair run satisfies the formula.
    Ltl(Formula),
}

#[derive(Clone, Debug)]
pub struct Instance {
    /// The values of `for each` variables, e.g. `p = Phil[1]`; empty if none.
    pub binding: String,
    pub check: Check,
    /// Locals used by the expressions.
    pub frame: usize,
    /// The names of the locals, as written in the model.
    pub names: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct Property {
    pub name: String,
    pub span: Span,
    pub instances: Vec<Instance>,
}

#[derive(Clone, Debug)]
pub struct MonitorHandler {
    pub event: EventPat,
    pub prog: u32,
}

#[derive(Clone, Debug)]
pub struct Monitor {
    pub name: String,
    pub handlers: Vec<MonitorHandler>,
}

#[derive(Clone, Debug)]
pub struct SlotInfo {
    pub name: String,
    pub ty: Ty,
    pub init: SlotInit,
    /// Its initial value reads variables, which come before it.
    pub follows: bool,
}

impl SlotInfo {
    /// Whether this is a variable at the top of the model, which every actor
    /// can change.
    pub fn is_shared(&self) -> bool {
        matches!(self.init, SlotInit::Var(_, None)) && !self.is_monitor()
    }

    /// Whether this is a variable of a monitor.
    pub fn is_monitor(&self) -> bool {
        self.name.ends_with(" (monitor)")
    }
}

#[derive(Clone, Debug)]
pub enum SlotInit {
    /// A global, monitor or actor variable (actor and copy for `me`).
    Var(Init, Option<(u32, u32)>),
    Fixed(Value),
}

/// How the state space is searched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Engine {
    /// Every reachable state, breadth first.
    Explore,
    /// Random runs (`runs` of them, up to `max depth` steps each).
    Simulate,
}

/// How a simulated run chooses its next step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    Random,
    Coverage,
    Pct,
}

#[derive(Clone, Debug)]
pub struct Settings {
    pub max_depth: Option<usize>,
    /// No steps are followed from states where one of these is false.
    pub constraint: Vec<E>,
    /// Nothing is followed after a step for which one of these is false.
    pub step_limits: Vec<E>,
    pub deadlock: bool,
    pub reach: Reach,
    pub max_states: usize,
    pub engine: Engine,
    /// Number of runs when simulating.
    pub runs: usize,
    /// Seed of the random choices when simulating.
    pub seed: u64,
    pub strategy: Strategy,
    /// Use bitstate hashing to limit breadth-first expansion.
    pub approximate: bool,
    /// Symmetry reduction (`symmetry auto`, the default) or not (`off`).
    pub symmetry: bool,
    /// Skip orders of steps that cannot matter (`skip orders on`).
    pub skip_orders: bool,
    /// Slots left out of state identity (`ignore x`, TLC's VIEW). With
    /// `ignore all but e`, those of every `var`.
    pub ignore: Vec<Slot>,
    /// What `ignore all but` keeps of them.
    pub all_but: Option<E>,
}

/// Steps per run when simulating without `max depth`.
pub const DEFAULT_SIM_DEPTH: usize = 100;

/// A promise names so many copies of an actor, and not more.
const COPIES: usize = 3;

impl Settings {
    /// The variables that are not part of a state's identity. A simulated
    /// run goes on from its own last state, not from a stored one that
    /// differs in ignored variables, so a simulation tells all states apart.
    pub fn ignored(&self) -> &[Slot] {
        match self.engine {
            Engine::Explore => &self.ignore,
            Engine::Simulate => &[],
        }
    }

    /// Whether states can be the same that differ in some variables.
    pub fn ignores(&self) -> bool {
        !self.ignored().is_empty() || self.view().is_some()
    }

    /// The expression of `ignore all but`, unless a simulation tells all
    /// states apart.
    pub fn view(&self) -> Option<&E> {
        let all_but = self.all_but.as_ref();
        all_but.filter(|_| self.engine == Engine::Explore)
    }
}

impl Default for Settings {
    fn default() -> Self {
        Settings {
            max_depth: None,
            constraint: vec![],
            step_limits: vec![],
            deadlock: true,
            reach: Reach::default(),
            max_states: 5_000_000,
            engine: Engine::Explore,
            runs: 1000,
            seed: 1,
            strategy: Strategy::Random,
            approximate: false,
            symmetry: true,
            skip_orders: false,
            all_but: None,
            ignore: vec![],
        }
    }
}

/// A `show name = value` line of a `view` block.
#[derive(Clone, Debug)]
pub struct ViewShow {
    pub name: String,
    pub value: E,
    /// Its type, where it is plain to see.
    pub ty: Option<Ty>,
}

#[derive(Clone, Debug)]
pub struct Model {
    pub name: String,
    pub syms: crate::compile::Interner,
    pub slots: Vec<SlotInfo>,
    pub assumes: Vec<E>,
    pub actors: Vec<Actor>,
    pub channels: Vec<Channel>,
    pub programs: Vec<Program>,
    /// Program and starting instruction of each urgent step.
    pub urgent: Vec<(u32, usize)>,
    pub defs: Vec<Def>,
    pub units: Vec<Unit>,
    /// The `fair` lines. The actions in them are [`Fairness::Unfair`] units.
    pub promises: Vec<Promise>,
    /// The actions, of any copy, in the `fair` lines. A `where` can leave a
    /// copy without a promise.
    pub in_promises: Vec<PromisedStep>,
    pub narrowed: Vec<Narrowed>,
    pub done_when: Option<E>,
    pub pauses: Vec<E>,
    pub has_processes: bool,
    pub monitors: Vec<Monitor>,
    pub properties: Vec<Property>,
    /// Property indices proved over the symbolic sweep before exploration.
    pub(crate) conservation: HashMap<usize, Vec<String>>,
    /// Display predicates evaluated only when serializing a reachable state.
    pub state_colours: Vec<(E, String)>,
    /// `show name = value` lines, evaluated for each written state.
    pub view_shows: Vec<ViewShow>,
    /// The enum types that lines of a `view` block name.
    pub view_types: Vec<(String, Ty)>,
    pub view_groups: Vec<(String, Vec<E>)>,
    pub settings: Settings,
    /// Things the result should mention, e.g. settings that are not implemented.
    pub notes: Vec<String>,
    /// Source locations for compiler notes, indexed before runtime notes are appended.
    pub note_spans: Vec<Span>,
    /// The constant values of a sweep, e.g. `N = 3`.
    pub sweep: Vec<(String, Value)>,
    /// Variant name to field names, for printing.
    pub variant_fields: HashMap<Sym, Vec<Sym>>,
    /// Where each `refines` is, which is also where the parts of its rules are,
    /// apart from the meanings in it.
    pub refined: Vec<Span>,
    /// The first type like `A or B`.
    pub either: Option<Span>,
    /// In an export: names are written as values that TLC can compare with
    /// anything, not as strings.
    pub names_apart: bool,
    /// Variants without fields of types that also have variants with fields.
    pub constants: HashSet<Sym>,
    /// Interchangeable actor copies and names, when the check uses symmetry reduction
    /// (set by [`crate::report::run_with`]).
    pub symmetry: Option<std::sync::Arc<crate::symmetry::Symmetry>>,
    /// The text of the model and its modules, to show parts of them.
    pub sources: std::sync::Arc<qedo_core::modules::Sources>,
}

impl Model {
    /// The code of a unit that has some.
    pub fn program(&self, unit: &Unit) -> Option<u32> {
        match (&unit.kind, unit.owner) {
            (UnitKind::Program { prog, .. }, _) => Some(*prog),
            (UnitKind::Process, Some((a, _))) => {
                Some(self.actors[a as usize].process.as_ref()?.prog)
            }
            _ => None,
        }
    }

    /// Whether `enabled` with this pattern, and so many values, looks at the
    /// steps of `unit`, if they are of the right copy.
    pub fn asks_about(&self, pat: &EventPat, values: usize, unit: &Unit) -> bool {
        if values > 0 && !self.takes(unit, values) {
            return false;
        }
        match (pat, &unit.kind, unit.owner) {
            (EventPat::Step { name, .. }, UnitKind::Program { event, .. }, _) => {
                *event == Some(*name)
            }
            (EventPat::Step { name, .. }, UnitKind::Process, Some((a, _))) => {
                let process = self.actors[a as usize].process.as_ref();
                process.is_some_and(|p| p.label_at.values().any(|label| label == name))
            }
            (EventPat::Send { .. } | EventPat::Receive { .. }, kind, _) => {
                matches!(kind, UnitKind::Program { .. } | UnitKind::Process)
            }
            _ => false,
        }
    }

    /// Whether `unit` can take so many values for its parameters.
    pub fn takes(&self, unit: &Unit, values: usize) -> bool {
        let UnitKind::Program { prog, .. } = &unit.kind else {
            return false;
        };
        self.programs[*prog as usize].params == values
    }

    /// The parts of the state whose initial values depend on others, in the
    /// order in which they get them: a variable of an actor gets its value in
    /// all copies before the next variable, as in TLA+ and in the prover.
    pub fn followers(&self) -> Vec<usize> {
        let slots = self.slots.iter().enumerate();
        let follows = slots.filter(|(_, s)| s.follows).map(|(k, _)| k);
        let mut follows: Vec<_> = follows.collect();
        // Actors have their slots one after the other, copy by copy.
        follows.sort_by_key(|&k| match self.slots[k].init {
            SlotInit::Var(_, Some((a, c))) => {
                let actor = &self.actors[a as usize];
                (actor.base as usize, k - actor.slot(c, 0), c)
            }
            _ => (k, 0, 0),
        });
        follows
    }

    /// Whether an expression of a rule that `refines` made fails if it compares
    /// different kinds of values. It is at the empty place where the name of
    /// the file starts then.
    pub fn looks_at(&self, span: Span) -> bool {
        span.is_empty() && self.refined.iter().any(|at| at.start == span.start)
    }

    /// The actions that a promise is about, like `Take or Give`. If its line
    /// makes one for each copy, or if it is about many copies, this says
    /// `Phil.Take` for all of them.
    pub fn promised(&self, promise: &Promise) -> String {
        let same = self.promises.iter().filter(|p| p.line == promise.line);
        let one = same.count() == 1;
        let mut names: Vec<String> = Vec::new();
        for step in &promise.steps {
            let name = self.syms.name(step.name);
            // Of `some p in Phil:`, not each copy.
            let actor = step.who.map(|(a, _)| a);
            let alike = promise.steps.iter().filter(|other| {
                let theirs = other.who.map(|(a, _)| a);
                theirs == actor && other.name == step.name
            });
            let copies: HashSet<_> = alike.map(|other| other.who).collect();
            let few = copies.len() <= COPIES;
            let name = match step.who {
                None => name.to_owned(),
                Some((a, Some(c))) if one && few => {
                    format!("{}.{name}", self.actor_copy_name(a, c))
                }
                Some((a, _)) => format!("{}.{name}", self.actors[a as usize].name),
            };
            if !names.contains(&name) {
                names.push(name);
            }
        }
        names.join(" or ")
    }

    /// Whether an expression of a rule that `refines` made compares a variable
    /// with the value it has. It is at the empty place where the name of the
    /// file ends then.
    pub fn settles(&self, span: Span) -> bool {
        let ends = |at: &Span| (at.end, at.end) == (span.start, span.end);
        self.refined.iter().any(ends)
    }
}

#[cfg(test)]
mod tests {
    /// All copies have a value of a variable before the next variable gets one.
    #[test]
    fn followers_go_variable_by_variable() {
        let src = "var x: 0..1 = any\nactor K count 3:\n    var a: 0..1 = x\n    \
                   var free: 0..1 = 0\n    var b: 0..1 = a\n    action Go:\n        a = b\n";
        let parsed = qedo_core::parse(src);
        let m = crate::compile::compile(src, &parsed.model)
            .unwrap()
            .remove(0);
        let names = m.followers().into_iter().map(|k| m.slots[k].name.clone());
        let names: Vec<_> = names.collect();
        let expected = ["K[1].a", "K[2].a", "K[3].a", "K[1].b", "K[2].b", "K[3].b"];
        assert_eq!(names, expected);
    }
}
