//! Evaluating expressions in a state.

use crate::exec::Patience;
use crate::ir::*;
use crate::reads::{self, Reads};
use crate::sorted::{SortedMap as BTreeMap, SortedSet as BTreeSet};
use crate::ty::{Beyond, Misfit, Reach};
use crate::value::{Sym, Value};
use qedo_core::ast::{BinaryOp, QuantKind};
use qedo_core::Span;
use std::borrow::Cow;
use std::cell::Cell;
use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

/// A runtime error: a violation with the line that caused it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalError {
    pub message: String,
    pub span: Span,
    /// The error is only that a value is beyond those that are explored: the
    /// step is skipped and the result marked incomplete, instead of a violation.
    pub beyond: Option<Beyond>,
    /// Definitions and questions about steps are nested too deeply. Who asks
    /// whether a step is possible gets no answer then.
    pub deep: bool,
}

impl EvalError {
    pub fn new(span: Span, message: impl Into<String>) -> Self {
        EvalError {
            message: message.into(),
            span,
            beyond: None,
            deep: false,
        }
    }

    /// For a value that does not fit. Nobody reads the message of one that is
    /// only beyond, and the value can be large.
    pub fn misfit(span: Span, misfit: Misfit, message: impl FnOnce() -> String) -> Self {
        EvalError {
            message: match misfit {
                Misfit::Outside => message(),
                Misfit::Beyond(_) => String::new(),
            },
            span,
            beyond: misfit.beyond(),
            deep: false,
        }
    }
}

pub type R<T> = Result<T, EvalError>;

/// A state: a full state with some slots replaced, as in the middle or at
/// the end of a step, which writes only the slots it changes (each once).
#[derive(Clone, Copy)]
pub struct St<'a> {
    pub base: &'a [Value],
    /// Replaced slots, each at most once, with their new values.
    pub over: &'a [(u32, Value)],
}

impl<'a> St<'a> {
    #[inline]
    pub fn get(self, i: usize) -> Option<&'a Value> {
        match self.over.iter().find(|(s, _)| *s as usize == i) {
            Some((_, v)) => Some(v),
            None => self.base.get(i),
        }
    }

    /// The whole state, with the replaced slots written in.
    pub fn to_vec(self) -> Vec<Value> {
        let mut v = self.base.to_vec();
        for (s, x) in self.over {
            v[*s as usize] = x.clone();
        }
        v
    }
}

impl std::ops::Index<usize> for St<'_> {
    type Output = Value;
    #[inline]
    fn index(&self, i: usize) -> &Value {
        self.get(i).expect("a slot of the state")
    }
}

impl<'a> From<&'a [Value]> for St<'a> {
    #[inline]
    fn from(base: &'a [Value]) -> St<'a> {
        St { base, over: &[] }
    }
}

impl<'a> From<&'a std::sync::Arc<[Value]>> for St<'a> {
    #[inline]
    fn from(base: &'a std::sync::Arc<[Value]>) -> St<'a> {
        St { base, over: &[] }
    }
}

impl<'a> From<&'a Vec<Value>> for St<'a> {
    #[inline]
    fn from(base: &'a Vec<Value>) -> St<'a> {
        St { base, over: &[] }
    }
}

/// Everything an expression may look at.
pub struct Env<'a> {
    pub m: &'a Model,
    pub state: St<'a>,
    /// The state before the most recent step (`was`); the state itself in an
    /// initial state.
    pub prev: &'a [Value],
    /// The copy taking the step, inside an actor.
    pub me: Option<(u32, u32)>,
    /// What the most recent step did (`last step is`).
    pub events: &'a [Event],
    /// Whether the most recent step was marked `(progress)`.
    pub progress: bool,
    /// This is an initial value: other copies may have no value yet.
    pub start: bool,
    pub depth: Cell<u32>,
    /// Takes notes of what is read, if somebody asks for them.
    pub(crate) reads: Option<&'a Reads>,
    /// Whether to give up looking for the steps of a state.
    pub(crate) patience: Option<&'a Patience<'a>>,
}

impl<'a> Env<'a> {
    pub fn new(m: &'a Model, state: &'a [Value]) -> Env<'a> {
        Env {
            m,
            state: state.into(),
            prev: state,
            me: None,
            events: &[],
            progress: false,
            start: false,
            depth: Cell::new(0),
            reads: None,
            patience: None,
        }
    }

    fn show(&self, v: &Value) -> String {
        self.m.show(v)
    }

    pub fn key(&self, a: u32, c: u32) -> Option<Value> {
        self.m.actors[a as usize]
            .keys
            .as_ref()
            .map(|k| k[c as usize].clone())
    }
}

/// Evaluates an expression that reads no state.
pub fn eval_const(m: &Model, e: &E, frame: &mut Vec<Value>) -> R<Value> {
    let env = Env::new(m, &[]);
    eval(&env, e, frame)
}

fn err<T>(span: Span, msg: impl Into<String>) -> R<T> {
    Err(EvalError::new(span, msg))
}

pub fn as_bool(env: &Env, v: &Value, span: Span) -> R<bool> {
    match v {
        Value::Bool(b) => Ok(*b),
        _ => err(span, format!("expected true or false, got {}", env.show(v))),
    }
}

pub fn as_int(env: &Env, v: &Value, span: Span) -> R<i64> {
    match v {
        Value::Int(i) => Ok(*i),
        _ => err(span, format!("expected a number, got {}", env.show(v))),
    }
}

/// The elements a collection is iterated over: set and list elements, map keys.
pub fn elements(env: &Env, v: &Value, span: Span) -> R<Vec<Value>> {
    match v {
        Value::Set(s) => Ok(s.iter().cloned().collect()),
        Value::List(l) => Ok(l.as_ref().clone()),
        Value::Map(m) => Ok(m.keys().cloned().collect()),
        _ => err(
            span,
            format!(
                "expected a set, list or map to go through, got {}",
                env.show(v)
            ),
        ),
    }
}

/// [`elements`], by reference.
fn element_refs<'v>(env: &Env, v: &'v Value, span: Span) -> R<Vec<&'v Value>> {
    match v {
        Value::Set(s) => Ok(s.iter().collect()),
        Value::List(l) => Ok(l.iter().collect()),
        Value::Map(m) => Ok(m.keys().collect()),
        _ => err(
            span,
            format!(
                "expected a set, list or map to go through, got {}",
                env.show(v)
            ),
        ),
    }
}

thread_local! {
    /// Frames of finished calls, reused by the next ones.
    static FRAMES: std::cell::RefCell<Vec<Vec<Value>>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// A frame of `n` locals for a call.
fn take_frame(n: usize) -> Vec<Value> {
    let mut f = FRAMES.with(|p| p.borrow_mut().pop()).unwrap_or_default();
    f.resize(n, Value::None);
    f
}

/// Returns a call's frame for reuse.
fn give_frame(mut f: Vec<Value>) {
    f.clear();
    FRAMES.with(|p| {
        let mut p = p.borrow_mut();
        if p.len() < 64 {
            p.push(f);
        }
    });
}

/// Equality, where a copy of `actor A in S` equals its element of `S`.
pub fn values_eq(env: &Env, a: &Value, b: &Value) -> bool {
    if a == b {
        return true;
    }
    let key_is = |v: &Value, other: &Value| match v {
        Value::Actor(a, c) => env.key(*a, *c).as_ref() == Some(other),
        _ => false,
    };
    match (a, b) {
        (Value::Actor(..), _) | (_, Value::Actor(..)) => key_is(a, b) || key_is(b, a),
        _ => false,
    }
}

/// Whether a variable that holds `a` was given `b`. A copy of `actor A in S`
/// becomes its element of `S` in a variable of that type, also inside a
/// collection. If two keys of a map become the same, the last one counts.
pub(crate) fn settled(env: &Env, a: &Value, b: &Value) -> bool {
    let all = |x: &[Value], y: &[Value]| {
        x.len() == y.len() && x.iter().zip(y).all(|(a, b)| settled(env, a, b))
    };
    if values_eq(env, a, b) {
        return true;
    }
    match (a, b) {
        (Value::Tuple(x), Value::Tuple(y)) => all(x, y),
        (Value::List(x), Value::List(y)) => all(x, y),
        // A copy and its element may both be in the new set.
        (Value::Set(x), Value::Set(y)) => {
            let within = |x: &BTreeSet<Value>, y: &BTreeSet<Value>| {
                let mut new = x.iter().filter(|a| !y.contains(a));
                new.all(|a| y.iter().any(|b| settled(env, a, b)))
            };
            within(x, y) && within(y, x)
        }
        (Value::Map(x), Value::Map(y)) => {
            let mut now = BTreeMap::new();
            for (k, b) in y.iter() {
                let key = match x.contains_key(k) {
                    true => Some(k),
                    false => x.keys().find(|key| settled(env, key, k)),
                };
                let Some(key) = key else {
                    return false;
                };
                now.insert(key, b);
            }
            let same = |(k, a)| now.get(k).is_some_and(|b| settled(env, a, b));
            x.iter().all(same)
        }
        _ => false,
    }
}

/// Fails if an expression compares two values of different kinds, such as a
/// number and a copy of an actor. This is for rules that `refines` made: a
/// constant of the simpler model may stand for another kind of value.
fn alike(env: &Env, op: BinaryOp, a: &Value, b: &Value, span: Span) -> R<()> {
    if are_alike(env, op, a, b) {
        return Ok(());
    }
    let part = match (op, b) {
        (BinaryOp::In | BinaryOp::NotIn, Value::Map(_)) => "the keys of ",
        (BinaryOp::In | BinaryOp::NotIn, _) => MEMBERS,
        _ => "",
    };
    differ_as(env.show(a), format!("{part}{}", env.show(b)), span)
}

/// How a message speaks of the values of a set or list.
const MEMBERS: &str = "the values in ";

fn are_alike(env: &Env, op: BinaryOp, a: &Value, b: &Value) -> bool {
    let key = |v: &Value| match v {
        Value::Actor(actor, copy) => env.key(*actor, *copy),
        _ => None,
    };
    let same = |a: &Value, b: &Value| {
        let keyed = |a: &Value, b: &Value| key(a).is_some_and(|k| same_kind([&k, b]));
        same_kind([a, b]) || keyed(a, b) || keyed(b, a)
    };
    match (op, b) {
        _ if a == b && !matches!(op, BinaryOp::In | BinaryOp::NotIn) => true,
        (BinaryOp::Eq | BinaryOp::Ne, _) => same(a, b),
        (BinaryOp::In | BinaryOp::NotIn, Value::List(items)) => items.iter().all(|i| same(a, i)),
        // The key of a copy is looked up, but not a copy with that key.
        (BinaryOp::In | BinaryOp::NotIn, Value::Set(items)) => {
            let key = key(a);
            let of = |v| same_kind(items.iter().chain([v]));
            of(a) || key.as_ref().is_some_and(of)
        }
        (BinaryOp::In | BinaryOp::NotIn, Value::Map(items)) => {
            let key = key(a);
            let of = |v| same_kind(items.keys().chain([v]));
            of(a) || key.as_ref().is_some_and(of)
        }
        (
            BinaryOp::Subset | BinaryOp::Union | BinaryOp::Intersect | BinaryOp::Sub,
            Value::Set(_),
        ) => same_kind([a, b]),
        _ => true,
    }
}

/// Fails if a rule that `refines` made puts values of different kinds in one
/// set, or in the keys of a map. Equal ones would count once there.
fn one_kind<'v, I>(env: &Env, values: I, span: Span) -> R<()>
where
    I: IntoIterator<Item = &'v Value> + Clone,
{
    if !env.m.looks_at(span) || same_kind(values.clone()) {
        return Ok(());
    }
    // `none` and `{}` are like the others, so the first value may be.
    let all: Vec<_> = values.into_iter().collect();
    let mut pairs = all.iter().enumerate().flat_map(|(i, a)| {
        let later = all[i..].iter();
        later.map(move |b| (*a, *b))
    });
    match pairs.find(|(a, b)| !same_kind([*a, *b])) {
        Some((a, b)) => differ(env, a, b, span),
        None => Ok(()),
    }
}

/// Fails if a variable of the simpler model means a set, or the keys of a map,
/// with both a copy and the element that it becomes there: they would count as
/// two.
fn once(env: &Env, v: &Value, span: Span) -> R<()> {
    let one = |vs: &[&Value]| {
        if same_kind(vs.iter().copied()) {
            return Ok(());
        }
        for (i, a) in vs.iter().enumerate() {
            if let Some(b) = vs[i + 1..].iter().find(|b| settled(env, a, b)) {
                differ(env, a, b, span)?;
            }
        }
        Ok(())
    };
    match v {
        Value::Tuple(vs) | Value::List(vs) => vs.iter().try_for_each(|v| once(env, v, span)),
        Value::Map(vs) => {
            one(&vs.keys().collect::<Vec<_>>())?;
            vs.iter().try_for_each(|(k, v)| {
                once(env, k, span)?;
                once(env, v, span)
            })
        }
        Value::Set(vs) => {
            one(&vs.iter().collect::<Vec<_>>())?;
            vs.iter().try_for_each(|v| once(env, v, span))
        }
        _ => Ok(()),
    }
}

fn differ(env: &Env, a: &Value, b: &Value, span: Span) -> R<()> {
    differ_as(env.show(a), env.show(b), span)
}

fn differ_as(a: String, b: String, span: Span) -> R<()> {
    err(
        span,
        format!(
            "the simpler model compares {a} with {b} here, which are different kinds of values"
        ),
    )
}

/// So many numbers of a range stand for all of them.
const SAMPLE: i64 = 10;

/// Whether all values are of the same kind, such as numbers or copies of one
/// actor. `none` is of every kind.
fn same_kind<'v>(values: impl IntoIterator<Item = &'v Value>) -> bool {
    let mut kind = Kind::Any;
    values.into_iter().all(|v| kind.fits(v))
}

/// The kind of some values.
enum Kind {
    /// There was no value yet, or only `none`.
    Any,
    Bool,
    Int,
    /// Names and variants, with the kinds of the fields of each.
    Names(HashMap<Sym, Vec<Kind>>),
    Actor(u32),
    Tuple(Vec<Kind>),
    Record(Vec<(Sym, Kind)>),
    /// `{}`, which is both a set and a map.
    Empty,
    Set(Box<Kind>),
    List(Box<Kind>),
    Map(Box<(Kind, Kind)>),
}

impl Kind {
    /// Adds a value. False if it is of another kind than those before.
    fn fits(&mut self, v: &Value) -> bool {
        let empty = match v {
            Value::Set(s) => s.is_empty(),
            _ => false,
        };
        if *v == Value::None || empty && matches!(self, Kind::Set(_) | Kind::Map(_)) {
            return true;
        }
        let new = |n: usize| (0..n).map(|_| Kind::Any).collect::<Vec<_>>();
        if matches!(self, Kind::Any) || matches!(self, Kind::Empty) && !empty {
            let any = || Box::new(Kind::Any);
            let first = match v {
                _ if empty => Kind::Empty,
                Value::None => Kind::Any,
                Value::Bool(_) => Kind::Bool,
                Value::Int(_) => Kind::Int,
                Value::Sym(_) | Value::Variant(..) => Kind::Names(HashMap::new()),
                Value::Actor(a, _) => Kind::Actor(*a),
                Value::Tuple(vs) => Kind::Tuple(new(vs.len())),
                Value::Record(fs) => {
                    Kind::Record(fs.iter().map(|(f, _)| (*f, Kind::Any)).collect())
                }
                Value::Set(_) => Kind::Set(any()),
                Value::List(_) => Kind::List(any()),
                Value::Map(_) => Kind::Map(Box::new((Kind::Any, Kind::Any))),
            };
            if matches!(self, Kind::Empty) && !matches!(first, Kind::Set(_) | Kind::Map(_)) {
                return false;
            }
            *self = first;
        }
        let all = |kinds: &mut Vec<Kind>, vs: &[Value]| {
            kinds.len() == vs.len() && kinds.iter_mut().zip(vs).all(|(k, v)| k.fits(v))
        };
        match (self, v) {
            (Kind::Empty, _) => empty,
            (Kind::Bool, Value::Bool(_)) | (Kind::Int, Value::Int(_)) => true,
            (Kind::Names(_), Value::Sym(_)) => true,
            (Kind::Names(known), Value::Variant(name, vs)) => {
                all(known.entry(*name).or_insert_with(|| new(vs.len())), vs)
            }
            (Kind::Actor(a), Value::Actor(b, _)) => a == b,
            (Kind::Tuple(kinds), Value::Tuple(vs)) => all(kinds, vs),
            (Kind::Record(kinds), Value::Record(fs)) => {
                let same = kinds.len() == fs.len();
                let mut both = kinds.iter_mut().zip(fs.iter());
                same && both.all(|((f, kind), (g, v))| f == g && kind.fits(v))
            }
            (Kind::Set(kind), Value::Set(vs)) => vs.iter().all(|v| kind.fits(v)),
            (Kind::List(kind), Value::List(vs)) => vs.iter().all(|v| kind.fits(v)),
            (Kind::Map(kinds), Value::Map(vs)) => {
                vs.iter().all(|(k, v)| kinds.0.fits(k) && kinds.1.fits(v))
            }
            _ => false,
        }
    }
}

/// What `was` sees: the state before the step.
fn before<'x>(env: &Env<'x>) -> Env<'x> {
    Env {
        m: env.m,
        state: env.prev.into(),
        prev: env.prev,
        me: env.me,
        events: &[],
        progress: false,
        start: false,
        depth: Cell::new(env.depth.get()),
        reads: None,
        patience: env.patience,
    }
}

/// How many definitions, and questions about steps, may be inside each other.
pub(crate) const DEEPEST: u32 = 200;

/// Evaluates the body of a definition with `with`.
#[inline(always)]
fn call<'x, T>(
    env: &Env<'x>,
    id: u32,
    args: &'x [E],
    span: Span,
    frame: &mut Vec<Value>,
    with: impl FnOnce(&Env<'x>, &'x E, &mut Vec<Value>) -> R<T>,
) -> R<T> {
    let def = &env.m.defs[id as usize];
    let mut f = take_frame(def.frame.max(args.len()));
    for (i, a) in args.iter().enumerate() {
        match eval(env, a, frame) {
            Ok(v) => f[i] = v,
            Err(e) => {
                give_frame(f);
                return Err(e);
            }
        }
    }
    let d = env.depth.get();
    if d > DEEPEST {
        give_frame(f);
        return Err(EvalError {
            deep: true,
            ..EvalError::new(span, format!("`{}` calls itself too deeply", def.name))
        });
    }
    env.depth.set(d + 1);
    let r = with(env, &def.body, &mut f);
    env.depth.set(d);
    give_frame(f);
    r
}

/// As many as TLC makes.
const MOST_MAPS: u64 = 1_000_000;

/// A set of all maps that is always the same: the value of a definition.
#[derive(Clone, Debug)]
pub struct AllMaps {
    choices: Choices,
    /// The set itself, once something needs more than `in`. None if it is too
    /// large. It does not matter who asks first, or how deep in other calls.
    built: OnceLock<Option<Value>>,
}

impl AllMaps {
    /// None if `e` has no value without a state.
    pub fn new(m: &Model, e: &E, frame: &mut Vec<Value>) -> Option<AllMaps> {
        let choices = choices(&Env::new(m, &[]), e, frame).ok()?;
        let built = OnceLock::new();
        Some(AllMaps { choices, built })
    }
}

impl Model {
    /// Frees the sets that were made for definitions. A later use makes them again.
    pub fn forget_sets(&mut self) {
        for all in self.defs.iter_mut().filter_map(|d| d.value.as_mut()) {
            all.built.take();
        }
    }
}

/// The set that a definition stands for, if it is one of all maps that is
/// always the same.
fn all_maps<'x>(m: &'x Model, def: &'x Def) -> Option<&'x Value> {
    let make = || eval_const(m, &def.body, &mut vec![Value::None; def.frame]).ok();
    def.value.as_ref()?.built.get_or_init(make).as_ref()
}

/// The most that the ends of a range can differ, where its numbers are needed.
const WIDEST: i64 = 1_000_000;

/// The most items in a list. Nothing else stops one that a step doubles again
/// and again, where nobody ends the step for its values.
const MOST_ITEMS: usize = 1_000_000;

/// An error for a list of too many items.
fn may_have(items: usize, span: Span) -> R<()> {
    match items <= MOST_ITEMS {
        true => Ok(()),
        false => err(span, "a list can have at most 1,000,000 items"),
    }
}

/// Whether a set of all maps that needs no state has a map in it.
pub fn has_maps(m: &Model, e: &E) -> bool {
    choices(&Env::new(m, &[]), e, &mut vec![]).is_ok_and(|all| all.any())
}

/// A set for `in`. A range, all subsets of a set, or all maps from one to
/// another, can be too many to build, and it is easy to say what is one of them.
#[derive(Clone, Debug)]
enum Choices {
    Of(Arc<BTreeSet<Value>>),
    Range(i64, i64),
    Subsets(Arc<BTreeSet<Value>>),
    Maps(Arc<BTreeSet<Value>>, Box<Choices>),
}

impl Choices {
    /// Whether the set, if it was built, had this very value in it.
    fn has(&self, x: &Value) -> bool {
        match (self, x) {
            (Choices::Of(all), x) => all.contains(x),
            (Choices::Range(lo, hi), Value::Int(i)) => lo <= i && i <= hi,
            (Choices::Subsets(all), Value::Set(some)) => some.is_subset(all),
            (Choices::Maps(keys, values), Value::Map(map)) => {
                map.keys().eq(keys.iter()) && map.values().all(|v| values.has(v))
            }
            (Choices::Maps(keys, _), Value::Set(map)) => keys.is_empty() && map.is_empty(),
            _ => false,
        }
    }

    fn any(&self) -> bool {
        match self {
            Choices::Of(all) => !all.is_empty(),
            Choices::Range(lo, hi) => lo <= hi,
            Choices::Subsets(_) => true,
            Choices::Maps(keys, values) => keys.is_empty() || values.any(),
        }
    }

    /// Their text, without listing all subsets, maps or numbers of a range.
    fn show(&self, env: &Env) -> String {
        match self {
            Choices::Of(all) => env.show(&Value::Set(all.clone())),
            Choices::Range(lo, hi) if hi.saturating_sub(*lo) >= SAMPLE => format!("{lo}..{hi}"),
            Choices::Range(..) => env.show(&Value::Set(Arc::new(self.some()))),
            Choices::Subsets(all) => {
                format!("powerset({})", env.show(&Value::Set(all.clone())))
            }
            Choices::Maps(keys, values) => {
                let keys = env.show(&Value::Set(keys.clone()));
                format!("maps({keys}, {})", values.show(env))
            }
        }
    }

    /// Few of them, but with a value of each kind that is in all of them.
    fn some(&self) -> BTreeSet<Value> {
        match self {
            Choices::Of(all) => all.as_ref().clone(),
            // The first ones say what they are.
            Choices::Range(lo, hi) => {
                let hi = lo.saturating_add(SAMPLE - 1).min(*hi);
                (*lo..=hi).map(Value::Int).collect()
            }
            Choices::Subsets(all) => [Value::Set(all.clone())].into(),
            // The map without a key has no values.
            Choices::Maps(keys, _) if keys.is_empty() => {
                [Value::from_map([].into_iter().collect())].into()
            }
            Choices::Maps(keys, values) => {
                let all = values.some().into_iter();
                let same = |v: Value| keys.iter().map(|k| (k.clone(), v.clone())).collect();
                all.map(|v| Value::from_map(same(v))).collect()
            }
        }
    }
}

/// Whether a set is a range or that of all subsets or maps, also through
/// definitions.
fn has_choices(m: &Model, e: &E) -> bool {
    matches!(
        named(m, e).k,
        K::Builtin(Builtin::Powerset | Builtin::Maps, _) | K::Binary(BinaryOp::Range, ..)
    )
}

/// Whether a set is that of all maps, also through definitions.
pub(crate) fn is_maps(m: &Model, e: &E) -> bool {
    matches!(named(m, e).k, K::Builtin(Builtin::Maps, _))
}

/// What an expression is, if it is a call of a definition or in `was`.
pub(crate) fn named<'m>(m: &'m Model, mut e: &'m E) -> &'m E {
    // One that calls itself has no end.
    for _ in 0..20 {
        e = match &e.k {
            K::Call(id, _) => &m.defs[*id as usize].body,
            K::Was(x) => x,
            _ => return e,
        };
    }
    e
}

/// The same set as from [`eval`], or the same error, but not built.
#[inline(never)]
fn choices<'x>(env: &Env<'x>, e: &'x E, frame: &mut Vec<Value>) -> R<Choices> {
    let set = |v: Value| set_of(env, v, e.span);
    match &e.k {
        K::Builtin(Builtin::Powerset, args) => {
            Ok(Choices::Subsets(set(eval(env, &args[0], frame)?)?))
        }
        K::Builtin(Builtin::Maps, args) => {
            let keys = eval(env, &args[0], frame)?;
            if has_choices(env.m, &args[1]) {
                let values = choices(env, &args[1], frame)?;
                return Ok(Choices::Maps(set(keys)?, Box::new(values)));
            }
            let values = eval(env, &args[1], frame)?;
            Ok(Choices::Maps(
                set(keys)?,
                Box::new(Choices::Of(set(values)?)),
            ))
        }
        K::Binary(BinaryOp::Range, lo, hi) => {
            let (a, b) = (eval(env, lo, frame)?, eval(env, hi, frame)?);
            let lo = as_int(env, &a, lo.span)?;
            Ok(Choices::Range(lo, as_int(env, &b, hi.span)?))
        }
        K::Call(id, args) => match &env.m.defs[*id as usize].value {
            Some(all) => Ok(all.choices.clone()),
            None => call(env, *id, args, e.span, frame, choices),
        },
        K::Was(x) => choices(&before(env), x, frame),
        _ => Ok(Choices::Of(set(eval(env, e, frame)?)?)),
    }
}

fn contains(env: &Env, coll: &Value, x: &Value, span: Span) -> R<bool> {
    let key = || match x {
        Value::Actor(a, c) => env.key(*a, *c),
        _ => None,
    };
    match coll {
        Value::Set(s) => Ok(s.contains(x) || key().is_some_and(|k| s.contains(&k))),
        Value::List(l) => Ok(l.iter().any(|y| values_eq(env, x, y))),
        Value::Map(m) => Ok(m.contains_key(x) || key().is_some_and(|k| m.contains_key(&k))),
        _ => err(
            span,
            format!("`in` needs a set, list or map, got {}", env.show(coll)),
        ),
    }
}

/// The set a value is, by reference.
fn set_ref<'v>(env: &Env, v: &'v Value, span: Span) -> R<&'v BTreeSet<Value>> {
    match v {
        Value::Set(s) => Ok(s),
        v => err(span, format!("expected a set, got {}", env.show(v))),
    }
}

fn set_of(env: &Env, v: Value, span: Span) -> R<Arc<BTreeSet<Value>>> {
    match v {
        Value::Set(s) => Ok(s),
        v => err(span, format!("expected a set, got {}", env.show(&v))),
    }
}

/// Reads field `f` of a record, a variant or an actor copy.
pub fn field(env: &Env, v: &Value, f: Sym, span: Span) -> R<Value> {
    match v {
        Value::Record(fields) => match fields.iter().find(|(s, _)| *s == f) {
            Some((_, x)) => Ok(x.clone()),
            None => err(
                span,
                format!("{} has no field `{}`", env.show(v), env.m.syms.name(f)),
            ),
        },
        Value::Variant(name, vals) => {
            let pos = env
                .m
                .variant_fields
                .get(name)
                .and_then(|fs| fs.iter().position(|s| *s == f));
            match pos {
                Some(p) => Ok(vals[p].clone()),
                None => err(
                    span,
                    format!("{} has no field `{}`", env.show(v), env.m.syms.name(f)),
                ),
            }
        }
        Value::Actor(a, c) => {
            let actor = &env.m.actors[*a as usize];
            if env.m.syms.name(f) == "id" {
                return Ok(env.key(*a, *c).unwrap_or(Value::Int(*c as i64 + 1)));
            }
            match actor.var_index.get(&f) {
                Some(_) if env.start => err(
                    span,
                    format!(
                        "`{}` of `{}` cannot be read, because a copy may have no value yet",
                        env.m.syms.name(f),
                        env.show(v)
                    ),
                ),
                Some(&var) => read(env, actor.slot(*c, var), span),
                None => err(
                    span,
                    format!("`{}` has no variable `{}`", actor.name, env.m.syms.name(f)),
                ),
            }
        }
        _ => err(
            span,
            format!("{} has no field `{}`", env.show(v), env.m.syms.name(f)),
        ),
    }
}

/// What error messages call a list or a tuple.
pub fn sequence(v: &Value) -> &'static str {
    match v {
        Value::Tuple(_) => "tuple",
        _ => "list",
    }
}

/// What map `m` has for key `i`. A copy of an `actor A in S` also finds the
/// value for its element of `S`.
pub fn value_at<'m>(env: &Env, m: &'m BTreeMap<Value, Value>, i: &Value) -> Option<&'m Value> {
    m.get(i).or_else(|| match i {
        Value::Actor(a, c) => m.get(&env.key(*a, *c)?),
        _ => None,
    })
}

/// The weights of a `pick`.
pub struct Weights<'a> {
    of: &'a BTreeMap<Value, Value>,
    /// The weights of copies of an `actor A in S`, by their elements of `S`.
    of_elements: BTreeMap<Value, &'a Value>,
}

impl<'a> Weights<'a> {
    pub fn new(env: &Env, of: &'a BTreeMap<Value, Value>) -> Weights<'a> {
        let element = |(k, w)| match k {
            &Value::Actor(a, c) => Some((env.key(a, c)?, w)),
            _ => None,
        };
        let of_elements = of.iter().filter_map(element).collect();
        Weights { of, of_elements }
    }

    /// The weight of a value that is `==` to `v`, or 1.
    pub fn get(&self, env: &Env, v: &Value) -> f64 {
        let weight = value_at(env, self.of, v);
        match weight.or_else(|| self.of_elements.get(v).copied()) {
            Some(Value::Int(n)) => *n as f64,
            _ => 1.0,
        }
    }
}

/// `x[i]` on a map (by key), a list or a tuple (by position from 0).
pub fn index(env: &Env, v: &Value, i: &Value, span: Span) -> R<Value> {
    match v {
        Value::Map(m) => match value_at(env, m, i) {
            Some(x) => Ok(x.clone()),
            None => err(span, format!("{} is not a key of this map", env.show(i))),
        },
        // The empty map.
        Value::Set(s) if s.is_empty() => {
            err(span, format!("{} is not a key of this map", env.show(i)))
        }
        Value::List(l) | Value::Tuple(l) => {
            let n = as_int(env, i, span)?;
            if n < 0 || n as usize >= l.len() {
                let kind = sequence(v);
                return err(
                    span,
                    format!("position {n} is outside a {kind} of length {}", l.len()),
                );
            }
            Ok(l[n as usize].clone())
        }
        _ => err(span, format!("{} cannot be indexed", env.show(v))),
    }
}

/// The copy of actor `a` with id or key `i`.
pub fn actor_index(env: &Env, a: u32, i: &Value, span: Span) -> R<Value> {
    let actor = &env.m.actors[a as usize];
    match (&actor.keys, i) {
        (_, Value::Actor(b, c)) if *b == a => Ok(Value::Actor(a, *c)),
        (Some(keys), _) => match keys.iter().position(|k| k == i) {
            Some(c) => Ok(Value::Actor(a, c as u32)),
            None => err(
                span,
                format!("`{}` has no copy {}", actor.name, env.show(i)),
            ),
        },
        (None, Value::Int(n)) if *n >= 1 && *n <= actor.copies as i64 => {
            Ok(Value::Actor(a, *n as u32 - 1))
        }
        _ => err(
            span,
            format!(
                "`{}` has copies 1 to {}, not {}",
                actor.name,
                actor.copies,
                env.show(i)
            ),
        ),
    }
}

fn arith(op: BinaryOp, a: i64, b: i64, span: Span) -> R<i64> {
    let r = match op {
        BinaryOp::Add => a.checked_add(b),
        BinaryOp::Sub => a.checked_sub(b),
        BinaryOp::Mul => a.checked_mul(b),
        BinaryOp::Div => {
            if b == 0 {
                return err(span, "division by zero");
            }
            a.checked_div(b)
        }
        BinaryOp::Mod => {
            if b == 0 {
                return err(span, "`mod` by zero");
            }
            a.checked_rem_euclid(b)
        }
        _ => unreachable!("not arithmetic"),
    };
    match r {
        Some(v) => Ok(v),
        None => err(span, "the number is too large"),
    }
}

fn compare(env: &Env, op: BinaryOp, a: &Value, b: &Value, span: Span) -> R<bool> {
    let ord = match (a, b) {
        (Value::Int(x), Value::Int(y)) => x.cmp(y),
        (Value::Tuple(x), Value::Tuple(y)) if x.len() == y.len() => {
            for (p, q) in x.iter().zip(y.iter()) {
                if !matches!((p, q), (Value::Int(_), Value::Int(_))) {
                    return err(
                        span,
                        format!(
                            "tuples are compared by their numbers; {} and {} hold other values",
                            env.show(a),
                            env.show(b)
                        ),
                    );
                }
            }
            x.cmp(y)
        }
        _ => {
            return err(
                span,
                format!(
                    "cannot compare {} with {} by size",
                    env.show(a),
                    env.show(b)
                ),
            )
        }
    };
    use std::cmp::Ordering::*;
    Ok(match op {
        BinaryOp::Lt => ord == Less,
        BinaryOp::Le => ord != Greater,
        BinaryOp::Gt => ord == Greater,
        BinaryOp::Ge => ord != Less,
        _ => unreachable!("not a comparison"),
    })
}

/// Single-name quantifiers and comprehensions walk the collection directly.
/// Only a Cartesian product needs random access and an index per name.
enum Bindings<'a> {
    Values(Local, std::slice::Iter<'a, Value>),
    Keys(Local, crate::sorted::Iter<'a, Value, Value>),
    Product(&'a [Local], Vec<&'a Value>, Odometer),
}

impl<'a> Bindings<'a> {
    fn new(env: &Env, binds: &'a [Local], domain: &'a Value, span: Span) -> R<Self> {
        match (binds, domain) {
            ([l], Value::List(xs)) => Ok(Self::Values(*l, xs.iter())),
            ([l], Value::Set(xs)) => Ok(Self::Values(*l, xs.iter())),
            ([l], Value::Map(xs)) => Ok(Self::Keys(*l, xs.iter())),
            _ => {
                let elems = element_refs(env, domain, span)?;
                let odo = Odometer::new(elems.len(), binds.len());
                Ok(Self::Product(binds, elems, odo))
            }
        }
    }

    fn advance(&mut self, frame: &mut Vec<Value>) -> bool {
        let (local, next) = match self {
            Self::Values(l, xs) => (*l, xs.next()),
            Self::Keys(l, xs) => (*l, xs.next().map(|(k, _)| k)),
            Self::Product(binds, elems, odo) => {
                if !odo.next() {
                    return false;
                }
                odo.bind(binds, elems, frame);
                return true;
            }
        };
        let Some(value) = next else { return false };
        set_local(frame, local, value.clone());
        true
    }
}

/// Goes through every combination of elements for several names.
struct Odometer {
    idx: Vec<usize>,
    size: usize,
    started: bool,
}

impl Odometer {
    fn new(size: usize, names: usize) -> Odometer {
        Odometer {
            idx: vec![0; names],
            size,
            started: false,
        }
    }

    /// Moves to the next combination; false when there are no more.
    fn next(&mut self) -> bool {
        if self.size == 0 {
            return false;
        }
        if !self.started {
            self.started = true;
            return true;
        }
        for k in (0..self.idx.len()).rev() {
            self.idx[k] += 1;
            if self.idx[k] < self.size {
                return true;
            }
            self.idx[k] = 0;
        }
        false
    }

    fn bind(&self, binds: &[Local], elems: &[&Value], frame: &mut Vec<Value>) {
        for (l, &i) in binds.iter().zip(&self.idx) {
            set_local(frame, *l, elems[i].clone());
        }
    }
}

/// Reads a slot of the state (an error when there is no state, as when
/// evaluating constants).
pub(crate) fn read(env: &Env, slot: usize, span: Span) -> R<Value> {
    match env.state.get(slot) {
        Some(v) => Ok(v.clone()),
        None => err(
            span,
            "this needs the current state, so it cannot be used here",
        ),
    }
}

pub fn set_local(frame: &mut Vec<Value>, l: Local, v: Value) {
    let l = l as usize;
    if l >= frame.len() {
        frame.resize(l + 1, Value::None);
    }
    frame[l] = v;
}

pub(crate) fn get_local(frame: &[Value], l: Local) -> Value {
    frame.get(l as usize).cloned().unwrap_or(Value::None)
}

/// Evaluates an expression, borrowing the result when it is a value stored
/// in the state or written in the model (a variable, a field or element of
/// one, a literal), so reading it touches no reference counts; other
/// expressions are computed as by [`eval`].
pub fn eval_ref<'x>(env: &Env<'x>, e: &'x E, frame: &mut Vec<Value>) -> R<Cow<'x, Value>> {
    if let Some(reads) = env.reads {
        return reads::value(env, reads, e, frame).map(Cow::Owned);
    }
    let span = e.span;
    match &e.k {
        K::Lit(v) => Ok(Cow::Borrowed(v)),
        K::Global(s) => match env.state.get(*s as usize) {
            Some(v) => Ok(Cow::Borrowed(v)),
            None => read(env, *s as usize, span).map(Cow::Owned),
        },
        K::Own { actor, var } => match env.me {
            Some((_, copy)) => {
                let slot = env.m.actors[*actor as usize].slot(copy, *var);
                match env.state.get(slot) {
                    Some(v) => Ok(Cow::Borrowed(v)),
                    None => read(env, slot, span).map(Cow::Owned),
                }
            }
            None => eval(env, e, frame).map(Cow::Owned),
        },
        // Constant definitions are folded to literals. Borrow their shared
        // collections without taking a call frame or changing the Arc count.
        K::Call(id, args) if args.is_empty() && env.depth.get() <= DEEPEST => {
            let def = &env.m.defs[*id as usize];
            match (&def.body.k, all_maps(env.m, def)) {
                (K::Lit(v), _) | (_, Some(v)) => Ok(Cow::Borrowed(v)),
                _ => eval(env, e, frame).map(Cow::Owned),
            }
        }
        K::Field(base, f) => {
            // A local cannot outlive the frame. Copy just its selected field.
            if let K::Local(l) = base.k {
                let v = frame.get(l as usize).unwrap_or(&Value::None);
                return field(env, v, *f, span).map(Cow::Owned);
            }
            match eval_ref(env, base, frame)? {
                Cow::Borrowed(b) => match b {
                    Value::Record(fields) => match fields.iter().find(|(s, _)| s == f) {
                        Some((_, x)) => Ok(Cow::Borrowed(x)),
                        None => field(env, b, *f, span).map(Cow::Owned),
                    },
                    _ => field(env, b, *f, span).map(Cow::Owned),
                },
                Cow::Owned(b) => field(env, &b, *f, span).map(Cow::Owned),
            }
        }
        K::Index(base, i) => {
            let b = eval_ref(env, base, frame)?;
            let i = eval_ref(env, i, frame)?;
            match b {
                Cow::Borrowed(b) => {
                    let found = match (b, &*i) {
                        (Value::Map(m), k) => m.get(k),
                        (Value::List(l) | Value::Tuple(l), Value::Int(n)) if *n >= 0 => {
                            l.get(*n as usize)
                        }
                        _ => None,
                    };
                    match found {
                        Some(x) => Ok(Cow::Borrowed(x)),
                        None => index(env, b, &i, span).map(Cow::Owned),
                    }
                }
                Cow::Owned(b) => index(env, &b, &i, span).map(Cow::Owned),
            }
        }
        _ => eval(env, e, frame).map(Cow::Owned),
    }
}

pub fn eval(env: &Env, e: &E, frame: &mut Vec<Value>) -> R<Value> {
    if let Some(reads) = env.reads {
        if reads::is_noted(e) {
            return reads::eval_noted(env, reads, e, frame);
        }
    }
    let span = e.span;
    match &e.k {
        K::Lit(v) => Ok(v.clone()),
        K::Global(s) => read(env, *s as usize, span),
        K::Own { actor, var } => {
            let Some((_, copy)) = env.me else {
                return err(
                    span,
                    "this variable belongs to an actor, but no actor is taking this step",
                );
            };
            read(env, env.m.actors[*actor as usize].slot(copy, *var), span)
        }
        K::Local(l) => Ok(get_local(frame, *l)),
        K::Me => match env.me {
            Some((a, c)) => Ok(Value::Actor(a, c)),
            None => err(span, "`me` is only meaningful inside an actor"),
        },
        K::Field(..) | K::Index(..) => eval_ref(env, e, frame).map(Cow::into_owned),
        K::ActorIndex(a, i) => {
            let i = eval(env, i, frame)?;
            actor_index(env, *a, &i, span)
        }
        K::Queue(c, copy) => {
            let slot = queue_slot(env, *c, copy.as_deref(), frame)?;
            read(env, slot, span)
        }
        K::Neg(x) => {
            let v = eval(env, x, frame)?;
            let i = as_int(env, &v, span)?;
            match i.checked_neg() {
                Some(n) => Ok(Value::Int(n)),
                None => err(span, "the number is too large"),
            }
        }
        K::Not(x) => {
            let v = eval(env, x, frame)?;
            Ok(Value::Bool(!as_bool(env, &v, x.span)?))
        }
        K::Binary(op, l, r) => binary(env, *op, l, r, span, frame),
        K::Cond(c, t, o) => {
            let cv = eval(env, c, frame)?;
            if as_bool(env, &cv, c.span)? {
                eval(env, t, frame)
            } else {
                eval(env, o, frame)
            }
        }
        K::Call(id, args) => match all_maps(env.m, &env.m.defs[*id as usize]) {
            Some(v) => Ok(v.clone()),
            None => call(env, *id, args, span, frame, eval),
        },
        K::Builtin(b, args) => {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(eval(env, a, frame)?);
            }
            builtin(env, *b, vals, span)
        }
        K::Variant(name, fields) => {
            let mut vals = Vec::with_capacity(fields.len());
            for (i, (x, ty)) in fields.iter().enumerate() {
                let v = eval(env, x, frame)?;
                let mixed = env.m.either.is_some();
                let v = if crate::ty::needs_coercion(&v, mixed) {
                    ty.coerce(v, &|a, c| env.key(a, c), mixed)
                } else {
                    v
                };
                if ty.check(&v, Reach::ALL).is_err() {
                    let fname = env
                        .m
                        .variant_fields
                        .get(name)
                        .and_then(|f| f.get(i))
                        .map_or("?", |s| env.m.syms.name(*s));
                    return Err(EvalError {
                        message: format!(
                            "field `{fname}` of `{}` would be {}; its type is {}",
                            env.m.syms.name(*name),
                            env.show(&v),
                            ty.show(env.m)
                        ),
                        span: x.span,
                        beyond: None,
                        deep: false,
                    });
                }
                vals.push(v);
            }
            Ok(Value::Variant(*name, Arc::new(vals)))
        }
        K::Record(fields) => {
            let mut vals = Vec::with_capacity(fields.len());
            for (f, x, ty) in fields {
                let v = eval(env, x, frame)?;
                let mixed = env.m.either.is_some();
                let v = if crate::ty::needs_coercion(&v, mixed) {
                    ty.coerce(v, &|a, c| env.key(a, c), mixed)
                } else {
                    v
                };
                if ty.check(&v, Reach::ALL).is_err() {
                    return Err(EvalError {
                        message: format!(
                            "field `{}` would be {}; its type is {}",
                            env.m.syms.name(*f),
                            env.show(&v),
                            ty.show(env.m)
                        ),
                        span: x.span,
                        beyond: None,
                        deep: false,
                    });
                }
                vals.push((*f, v));
            }
            Ok(Value::Record(Arc::new(vals)))
        }
        K::Tuple(xs) => {
            let mut v = Vec::with_capacity(xs.len());
            for x in xs {
                v.push(eval(env, x, frame)?);
            }
            Ok(Value::tuple(v))
        }
        K::List(xs) => {
            let mut v = Vec::with_capacity(xs.len());
            for x in xs {
                v.push(eval(env, x, frame)?);
            }
            Ok(Value::list(v))
        }
        K::Set(xs) => {
            let mut v = BTreeSet::new();
            for x in xs {
                v.insert(eval(env, x, frame)?);
            }
            one_kind(env, &v, span)?;
            Ok(Value::Set(Arc::new(v)))
        }
        K::MapLit(kvs) => {
            let mut m = BTreeMap::new();
            for (k, x) in kvs {
                let k = eval(env, k, frame)?;
                let x = eval(env, x, frame)?;
                m.insert(k, x);
            }
            one_kind(env, m.keys(), span)?;
            Ok(Value::from_map(m))
        }
        K::Comprehension {
            kind,
            element,
            value,
            binds,
            domain,
            filter,
        } => {
            let d = eval_ref(env, domain, frame)?;
            let mut items = Bindings::new(env, binds, &d, domain.span)?;
            let mut list = Vec::new();
            let mut set = BTreeSet::new();
            let mut map = BTreeMap::new();
            while items.advance(frame) {
                if let Some(f) = filter {
                    let fv = eval(env, f, frame)?;
                    if !as_bool(env, &fv, f.span)? {
                        continue;
                    }
                }
                let x = eval(env, element, frame)?;
                match kind {
                    Comp::List => {
                        may_have(list.len() + 1, span)?;
                        list.push(x);
                    }
                    Comp::Set => {
                        set.insert(x);
                    }
                    Comp::Map => {
                        let v = match value {
                            Some(v) => eval(env, v, frame)?,
                            None => Value::None,
                        };
                        map.insert(x, v);
                    }
                }
            }
            one_kind(env, set.iter().chain(map.keys()), span)?;
            Ok(match kind {
                Comp::List => Value::list(list),
                Comp::Set => Value::Set(Arc::new(set)),
                Comp::Map => Value::from_map(map),
            })
        }
        K::Quant {
            kind,
            binds,
            domain,
            filter,
            body,
        } => {
            let d = eval_ref(env, domain, frame)?;
            let mut items = Bindings::new(env, binds, &d, domain.span)?;
            let mut count = 0i64;
            // Wide, so that no order of the items makes it too large.
            let mut sum = 0i128;
            let mut map = BTreeMap::new();
            // An error counts only if no other item decides, so that the
            // result does not depend on the order of the items.
            let mut error = None;
            let mut notes = env.reads.filter(|r| !r.replay).map(Reads::items);
            while items.advance(frame) {
                let key = if *kind == QuantKind::Map {
                    binds.first().map_or(Value::None, |l| get_local(frame, *l))
                } else {
                    Value::None
                };
                let mut holds = |e: &E| {
                    let v = eval(env, e, frame)?;
                    as_bool(env, &v, e.span)
                };
                if let QuantKind::All | QuantKind::Some = kind {
                    let all = *kind == QuantKind::All;
                    if let Some(notes) = &mut notes {
                        notes.next();
                    }
                    let decides = match filter.as_deref().map_or(Ok(true), &mut holds) {
                        Ok(true) => holds(body).map(|h| h != all),
                        other => other,
                    };
                    match decides {
                        Ok(true) => {
                            if let Some(notes) = notes {
                                notes.only_this();
                            }
                            return Ok(Value::Bool(!all));
                        }
                        Ok(false) => {}
                        Err(e) => error = error.or(Some(e)),
                    }
                    continue;
                }
                if let Some(f) = filter {
                    if !holds(f)? {
                        continue;
                    }
                }
                let v = eval(env, body, frame)?;
                match kind {
                    QuantKind::Count => {
                        if as_bool(env, &v, body.span)? {
                            count += 1;
                        }
                    }
                    QuantKind::Sum => {
                        sum += i128::from(as_int(env, &v, body.span)?);
                    }
                    QuantKind::Map => {
                        map.insert(key, v);
                    }
                    QuantKind::All | QuantKind::Some => unreachable!("handled above"),
                    QuantKind::Choose => {
                        if as_bool(env, &v, body.span)? {
                            return Ok(binds.first().map_or(Value::None, |l| get_local(frame, *l)));
                        }
                    }
                    QuantKind::ForEach => unreachable!("for each is expanded when compiling"),
                }
            }
            if let Some(error) = error {
                return Err(error);
            }
            one_kind(env, map.keys(), span)?;
            Ok(match kind {
                QuantKind::Choose => return err(span, "`choose` found no value that fits"),
                QuantKind::All => Value::Bool(true),
                QuantKind::Some => Value::Bool(false),
                QuantKind::Count => Value::Int(count),
                QuantKind::Sum => match i64::try_from(sum) {
                    Ok(sum) => Value::Int(sum),
                    Err(_) => return err(span, "the number is too large"),
                },
                QuantKind::Map => Value::from_map(map),
                QuantKind::ForEach => unreachable!("for each is expanded when compiling"),
            })
        }
        K::Fold {
            result,
            first,
            binds,
            domain,
            filter,
            body,
        } => {
            let mut so_far = eval(env, first, frame)?;
            let d = eval_ref(env, domain, frame)?;
            let mut items = Bindings::new(env, binds, &d, domain.span)?;
            while items.advance(frame) {
                set_local(frame, *result, so_far.clone());
                if let Some(f) = filter {
                    let fv = eval(env, f, frame)?;
                    if !as_bool(env, &fv, f.span)? {
                        continue;
                    }
                }
                so_far = eval(env, body, frame)?;
            }
            Ok(so_far)
        }
        K::IsAt(subject, label) => {
            let copy = copy_of(env, subject, frame)?;
            has_state(env, copy, span)?;
            is_at(env, copy, *label, span).map(Value::Bool)
        }
        K::IsDone(subject) => {
            let (a, c) = copy_of(env, subject, frame)?;
            has_state(env, (a, c), span)?;
            Ok(Value::Bool(copy_done(env.m, env.state, a, c)))
        }
        K::Expired(t) => {
            let v = eval(env, t, frame)?;
            Ok(Value::Bool(v == Value::Int(0)))
        }
        K::Was(x) => eval(&before(env), x, frame),
        K::LastStep(pat) => {
            if matches!(**pat, EventPat::Progress) {
                return Ok(Value::Bool(env.progress));
            }
            for ev in env.events {
                if match_event(env, pat, ev, frame)? {
                    return Ok(Value::Bool(true));
                }
            }
            Ok(Value::Bool(false))
        }
        K::Enabled(pat, values) => {
            if env.state.base.len() < env.m.slots.len() {
                return err(span, "`enabled` needs a state, so it cannot be used here");
            }
            if env.depth.get() > DEEPEST {
                return Err(EvalError {
                    deep: true,
                    ..EvalError::new(
                        span,
                        "too many questions about `enabled` are inside each other",
                    )
                });
            }
            let mut given = Vec::with_capacity(values.len());
            for value in values {
                let value = value.as_ref().map(|e| eval(env, e, frame));
                given.push(value.transpose()?);
            }
            crate::exec::can_step(env, pat, &given, frame).map(Value::Bool)
        }
    }
}

/// The slot of the queue `c`, or of the one for `copy`.
pub(crate) fn queue_slot(env: &Env, c: u32, copy: Option<&E>, frame: &mut Vec<Value>) -> R<usize> {
    let ch = &env.m.channels[c as usize];
    let copy = match (copy, ch.per) {
        (Some(i), Some(a)) => {
            let v = eval(env, i, frame)?;
            match actor_index(env, a, &v, i.span)? {
                Value::Actor(_, c) => c,
                _ => unreachable!("actor_index returns a copy"),
            }
        }
        _ => 0,
    };
    Ok((ch.base + copy) as usize)
}

/// An error when there is no state that says where the process of a copy is.
fn has_state(env: &Env, (a, c): (u32, u32), span: Span) -> R<()> {
    let actor = &env.m.actors[a as usize];
    match actor.pc.or(actor.alive) {
        Some(at) => read(env, actor.slot(c, at), span).map(drop),
        None => Ok(()),
    }
}

/// `x is at label`
pub(crate) fn is_at(env: &Env, (a, c): (u32, u32), label: Sym, span: Span) -> R<bool> {
    let actor = &env.m.actors[a as usize];
    let (Some(p), Some(pc)) = (&actor.process, actor.pc) else {
        return err(span, format!("`{}` has no process", actor.name));
    };
    if !alive(env.m, env.state, a, c) {
        return Ok(false);
    }
    let Some(places) = p.labels.get(&label) else {
        let label = env.m.syms.name(label);
        return err(
            span,
            format!("`{}` has no step named `{label}`", actor.name),
        );
    };
    let Value::Int(at) = env.state[actor.slot(c, pc)] else {
        return Ok(false);
    };
    Ok(places.contains(&(at as usize)))
}

pub(crate) fn copy_of(env: &Env, subject: &E, frame: &mut Vec<Value>) -> R<(u32, u32)> {
    match eval(env, subject, frame)? {
        Value::Actor(a, c) => Ok((a, c)),
        v => err(
            subject.span,
            format!("expected an actor copy, got {}", env.show(&v)),
        ),
    }
}

/// Whether a copy is alive (always, unless it belongs to a pool).
pub fn alive<'a>(m: &Model, state: impl Into<St<'a>>, a: u32, c: u32) -> bool {
    let state = state.into();
    let actor = &m.actors[a as usize];
    match actor.alive {
        Some(off) => state[actor.slot(c, off)] == Value::Bool(true),
        None => true,
    }
}

/// Whether a copy has finished its process (or is an unused pool copy).
pub fn copy_done<'a>(m: &Model, state: impl Into<St<'a>>, a: u32, c: u32) -> bool {
    let state = state.into();
    let actor = &m.actors[a as usize];
    if !alive(m, state, a, c) {
        return true;
    }
    match actor.pc {
        Some(pc) => state[actor.slot(c, pc)] == Value::Int(-1),
        None => false,
    }
}

fn binary<'x>(
    env: &Env<'x>,
    op: BinaryOp,
    l: &'x E,
    r: &'x E,
    span: Span,
    frame: &mut Vec<Value>,
) -> R<Value> {
    match op {
        BinaryOp::And => {
            let a = eval(env, l, frame)?;
            if !as_bool(env, &a, l.span)? {
                return Ok(Value::Bool(false));
            }
            let b = eval(env, r, frame)?;
            return Ok(Value::Bool(as_bool(env, &b, r.span)?));
        }
        BinaryOp::Or => {
            let a = eval(env, l, frame)?;
            if as_bool(env, &a, l.span)? {
                return Ok(Value::Bool(true));
            }
            let b = eval(env, r, frame)?;
            return Ok(Value::Bool(as_bool(env, &b, r.span)?));
        }
        BinaryOp::Implies => {
            let a = eval(env, l, frame)?;
            if !as_bool(env, &a, l.span)? {
                return Ok(Value::Bool(true));
            }
            let b = eval(env, r, frame)?;
            return Ok(Value::Bool(as_bool(env, &b, r.span)?));
        }
        _ => {}
    }
    let a = eval_ref(env, l, frame)?;
    let is_in = matches!(op, BinaryOp::In | BinaryOp::NotIn);
    if is_in && has_choices(env.m, r) {
        let all = choices(env, r, frame)?;
        if env.m.looks_at(span) {
            let some = Value::Set(Arc::new(all.some()));
            if !are_alike(env, op, &a, &some) {
                let all = format!("{MEMBERS}{}", all.show(env));
                return differ_as(env.show(&a), all, span).map(|()| Value::None);
            }
        }
        let key = match &*a {
            Value::Actor(a, c) => env.key(*a, *c),
            _ => None,
        };
        let found = all.has(&a) || key.is_some_and(|k| all.has(&k));
        return Ok(Value::Bool(found == (op == BinaryOp::In)));
    }
    let b = eval_ref(env, r, frame)?;
    if env.m.looks_at(span) {
        alike(env, op, &a, &b, span)?;
    }
    match op {
        BinaryOp::Eq if !env.m.settles(span) => return Ok(Value::Bool(values_eq(env, &a, &b))),
        BinaryOp::Eq => {
            once(env, &a, span)?;
            return Ok(Value::Bool(settled(env, &a, &b)));
        }
        BinaryOp::Ne => return Ok(Value::Bool(!values_eq(env, &a, &b))),
        BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
            return Ok(Value::Bool(compare(env, op, &a, &b, span)?))
        }
        BinaryOp::In => return Ok(Value::Bool(contains(env, &b, &a, span)?)),
        BinaryOp::NotIn => return Ok(Value::Bool(!contains(env, &b, &a, span)?)),
        BinaryOp::Subset => {
            let x = set_ref(env, &a, l.span)?;
            let y = set_ref(env, &b, r.span)?;
            return Ok(Value::Bool(x.is_subset(y)));
        }
        _ => {}
    }
    let (a, b) = (a.into_owned(), b.into_owned());
    match op {
        BinaryOp::Add => match (&a, &b) {
            (Value::List(x), Value::List(y)) => {
                may_have(x.len() + y.len(), span)?;
                let mut v = x.as_ref().clone();
                v.extend(y.iter().cloned());
                Ok(Value::list(v))
            }
            _ => {
                let x = as_int(env, &a, l.span)?;
                let y = as_int(env, &b, r.span)?;
                Ok(Value::Int(arith(op, x, y, span)?))
            }
        },
        BinaryOp::Sub => match (&a, &b) {
            (Value::Set(_), _) | (_, Value::Set(_)) => {
                let x = set_of(env, a, l.span)?;
                let y = set_of(env, b, r.span)?;
                Ok(Value::set(x.iter().filter(|v| !y.contains(v)).cloned()))
            }
            _ => {
                let x = as_int(env, &a, l.span)?;
                let y = as_int(env, &b, r.span)?;
                Ok(Value::Int(arith(op, x, y, span)?))
            }
        },
        BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
            let x = as_int(env, &a, l.span)?;
            let y = as_int(env, &b, r.span)?;
            Ok(Value::Int(arith(op, x, y, span)?))
        }
        BinaryOp::Union => {
            let x = set_of(env, a, l.span)?;
            let y = set_of(env, b, r.span)?;
            let mut s = x.as_ref().clone();
            s.extend(y.iter().cloned());
            Ok(Value::Set(Arc::new(s)))
        }
        BinaryOp::Intersect => {
            let x = set_of(env, a, l.span)?;
            let y = set_of(env, b, r.span)?;
            Ok(Value::set(x.iter().filter(|v| y.contains(v)).cloned()))
        }
        BinaryOp::Range => {
            let x = as_int(env, &a, l.span)?;
            let y = as_int(env, &b, r.span)?;
            if y.saturating_sub(x) > WIDEST {
                return err(span, "this range is too large");
            }
            Ok(Value::set((x..=y).map(Value::Int)))
        }
        BinaryOp::And
        | BinaryOp::Or
        | BinaryOp::Implies
        | BinaryOp::Eq
        | BinaryOp::Ne
        | BinaryOp::Lt
        | BinaryOp::Le
        | BinaryOp::Gt
        | BinaryOp::Ge
        | BinaryOp::In
        | BinaryOp::NotIn
        | BinaryOp::Subset => unreachable!("handled above"),
        BinaryOp::Until | BinaryOp::LeadsTo => {
            err(span, "temporal operators are only allowed in `expect`")
        }
    }
}

fn builtin(env: &Env, b: Builtin, mut args: Vec<Value>, span: Span) -> R<Value> {
    use Builtin::*;
    let a0 = args.first().cloned().unwrap_or(Value::None);
    match b {
        Len => match &a0 {
            Value::Set(s) => Ok(Value::Int(s.len() as i64)),
            Value::List(l) | Value::Tuple(l) => Ok(Value::Int(l.len() as i64)),
            Value::Map(m) => Ok(Value::Int(m.len() as i64)),
            v => err(
                span,
                format!("`len` needs a collection, got {}", env.show(v)),
            ),
        },
        Min | Max => {
            let items: Vec<Value> = if args.len() == 2 {
                args
            } else {
                elements(env, &a0, span)?
            };
            if items.is_empty() {
                return err(
                    span,
                    format!(
                        "`{}` of an empty collection",
                        if b == Min { "min" } else { "max" }
                    ),
                );
            }
            let mut best = as_int(env, &items[0], span)?;
            for x in &items[1..] {
                let i = as_int(env, x, span)?;
                best = if b == Min { best.min(i) } else { best.max(i) };
            }
            Ok(Value::Int(best))
        }
        Abs => {
            let i = as_int(env, &a0, span)?;
            match i.checked_abs() {
                Some(v) => Ok(Value::Int(v)),
                None => err(span, "the number is too large"),
            }
        }
        First | Last if matches!(a0, Value::Set(_)) => {
            // On a set, `first` is the smallest element and `last` the largest.
            let Value::Set(s) = &a0 else { unreachable!() };
            let x = if b == First { s.first() } else { s.last() };
            match x {
                Some(x) => Ok(x.clone()),
                None => err(
                    span,
                    format!(
                        "`{}` of an empty set",
                        if b == First { "first" } else { "last" }
                    ),
                ),
            }
        }
        First | Last | Rest => {
            let Value::List(l) = &a0 else {
                return err(span, format!("expected a list, got {}", env.show(&a0)));
            };
            if l.is_empty() {
                let name = match b {
                    First => "first",
                    Last => "last",
                    _ => "rest",
                };
                return err(span, format!("`{name}` of an empty list"));
            }
            Ok(match b {
                First => l[0].clone(),
                Last => l[l.len() - 1].clone(),
                _ => Value::list(l[1..].to_vec()),
            })
        }
        Append => {
            let x = args.pop().unwrap_or(Value::None);
            match a0 {
                Value::List(l) => {
                    may_have(l.len() + 1, span)?;
                    let mut v = l.as_ref().clone();
                    v.push(x);
                    Ok(Value::list(v))
                }
                v => err(span, format!("`append` needs a list, got {}", env.show(&v))),
            }
        }
        With | Without => {
            let x = args.pop().unwrap_or(Value::None);
            if b == Without && env.m.looks_at(span) {
                alike(env, BinaryOp::In, &x, &a0, span)?;
            }
            if let (Without, Value::Map(m)) = (b, &a0) {
                let element = match x {
                    Value::Actor(a, c) => env.key(a, c),
                    _ => None,
                };
                let mut rest = m.as_ref().clone();
                rest.remove(&x);
                element.map(|k| rest.remove(&k));
                return Ok(Value::from_map(rest));
            }
            let s = set_of(env, a0, span)?;
            if b == With {
                one_kind(env, s.iter().chain([&x]), span)?;
            }
            let mut s = s.as_ref().clone();
            if b == With {
                s.insert(x);
            } else {
                s.remove(&x);
                if let Value::Actor(a, c) = x {
                    if let Some(k) = env.key(a, c) {
                        s.remove(&k);
                    }
                }
            }
            Ok(Value::Set(Arc::new(s)))
        }
        Keys => match &a0 {
            Value::Map(m) => Ok(Value::set(m.keys().cloned())),
            // `{}` is also the empty map.
            Value::Set(s) if s.is_empty() => Ok(a0.clone()),
            v => err(span, format!("`keys` needs a map, got {}", env.show(v))),
        },
        Values => match &a0 {
            // A list in key order, so `sum v in values(m): v` counts repeats.
            Value::Map(m) => {
                may_have(m.len(), span)?;
                Ok(Value::list(m.values().cloned().collect()))
            }
            Value::Set(s) if s.is_empty() => Ok(Value::list(vec![])),
            v => err(span, format!("`values` needs a map, got {}", env.show(v))),
        },
        Range => {
            let lo = as_int(env, &a0, span)?;
            let hi = as_int(env, &args[1], span)?;
            if hi.saturating_sub(lo) > WIDEST {
                return err(span, "this range is too large");
            }
            Ok(Value::list((lo..hi).map(Value::Int).collect()))
        }
        Powerset => {
            let s = set_of(env, a0, span)?;
            if s.len() > 16 {
                return err(span, "`powerset` of more than 16 elements is too large");
            }
            // Each element doubles the subsets: those without it and with it.
            let mut subsets: Vec<BTreeSet<Value>> = vec![BTreeSet::new()];
            for x in s.iter() {
                for i in 0..subsets.len() {
                    let mut with = subsets[i].clone();
                    with.insert(x.clone());
                    subsets.push(with);
                }
            }
            Ok(Value::set(
                subsets.into_iter().map(|t| Value::Set(Arc::new(t))),
            ))
        }
        Maps => {
            let keys = set_of(env, a0, span)?;
            let values = set_of(env, args[1].clone(), span)?;
            // Without a key there is one map, the empty one.
            let each = values.len() as u64;
            let count = u32::try_from(keys.len())
                .ok()
                .and_then(|n| each.checked_pow(n));
            let Some(count) = count.filter(|n| *n <= MOST_MAPS) else {
                return err(
                    span,
                    "`maps` gives more than 1,000,000 maps here, which is too many. Only `in` can use so many, with `maps` right there or in a `def`",
                );
            };
            let each = each as usize;
            let values: Vec<&Value> = values.iter().collect();
            // The digits of its number say which value each key has.
            let one = |number: u64| {
                let mut rest = number as usize;
                let pairs = keys.iter().map(|k| {
                    let v = values[rest % each];
                    rest /= each;
                    (k.clone(), v.clone())
                });
                Value::from_map(pairs.collect())
            };
            Ok(Value::set((0..count).map(one)))
        }
        JoinSets => {
            let mut all = Vec::new();
            for part in elements(env, &a0, span)? {
                all.extend(set_of(env, part, span)?.iter().cloned());
            }
            let all: BTreeSet<Value> = all.into_iter().collect();
            one_kind(env, &all, span)?;
            Ok(Value::Set(Arc::new(all)))
        }
        JoinLists => {
            let mut all = Vec::new();
            for part in elements(env, &a0, span)? {
                let part = elements(env, &part, span)?;
                may_have(all.len() + part.len(), span)?;
                all.extend(part);
            }
            Ok(Value::list(all))
        }
        JoinMaps => {
            let mut all = Vec::new();
            for part in elements(env, &a0, span)? {
                if let Value::Map(m) = part {
                    all.extend(m.iter().map(|(k, v)| (k.clone(), v.clone())));
                }
            }
            // The last one for a key counts.
            let all: BTreeMap<Value, Value> = all.into_iter().collect();
            one_kind(env, all.keys(), span)?;
            Ok(Value::from_map(all))
        }
        Closure | Reachable => {
            let rel = set_of(env, a0, span)?;
            let mut edges: BTreeSet<(Value, Value)> = BTreeSet::new();
            for p in rel.iter() {
                match p {
                    Value::Tuple(t) if t.len() == 2 => {
                        edges.insert((t[0].clone(), t[1].clone()));
                    }
                    _ => return err(span, "a relation is a set of pairs (a, b)"),
                }
            }
            one_kind(env, edges.iter().flat_map(|(a, b)| [a, b]), span)?;
            loop {
                let mut added = Vec::new();
                for (a, b) in &edges {
                    for (c, d) in edges.starting_at(&(b.clone(), Value::Bool(false))) {
                        if c != b {
                            break;
                        }
                        if !edges.contains(&(a.clone(), d.clone())) {
                            added.push((a.clone(), d.clone()));
                        }
                    }
                }
                if added.is_empty() {
                    break;
                }
                edges.extend(added);
            }
            if b == Closure {
                Ok(Value::set(
                    edges.into_iter().map(|(a, b)| Value::tuple(vec![a, b])),
                ))
            } else {
                let from = args[1].clone();
                let to = args[2].clone();
                let ends = edges.iter().flat_map(|(a, b)| [a, b]);
                let ends = [&from].into_iter().chain(ends).chain([&to]);
                one_kind(env, ends, span)?;
                Ok(Value::Bool(edges.contains(&(from.clone(), to.clone()))))
            }
        }
    }
}

/// Matches a value against a pattern, binding names in `frame`.
pub fn match_pat(env: &Env, p: &Pat, v: &Value, frame: &mut Vec<Value>) -> R<bool> {
    match p {
        Pat::Any => Ok(true),
        Pat::Bind(l) => {
            set_local(frame, *l, v.clone());
            Ok(true)
        }
        Pat::Eq(e) => {
            let x = eval(env, e, frame)?;
            Ok(values_eq(env, &x, v))
        }
        Pat::Variant(name, fields) => match v {
            Value::Sym(s) => Ok(s == name && fields.is_empty()),
            Value::Variant(s, vals) => {
                if s != name {
                    return Ok(false);
                }
                for (i, sub) in fields {
                    if !match_pat(env, sub, &vals[*i], frame)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            // A copy of an `actor A in S` matches like its element of `S`.
            Value::Actor(a, c) => match env.key(*a, *c) {
                // As with `==`, the element of an element does not count.
                Some(Value::Actor(..)) | None => Ok(false),
                Some(k) => match_pat(env, p, &k, frame),
            },
            _ => Ok(false),
        },
    }
}

/// Whether `v` stands for this copy. A copy may have the id of another one, but
/// only its own steps count.
pub(crate) fn is_copy(env: &Env, v: &Value, (a, c): (u32, u32)) -> bool {
    match v {
        Value::Actor(b, d) => (a, c) == (*b, *d),
        v => values_eq(env, v, &Value::Actor(a, c)),
    }
}

fn match_who(env: &Env, who: &Who, actual: Option<(u32, u32)>, frame: &mut Vec<Value>) -> R<bool> {
    match (who, actual) {
        (Who::Top, None) => Ok(true),
        (Who::Top, Some(_)) => Ok(false),
        (_, None) => Ok(false),
        (Who::AnyCopy(a), Some((b, _))) => Ok(*a == b),
        (Who::Bind(a, l), Some((b, c))) => {
            if *a != b {
                return Ok(false);
            }
            let id = env.key(b, c).unwrap_or(Value::Int(c as i64 + 1));
            set_local(frame, *l, id);
            Ok(true)
        }
        (Who::Expr(e), Some(copy)) => Ok(is_copy(env, &eval(env, e, frame)?, copy)),
    }
}

/// Whether event `ev` of the most recent step matches the pattern.
pub fn match_event(env: &Env, pat: &EventPat, ev: &Event, frame: &mut Vec<Value>) -> R<bool> {
    match (pat, ev) {
        (
            EventPat::Step { who, name },
            Event::Step {
                who: w, name: n, ..
            },
        ) => Ok(name == n && match_who(env, who, *w, frame)?),
        (EventPat::Send { who, pat }, Event::Send { who: w, msg }) => {
            Ok(match_who(env, who, *w, frame)? && match_pat(env, pat, msg, frame)?)
        }
        (EventPat::Receive { who, pat }, Event::Receive { who: w, msg, .. }) => {
            Ok(match_who(env, who, *w, frame)? && match_pat(env, pat, msg, frame)?)
        }
        // `[condition]`: a fact about the step's states, whatever happened.
        (EventPat::State(c), _) => {
            let v = eval(env, c, frame)?;
            as_bool(env, &v, c.span)
        }
        _ => Ok(false),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A long range is looked at through its first ten numbers.
    #[test]
    fn some_of_a_range() {
        let some = |lo, hi| Choices::Range(lo, hi).some().len();
        assert_eq!([some(1, 9), some(1, 10), some(1, 99)], [9, 10, 10]);
    }

    /// Only without keys is there a map if there are no values.
    #[test]
    fn some_of_maps() {
        let some = |keys, values| {
            let set = |n| Arc::new((0..n).map(Value::Int).collect());
            Choices::Maps(set(keys), Box::new(Choices::Of(set(values)))).some()
        };
        let empty = BTreeSet::from([Value::from_map(BTreeMap::new())]);
        assert_eq!([some(0, 0), some(0, 2)], [empty.clone(), empty]);
        assert_eq!([some(1, 0).len(), some(2, 2).len()], [0, 2]);
    }

    /// Equal values can be compared, also with values of two kinds inside. As a
    /// member such a value has to be like the others.
    #[test]
    fn equal_values_are_alike() {
        let src = "var x: 0..1 = 0\naction A:\n    x = 1 - x\n";
        let parsed = qedo_core::parse(src);
        let m = crate::compile::compile(src, &parsed.model)
            .unwrap()
            .remove(0);
        let env = Env::new(&m, &[]);
        let mixed = Value::set([Value::Int(1), Value::Bool(true)]);
        let alike = |op, b: &Value| are_alike(&env, op, &mixed, b);
        assert!(alike(BinaryOp::Eq, &mixed) && alike(BinaryOp::Ne, &mixed));
        assert!(!alike(BinaryOp::In, &Value::set([mixed.clone()])));
    }

    /// A set of all maps with a name is made once, and only if something needs it.
    #[test]
    fn sets_that_are_made() {
        let src = "\
var x: 0..1 = 0
def few = maps({1}, 0..1)
def of_state = maps({1}, {x})
def too_many = maps(1..99, 0..9)
def looked = {1: 0} in few and {1: x} not in too_many
def counted = len(few)
def counted_all = len(too_many)
action A:
    x = 1 - x
";
        let parsed = qedo_core::parse(src);
        assert!(!parsed.has_errors(), "{:?}", parsed.diagnostics);
        let compiled = crate::compile::compile(src, &parsed.model);
        let mut m = compiled.expect("compiles").remove(0);
        let find = |m: &Model, name: &str| m.defs.iter().position(|d| d.name == name).unwrap();
        let (few, many) = (find(&m, "few"), find(&m, "too_many"));
        assert!(m.defs[find(&m, "of_state")].value.is_none());
        let call = |i| E::new(K::Call(i as u32, vec![]), Span::default());
        let state = [Value::Int(0)];
        let env = Env::new(&m, &state);
        let made = |i: usize| m.defs[i].value.as_ref().unwrap().built.get();
        // `counted` is worked out while compiling, but does not keep the set.
        assert_eq!((made(few), made(many)), (None, None));
        eval(&env, &call(find(&m, "looked")), &mut vec![]).unwrap();
        assert_eq!((made(few), made(many)), (None, None));
        assert!(eval(&env, &call(many), &mut vec![]).is_err());
        assert_eq!(made(many), Some(&None));
        let Value::Set(set) = eval(&env, &call(few), &mut vec![]).unwrap() else {
            panic!("a set");
        };
        assert_eq!(set.len(), 2);
        let Value::Set(again) = eval(&env, &call(few), &mut vec![]).unwrap() else {
            panic!("a set");
        };
        assert!(Arc::ptr_eq(&set, &again));
        m.forget_sets();
        assert_eq!(m.defs[few].value.as_ref().unwrap().built.get(), None);
    }

    /// Values are in groups of the same kind, and `none` is in each.
    #[test]
    fn kinds_of_values() {
        let int = Value::Int;
        let copy = |actor, copy| Value::Actor(actor, copy);
        let record = |field, v| Value::Record(Arc::new(vec![(field, v)]));
        let map = |k, v| Value::from_map([(k, v)].into_iter().collect());
        let variant = |name, v| Value::Variant(name, Arc::new(vec![v]));
        let groups = [
            vec![Value::Bool(true), Value::Bool(false)],
            vec![int(1), int(2)],
            vec![
                Value::Sym(1),
                Value::Sym(2),
                variant(3, int(1)),
                variant(3, int(2)),
            ],
            vec![copy(0, 0), copy(0, 1)],
            vec![copy(1, 0)],
            vec![
                Value::tuple(vec![int(1), int(2)]),
                Value::tuple(vec![int(3), int(4)]),
            ],
            vec![Value::tuple(vec![int(1), copy(0, 0)])],
            vec![Value::tuple(vec![int(1)])],
            vec![record(1, int(1)), record(1, int(2))],
            vec![record(1, copy(0, 0))],
            vec![record(2, int(1))],
            vec![Value::Record(Arc::new(vec![(1, int(1)), (2, int(1))]))],
            vec![Value::set([int(1), int(2)]), Value::set([int(3)])],
            vec![Value::set([copy(0, 0)])],
            vec![Value::list(vec![int(1), int(2)]), Value::list(vec![int(3)])],
            vec![Value::list(vec![copy(0, 0)])],
            vec![map(int(1), int(1)), map(int(2), int(2))],
            vec![map(int(1), copy(0, 0))],
            vec![map(copy(0, 0), int(1))],
        ];
        let all = || {
            groups
                .iter()
                .enumerate()
                .flat_map(|(i, g)| g.iter().map(move |v| (i, v)))
        };
        for (i, a) in all() {
            assert!(same_kind([a, &Value::None]) && same_kind([&Value::None, a]));
            for (j, b) in all() {
                assert_eq!(same_kind([a, b]), i == j, "{a:?} {b:?}");
            }
        }
        assert!(!same_kind([&variant(3, int(1)), &variant(3, copy(0, 0))]));
        assert!(same_kind([&variant(3, int(1)), &variant(4, copy(0, 0))]));
        let maybe = Value::tuple(vec![int(3), Value::None]);
        assert!(same_kind([&maybe, &Value::tuple(vec![int(1), copy(0, 0)])]));
        assert!(!same_kind([
            &maybe,
            &Value::tuple(vec![copy(0, 0), int(1)])
        ]));
        // `{}` may be a set or a map with anything in it.
        let none = Value::empty_set();
        for v in [Value::set([int(1)]), map(int(1), int(1))] {
            assert!(same_kind([&none, &v]) && same_kind([&v, &none]));
        }
        let empty = Value::from_map([].into_iter().collect());
        assert!(same_kind([&empty, &none, &Value::set([int(1)])]));
        assert!(!same_kind([&none, &int(1)]));
        assert!(!same_kind([
            &none,
            &map(int(1), int(1)),
            &Value::set([int(1)])
        ]));
    }
}
