//! Resolved types: which values a variable may hold.

use crate::sorted::SortedSet as BTreeSet;
use crate::value::{Names, Sym, Value};
use std::sync::{Arc, OnceLock};

/// One variant of a union: its name and named fields.
pub type Variant = (Sym, Vec<(Sym, Ty)>);

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Bool,
    /// Any whole number; the explicit checker bounds it (`check: int in a..b`).
    Int,
    Range(i64, i64),
    /// A finite set of values: an enum, or a constant set used as a type.
    OneOf(Arc<BTreeSet<Value>>),
    /// Tagged union with fields: variant name and its fields.
    Union(Arc<Vec<Variant>>),
    /// Record fields sorted by name symbol.
    Record(Arc<Vec<(Sym, Ty)>>),
    Tuple(Vec<Ty>),
    Set(Box<Ty>),
    /// A list and its `max`, which is [`ANY_LENGTH`] if it has none.
    List(Box<Ty>, usize),
    Map(Box<Ty>, Box<Ty>, Keys),
    Optional(Box<Ty>),
    /// Values of several types. Only [`Ty::either`] makes one.
    Either(Arc<Either>),
    /// A copy of the actor with this index; `copies` is how many there are.
    Actor {
        actor: u32,
        copies: u32,
    },
}

/// Which keys a map has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Keys {
    /// Every value of the key type.
    All,
    /// Some of them, or none: `partial map K to V`.
    Some,
}

impl Keys {
    /// The keys of maps of which some have these and some `other`.
    pub fn or(self, other: Keys) -> Keys {
        match (self, other) {
            (Keys::All, Keys::All) => Keys::All,
            _ => Keys::Some,
        }
    }
}

/// Two or more types of which a value has one. None of them is an `or none`,
/// which goes around all of them, or another [`Ty::Either`].
#[derive(Debug)]
pub struct Either {
    pub types: Vec<Ty>,
    /// How many values there are, once somebody asked: a map with these keys
    /// does so each time that it is stored.
    count: OnceLock<Result<usize, String>>,
}

impl PartialEq for Either {
    fn eq(&self, other: &Self) -> bool {
        self.types == other.types
    }
}

/// The `max` of a list that may have any length.
pub const ANY_LENGTH: usize = usize::MAX;

/// Why nobody can go through the values of a list type without `max`.
const NO_END: &str = "has lists of any length";

/// Why a value does not fit a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Misfit {
    /// The value is outside the type.
    Outside,
    /// It is of the type, but the checker does not go there.
    Beyond(Beyond),
}

impl Misfit {
    pub fn beyond(self) -> Option<Beyond> {
        match self {
            Misfit::Outside => None,
            Misfit::Beyond(what) => Some(what),
        }
    }
}

/// What the checker does not follow any further.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Beyond {
    /// An `int` outside of `check: int in a..b`.
    Int,
    /// A list without `max` of more than [`LONGEST`] items.
    List,
}

/// The longest list without `max` that is explored. One that grows without an
/// end would soon fill the memory, since each state has a longer one.
pub const LONGEST: usize = 1000;

impl Beyond {
    pub const ALL: [Beyond; 2] = [Beyond::Int, Beyond::List];

    /// Where the search stopped, for people.
    pub fn end(self) -> &'static str {
        match self {
            Beyond::Int => "the `int` range",
            Beyond::List => "1,000 items in a list without `max`",
        }
    }

    /// What a step does that is not followed.
    pub fn step(self) -> &'static str {
        match self {
            Beyond::Int => "an `int` leaves the range that is checked",
            Beyond::List => "a list without `max` gets more than the 1,000 items that are checked",
        }
    }

    /// What to change in the model to go further.
    pub fn help(self) -> &'static str {
        match self {
            Beyond::Int => "a wider range for `int in` under `check:`",
            Beyond::List => "a `max` for the list",
        }
    }

    /// The same as [`Beyond::end`] for programs.
    pub fn name(self) -> &'static str {
        match self {
            Beyond::Int => "int",
            Beyond::List => "list",
        }
    }
}

/// How far the checker follows values of types without an end. This ends only
/// the search: a value further on is still one of the model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reach {
    /// The values of an `int`.
    pub int: (i64, i64),
    /// The most items in a list without `max`.
    pub list: usize,
}

impl Reach {
    /// Every value.
    pub const ALL: Reach = Reach {
        int: (i64::MIN, i64::MAX),
        list: usize::MAX,
    };
}

impl Default for Reach {
    fn default() -> Self {
        Reach {
            int: (-8, 8),
            list: LONGEST,
        }
    }
}

/// The largest number of values a type may have when it is enumerated.
pub const MAX_ENUMERATION: usize = 1 << 20;

impl Ty {
    /// The type with the values of all of `types`.
    pub fn either(types: impl IntoIterator<Item = Ty>) -> Ty {
        let mut all: Vec<Ty> = Vec::new();
        let mut none = false;
        let mut todo: Vec<Ty> = types.into_iter().collect();
        todo.reverse();
        while let Some(t) = todo.pop() {
            match t {
                Ty::Optional(t) => {
                    none = true;
                    todo.push(*t);
                }
                Ty::Either(e) => todo.extend(e.types.iter().rev().cloned()),
                Ty::Range(mut lo, mut hi) => {
                    // Ranges without a gap between them are one.
                    let mut at = all.len();
                    while let Some(i) = all.iter().position(|t| match t {
                        Ty::Range(a, b) => *a <= hi.saturating_add(1) && lo <= b.saturating_add(1),
                        _ => false,
                    }) {
                        if let Ty::Range(a, b) = all.remove(i) {
                            (lo, hi) = (lo.min(a), hi.max(b));
                        }
                        at = i;
                    }
                    all.insert(at.min(all.len()), Ty::Range(lo, hi));
                }
                t => {
                    if !all.contains(&t) {
                        all.push(t);
                    }
                }
            }
        }
        let ty = match all.len() {
            1 => all.remove(0),
            _ => Ty::Either(Arc::new(Either {
                types: all,
                count: OnceLock::new(),
            })),
        };
        match none {
            true => Ty::Optional(Box::new(ty)),
            false => ty,
        }
    }

    /// Whether no value is certainly of both types. Two that are not told
    /// apart here may still have none in common.
    fn apart(&self, other: &Ty) -> bool {
        let fits = |t: &Ty, v: &Value| t.check(v, Reach::ALL).is_ok();
        let fields = |a: &[(Sym, Ty)], b: &[(Sym, Ty)]| {
            let same = a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.0 == y.0);
            !same || a.iter().zip(b).any(|(x, y)| x.1.apart(&y.1))
        };
        match (self, other) {
            (Ty::OneOf(s), t) | (t, Ty::OneOf(s)) => !s.iter().any(|v| fits(t, v)),
            (Ty::Record(a), Ty::Record(b)) => fields(a, b),
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                a.len() != b.len() || a.iter().zip(b).any(|(x, y)| x.apart(y))
            }
            (Ty::Union(a), Ty::Union(b)) => {
                let shared = |x: &Variant| b.iter().any(|y| x.0 == y.0);
                !a.iter().any(shared)
            }
            (Ty::Actor { actor: a, .. }, Ty::Actor { actor: b, .. }) => a != b,
            // `{}` is a set, and a map from no keys.
            (Ty::Set(_), Ty::Map(k, _, keys)) | (Ty::Map(k, _, keys), Ty::Set(_)) => {
                *keys == Keys::All && k.cardinality() != Some(0)
            }
            (Ty::Optional(a), b) | (b, Ty::Optional(a)) => !fits(b, &Value::None) && a.apart(b),
            (Ty::Either(e), t) | (t, Ty::Either(e)) => e.types.iter().all(|x| x.apart(t)),
            (Ty::Int | Ty::Range(..), Ty::Int | Ty::Range(..)) => false,
            (a, b) => std::mem::discriminant(a) != std::mem::discriminant(b),
        }
    }

    /// Checks that `v` is a value of this type, and within `reach`.
    pub fn check(&self, v: &Value, reach: Reach) -> Result<(), Misfit> {
        let ok = |b: bool| if b { Ok(()) } else { Err(Misfit::Outside) };
        // A part outside of its type counts before one that is only beyond.
        let mut beyond = Ok(());
        let mut part = |t: &Ty, x: &Value| match t.check(x, reach) {
            Err(Misfit::Outside) => Err(Misfit::Outside),
            Err(more) => {
                beyond = beyond.and(Err(more));
                Ok(())
            }
            Ok(()) => Ok(()),
        };
        match (self, v) {
            // `{}` is both the empty set and the empty map.
            (Ty::Map(_, _, Keys::Some), Value::Set(s)) if s.is_empty() => Ok(()),
            (Ty::Map(k, _, Keys::All), Value::Set(s)) if s.is_empty() => {
                ok(k.cardinality().is_none_or(|n| n == 0))
            }
            (Ty::Bool, Value::Bool(_)) => Ok(()),
            (Ty::Int, Value::Int(i)) => {
                if *i < reach.int.0 || *i > reach.int.1 {
                    Err(Misfit::Beyond(Beyond::Int))
                } else {
                    Ok(())
                }
            }
            (Ty::Range(lo, hi), Value::Int(i)) => ok(lo <= i && i <= hi),
            (Ty::OneOf(s), v) => ok(s.contains(v)),
            (Ty::Union(variants), Value::Variant(name, vals)) => {
                let Some((_, fields)) = variants.iter().find(|(n, _)| n == name) else {
                    return Err(Misfit::Outside);
                };
                if fields.len() != vals.len() {
                    return Err(Misfit::Outside);
                }
                for ((_, t), x) in fields.iter().zip(vals.iter()) {
                    part(t, x)?;
                }
                beyond
            }
            (Ty::Union(variants), Value::Sym(name)) => {
                ok(variants.iter().any(|(n, f)| n == name && f.is_empty()))
            }
            (Ty::Record(fields), Value::Record(vals)) => {
                if fields.len() != vals.len() {
                    return Err(Misfit::Outside);
                }
                for ((f, t), (g, x)) in fields.iter().zip(vals.iter()) {
                    if f != g {
                        return Err(Misfit::Outside);
                    }
                    part(t, x)?;
                }
                beyond
            }
            (Ty::Tuple(ts), Value::Tuple(vals)) => {
                if ts.len() != vals.len() {
                    return Err(Misfit::Outside);
                }
                for (t, x) in ts.iter().zip(vals.iter()) {
                    part(t, x)?;
                }
                beyond
            }
            (Ty::Set(t), Value::Set(vals)) => {
                for x in vals.iter() {
                    part(t, x)?;
                }
                beyond
            }
            (Ty::List(t, max), Value::List(vals)) => {
                if vals.len() > *max {
                    return Err(Misfit::Outside);
                }
                for x in vals.iter() {
                    part(t, x)?;
                }
                if *max == ANY_LENGTH && vals.len() > reach.list {
                    return Err(Misfit::Beyond(Beyond::List));
                }
                beyond
            }
            (Ty::Map(k, t, keys), Value::Map(vals)) => {
                for (key, x) in vals.iter() {
                    part(k, key)?;
                    part(t, x)?;
                }
                if *keys == Keys::Some {
                    return beyond;
                }
                // Every key of a finite key type is present.
                match k.cardinality() {
                    Some(n) if n != vals.len() as u128 => Err(Misfit::Outside),
                    _ => beyond,
                }
            }
            (Ty::Optional(_), Value::None) => Ok(()),
            (Ty::Optional(t), v) => t.check(v, reach),
            (Ty::Actor { actor, copies }, Value::Actor(a, c)) => ok(a == actor && c < copies),
            (Ty::Either(e), v) => {
                let mut best = Err(Misfit::Outside);
                for t in &e.types {
                    match t.check(v, reach) {
                        Ok(()) => return Ok(()),
                        Err(Misfit::Outside) => {}
                        beyond => best = beyond,
                    }
                }
                best
            }
            _ => Err(Misfit::Outside),
        }
    }

    /// How many values the type has, when it is finite and small enough to say.
    pub fn cardinality(&self) -> Option<u128> {
        match self {
            // Counted directly, so a huge range still has a size.
            Ty::Range(lo, hi) => Some(if hi < lo {
                0
            } else {
                (i128::from(*hi) - i128::from(*lo)) as u128 + 1
            }),
            Ty::Optional(t) => {
                let more = t.check(&Value::None, Reach::ALL).is_err();
                t.cardinality().map(|n| n + u128::from(more))
            }
            _ => self.count().ok().map(|n| n as u128),
        }
    }

    /// How many [`Ty::values`] there are, or the same error, without listing
    /// them.
    pub fn count(&self) -> Result<usize, String> {
        let few = |n: usize| match n > MAX_ENUMERATION {
            true => Err(format!("has more than {MAX_ENUMERATION} values")),
            false => Ok(n),
        };
        let product = |counts: &mut dyn Iterator<Item = Result<usize, String>>| {
            let mut all = 1usize;
            for n in counts {
                all = few(all.saturating_mul(n?))?;
            }
            Ok::<_, String>(all)
        };
        Ok(match self {
            Ty::Bool => 2,
            Ty::Int => return Err("is unbounded".into()),
            Ty::Range(lo, hi) if hi < lo => 0,
            Ty::Range(lo, hi) => {
                // On a computer with 32 bits, a `usize` holds less than this.
                let more = usize::try_from(hi.saturating_sub(*lo)).unwrap_or(usize::MAX);
                few(more.saturating_add(1))?
            }
            Ty::OneOf(s) => s.len(),
            Ty::Union(variants) => {
                let mut sum = 0;
                for (_, fields) in variants.iter() {
                    sum = few(sum + product(&mut fields.iter().map(|(_, t)| t.count()))?)?;
                }
                sum
            }
            Ty::Record(fields) => product(&mut fields.iter().map(|(_, t)| t.count()))?,
            Ty::Tuple(ts) => product(&mut ts.iter().map(Ty::count))?,
            Ty::Set(t) => match t.count()? {
                n @ 0..=16 => 1 << n,
                _ => return few(usize::MAX),
            },
            Ty::List(t, max) => {
                let n = t.count()?;
                if *max == ANY_LENGTH && n > 0 {
                    return Err(NO_END.into());
                }
                let (mut sum, mut longest) = (1usize, 1usize);
                for _ in 0..*max {
                    longest = longest.saturating_mul(n);
                    sum = few(sum.saturating_add(longest))?;
                    if longest == 0 {
                        break;
                    }
                }
                sum
            }
            Ty::Map(k, t, keys) => {
                // A key that may be missing has one more choice.
                let n = match keys {
                    Keys::All => t.count(),
                    Keys::Some => t.count().map(|n| n.saturating_add(1)),
                };
                product(&mut std::iter::repeat_n(n, k.count()?))?
            }
            // A constant set can have `none` already.
            Ty::Optional(t) => {
                let more = t.check(&Value::None, Reach::ALL).is_err();
                t.count()?.saturating_add(usize::from(more))
            }
            Ty::Actor { copies, .. } => *copies as usize,
            Ty::Either(e) => return e.count.get_or_init(|| e.count()).clone(),
        })
    }

    /// How many values the largest of its values has at most, with those inside
    /// of others. Fails where [`Ty::count`] does.
    pub fn largest(&self) -> Result<usize, String> {
        let all = |parts: &mut dyn Iterator<Item = &Ty>| {
            let mut sum = 1usize;
            for t in parts {
                sum = sum.saturating_add(t.largest()?);
            }
            Ok::<_, String>(sum)
        };
        Ok(match self {
            Ty::Bool | Ty::Int | Ty::Range(..) | Ty::OneOf(_) | Ty::Actor { .. } => 1,
            Ty::Union(variants) => {
                let mut most = 1;
                for (_, fields) in variants.iter() {
                    most = most.max(all(&mut fields.iter().map(|(_, t)| t))?);
                }
                most
            }
            Ty::Record(fields) => all(&mut fields.iter().map(|(_, t)| t))?,
            Ty::Tuple(ts) => all(&mut ts.iter())?,
            Ty::Set(t) => t.count()?.saturating_mul(t.largest()?).saturating_add(1),
            Ty::List(t, max) => max.saturating_mul(t.largest()?).saturating_add(1),
            Ty::Map(k, t, _) => {
                let one = k.largest()?.saturating_add(t.largest()?);
                k.count()?.saturating_mul(one).saturating_add(1)
            }
            Ty::Optional(t) => t.largest()?,
            Ty::Either(e) => {
                let mut each = e.types.iter().map(Ty::largest);
                each.try_fold(1, |most, n| Ok::<_, String>(most.max(n?)))?
            }
        })
    }

    /// Every value of the type, in order. Fails for `int` and for types with
    /// more than [`MAX_ENUMERATION`] values.
    pub fn values(&self) -> Result<Vec<Value>, String> {
        let too_big = || format!("has more than {MAX_ENUMERATION} values");
        Ok(match self {
            Ty::Bool => vec![Value::Bool(false), Value::Bool(true)],
            Ty::Int => return Err("is unbounded".into()),
            Ty::Range(lo, hi) => {
                if hi.saturating_sub(*lo) >= MAX_ENUMERATION as i64 {
                    return Err(too_big());
                }
                (*lo..=*hi).map(Value::Int).collect()
            }
            Ty::OneOf(s) => s.iter().cloned().collect(),
            Ty::Union(variants) => {
                let mut out = Vec::new();
                for (name, fields) in variants.iter() {
                    if fields.is_empty() {
                        out.push(Value::Sym(*name));
                    } else {
                        let tys: Vec<Ty> = fields.iter().map(|(_, t)| t.clone()).collect();
                        for vals in product(&tys)? {
                            out.push(Value::Variant(*name, Arc::new(vals)));
                        }
                    }
                    if out.len() > MAX_ENUMERATION {
                        return Err(too_big());
                    }
                }
                out.sort();
                out
            }
            Ty::Record(fields) => {
                let tys: Vec<Ty> = fields.iter().map(|(_, t)| t.clone()).collect();
                product(&tys)?
                    .into_iter()
                    .map(|vals| {
                        Value::Record(Arc::new(fields.iter().map(|(f, _)| *f).zip(vals).collect()))
                    })
                    .collect()
            }
            Ty::Tuple(ts) => product(ts)?.into_iter().map(Value::tuple).collect(),
            Ty::Set(t) => {
                let elems = t.values()?;
                if elems.len() > 16 {
                    return Err(too_big());
                }
                // Each element doubles the subsets: those without it and with it.
                let mut subsets: Vec<Vec<Value>> = vec![vec![]];
                for e in &elems {
                    let with: Vec<Vec<Value>> = subsets
                        .iter()
                        .map(|s| s.iter().chain([e]).cloned().collect())
                        .collect();
                    subsets.extend(with);
                }
                let mut out: Vec<Value> = subsets.into_iter().map(Value::set).collect();
                out.sort();
                out
            }
            Ty::List(t, max) => {
                let elems = t.values()?;
                let mut out = vec![Value::list(vec![])];
                let mut layer: Vec<Vec<Value>> = vec![vec![]];
                if *max == ANY_LENGTH && !elems.is_empty() {
                    return Err(NO_END.into());
                }
                for _ in 0..*max {
                    if elems.is_empty() {
                        break;
                    }
                    if out.len() + layer.len() * elems.len() > MAX_ENUMERATION {
                        return Err(too_big());
                    }
                    let mut next = Vec::new();
                    for l in &layer {
                        for e in &elems {
                            let mut l2 = l.clone();
                            l2.push(e.clone());
                            next.push(l2);
                        }
                    }
                    out.extend(next.iter().cloned().map(Value::list));
                    layer = next;
                }
                out.sort();
                out
            }
            Ty::Map(k, v, Keys::Some) => {
                let keys = k.values()?;
                let values = match keys.is_empty() {
                    true => vec![],
                    false => v.values()?,
                };
                let mut maps: Vec<Vec<(Value, Value)>> = vec![vec![]];
                for key in keys {
                    if maps.len().saturating_mul(values.len() + 1) > MAX_ENUMERATION {
                        return Err(too_big());
                    }
                    let with = |m: &Vec<(Value, Value)>, v: &Value| {
                        let mut m = m.clone();
                        m.push((key.clone(), v.clone()));
                        m
                    };
                    let more = maps
                        .iter()
                        .flat_map(|m| values.iter().map(move |v| with(m, v)));
                    let more: Vec<_> = more.collect();
                    maps.extend(more);
                }
                let mut out: Vec<Value> = maps.into_iter().map(Value::map).collect();
                out.sort();
                out
            }
            Ty::Map(k, v, Keys::All) => {
                let keys = k.values()?;
                let tys = vec![(**v).clone(); keys.len()];
                product(&tys)?
                    .into_iter()
                    .map(|vals| Value::map(keys.iter().cloned().zip(vals)))
                    .collect()
            }
            Ty::Optional(t) => {
                let mut out = vec![Value::None];
                out.extend(t.values()?.into_iter().filter(|v| *v != Value::None));
                out
            }
            Ty::Actor { actor, copies } => (0..*copies).map(|c| Value::Actor(*actor, c)).collect(),
            Ty::Either(e) => e.values()?,
        })
    }

    /// Converts a value into the form this type stores: a copy of an `actor A in S` becomes its element of `S`
    /// where the type expects plain values. `key` gives that element.
    ///
    /// `mixed` says whether the model has a type like `A or B`. Only then does
    /// this look inside records and variants: a value for such a type is not
    /// built as one of its records, so their fields may lack their form.
    pub fn coerce(&self, v: Value, key: &dyn Fn(u32, u32) -> Option<Value>, mixed: bool) -> Value {
        let needed = |v: &Value| needs_coercion(v, mixed);
        match (self, v) {
            (Ty::Actor { .. }, v) => v,
            (Ty::Optional(_), Value::None) => Value::None,
            (Ty::Optional(t), v) => t.coerce(v, key, mixed),
            // The set itself says whether it holds copies or their elements.
            (Ty::OneOf(s), v) if s.contains(&v) => v,
            (Ty::OneOf(s), v) => {
                let member = s.iter().find(|x| stands_for(&v, x, key)).cloned();
                member.unwrap_or(v)
            }
            (Ty::Either(e), v) => e.coerce(v, key, mixed),
            (_, Value::Actor(a, c)) => match key(a, c) {
                Some(k) => k,
                None => Value::Actor(a, c),
            },
            (Ty::Set(t), Value::Set(s)) => {
                if s.iter().any(needed) {
                    Value::set(s.iter().map(|x| t.coerce(x.clone(), key, mixed)))
                } else {
                    Value::Set(s)
                }
            }
            (Ty::List(t, _), Value::List(l)) => {
                if l.iter().any(needed) {
                    Value::list(l.iter().map(|x| t.coerce(x.clone(), key, mixed)).collect())
                } else {
                    Value::List(l)
                }
            }
            (Ty::Map(kt, vt, _), Value::Map(m)) => {
                if m.iter().any(|(k, x)| needed(k) || needed(x)) {
                    let stored = Value::map(m.iter().map(|(k, x)| {
                        (
                            kt.coerce(k.clone(), key, mixed),
                            vt.coerce(x.clone(), key, mixed),
                        )
                    }));
                    // A copy and its element were two keys: nobody can tell
                    // which value the one key should have.
                    match &stored {
                        Value::Map(new) if new.len() < m.len() => Value::Map(m),
                        _ => stored,
                    }
                } else {
                    Value::Map(m)
                }
            }
            (Ty::Tuple(ts), Value::Tuple(items)) if ts.len() == items.len() => Value::tuple(
                ts.iter()
                    .zip(items.iter())
                    .map(|(t, x)| t.coerce(x.clone(), key, mixed))
                    .collect(),
            ),
            (Ty::Record(ts), Value::Record(fs))
                if mixed && ts.len() == fs.len() && fs.iter().any(|(_, x)| needed(x)) =>
            {
                let fields = ts.iter().zip(fs.iter());
                let fields = fields.map(|((_, t), (f, x))| (*f, t.coerce(x.clone(), key, mixed)));
                Value::Record(Arc::new(fields.collect()))
            }
            (Ty::Union(variants), Value::Variant(name, vals))
                if mixed && vals.iter().any(needed) =>
            {
                let fields = variants.iter().find(|(n, _)| *n == name).map(|(_, fs)| fs);
                match fields.filter(|fs| fs.len() == vals.len()) {
                    Some(fs) => {
                        let vals = fs.iter().zip(vals.iter());
                        let vals = vals.map(|((_, t), x)| t.coerce(x.clone(), key, mixed));
                        Value::Variant(name, Arc::new(vals.collect()))
                    }
                    None => Value::Variant(name, vals),
                }
            }
            (_, v) => v,
        }
    }

    /// The type written as in a model, for messages: `0..100`, `set of Colour`.
    pub fn show(&self, n: &dyn Names) -> String {
        match self {
            Ty::Bool => "bool".into(),
            Ty::Int => "int".into(),
            Ty::Range(lo, hi) => format!("{lo}..{hi}"),
            Ty::OneOf(s) => crate::value::show(&Value::Set(s.clone()), n),
            Ty::Union(vs) => vs
                .iter()
                .map(|(name, fields)| {
                    if fields.is_empty() {
                        n.sym(*name).to_string()
                    } else {
                        let fs: Vec<String> = fields
                            .iter()
                            .map(|(f, t)| format!("{}: {}", n.sym(*f), t.show(n)))
                            .collect();
                        format!("{}({})", n.sym(*name), fs.join(", "))
                    }
                })
                .collect::<Vec<_>>()
                .join(" | "),
            Ty::Record(fs) => {
                let fs: Vec<String> = fs
                    .iter()
                    .map(|(f, t)| format!("{}: {}", n.sym(*f), t.show(n)))
                    .collect();
                format!("{{ {} }}", fs.join(", "))
            }
            Ty::Tuple(ts) => {
                let ts: Vec<String> = ts.iter().map(|t| t.show(n)).collect();
                format!("({})", ts.join(", "))
            }
            Ty::Set(t) => format!("set of {}", t.show(n)),
            Ty::List(t, ANY_LENGTH) => format!("list of {}", t.show(n)),
            Ty::List(t, max) => match t.takes_max() {
                true => format!("list of ({}) max {max}", t.show(n)),
                false => format!("list of {} max {max}", t.show(n)),
            },
            Ty::Map(k, v, keys) => {
                let map = match keys {
                    Keys::All => "map",
                    Keys::Some => "partial map",
                };
                format!("{map} {} to {}", k.show(n), v.show(n))
            }
            Ty::Optional(t) => match **t {
                Ty::Set(_) | Ty::List(..) | Ty::Map(..) => format!("({}) or none", t.show(n)),
                _ => format!("{} or none", t.show(n)),
            },
            Ty::Either(e) => {
                let each = e.types.iter().map(|t| match t {
                    Ty::Set(_) | Ty::List(..) | Ty::Map(..) => format!("({})", t.show(n)),
                    Ty::Union(vs) if vs.len() > 1 => format!("({})", t.show(n)),
                    _ => t.show(n),
                });
                each.collect::<Vec<_>>().join(" or ")
            }
            Ty::Actor { actor, .. } => n.actor_name(*actor).to_string(),
        }
    }

    /// Whether a value of this type can hold a `partial map`.
    pub fn may_lack_keys(&self) -> bool {
        let fields = |fs: &[(Sym, Ty)]| fs.iter().any(|f| f.1.may_lack_keys());
        match self {
            Ty::Map(k, v, keys) => *keys == Keys::Some || k.may_lack_keys() || v.may_lack_keys(),
            Ty::Set(t) | Ty::List(t, _) | Ty::Optional(t) => t.may_lack_keys(),
            Ty::Tuple(ts) => ts.iter().any(Ty::may_lack_keys),
            Ty::Either(e) => e.types.iter().any(Ty::may_lack_keys),
            Ty::Record(fs) => fields(fs),
            Ty::Union(vs) => vs.iter().any(|v| fields(&v.1)),
            Ty::Bool | Ty::Int | Ty::Range(..) | Ty::OneOf(_) | Ty::Actor { .. } => false,
        }
    }

    /// Whether a `max` written after the type would belong to a list in it.
    fn takes_max(&self) -> bool {
        match self {
            Ty::List(_, max) => *max == ANY_LENGTH,
            Ty::Set(t) | Ty::Map(_, t, _) => t.takes_max(),
            _ => false,
        }
    }
}

impl Either {
    /// The form in which a value is stored: as it is, if it fits one of the
    /// types, or else that of the first type that it fits.
    fn coerce(&self, v: Value, key: &dyn Fn(u32, u32) -> Option<Value>, mixed: bool) -> Value {
        let fits = |t: &Ty, v: &Value| t.check(v, Reach::ALL).is_ok();
        if !needs_coercion(&v, true) || self.types.iter().any(|t| fits(t, &v)) {
            return v;
        }
        let mut all = (self.types.iter()).map(|t| (t, t.coerce(v.clone(), key, mixed)));
        let fit = all.find(|(t, v)| fits(t, v));
        fit.map_or(v, |(_, v)| v)
    }

    /// Every value of one of the types, in order.
    fn values(&self) -> Result<Vec<Value>, String> {
        let mut out = Vec::new();
        for t in &self.types {
            out.extend(t.values()?);
            out.sort();
            out.dedup();
            if out.len() > MAX_ENUMERATION {
                return Err(format!("has more than {MAX_ENUMERATION} values"));
            }
        }
        Ok(out)
    }

    fn count(&self) -> Result<usize, String> {
        let mut rest = self.types.as_slice();
        let mut sum = 0usize;
        while let [t, more @ ..] = rest {
            let n = t.count()?;
            if more.iter().any(|other| !t.apart(other)) {
                return Ok(self.values()?.len());
            }
            sum = sum.saturating_add(n);
            rest = more;
        }
        match sum > MAX_ENUMERATION {
            true => Err(format!("has more than {MAX_ENUMERATION} values")),
            false => Ok(sum),
        }
    }
}

/// Whether each of `vs` has one of `xs` for itself that it fits, and none is
/// left. A copy and its element may have another order. Each takes the first
/// that it fits, which is right unless the values in a set hold copies and
/// their elements side by side.
fn pair_up<T>(
    vs: impl Iterator<Item = T>,
    xs: impl Iterator<Item = T>,
    fits: impl Fn(&T, &T) -> bool,
) -> bool {
    let mut left: Vec<T> = xs.collect();
    for v in vs {
        match left.iter().position(|x| fits(&v, x)) {
            Some(i) => left.remove(i),
            None => return false,
        };
    }
    left.is_empty()
}

/// Whether `v` is `x`, or would be with some of its copies of an `actor A in S`
/// as their elements of `S`.
pub fn stands_for(v: &Value, x: &Value, key: &dyn Fn(u32, u32) -> Option<Value>) -> bool {
    let all = |vs: &[Value], xs: &[Value]| {
        vs.len() == xs.len() && vs.iter().zip(xs).all(|(v, x)| stands_for(v, x, key))
    };
    match (v, x) {
        (Value::Actor(a, c), x) => v == x || key(*a, *c).as_ref() == Some(x),
        (Value::Tuple(vs), Value::Tuple(xs)) | (Value::List(vs), Value::List(xs)) => all(vs, xs),
        (Value::Record(vs), Value::Record(xs)) => {
            vs.len() == xs.len()
                && (vs.iter().zip(xs.iter()))
                    .all(|(v, x)| v.0 == x.0 && stands_for(&v.1, &x.1, key))
        }
        (Value::Set(vs), Value::Set(xs)) => {
            pair_up(vs.iter(), xs.iter(), |v, x| stands_for(v, x, key))
        }
        (Value::Map(vs), Value::Map(xs)) => pair_up(vs.iter(), xs.iter(), |v, x| {
            stands_for(v.0, x.0, key) && stands_for(v.1, x.1, key)
        }),
        _ => v == x,
    }
}

/// Whether [`Ty::coerce`] could change the value, with the same `mixed`.
pub fn needs_coercion(v: &Value, mixed: bool) -> bool {
    let needed = |v: &Value| needs_coercion(v, mixed);
    match v {
        Value::Actor(..) => true,
        Value::Set(s) => s.iter().any(needed),
        Value::List(l) => l.iter().any(needed),
        Value::Tuple(l) => l.iter().any(needed),
        Value::Map(m) => m.iter().any(|(k, x)| needed(k) || needed(x)),
        Value::Record(fs) => mixed && fs.iter().any(|(_, x)| needed(x)),
        Value::Variant(_, l) => mixed && l.iter().any(needed),
        _ => false,
    }
}

/// Every combination of one value from each type.
fn product(tys: &[Ty]) -> Result<Vec<Vec<Value>>, String> {
    let mut out: Vec<Vec<Value>> = vec![vec![]];
    for t in tys {
        let vals = t.values()?;
        if out.len().saturating_mul(vals.len()) > MAX_ENUMERATION {
            return Err(format!("has more than {MAX_ENUMERATION} values"));
        }
        let mut next = Vec::with_capacity(out.len() * vals.len());
        for prefix in &out {
            for v in &vals {
                let mut p = prefix.clone();
                p.push(v.clone());
                next.push(p);
            }
        }
        out = next;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(i: i64) -> Value {
        Value::Int(i)
    }

    /// Copies 0 and 1 are named by the elements 10 and 11.
    fn named(_: u32, c: u32) -> Option<Value> {
        Some(Value::Int(i64::from(c) + 10))
    }

    #[test]
    fn copies_stand_for_their_elements() {
        let (a, b) = (Value::Actor(0, 0), Value::Actor(0, 1));
        let n = Value::Int;
        let fits = |v: &Value, x: &Value| stands_for(v, x, &named);
        assert!(fits(&a, &a) && fits(&a, &n(10)) && fits(&n(10), &n(10)));
        assert!(!fits(&a, &b) && !fits(&a, &n(11)) && !fits(&n(10), &a));

        let pair = |x: &Value, y: &Value| vec![x.clone(), y.clone()];
        for of in [Value::tuple, Value::list, Value::set] {
            assert!(fits(&of(pair(&a, &b)), &of(pair(&n(10), &b))));
            assert!(!fits(&of(pair(&a, &b)), &of(pair(&n(10), &n(12)))));
            assert!(!fits(&of(pair(&a, &n(10))), &of(vec![n(10)])));
        }
        // Two elements that stand for the same one, and one without a partner.
        let set = |x: &Value, y: &Value| Value::set(pair(x, y));
        assert!(!fits(&set(&a, &n(10)), &set(&n(10), &n(11))));
        assert!(!fits(&set(&a, &n(12)), &set(&a, &n(10))));
        let three = Value::set([a.clone(), n(10), b.clone()]);
        assert!(!fits(&three, &Value::set([n(10), n(11), b.clone()])));
        assert!(fits(&three, &Value::set([a.clone(), n(10), n(11)])));

        let record = |f: Sym, v: &Value| (f, v.clone());
        let of = |fs: Vec<(Sym, Value)>| Value::Record(Arc::new(fs));
        assert!(fits(&of(vec![record(1, &a)]), &of(vec![record(1, &n(10))])));
        assert!(!fits(
            &of(vec![record(1, &a)]),
            &of(vec![record(2, &n(10))])
        ));
        assert!(!fits(
            &of(vec![record(1, &a)]),
            &of(vec![record(1, &n(11))])
        ));
        let longer = of(vec![record(1, &n(10)), record(2, &n(0))]);
        assert!(!fits(&of(vec![record(1, &a)]), &longer));

        let map = |x: &Value, i, y: &Value, j| Value::map([(x.clone(), n(i)), (y.clone(), n(j))]);
        assert!(fits(&map(&a, 1, &b, 2), &map(&n(10), 1, &n(11), 2)));
        assert!(!fits(&map(&a, 1, &b, 2), &map(&n(10), 2, &n(11), 2)));
        assert!(!fits(&map(&a, 1, &b, 2), &map(&n(10), 1, &n(12), 2)));
        assert!(!fits(&map(&a, 1, &n(10), 1), &map(&n(10), 1, &n(11), 1)));
        assert!(!fits(&map(&a, 1, &n(12), 1), &map(&a, 1, &n(10), 1)));
        assert!(!fits(&map(&a, 1, &n(10), 1), &Value::map([(n(10), n(1))])));
    }

    #[test]
    fn a_member_of_a_set_goes_into_it_as_it_is() {
        let (copy, element) = (Value::Actor(0, 0), Value::Int(10));
        let both = Ty::OneOf(Arc::new(
            [copy.clone(), element.clone()].into_iter().collect(),
        ));
        assert_eq!(both.coerce(copy.clone(), &named, true), copy);
        let elements = Ty::OneOf(Arc::new([element.clone()].into_iter().collect()));
        assert_eq!(elements.coerce(copy, &named, true), element);
        assert_eq!(
            elements.coerce(Value::Actor(0, 1), &named, true),
            Value::Actor(0, 1)
        );
    }

    #[test]
    fn a_partial_map_is_no_set() {
        let some = |k, v| Ty::Map(Box::new(k), Box::new(v), Keys::Some);
        let ty = some(Ty::Bool, Ty::Bool);
        assert!(ty.check(&Value::set(vec![]), Reach::ALL).is_ok());
        assert!(ty.check(&Value::set(vec![int(1)]), Reach::ALL).is_err());

        // `{}` counts too: one value less than the most of them.
        let many = |n: usize| some(Ty::Range(0, 0), Ty::Range(1, n as i64)).values();
        assert_eq!(many(MAX_ENUMERATION - 1).unwrap().len(), MAX_ENUMERATION);
        assert!(many(MAX_ENUMERATION).is_err());
    }

    #[test]
    fn check_rejects_mismatched_shapes() {
        let b = Reach::default();
        let union = Ty::Union(Arc::new(vec![(0, vec![(1, Ty::Range(0, 1))]), (2, vec![])]));
        assert!(union
            .check(&Value::Variant(0, Arc::new(vec![int(1)])), b)
            .is_ok());
        assert!(union
            .check(&Value::Variant(0, Arc::new(vec![])), b)
            .is_err());
        assert!(union
            .check(&Value::Variant(9, Arc::new(vec![])), b)
            .is_err());
        assert!(union.check(&Value::Sym(2), b).is_ok());
        assert!(union.check(&Value::Sym(0), b).is_err());
        let record = Ty::Record(Arc::new(vec![(1, Ty::Bool)]));
        assert!(record
            .check(&Value::Record(Arc::new(vec![(1, Value::Bool(true))])), b)
            .is_ok());
        assert!(record
            .check(&Value::Record(Arc::new(vec![(2, Value::Bool(true))])), b)
            .is_err());
        assert!(record.check(&Value::Record(Arc::new(vec![])), b).is_err());
        // A map from no keys is `{}`, and no other set.
        let no_keys = Ty::OneOf(Arc::new([].into_iter().collect()));
        let map = |k: Ty| Ty::Map(Box::new(k), Box::new(Ty::Bool), Keys::All);
        assert!(map(no_keys.clone()).check(&Value::set([]), b).is_ok());
        assert!(map(no_keys).check(&Value::set([int(1)]), b).is_err());
        assert!(map(Ty::Range(0, 1)).check(&Value::set([]), b).is_err());
        let tuple = Ty::Tuple(vec![Ty::Bool, Ty::Bool]);
        assert!(tuple
            .check(&Value::tuple(vec![Value::Bool(true)]), b)
            .is_err());
        assert_eq!(Ty::Int.check(&int(9), b), Err(Misfit::Beyond(Beyond::Int)));
        assert_eq!(Ty::Int.check(&int(8), b), Ok(()));
    }

    #[test]
    fn cardinality_and_enumeration() {
        assert_eq!(Ty::Bool.cardinality(), Some(2));
        assert_eq!(Ty::Int.cardinality(), None);
        assert_eq!(Ty::Range(3, 1).cardinality(), Some(0));
        assert_eq!(
            Ty::Actor {
                actor: 0,
                copies: 3
            }
            .cardinality(),
            Some(3)
        );
        assert_eq!(Ty::Optional(Box::new(Ty::Bool)).cardinality(), Some(3));
        assert_eq!(Ty::Set(Box::new(Ty::Range(0, 2))).cardinality(), Some(8));
        assert_eq!(Ty::List(Box::new(Ty::Bool), 2).cardinality(), Some(7));
        assert!(Ty::Range(0, 1 << 30).values().is_err());
        assert!(Ty::Set(Box::new(Ty::Range(0, 30))).values().is_err());
        assert!(Ty::List(Box::new(Ty::Range(0, 99)), 4).values().is_err());
        let big = Ty::Union(Arc::new(vec![(
            0,
            vec![(1, Ty::Range(0, 2047)), (2, Ty::Range(0, 1023))],
        )]));
        assert!(big.values().is_err());
    }

    #[test]
    fn enumeration_limits_are_inclusive() {
        let big = 1i64 << 40;
        assert_eq!(Ty::Range(0, big).cardinality(), Some(big as u128 + 1));
        assert_eq!(
            Ty::Optional(Box::new(Ty::Range(0, big))).cardinality(),
            Some(big as u128 + 2)
        );
        assert_eq!(
            Ty::Set(Box::new(Ty::Range(1, 16)))
                .values()
                .map(|v| v.len()),
            Ok(1 << 16)
        );
        assert!(Ty::Set(Box::new(Ty::Range(1, 17))).values().is_err());
        let exactly = Ty::Union(Arc::new(vec![(
            0,
            vec![(1, Ty::Range(0, 1023)), (2, Ty::Range(0, 1023))],
        )]));
        assert_eq!(exactly.values().map(|v| v.len()), Ok(MAX_ENUMERATION));
        let over = Ty::Union(Arc::new(vec![
            (0, vec![(1, Ty::Range(0, 1023)), (2, Ty::Range(0, 1023))]),
            (3, vec![]),
        ]));
        assert!(over.values().is_err());
        let list = |max| Ty::List(Box::new(Ty::Bool), max);
        assert_eq!(list(19).values().map(|v| v.len()), Ok(MAX_ENUMERATION - 1));
        assert!(list(20).values().is_err());
        let pair = Ty::Tuple(vec![Ty::Range(0, 1023), Ty::Range(0, 1023)]);
        assert_eq!(pair.values().map(|v| v.len()), Ok(MAX_ENUMERATION));
        assert!(Ty::Tuple(vec![Ty::Range(0, 1024), Ty::Range(0, 1023)])
            .values()
            .is_err());
    }

    #[test]
    fn several_types_in_one() {
        let set = |t: &Ty| Ty::Set(Box::new(t.clone()));
        let optional = |t: &Ty| Ty::Optional(Box::new(t.clone()));
        let two = |a: Ty, b: Ty| Ty::either(vec![a, b]);
        let bool_int = two(Ty::Bool, Ty::Int);
        assert!(matches!(&bool_int, Ty::Either(e) if e.types == [Ty::Bool, Ty::Int]));
        // Only one is left.
        assert_eq!(two(Ty::Bool, Ty::Bool), Ty::Bool);
        // Those inside of one, and one `none` around all.
        assert_eq!(two(bool_int.clone(), Ty::Bool), bool_int);
        let all = two(optional(&bool_int), set(&Ty::Bool));
        let three = Ty::either(vec![Ty::Bool, Ty::Int, set(&Ty::Bool)]);
        assert_eq!(all, optional(&three));
        assert_eq!(two(optional(&Ty::Bool), Ty::Bool), optional(&Ty::Bool));
        // Ranges that touch are one.
        let range = Ty::Range;
        assert_eq!(two(range(0, 2), range(3, 5)), range(0, 5));
        assert_eq!(two(range(4, 9), range(0, 5)), range(0, 9));
        assert_eq!(two(range(0, 9), range(2, 3)), range(0, 9));
        let gap = two(range(0, 2), range(4, 5));
        assert_eq!(gap.count(), Ok(5));
        assert_eq!(two(gap.clone(), range(3, 3)), range(0, 5));
        // Those of `int` end where the check says, those of a range do not.
        let wide = two(Ty::Int, range(0, 100));
        assert_eq!(wide.check(&int(50), Reach::default()), Ok(()));
        let beyond = Err(Misfit::Beyond(Beyond::Int));
        assert_eq!(wide.check(&int(-50), Reach::default()), beyond);
        assert_eq!(bool_int.check(&int(-50), Reach::default()), beyond);
        let int_bool = two(Ty::Int, Ty::Bool);
        assert_eq!(int_bool.check(&int(-50), Reach::default()), beyond);
        let bad = wide.check(&Value::None, Reach::default());
        assert_eq!(bad, Err(Misfit::Outside));
        assert_eq!(bool_int.check(&int(1), Reach::ALL), Ok(()));
        assert_eq!(wide.values(), Err("is unbounded".into()));
    }

    /// `{}` is a value of sets, and of maps without keys.
    #[test]
    fn an_empty_map_is_the_empty_set() {
        let set = Ty::Set(Box::new(Ty::Bool));
        let map = |keys: Ty| Ty::Map(Box::new(keys), Box::new(Ty::Bool), Keys::All);
        let no_keys = map(Ty::Range(1, 0));
        let empty = Value::map([]);
        assert_eq!(empty, Value::empty_set());
        for (ty, fits) in [
            (set.clone(), true),
            (no_keys.clone(), true),
            (map(Ty::Bool), false),
            (Ty::either(vec![map(Ty::Bool), set.clone()]), true),
            (Ty::either(vec![map(Ty::Bool), Ty::Int]), false),
        ] {
            assert_eq!(ty.check(&empty, Reach::ALL).is_ok(), fits, "{ty:?}");
        }
        let full = Value::map([(int(0), int(0))]);
        assert_eq!(set.check(&full, Reach::ALL), Err(Misfit::Outside));
        let one_of = Ty::OneOf(Arc::new([Value::tuple(vec![empty])].into()));
        for (types, count) in [
            (vec![no_keys.clone(), set.clone()], 4),
            (vec![Ty::Tuple(vec![no_keys]), one_of.clone()], 1),
            (vec![one_of, Ty::Tuple(vec![set])], 4),
        ] {
            let ty = Ty::either(types);
            assert_eq!(ty.count(), Ok(count), "{ty:?}");
            assert_eq!(ty.values().unwrap().len(), count, "{ty:?}");
        }
    }

    #[test]
    fn types_of_other_parts_differ() {
        let two = |a, b| Ty::either(vec![a, b]);
        assert_eq!(two(Ty::Bool, Ty::Int), two(Ty::Bool, Ty::Int));
        assert_ne!(two(Ty::Bool, Ty::Int), two(Ty::Bool, Ty::Range(0, 1)));
    }

    #[test]
    fn types_without_a_common_value() {
        let range = Ty::Range;
        let optional = |t| Ty::Optional(Box::new(t));
        let record = |fs: &[(Sym, Ty)]| Ty::Record(Arc::new(fs.to_vec()));
        let union =
            |names: &[Sym]| Ty::Union(Arc::new(names.iter().map(|n| (*n, vec![])).collect()));
        let only = |v| Ty::OneOf(Arc::new([v].into()));
        let tuple = Ty::Tuple;
        for (a, b, apart) in [
            (Ty::Bool, Ty::Int, true),
            (Ty::Int, range(0, 1), false),
            (only(int(3)), range(0, 2), true),
            (only(int(2)), range(0, 2), false),
            (record(&[(1, Ty::Bool)]), record(&[(1, Ty::Int)]), true),
            (record(&[(1, Ty::Bool)]), record(&[(2, Ty::Bool)]), true),
            (
                record(&[(1, Ty::Bool)]),
                record(&[(1, Ty::Bool), (2, Ty::Bool)]),
                true,
            ),
            (
                record(&[(1, Ty::Bool), (2, Ty::Int)]),
                record(&[(1, Ty::Bool), (2, Ty::Int)]),
                false,
            ),
            (tuple(vec![Ty::Bool]), tuple(vec![Ty::Bool, Ty::Bool]), true),
            (
                tuple(vec![Ty::Bool, Ty::Int]),
                tuple(vec![Ty::Bool, Ty::Bool]),
                true,
            ),
            (tuple(vec![Ty::Bool]), tuple(vec![Ty::Bool]), false),
            (union(&[1, 2]), union(&[3]), true),
            (union(&[1, 2]), union(&[2, 3]), false),
            (optional(Ty::Bool), Ty::Int, true),
            (optional(Ty::Bool), Ty::Bool, false),
            (optional(Ty::Bool), optional(Ty::Int), false),
            (
                optional(Ty::Bool),
                Ty::either(vec![Ty::Int, only(Value::None)]),
                false,
            ),
            (Ty::either(vec![Ty::Int, Ty::Bool]), union(&[1]), true),
            (Ty::either(vec![Ty::Int, Ty::Bool]), Ty::Bool, false),
        ] {
            assert_eq!((a.apart(&b), b.apart(&a)), (apart, apart), "{a:?} {b:?}");
        }
    }

    #[test]
    fn a_value_in_several_types_counts_once() {
        let one_of = |all: &[i64]| Ty::OneOf(Arc::new(all.iter().map(|n| int(*n)).collect()));
        let list = |max| Ty::List(Box::new(Ty::Range(0, 1)), max);
        let bool_or = |t| Ty::either(vec![Ty::Bool, t]);
        let set = |t| Ty::Set(Box::new(t));
        let no_keys = Ty::Map(Box::new(Ty::Range(1, 0)), Box::new(Ty::Bool), Keys::All);
        let one_or_none = Ty::OneOf(Arc::new([int(1), Value::None].into()));
        let maybe_bool = Ty::Optional(Box::new(Ty::Bool));
        let pair = |t| Ty::Tuple(vec![t, Ty::Range(0, 0)]);
        for (types, count) in [
            (vec![one_of(&[1, 5]), Ty::Range(0, 2)], 4),
            (vec![one_of(&[1, 5]), one_of(&[5, 6]), Ty::Bool], 5),
            (vec![list(1), list(2)], 7),
            (vec![list(1), Ty::Range(0, 1), Ty::Bool], 7),
            // `{}` is one value.
            (vec![set(Ty::Bool), set(Ty::Range(0, 1))], 7),
            (vec![set(Ty::Bool), no_keys.clone()], 4),
            (vec![no_keys, Ty::Bool], 3),
            (vec![bool_or(Ty::Range(0, 1)), Ty::Range(7, 8)], 6),
            (
                vec![pair(Ty::Optional(Box::new(one_or_none.clone()))), Ty::Bool],
                4,
            ),
            (
                vec![pair(maybe_bool.clone()), pair(bool_or(one_or_none))],
                4,
            ),
        ] {
            let ty = Ty::either(types);
            let values = ty.values().unwrap();
            assert_eq!((values.len(), ty.count()), (count, Ok(count)), "{ty:?}");
            assert!(values.is_sorted_by(|a, b| a < b), "{ty:?}");
            for v in values {
                assert_eq!(ty.check(&v, Reach::default()), Ok(()), "{ty:?}: {v:?}");
                assert_eq!(ty.coerce(v.clone(), &|_, _| None, true), v, "{ty:?}");
            }
        }
        let half = MAX_ENUMERATION as i64 / 2;
        let exact = |more| Ty::either(vec![Ty::Range(1, half), Ty::Range(-half - more, -1)]);
        assert_eq!(exact(0).count(), Ok(MAX_ENUMERATION));
        assert_eq!(exact(0).values().map(|v| v.len()), Ok(MAX_ENUMERATION));
        let over = Err(format!("has more than {MAX_ENUMERATION} values"));
        assert_eq!(exact(1).count(), over);
        assert!(exact(1).values().is_err());
        assert_eq!(bool_or(set(Ty::Range(1, 3))).largest(), Ok(4));
    }

    #[test]
    fn a_value_takes_the_form_of_the_type_that_it_fits() {
        let copies = |actor| Ty::Actor { actor, copies: 2 };
        let (copy, other) = (Value::Actor(0, 0), Value::Actor(1, 0));
        let set = |t: Ty| Ty::Set(Box::new(t));
        // Its own type first, then its element.
        let ty = Ty::either(vec![Ty::Range(9, 11), copies(0)]);
        assert_eq!(ty.coerce(copy.clone(), &named, true), copy);
        assert_eq!(ty.coerce(other.clone(), &named, true), int(10));
        let ty = Ty::either(vec![Ty::Bool, set(Ty::Range(9, 11))]);
        let one = |v: &Value| Value::set([v.clone()]);
        assert_eq!(ty.coerce(one(&copy), &named, true), one(&int(10)));
        // One that fits nowhere stays as it is, for the message.
        assert_eq!(ty.coerce(copy.clone(), &named, true), copy);
        // An empty map only if no type has the empty set.
        let map = Ty::Map(Box::new(Ty::Range(1, 0)), Box::new(Ty::Bool), Keys::All);
        let no_map = Value::map([]);
        let ty = Ty::either(vec![map.clone(), set(Ty::Bool)]);
        assert_eq!(ty.coerce(no_map.clone(), &named, true), Value::empty_set());
        let ty = Ty::either(vec![map, Ty::Bool]);
        for v in [no_map.clone(), Value::empty_set()] {
            assert_eq!(ty.coerce(v, &named, true), no_map);
        }
        // A record or variant that has its form is not built again.
        let rows = Ty::Record(Arc::new(vec![(1, Ty::Bool), (2, copies(0))]));
        let messages = Ty::Union(Arc::new(vec![(3, vec![(1, copies(0))])]));
        let kept = Arc::new(vec![(1, Value::Bool(true)), (2, Value::None)]);
        let Value::Record(same) = rows.coerce(Value::Record(kept.clone()), &named, true) else {
            panic!("a record stays one")
        };
        assert!(Arc::ptr_eq(&same, &kept));
        let sent = Arc::new(vec![Value::None]);
        let Value::Variant(_, same) =
            messages.coerce(Value::Variant(3, sent.clone()), &named, true)
        else {
            panic!("a variant stays one")
        };
        assert!(Arc::ptr_eq(&same, &sent));
        // Without a type of several, one is taken as it is, and so is one with
        // other fields.
        let bools = Ty::Record(Arc::new(vec![(1, Ty::Bool)]));
        let to_bools = Ty::Union(Arc::new(vec![(3, vec![(1, Ty::Bool)])]));
        let row = Value::Record(Arc::new(vec![(1, copy.clone())]));
        let message = Value::Variant(3, Arc::new(vec![copy.clone()]));
        assert_eq!(bools.coerce(row.clone(), &named, false), row);
        assert_eq!(to_bools.coerce(message.clone(), &named, false), message);
        assert_ne!(bools.coerce(row.clone(), &named, true), row);
        assert_eq!(rows.coerce(row.clone(), &named, true), row);
        // In the fields of records and variants too.
        let field = Ty::Range(10, 11);
        let record = Ty::Record(Arc::new(vec![(3, field.clone())]));
        let of = |v: &Value| Value::Record(Arc::new(vec![(3, v.clone())]));
        assert_eq!(record.coerce(of(&copy), &named, true), of(&int(10)));
        let union = Ty::Union(Arc::new(vec![(4, vec![(3, field)])]));
        let of = |name, v: &[&Value]| {
            Value::Variant(name, Arc::new(v.iter().map(|v| (*v).clone()).collect()))
        };
        assert_eq!(
            union.coerce(of(4, &[&copy]), &named, true),
            of(4, &[&int(10)])
        );
        for wrong in [of(5, &[&copy]), of(4, &[&copy, &copy])] {
            assert_eq!(union.coerce(wrong.clone(), &named, true), wrong);
        }
    }

    #[test]
    fn coerce_replaces_keyed_copies() {
        let key = |a: u32, c: u32| (a == 1).then(|| Value::Sym(10 + c));
        let copy = Value::Actor(1, 0);
        let plain = Value::Actor(0, 0);
        assert_eq!(Ty::Bool.coerce(copy.clone(), &key, true), Value::Sym(10));
        assert_eq!(Ty::Bool.coerce(plain.clone(), &key, true), plain);
        let map = Ty::Map(Box::new(Ty::Bool), Box::new(Ty::Bool), Keys::All);
        assert_eq!(map.coerce(Value::empty_set(), &key, true), Value::map([]));
        assert_eq!(
            map.coerce(Value::map([(copy.clone(), copy.clone())]), &key, true),
            Value::map([(Value::Sym(10), Value::Sym(10))])
        );
        let list = Ty::List(Box::new(Ty::Bool), 2);
        assert_eq!(
            list.coerce(Value::list(vec![copy.clone()]), &key, true),
            Value::list(vec![Value::Sym(10)])
        );
        let set = Ty::Set(Box::new(Ty::Bool));
        assert_eq!(
            set.coerce(Value::set([copy.clone()]), &key, true),
            Value::set([Value::Sym(10)])
        );
        let actor = Ty::Actor {
            actor: 1,
            copies: 2,
        };
        assert_eq!(actor.coerce(copy.clone(), &key, true), copy);
        let tuple = Ty::Tuple(vec![Ty::Bool]);
        assert_eq!(
            tuple.coerce(Value::tuple(vec![copy.clone()]), &key, true),
            Value::tuple(vec![Value::Sym(10)])
        );
        // Only what has another form changes, wherever it stands.
        let row = |at: usize, x: Value| {
            let mut items = vec![int(1), int(2), int(3)];
            items[at] = x;
            Value::list(items)
        };
        for at in 0..3 {
            let want = row(at, Value::Sym(10));
            assert_eq!(list.coerce(row(at, copy.clone()), &key, true), want);
        }
        for (k, v) in [(copy.clone(), int(1)), (int(1), copy.clone())] {
            let changed = |x: &Value| match x {
                Value::Actor(..) => Value::Sym(10),
                x => x.clone(),
            };
            let want = Value::map([(changed(&k), changed(&v))]);
            assert_eq!(map.coerce(Value::map([(k, v)]), &key, true), want);
        }
        assert!(needs_coercion(&Value::list(vec![copy.clone()]), true));
        assert!(needs_coercion(
            &Value::map([(copy.clone(), Value::Int(1))]),
            true
        ));
        assert!(needs_coercion(
            &Value::map([(Value::Int(1), copy.clone())]),
            true
        ));
        assert!(!needs_coercion(
            &Value::map([(Value::Int(1), Value::Int(1))]),
            true
        ));
        assert!(!needs_coercion(&Value::empty_set(), true));
        // The parts of records and messages matter only next to `A or B`.
        for part in [copy.clone(), int(1)] {
            let is_copy = part == copy;
            let record = Value::Record(Arc::new(vec![(3, int(1)), (4, part.clone())]));
            let message = Value::Variant(5, Arc::new(vec![int(1), part]));
            for v in [record, message] {
                assert_eq!(needs_coercion(&v, true), is_copy, "{v:?}");
                assert!(!needs_coercion(&v, false), "{v:?}");
            }
        }
        assert!(!needs_coercion(&Value::set([Value::Bool(true)]), true));
    }

    #[test]
    fn maps_are_total_and_copies_belong_to_their_actor() {
        let b = Reach::default();
        let map = Ty::Map(Box::new(Ty::Range(0, 1)), Box::new(Ty::Bool), Keys::All);
        let t = Value::Bool(true);
        assert!(map.check(&Value::map([(int(0), t.clone())]), b).is_err());
        assert!(map
            .check(&Value::map([(int(0), t.clone()), (int(1), t.clone())]), b)
            .is_ok());
        let node = Ty::Actor {
            actor: 0,
            copies: 2,
        };
        assert!(node.check(&Value::Actor(0, 1), b).is_ok());
        assert!(node.check(&Value::Actor(0, 2), b).is_err());
        assert!(node.check(&Value::Actor(1, 0), b).is_err());
    }

    #[test]
    fn cardinalities() {
        assert_eq!(Ty::Bool.cardinality(), Some(2));
        assert_eq!(Ty::Int.cardinality(), None);
        assert_eq!(Ty::Range(1, 1).cardinality(), Some(1));
        assert_eq!(Ty::Range(2, 1).cardinality(), Some(0));
        assert_eq!(Ty::Range(0, 1 << 40).cardinality(), Some((1 << 40) + 1));
        let node = Ty::Actor {
            actor: 0,
            copies: 3,
        };
        assert_eq!(node.cardinality(), Some(3));
        assert_eq!(Ty::Set(Box::new(Ty::Range(0, 2))).cardinality(), Some(8));
        assert_eq!(Ty::Optional(Box::new(Ty::Bool)).cardinality(), Some(3));
    }

    #[test]
    fn subsets_are_listed_once_each() {
        let sets = Ty::Set(Box::new(Ty::Range(0, 1))).values().unwrap();
        let want = [
            Value::empty_set(),
            Value::set([int(0)]),
            Value::set([int(0), int(1)]),
            Value::set([int(1)]),
        ];
        let mut want = want.to_vec();
        want.sort();
        assert_eq!(sets, want);
    }

    #[test]
    fn list_enumeration_stops_exactly_at_the_limit() {
        // One empty list plus one list per element: exactly the limit.
        let n = MAX_ENUMERATION as i64 - 1;
        let at_limit = Ty::List(Box::new(Ty::Range(1, n)), 1);
        assert_eq!(at_limit.values().map(|v| v.len()), Ok(MAX_ENUMERATION));
        let over = Ty::List(Box::new(Ty::Range(0, n)), 1);
        assert!(over.values().is_err());
    }

    #[test]
    fn counting_agrees_with_listing() {
        let boxed = |ty: &Ty| Box::new(ty.clone());
        let limit = MAX_ENUMERATION as i64;
        let small = [
            Ty::Bool,
            Ty::Int,
            Ty::Range(0, -1),
            Ty::Range(-3, 5),
            Ty::Range(1, 16),
            Ty::Range(0, 16),
            Ty::Range(0, limit),
            Ty::Range(i64::MIN, i64::MAX),
            Ty::OneOf(match Value::set([int(1), Value::None]) {
                Value::Set(values) => values,
                _ => unreachable!(),
            }),
            Ty::Actor {
                actor: 0,
                copies: 3,
            },
        ];
        let mut all = small.to_vec();
        all.push(Ty::Range(1, limit));
        all.extend([(4, 4), (4, 3), (4, 1)].map(|(lo, hi)| Ty::Range(lo, hi)));
        for a in &small {
            all.push(Ty::Set(boxed(a)));
            all.push(Ty::Optional(boxed(a)));
            all.extend((0..=5).map(|max| Ty::List(boxed(a), max)));
            for b in &small {
                all.push(Ty::Tuple(vec![a.clone(), b.clone()]));
                all.push(Ty::Map(boxed(a), boxed(b), Keys::All));
                all.push(Ty::Map(boxed(a), boxed(b), Keys::Some));
                all.push(Ty::Record(Arc::new(vec![(0, a.clone()), (1, b.clone())])));
                let one = (0, vec![(0, a.clone())]);
                let two = (2, vec![(0, b.clone()), (1, b.clone())]);
                all.push(Ty::Union(Arc::new(vec![one, (1, vec![]), two])));
            }
        }
        let nested = [&all[12], &all[20], all.last().unwrap()].map(|t| Ty::Set(boxed(t)));
        all.extend(nested);
        // Large ones would take long.
        let few = |t: &&Ty| t.count().is_ok_and(|n| n < 50);
        let few: Vec<Ty> = all.iter().filter(few).cloned().collect();
        for (i, a) in few.iter().enumerate() {
            let others = few[..i].iter().chain([&Ty::Int]);
            all.extend(others.map(|b| Ty::either(vec![a.clone(), b.clone()])));
        }
        // As many as there may be, and one more.
        all.extend([2, 1].map(|less| Ty::either(vec![Ty::Range(1, limit - less), Ty::Bool])));
        for ty in &all {
            let listed = ty.values().map(|values| values.len());
            assert_eq!(ty.count(), listed, "{ty:?}");
        }
        // A number of keys or places that would take long to go through.
        let empty = Ty::Range(0, -1);
        assert_eq!(Ty::List(boxed(&empty), usize::MAX).count(), Ok(1));
        let one = Ty::Map(boxed(&Ty::Range(1, 20)), boxed(&Ty::Bool), Keys::All);
        assert_eq!(one.count(), Ok(MAX_ENUMERATION));
    }

    #[test]
    fn shown_as_it_is_written() {
        for ty in [
            "list of int",
            "list of int max 2",
            "list of list of int",
            "list of list of int max 2",
            "list of (list of int) max 2",
            "list of list of int max 3 max 2",
            "list of (set of list of int) max 2",
            "list of (map 1..2 to list of int) max 2",
            "list of set of list of int max 2",
            "list of int or none",
            "(list of int) or none",
            "(list of int max 2) or none",
            "list of (list of int) or none max 2",
            "(set of int) or none",
            "set of int or none",
            "(map 1..2 to int) or none",
            "map 1..2 to int or none",
            "int or bool",
            "1..2 or bool or none",
            "(set of int) or bool",
            "set of int or bool",
            "bool or (set of 1..2 or none)",
            "(1..2, bool or int) or (list of int max 2)",
            "(list of int) or (map 1..2 to int) or none",
            "map 1..2 or bool to int or bool",
            "partial map int to 0..1",
            "(partial map 1..2 to set of int) or (partial map bool to int) or none",
            "list of (partial map 1..2 to list of int) max 2",
            "list of int or bool max 2",
        ] {
            let src = format!("const E = {{}}\nvar x: {ty} = any of E\n");
            let m = crate::compile::compile(&src, &qedo_core::parse(&src).model)
                .unwrap()
                .remove(0);
            assert_eq!(m.slots[0].ty.show(&m), ty);
        }
        let src = "type One = Hi(n: 0..1)\ntype Two = Ho(n: 0..1) | Bye(n: 0..1)\n\
                   var x: One or bool = true\nvar y: Two or bool = true\n";
        let m = &crate::compile::compile(src, &qedo_core::parse(src).model).unwrap()[0];
        assert_eq!(m.slots[0].ty.show(m), "Hi(n: 0..1) or bool");
        assert_eq!(
            m.slots[1].ty.show(m),
            "(Ho(n: 0..1) | Bye(n: 0..1)) or bool"
        );
    }

    #[test]
    fn lists_of_any_length() {
        let boxed = |ty: &Ty| Box::new(ty.clone());
        let any = |ty: &Ty| Ty::List(boxed(ty), ANY_LENGTH);
        let items = |n: usize, i| Value::list(vec![int(i); n]);
        let few = Reach {
            int: (0, 5),
            list: 2,
        };
        let int_list = any(&Ty::Int);
        let too_long = Err(Misfit::Beyond(Beyond::List));
        assert_eq!(int_list.check(&items(2, 5), few), Ok(()));
        assert_eq!(int_list.check(&items(3, 5), few), too_long);
        assert_eq!(int_list.check(&items(3, 5), Reach::ALL), Ok(()));
        assert_eq!(int_list.check(&items(1000, 5), Reach::default()), Ok(()));
        assert_eq!(int_list.check(&items(1001, 5), Reach::default()), too_long);
        assert_eq!(
            int_list.check(&items(2, 6), few),
            Err(Misfit::Beyond(Beyond::Int))
        );
        // Only one without a `max` ends there.
        let short = Ty::List(boxed(&Ty::Int), 3);
        assert_eq!(short.check(&items(3, 5), few), Ok(()));
        assert_eq!(short.check(&items(4, 9), few), Err(Misfit::Outside));
        // What is outside of a type counts first, in every kind of value.
        let (far, outside) = (int(9), Value::None);
        let both = || vec![far.clone(), outside.clone()];
        let two = Ty::Tuple(vec![Ty::Int, Ty::Int]);
        for (ty, value) in [
            (two, Value::tuple(both())),
            (any(&Ty::Int), Value::list(both())),
            (Ty::Set(boxed(&Ty::Int)), Value::set(both())),
        ] {
            assert_eq!(ty.check(&value, few), Err(Misfit::Outside), "{ty:?}");
        }
        for ty in [any(&Ty::Bool), any(&Ty::Range(1, 1)), any(&any(&Ty::Bool))] {
            assert_eq!(ty.count(), Err(NO_END.into()), "{ty:?}");
            assert_eq!(ty.values(), Err(NO_END.into()), "{ty:?}");
            assert_eq!(ty.cardinality(), None, "{ty:?}");
        }
        let nothing = any(&Ty::Range(0, -1));
        assert_eq!(nothing.values(), Ok(vec![Value::list(vec![])]));
        assert_eq!(nothing.count(), Ok(1));
        let all = Ty::Range(i64::MIN, i64::MAX);
        assert_eq!(all.cardinality(), Some(1 << 64));
    }

    #[test]
    fn coercion_leaves_other_shapes_alone() {
        let key = |_: u32, _: u32| None;
        let map = Ty::Map(Box::new(Ty::Bool), Box::new(Ty::Bool), Keys::All);
        let full = Value::set([int(1)]);
        assert_eq!(map.coerce(full.clone(), &key, true), full);
        // A value that needs coercion under a key that does not.
        let nested = Ty::Map(Box::new(Ty::Bool), Box::new(map.clone()), Keys::All);
        assert_eq!(
            nested.coerce(
                Value::map([(Value::Bool(true), Value::empty_set())]),
                &key,
                true
            ),
            Value::map([(Value::Bool(true), Value::map([]))])
        );
        let pair = Value::tuple(vec![Value::empty_set(), int(1)]);
        let single = Ty::Tuple(vec![map]);
        assert_eq!(single.coerce(pair.clone(), &key, true), pair);
        assert!(!needs_coercion(&Value::tuple(vec![int(1)]), true));
    }
}
