//! What an expression may be worth, worked out while it is written.
//!
//! Qedo has no static types for expressions, but TLA+ has a different
//! operator for each kind of collection, so the export needs to know which
//! one it is looking at. The types here are the declared ones ([`Ty`]) with
//! two additions: `OneOf({})` stands for "no value seen yet", and numbers
//! keep their range, which saves checks that can never fail.

use crate::ir::Model;
use crate::sorted::SortedSet as BTreeSet;
use crate::ty::{Keys, Reach, Ty, ANY_LENGTH};
use crate::value::{Sym, Value};
use std::sync::Arc;

pub(super) fn one_of(values: impl IntoIterator<Item = Value>) -> Ty {
    Ty::OneOf(Arc::new(values.into_iter().collect::<BTreeSet<_>>()))
}

/// The type with no values: that of the elements of `{}`.
pub(super) fn nothing() -> Ty {
    one_of([])
}

pub(super) fn is_nothing(t: &Ty) -> bool {
    matches!(t, Ty::OneOf(s) if s.is_empty())
}

/// Whether every value of `ty`, except `none`, is a tuple of `n` values.
pub(super) fn is_tuple(m: &Model, ty: &Ty, n: usize) -> bool {
    matches!(plain(m, ty).as_ref().map(present), Some(Ty::Tuple(ts)) if ts.len() == n)
}

/// Whether `n` different keys of type `ty` are all that there are.
pub(super) fn keys_for(ty: &Ty, n: usize) -> Keys {
    match ty.cardinality() == Some(n as u128) {
        true => Keys::All,
        false => Keys::Some,
    }
}

/// The type `map` for `{}`: a map without keys.
pub(super) fn no_keys(map: &Ty) -> Ty {
    match map {
        Ty::Map(k, v, _) => Ty::Map(k.clone(), v.clone(), keys_for(k, 0)),
        t => t.clone(),
    }
}

/// The type of all `values` together.
fn of_values<'a>(m: &Model, mut values: impl Iterator<Item = &'a Value>) -> Option<Ty> {
    values.try_fold(nothing(), |t, v| {
        let one = of_value(m, v)?;
        kept(m, &with_maps(m, &t, &one), &with_maps(m, &one, &t))
    })
}

/// `t`, with a map in each place where it has only `{}` and `other` a map:
/// `{}` is also the empty map.
pub(super) fn with_maps(m: &Model, t: &Ty, other: &Ty) -> Ty {
    let go = |a: &Ty, b: &Ty| with_maps(m, a, b);
    let bx = |a: &Ty, b: &Ty| Box::new(with_maps(m, a, b));
    let fields = |a: &[(u32, Ty)], b: &[(u32, Ty)]| -> Vec<_> {
        let other = |n: u32| b.iter().find(|f| f.0 == n);
        a.iter()
            .map(|(n, t)| (*n, other(*n).map_or_else(|| t.clone(), |f| go(t, &f.1))))
            .collect()
    };
    let Some(other) = plain(m, other) else {
        return t.clone();
    };
    if let Ty::OneOf(_) = t {
        return match plain(m, t) {
            Some(parts) if parts != *t => match with_maps(m, &parts, &other) {
                same if same == parts => t.clone(),
                new => new,
            },
            _ => t.clone(),
        };
    }
    match (t, present(&other)) {
        (Ty::Optional(t), o) => Ty::Optional(bx(t, o)),
        (Ty::Either(e), o) => Ty::either(e.types.iter().map(|t| go(t, o))),
        (t, Ty::Either(e)) => e.types.iter().fold(t.clone(), |t, o| go(&t, o)),
        (Ty::Set(t), o @ Ty::Map(..)) if is_nothing(t) => no_keys(o),
        (Ty::Set(a), Ty::Set(b)) => Ty::Set(bx(a, b)),
        (Ty::List(a, n), Ty::List(b, _)) => Ty::List(bx(a, b), *n),
        (Ty::Map(k, v, some), Ty::Map(l, w, _)) => {
            let keys = bx(k, l);
            // `{}` was the only key of its type, and may be one of many now.
            let some = if keys == *k { *some } else { Keys::Some };
            Ty::Map(keys, bx(v, w), some)
        }
        (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
            Ty::Tuple(a.iter().zip(b).map(|(a, b)| go(a, b)).collect())
        }
        (Ty::Record(a), Ty::Record(b)) => Ty::Record(Arc::new(fields(a, b))),
        (Ty::Union(a), Ty::Union(b)) => {
            let same = |n: u32| b.iter().find(|v| v.0 == n);
            let all = a.iter().map(|(n, fs)| match same(*n) {
                Some((_, gs)) => (*n, fields(fs, gs)),
                None => (*n, fs.clone()),
            });
            Ty::Union(Arc::new(all.collect()))
        }
        _ => t.clone(),
    }
}

/// The type of one value.
pub(super) fn of_value(m: &Model, v: &Value) -> Option<Ty> {
    Some(match v {
        Value::Bool(_) | Value::Int(_) => one_of([v.clone()]),
        Value::None => Ty::Optional(Box::new(nothing())),
        Value::Sym(s) if m.constants.contains(s) => Ty::Union(Arc::new(vec![(*s, vec![])])),
        Value::Sym(_) => one_of([v.clone()]),
        Value::Variant(s, vals) => {
            let names = m.variant_fields.get(s)?;
            let fields = names.iter().zip(vals.iter());
            let fields = fields.map(|(n, v)| Some((*n, of_value(m, v)?)));
            Ty::Union(Arc::new(vec![(*s, fields.collect::<Option<_>>()?)]))
        }
        Value::Actor(a, _) => Ty::Actor {
            actor: *a,
            copies: m.actors[*a as usize].copies,
        },
        Value::Tuple(vs) => Ty::Tuple(vs.iter().map(|v| of_value(m, v)).collect::<Option<_>>()?),
        Value::Record(fs) => {
            let fields = fs.iter().map(|(n, v)| Some((*n, of_value(m, v)?)));
            Ty::Record(Arc::new(fields.collect::<Option<_>>()?))
        }
        Value::Set(vs) => Ty::Set(Box::new(of_values(m, vs.iter())?)),
        Value::List(vs) => Ty::List(Box::new(of_values(m, vs.iter())?), vs.len()),
        Value::Map(kvs) => {
            let keys = of_values(m, kvs.keys())?;
            let some = keys_for(&keys, kvs.len());
            Ty::Map(Box::new(keys), Box::new(of_values(m, kvs.values())?), some)
        }
    })
}

/// `t` with every set of values that are not plain numbers, names or
/// booleans replaced by the type of its values.
pub(super) fn plain(m: &Model, t: &Ty) -> Option<Ty> {
    let s = match t {
        Ty::OneOf(s) => s,
        Ty::Optional(t) => return Some(Ty::Optional(Box::new(plain(m, t)?))),
        Ty::Either(e) => {
            let mut all = e.types.iter();
            return all.try_fold(nothing(), |t, part| kept(m, &t, &plain(m, part)?));
        }
        t => return Some(t.clone()),
    };
    let simple = |v: &Value| match v {
        Value::Bool(_) | Value::Int(_) => true,
        Value::Sym(s) => !m.constants.contains(s),
        _ => false,
    };
    let mut kinds = s.iter().map(std::mem::discriminant);
    let first = kinds.next();
    if s.iter().all(simple) && kinds.all(|k| Some(k) == first) {
        return Some(t.clone());
    }
    of_values(m, s.iter())
}

/// The type of a value that is one of `a` or one of `b`, if those are not
/// written the same.
fn kept(m: &Model, a: &Ty, b: &Ty) -> Option<Ty> {
    (!confuses(m, a, b, false)).then(|| joined(m, a, b))?
}

/// Whether `t` has a place for values of kinds that TLC cannot compare, or
/// that are written the same.
pub(super) fn mixes(m: &Model, t: &Ty) -> bool {
    match t {
        Ty::OneOf(_) => plain(m, t).is_none(),
        Ty::Either(e) => plain(m, t).is_none() || e.types.iter().any(|t| mixes(m, t)),
        Ty::Optional(t) | Ty::Set(t) | Ty::List(t, _) => mixes(m, t),
        Ty::Map(k, t, _) => mixes(m, k) || mixes(m, t),
        Ty::Tuple(ts) => ts.iter().any(|t| mixes(m, t)),
        Ty::Record(fs) => fs.iter().any(|f| mixes(m, &f.1)),
        Ty::Union(vs) => vs.iter().flat_map(|v| &v.1).any(|f| mixes(m, &f.1)),
        _ => false,
    }
}

/// Whether `t` has a place for names next to other values.
pub(super) fn has_names_apart(m: &Model, t: &Ty) -> bool {
    let whole = plain(m, t).unwrap_or_else(|| t.clone());
    let here = match present(&whole) {
        Ty::Either(e) => e.types.iter().any(|t| is_names(m, t)),
        _ => false,
    };
    here || match present(&whole) {
        Ty::Set(t) | Ty::List(t, _) => has_names_apart(m, t),
        Ty::Map(k, t, _) => has_names_apart(m, k) || has_names_apart(m, t),
        Ty::Tuple(ts) => ts.iter().any(|t| has_names_apart(m, t)),
        Ty::Either(e) => e.types.iter().any(|t| has_names_apart(m, t)),
        Ty::Record(fs) => fs.iter().any(|f| has_names_apart(m, &f.1)),
        Ty::Union(vs) => vs
            .iter()
            .flat_map(|v| &v.1)
            .any(|f| has_names_apart(m, &f.1)),
        _ => false,
    }
}

/// How many types `t` is made of.
pub(super) fn parts(t: &Ty) -> usize {
    let all = |ts: &mut dyn Iterator<Item = &Ty>| ts.map(parts).sum::<usize>();
    1 + match t {
        Ty::Optional(t) | Ty::Set(t) | Ty::List(t, _) => parts(t),
        Ty::Map(k, t, _) => parts(k) + parts(t),
        Ty::Tuple(ts) => all(&mut ts.iter()),
        Ty::Either(e) => all(&mut e.types.iter()),
        Ty::Record(fs) => all(&mut fs.iter().map(|f| &f.1)),
        Ty::Union(vs) => all(&mut vs.iter().flat_map(|v| &v.1).map(|f| &f.1)),
        _ => 0,
    }
}

/// The smallest and largest number of a type of numbers (`None` for `int`).
pub(super) fn numbers(t: &Ty) -> Option<Option<(i64, i64)>> {
    match t {
        Ty::Int => Some(None),
        Ty::Range(lo, hi) => Some(Some((*lo, *hi))),
        Ty::OneOf(s) => match (s.first(), s.last()) {
            (Some(Value::Int(lo)), Some(Value::Int(hi))) => Some(Some((*lo, *hi))),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn range(r: Option<(i64, i64)>) -> Ty {
    r.map_or(Ty::Int, |(lo, hi)| Ty::Range(lo, hi))
}

/// The type `actor A in S` gives its copies: that of the elements of `S`.
fn keys(m: &Model, actor: u32) -> Option<Ty> {
    let keys = m.actors[actor as usize].keys.as_ref()?;
    plain(m, &one_of(keys.iter().cloned()))
}

/// The type of a value of type `from` once it is in a place of type `to`: a
/// copy of `actor A in S` turns into its element of `S` there, except in a
/// place for copies (see [`Ty::coerce`]).
pub(super) fn placed(m: &Model, from: &Ty, to: &Ty) -> Ty {
    let bx = |a, b| Box::new(placed(m, a, b));
    match (from, to) {
        (_, Ty::Actor { .. }) => from.clone(),
        (Ty::Optional(t), to) => Ty::Optional(bx(t, present(to))),
        (from, Ty::Optional(to)) => placed(m, from, to),
        (Ty::Either(e), to) => Ty::either(e.types.iter().map(|t| placed(m, t, to))),
        // The first part that takes it, unless it may stay as it is.
        (from, Ty::Either(e)) => {
            let stays = |t: &&Ty| matches!((from, t), (Ty::Actor { actor: a, .. }, Ty::Actor { actor: b, .. }) if a == b);
            let part = e.types.iter().find(stays);
            let part = part.or_else(|| e.types.iter().find(|t| goes(m, from, t)));
            part.map_or_else(|| from.clone(), |t| placed(m, from, t))
        }
        (Ty::Actor { actor, .. }, _) => keys(m, *actor).unwrap_or_else(|| from.clone()),
        (Ty::Set(a), Ty::Set(b)) => Ty::Set(bx(a, b)),
        (Ty::List(a, n), Ty::List(b, _)) => Ty::List(bx(a, b), *n),
        (Ty::Map(k, v, some), Ty::Map(l, w, _)) => Ty::Map(bx(k, l), bx(v, w), *some),
        (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
            Ty::Tuple(a.iter().zip(b).map(|(a, b)| placed(m, a, b)).collect())
        }
        _ => from.clone(),
    }
}

/// The parts of `t`, which is one of several types or just one.
fn each(t: &Ty) -> &[Ty] {
    match t {
        Ty::Either(e) => &e.types,
        t => std::slice::from_ref(t),
    }
}

/// Whether the values of `t` are written as names.
fn is_names(m: &Model, t: &Ty) -> bool {
    match t {
        Ty::OneOf(s) => matches!(s.first(), Some(Value::Sym(s)) if !m.constants.contains(s)),
        Ty::Actor { actor, .. } => keys(m, *actor).is_some_and(|k| is_names(m, &k)),
        _ => false,
    }
}

/// `t` without `none` and without its names, if it also has other values:
/// what is left can be asked for a field, a sum and so on. With `true` if
/// something was left out.
pub(super) fn main(m: &Model, t: &Ty) -> Option<(Ty, bool)> {
    let whole = plain(m, t)?;
    let t = present(&whole);
    let none = *t != whole;
    let Ty::Either(e) = t else {
        return Some((t.clone(), none));
    };
    let names = |t: &&Ty| matches!(t, Ty::OneOf(_)) && is_names(m, t);
    let some = e.types.iter().any(|t| names(&t));
    let rest = e.types.iter().filter(|t| !names(t)).cloned();
    Some((Ty::either(rest), none || some))
}

/// The declared part of `t`, if all its other values are `none` and names.
pub(super) fn one_part(m: &Model, t: &Ty) -> Option<Ty> {
    let mut rest = each(present(t)).iter().filter(|t| !is_names(m, t));
    let one = rest.next().cloned();
    one.filter(|_| rest.next().is_none())
}

/// Whether `t` has copies of another actor than `a`, whose numbers or keys
/// could pass for one of `a`.
pub(super) fn is_other(m: &Model, t: &Ty, a: u32) -> bool {
    let whole = plain(m, t).unwrap_or_else(|| t.clone());
    let other = |t: &Ty| matches!(t, Ty::Actor { actor, .. } if *actor != a);
    each(present(&whole)).iter().any(other)
}

/// The types of the fields `fs` in the records of `all` with the same names.
pub(super) fn same_fields<'a>(all: &'a Ty, fs: &'a [(Sym, Ty)]) -> Vec<&'a Ty> {
    let names = |fs: &'a [(Sym, Ty)]| fs.iter().map(|f| f.0);
    let found = each(all).iter().find_map(|t| match t {
        Ty::Record(of) if names(of).eq(names(fs)) => Some(&of[..]),
        _ => None,
    });
    found.unwrap_or(fs).iter().map(|f| &f.1).collect()
}

/// The types of the fields `fs` of variant `v` in the messages of `all`.
pub(super) fn same_variant<'a>(all: &'a Ty, v: Sym, fs: &'a [(Sym, Ty)]) -> Vec<&'a Ty> {
    let found = each(all).iter().find_map(|t| match t {
        Ty::Union(vs) => vs.iter().find(|(n, of)| *n == v && of.len() == fs.len()),
        _ => None,
    });
    let found = found.map_or(fs, |(_, of)| &of[..]);
    found.iter().map(|f| &f.1).collect()
}

/// `t` with the names of `S` for the copies of an `actor A in S`.
pub(super) fn with_names(m: &Model, t: &Ty) -> Ty {
    let of = |t: &Ty| match t {
        Ty::Actor { actor, .. } if is_names(m, t) => keys(m, *actor).unwrap_or_else(|| t.clone()),
        t => t.clone(),
    };
    let parts = Ty::either(each(present(t)).iter().map(of));
    let parts = plain(m, &parts).unwrap_or(parts);
    match t {
        Ty::Optional(_) => Ty::Optional(Box::new(parts)),
        _ => parts,
    }
}

/// The type of a value of type `all` where a test for type `t` looks at its
/// parts, and whether that test rules out the others first: `none` and names
/// that are no values of `t`.
pub(super) fn looked_at(m: &Model, t: &Ty, all: &Ty) -> (Ty, bool) {
    let all = with_names(m, all);
    let some = present(&all);
    let rest = main(m, some).map_or_else(|| some.clone(), |(t, _)| t);
    match t {
        Ty::Optional(_) => (some.clone(), false),
        // This asks for its own names first.
        Ty::Either(_) => {
            let own = names_in(m, &with_names(m, t));
            let known = |n: Ty| own.as_ref().is_some_and(|own| fits(m, &n, own));
            match *some == all && names_in(m, some).is_none_or(known) {
                true => (rest, false),
                false => (all, false),
            }
        }
        _ => {
            let others = rest != all;
            (rest, others)
        }
    }
}

/// Whether TLC stops when it is asked if a value of type `all` is in the set of
/// those of type `t`. It can compare a name or `none` with anything, but not
/// look for its members or fields.
pub(super) fn asks_too_much(m: &Model, t: &Ty, all: &Ty) -> bool {
    let (rest, others) = &looked_at(m, t, all);
    let pairs = |ts: &[(Sym, Ty)], of: Vec<&Ty>| {
        let mut pairs = ts.iter().zip(of);
        pairs.any(|((_, t), of)| asks_too_much(m, t, of))
    };
    match t {
        Ty::Bool | Ty::Int | Ty::Range(..) | Ty::OneOf(_) | Ty::Actor { .. } => false,
        Ty::Optional(t) => asks_too_much(m, t, rest),
        Ty::Either(e) => e.types.iter().any(|t| asks_too_much(m, t, rest)),
        _ if *others => true,
        Ty::Set(t) => matches!(rest, Ty::Set(of) if asks_too_much(m, t, of)),
        Ty::List(t, _) => matches!(rest, Ty::List(of, _) if asks_too_much(m, t, of)),
        Ty::Map(_, t, _) => matches!(rest, Ty::Map(_, of, _) if asks_too_much(m, t, of)),
        Ty::Tuple(ts) => match rest {
            Ty::Tuple(of) => ts.iter().zip(of).any(|(t, of)| asks_too_much(m, t, of)),
            _ => false,
        },
        Ty::Record(fs) => pairs(fs, same_fields(rest, fs)),
        Ty::Union(vs) => vs
            .iter()
            .any(|(v, fs)| pairs(fs, same_variant(rest, *v, fs))),
    }
}

/// The names among the values of `t`, which also has others.
pub(super) fn names_in(m: &Model, t: &Ty) -> Option<Ty> {
    match present(&plain(m, t)?) {
        Ty::Either(e) => {
            let names = |t: &&Ty| matches!(t, Ty::OneOf(_)) && is_names(m, t);
            e.types.iter().find(names).cloned()
        }
        _ => None,
    }
}

/// The parts of `t`, first those whose values are names.
pub(super) fn names_first(m: &Model, t: &Ty) -> Vec<Ty> {
    let (names, others) = apart(m, each(t));
    names.into_iter().chain(others).collect()
}

/// The types whose values are names, and the others.
pub(super) fn apart(m: &Model, types: &[Ty]) -> (Vec<Ty>, Vec<Ty>) {
    types.iter().cloned().partition(|t| is_names(m, t))
}

/// Whether TLC can compare values of the types `a` and `b`, which have no
/// type for both. It finds two records to be different by the names of their
/// fields, but may look at a field first that both have.
fn comparable(m: &Model, a: &Ty, b: &Ty) -> bool {
    if is_names(m, a) || is_names(m, b) {
        return m.names_apart && is_names(m, a) != is_names(m, b);
    }
    let fields = |a: &[(u32, Ty)], b: &[(u32, Ty)]| {
        let mut both = a
            .iter()
            .filter_map(|x| Some((x, b.iter().find(|y| x.0 == y.0)?)));
        both.all(|(x, y)| join(m, &x.1, &y.1).is_some())
    };
    let is_type = |f: &(u32, Ty)| m.syms.name(f.0) == "type";
    match (a, b) {
        (Ty::Record(a), Ty::Record(b)) => {
            !a.iter().map(|f| f.0).eq(b.iter().map(|f| f.0)) && fields(a, b)
        }
        (Ty::Record(r), Ty::Union(u)) | (Ty::Union(u), Ty::Record(r)) => {
            !r.iter().any(is_type) && u.iter().all(|(_, fs)| fields(r, fs))
        }
        _ => false,
    }
}

/// A type that holds the values of both, or `None` when TLA+ could not even
/// compare them.
pub(super) fn join(m: &Model, a: &Ty, b: &Ty) -> Option<Ty> {
    joined(m, &plain(m, a)?, &plain(m, b)?)
}

/// The same for two types that are [`plain`]. Asking for that again for each
/// part of `A or B or C` would double the time with every part.
fn joined(m: &Model, a: &Ty, b: &Ty) -> Option<Ty> {
    let mut all = each(present(a)).to_vec();
    for t in each(present(b)) {
        let one = (all.iter().enumerate()).find_map(|(i, x)| Some((i, one_kind(m, x, t)?)));
        match one {
            Some((i, both)) => all[i] = both,
            None if all.iter().all(|x| comparable(m, x, t)) => all.push(t.clone()),
            None => return None,
        }
    }
    let ty = Ty::either(all);
    let none = [a, b].iter().any(|t| matches!(t, Ty::Optional(_)));
    Some(match (none, ty) {
        (true, ty @ Ty::Optional(_)) | (false, ty) => ty,
        (true, ty) => Ty::Optional(Box::new(ty)),
    })
}

/// A type of one kind of values that holds those of `a` and `b`, which are
/// [`plain`] and never `none`.
fn one_kind(m: &Model, a: &Ty, b: &Ty) -> Option<Ty> {
    let bx = |a, b| join(m, a, b).map(Box::new);
    if a == b || is_nothing(b) {
        return Some(a.clone());
    }
    Some(match (a, b) {
        (a, b) if is_nothing(a) => b.clone(),
        (Ty::Bool, Ty::OneOf(s)) | (Ty::OneOf(s), Ty::Bool)
            if matches!(s.first(), Some(Value::Bool(_))) =>
        {
            Ty::Bool
        }
        (Ty::OneOf(s), Ty::OneOf(t))
            if s.first().map(std::mem::discriminant) == t.first().map(std::mem::discriminant) =>
        {
            one_of(s.iter().chain(t.iter()).cloned())
        }
        (Ty::Union(x), Ty::Union(y)) => {
            let mut out = x.to_vec();
            for (name, fields) in y.iter() {
                match out.iter_mut().find(|(n, _)| n == name) {
                    Some((_, mine)) => {
                        for ((_, t), (_, u)) in mine.iter_mut().zip(fields) {
                            *t = join(m, t, u)?;
                        }
                    }
                    None => out.push((*name, fields.clone())),
                }
            }
            Ty::Union(Arc::new(out))
        }
        (Ty::Record(x), Ty::Record(y)) if x.iter().map(|f| f.0).eq(y.iter().map(|f| f.0)) => {
            let fields = x.iter().zip(y.iter());
            let fields = fields.map(|((n, t), (_, u))| Some((*n, join(m, t, u)?)));
            Ty::Record(Arc::new(fields.collect::<Option<_>>()?))
        }
        (Ty::Tuple(x), Ty::Tuple(y)) if x.len() == y.len() => {
            let items = x.iter().zip(y).map(|(t, u)| join(m, t, u));
            Ty::Tuple(items.collect::<Option<_>>()?)
        }
        (Ty::Set(x), Ty::Set(y)) => Ty::Set(bx(x, y)?),
        (Ty::List(x, n), Ty::List(y, k)) => Ty::List(bx(x, y)?, *n.max(k)),
        (Ty::Map(k, v, a), Ty::Map(l, w, b)) => {
            let some = if k == l { a.or(*b) } else { Keys::Some };
            Ty::Map(bx(k, l)?, bx(v, w)?, some)
        }
        // A copy of `actor A in S` is written as its element of `S`.
        (Ty::Actor { actor, .. }, other) | (other, Ty::Actor { actor, .. }) => {
            match join(m, &keys(m, *actor)?, other)? {
                Ty::Either(_) => return None,
                t => t,
            }
        }
        _ => range(match (numbers(a)?, numbers(b)?) {
            (Some((a, b)), Some((c, d))) => Some((a.min(c), b.max(d))),
            _ => None,
        }),
    })
}

/// Whether a place of type `to` takes some value of type `from`, other than by
/// chance: TLA+ would take the number of a copy for a plain number.
pub(super) fn goes(m: &Model, from: &Ty, to: &Ty) -> bool {
    let (Some(from), Some(to)) = (&plain(m, from), &plain(m, to)) else {
        return false;
    };
    let fields =
        |a: &[(u32, Ty)], b: &[(u32, Ty)]| a.iter().zip(b).all(|(x, y)| goes(m, &x.1, &y.1));
    match (from, to) {
        (Ty::Optional(_), _) | (_, Ty::Optional(_)) => goes(m, present(from), present(to)),
        (a, _) if is_nothing(a) => true,
        // A copy that is no value of the place must not pass for a number.
        (Ty::Either(_), _) | (_, Ty::Either(_)) => {
            let mut pairs = each(from)
                .iter()
                .flat_map(|a| each(to).iter().map(move |b| (a, b)));
            let taken = |a: &Ty| each(to).iter().any(|b| goes(m, a, b));
            pairs.all(|(a, b)| taken(a) || !confuses(m, a, b, false))
                && each(from).iter().any(taken)
        }
        (Ty::Actor { actor: x, .. }, Ty::Actor { actor: y, .. }) => x == y,
        (_, Ty::Actor { .. }) => false,
        (Ty::Set(a), Ty::Set(b)) | (Ty::List(a, _), Ty::List(b, _)) => goes(m, a, b),
        (Ty::Map(k, v, _), Ty::Map(l, w, _)) => goes(m, k, l) && goes(m, v, w),
        (Ty::Tuple(a), Ty::Tuple(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(x, y)| goes(m, x, y))
        }
        (Ty::Record(a), Ty::Record(b)) => {
            a.iter().map(|f| f.0).eq(b.iter().map(|f| f.0)) && fields(a, b)
        }
        (Ty::Union(a), Ty::Union(b)) => a.iter().all(|(n, f)| {
            let same = b.iter().find(|(o, _)| o == n);
            same.is_none_or(|(_, g)| fields(f, g))
        }),
        // A copy of `actor A in S` turns into its element of `S`.
        _ => one_kind(m, from, to).is_some(),
    }
}

/// Whether a value of `a` and one of `b` may be written the same in TLA+ but
/// differ in Qedo. A copy of `actor A count N` is written as its number, and
/// one of `actor A in S` as its element of `S`, with which it counts as equal
/// only when they are compared directly, at the `top`.
pub(super) fn confuses(m: &Model, a: &Ty, b: &Ty, top: bool) -> bool {
    // The actor whose copies are the elements of `S`.
    let of = |actor: u32| match keys(m, actor) {
        Some(Ty::Actor { actor, .. }) => Some(actor),
        _ => None,
    };
    let inner = |a: &Ty, b: &Ty| confuses(m, a, b, false);
    let fields = |a: &[(u32, Ty)], b: &[(u32, Ty)]| a.iter().zip(b).any(|(x, y)| inner(&x.1, &y.1));
    match (a, b) {
        (Ty::Optional(a), b) | (b, Ty::Optional(a)) => confuses(m, a, b, top),
        (Ty::Either(e), b) | (b, Ty::Either(e)) => e.types.iter().any(|a| confuses(m, a, b, top)),
        (Ty::Actor { actor: x, .. }, Ty::Actor { actor: y, .. }) => x != y,
        (Ty::Actor { actor, .. }, other) | (other, Ty::Actor { actor, .. }) => {
            match (plain(m, other), &m.actors[*actor as usize].keys) {
                (Some(Ty::Either(e)), _) => {
                    let copy = if matches!(a, Ty::Actor { .. }) { a } else { b };
                    e.types.iter().any(|t| confuses(m, copy, t, top))
                }
                // The id of a copy can be a copy too.
                (Some(Ty::Actor { actor: id, .. }), _) => {
                    id != *actor && !(top && of(*actor) == Some(id))
                }
                (_, None) => numbers(other).is_some(),
                (None, Some(_)) => !top || of(*actor).is_some(),
                (Some(t), Some(_)) => {
                    let same =
                        keys(m, *actor).is_none_or(|k| one_kind(m, &k, present(&t)).is_some());
                    same && !is_nothing(&t) && (!top || of(*actor).is_some())
                }
            }
        }
        (Ty::Set(a), Ty::Set(b)) | (Ty::List(a, _), Ty::List(b, _)) => inner(a, b),
        (Ty::Map(a, x, _), Ty::Map(b, y, _)) => inner(a, b) || inner(x, y),
        (Ty::Tuple(a), Ty::Tuple(b)) => a.iter().zip(b).any(|(x, y)| inner(x, y)),
        (Ty::Record(a), Ty::Record(b)) => fields(a, b),
        (Ty::Union(a), Ty::Union(b)) => a.iter().any(|(n, f)| {
            let same = b.iter().find(|(o, _)| o == n);
            same.is_some_and(|(_, g)| fields(f, g))
        }),
        _ => false,
    }
}

/// Whether every value of `from` is certainly one of `to`.
pub(super) fn fits(m: &Model, from: &Ty, to: &Ty) -> bool {
    // `plain` puts the numbers of two parts into one range.
    let many = matches!(present(to), Ty::Either(_));
    if many || matches!(present(from), Ty::Either(_)) {
        let none = |t: &Ty| matches!(t, Ty::Optional(_));
        let taken = |a: &Ty| each(present(to)).iter().any(|b| fits(m, a, b));
        return (none(to) || !none(from)) && each(present(from)).iter().all(taken);
    }
    if from == to {
        return true;
    }
    // Not each pair is one of a set of pairs, whatever is in them.
    if let Ty::OneOf(some) = present(to) {
        let whole = |v: &Value| !matches!(v, Value::Bool(_) | Value::Int(_) | Value::Sym(_));
        if some.iter().any(whole) {
            let few = from.cardinality().is_some_and(|n| n <= some.len() as u128);
            let all = few.then(|| present(from).values().ok()).flatten();
            let none = matches!(to, Ty::Optional(_)) || !matches!(from, Ty::Optional(_));
            let known = all.is_some_and(|all| all.iter().all(|v| some.contains(v)));
            return is_nothing(from) || none && known;
        }
    }
    let (Some(from), Some(to)) = (&plain(m, from), &plain(m, to)) else {
        return false;
    };
    if from == to || is_nothing(from) {
        return true;
    }
    if [from, to]
        .iter()
        .any(|t| matches!(present(t), Ty::Either(_)))
    {
        return fits(m, from, to);
    }
    match (from, to) {
        (Ty::Optional(a), Ty::Optional(b)) => fits(m, a, b),
        (a, Ty::Optional(b)) => fits(m, a, b),
        (Ty::OneOf(s), Ty::OneOf(t)) => s.iter().all(|v| t.contains(v)),
        (Ty::OneOf(s), Ty::Bool) => matches!(s.first(), Some(Value::Bool(_))),
        (Ty::Bool, Ty::OneOf(s)) => s.len() == 2 && matches!(s.first(), Some(Value::Bool(_))),
        (Ty::Union(x), Ty::Union(y)) => x.iter().all(|(n, fs)| {
            let same = y.iter().find(|(o, _)| o == n);
            same.is_some_and(|(_, gs)| fs.iter().zip(gs).all(|((_, a), (_, b))| fits(m, a, b)))
        }),
        (Ty::Record(x), Ty::Record(y)) => {
            x.len() == y.len()
                && (x.iter().zip(y.iter())).all(|((n, a), (o, b))| n == o && fits(m, a, b))
        }
        (Ty::Tuple(x), Ty::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(a, b)| fits(m, a, b))
        }
        (Ty::Set(a), Ty::Set(b)) => fits(m, a, b),
        (Ty::List(a, n), Ty::List(b, k)) => n <= k && fits(m, a, b),
        (Ty::Map(k, v, _), Ty::Map(l, w, Keys::Some)) => fits(m, k, l) && fits(m, v, w),
        (Ty::Map(k, v, some), Ty::Map(l, w, _)) => *some == Keys::All && k == l && fits(m, v, w),
        // The number of a copy, or its key, where the declared type wants it.
        (Ty::Actor { actor, .. }, to) => keys(m, *actor).is_some_and(|k| fits(m, &k, to)),
        (from, to) => match (numbers(from), numbers(to)) {
            (Some(_), Some(None)) => true,
            (Some(Some((a, b))), Some(Some((c, d)))) if !matches!(to, Ty::OneOf(_)) => {
                c <= a && b <= d
            }
            _ => false,
        },
    }
}

/// `t` without `none`.
pub(super) fn present(t: &Ty) -> &Ty {
    match t {
        Ty::Optional(t) => present(t),
        t => t,
    }
}

/// `t` with only the values that a check explores. TLC has no numbers of more
/// than 32 bits, so nothing is said about those.
pub(super) fn bounded(t: &Ty, reach: Reach) -> Ty {
    let b = |t: &Ty| Box::new(bounded(t, reach));
    let fields = |fs: &[(u32, Ty)]| fs.iter().map(|(n, t)| (*n, bounded(t, reach))).collect();
    match t {
        Ty::Int => {
            let (least, most) = (i32::MIN.into(), i32::MAX.into());
            match reach.int {
                (lo, hi) if lo <= least && most <= hi => Ty::Int,
                (lo, hi) => Ty::Range(lo.max(least), hi.min(most)),
            }
        }
        Ty::Set(x) => Ty::Set(b(x)),
        Ty::Optional(x) => Ty::Optional(b(x)),
        Ty::List(x, ANY_LENGTH) => Ty::List(b(x), reach.list),
        Ty::List(x, n) => Ty::List(b(x), *n),
        Ty::Map(k, v, some) => Ty::Map(b(k), b(v), *some),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| bounded(t, reach)).collect()),
        Ty::Either(e) => Ty::either(e.types.iter().map(|t| bounded(t, reach))),
        Ty::Record(fs) => Ty::Record(Arc::new(fields(fs))),
        Ty::Union(vs) => Ty::Union(Arc::new(
            vs.iter().map(|(n, fs)| (*n, fields(fs))).collect(),
        )),
        t => t.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each variable names its type.
    const MODEL: &str = "\
const N = {ana, ben}
const ODD = {1, 3}
const HIGH = {5, 7}
const YES = {true}
const MIX = {(1, true), (2, false)}
const SOME = {P[1], P[2]}
type V = Full(n: 0..1) | Bare
type Rest = Other(n: 0..1)
type R = { a: 0..1, b: bool }
type S = { a: 5..6, b: bool }
type T = { a: 0..1, c: bool }
type U = { a: P, b: bool }
type One = { a: 0..1 }
type Swap = { a: bool, b: 0..1 }
type ByName = { by: N }
type ByK = { by: K }
type Half = { a: 0..1, b: 0..1 }
actor P count 2:
    var x: 0..1 = 0
actor Q count 3:
    var x: 0..1 = 0
actor K in N:
    var x: 0..1 = 0
actor J in ODD:
    var x: 0..1 = 0
actor H in P:
    var x: 0..1 = 0
var int: int = 0
var low: 0..1 = 0
var mid: 1..5 = 1
var high: 5..6 = 5
var odd: ODD = 1
var highs: HIGH = 5
var flag: bool = true
var yes: YES = true
var name: N = ana
var mix: MIX = (1, true)
var maybe: 0..1 or none = 0
var maybe_flag: bool or none = none
var maybe_high: 5..6 or none = none
var p: P = P[1]
var q: Q = Q[1]
var k: K = K[ana]
var j: J = J[1]
var h: H = H[P[1]]
var some_p: SOME = P[1]
var maybe_p: P or none = none
var v: V = Bare
var rest: Rest = Other(n: 0)
var r: R = R { a: 0, b: true }
var s: S = S { a: 5, b: true }
var t: T = T { a: 0, c: true }
var u: U = U { a: P[1], b: true }
var one: One = One { a: 0 }
var swap: Swap = Swap { a: true, b: 0 }
var half: Half = Half { a: 0, b: 0 }
var lows: set of 0..1 = {}
var high_set: set of 5..6 = {}
var flags: set of bool = {}
var ps: set of P = {}
var items: list of 0..1 max 2 = []
var longer: list of 0..1 max 3 = []
var high_list: list of 5..6 max 2 = []
var flag_list: list of bool max 2 = []
var p_list: list of P max 2 = []
var table: map 0..1 to 0..1 = {i: 0 for i in 0..1}
var high_map: map 0..1 to 5..6 = {i: 5 for i in 0..1}
var high_keys: map 5..6 to 0..1 = {i: 0 for i in 5..6}
var flag_map: map 0..1 to bool = {i: true for i in 0..1}
var flag_keys: map bool to 0..1 = {i: 0 for i in {true, false}}
var p_map: map 0..1 to P = {i: P[1] for i in 0..1}
var names: set of N = {}
var maybe_k: K or none = none
var maybe_name: N or none = none
var maybe_names: set of N or none = none
var ks: set of K = {}
var name_list: list of N max 2 = []
var k_list: list of K max 2 = []
var name_map: map 0..1 to N = {i: ana for i in 0..1}
var k_map: map 0..1 to K = {i: K[ana] for i in 0..1}
var name_keys: map N to 0..1 = {i: 0 for i in N}
var k_keys: map K to 0..1 = {i: 0 for i in K}
var name_pair: (N, bool) = (ana, true)
var k_pair: (K, bool) = (K[ana], true)
var by_name: ByName = ByName { by: ana }
var by_k: ByK = ByK { by: K[ana] }
var p_keys: map P to 0..1 = {i: 0 for i in P}
var pair: (0..1, bool) = (0, true)
var high_pair: (5..6, bool) = (5, true)
var bad_pair: (0..1, 0..1) = (0, 0)
var p_pair: (P, bool) = (P[1], true)
var three: (0..1, bool, bool) = (0, true, true)
type Swapped = { b: bool, a: bool }
type Tagged = { type: 0..1 }
type NRec = { n: bool }
var maybe_one: One or none = none
var b_and_a: Swapped = Swapped { b: true, a: true }
var tagged: Tagged = Tagged { type: 0 }
var n_rec: NRec = NRec { n: true }
var seat: 0..1 or N or 5..6 = 0
var small_seat: N or 0..1 = 0
var bad_seat: 0..1 or bool = 0
var k_or_low: K or 0..1 = 0
var p_or_name: P or N = ana
action Stay:
    int = 0
";

    struct Types(Model);

    impl Types {
        fn new() -> Types {
            let parsed = qedo_core::parse(MODEL);
            assert!(!parsed.has_errors());
            let mut models = crate::compile::compile(MODEL, &parsed.model).expect("a valid model");
            Types(models.remove(0))
        }

        fn get(&self, name: &str) -> Ty {
            match name {
                "nothing" => nothing(),
                "{}" => Ty::Set(Box::new(nothing())),
                "none" => Ty::Optional(Box::new(nothing())),
                // As a value of `v` with this field, and others beside it.
                "w" => self.full("high", "rest"),
                "from_name" => self.full("name", "v"),
                "from_k" => self.full("k", "v"),
                "mixed_names" => {
                    let Ty::OneOf(names) = self.get("name") else {
                        panic!("not names");
                    };
                    one_of(names.iter().cloned().chain([Value::Int(1)]))
                }
                "mixed" => one_of([Value::Int(1), Value::Bool(true)]),
                "here" => self.full("p", "v"),
                _ => {
                    let slot = self.0.slots.iter().find(|s| s.name == name);
                    slot.unwrap_or_else(|| panic!("no `{name}`")).ty.clone()
                }
            }
        }

        /// `Full(n: …)` with the type of `field`, and the last variant of `more`.
        fn full(&self, field: &str, more: &str) -> Ty {
            let (Ty::Union(v), Ty::Union(more)) = (self.get("v"), self.get(more)) else {
                panic!("not a union");
            };
            let (full, fields) = &v[0];
            let fields = vec![(fields[0].0, self.get(field))];
            Ty::Union(Arc::new(vec![
                (*full, fields),
                more[more.len() - 1].clone(),
            ]))
        }

        /// The pairs for which `f` holds, out of `pairs`.
        fn check(&self, pairs: &[(&str, &str, bool)], f: impl Fn(&Model, &Ty, &Ty) -> bool) {
            let wrong: Vec<_> = pairs
                .iter()
                .filter(|(a, b, want)| f(&self.0, &self.get(a), &self.get(b)) != *want)
                .collect();
            assert!(wrong.is_empty(), "{wrong:?}");
        }
    }

    #[test]
    fn joins_types() {
        let types = Types::new();
        let cases = [
            ("nothing", "p", "P"),
            ("low", "high", "0..6"),
            ("low", "int", "int"),
            ("odd", "highs", "{1, 3, 5, 7}"),
            ("odd", "low", "0..3"),
            ("odd", "yes", "-"),
            ("odd", "name", "-"),
            ("flag", "yes", "bool"),
            ("flag", "odd", "-"),
            ("flag", "low", "-"),
            ("maybe", "high", "0..6 or none"),
            ("maybe", "maybe_high", "0..6 or none"),
            ("maybe", "maybe_flag", "-"),
            ("maybe", "none", "0..1 or none"),
            ("none", "flag", "bool or none"),
            ("mixed", "flag", "-"),
            ("mixed", "low", "-"),
            ("p", "p", "P"),
            ("p", "q", "-"),
            ("p", "low", "-"),
            ("k", "name", "{ana, ben}"),
            ("k", "low", "-"),
            ("j", "low", "0..3"),
            ("j", "k", "-"),
            ("v", "w", "Full(n: 0..6) | Bare | Other(n: 0..1)"),
            ("v", "here", "-"),
            ("r", "s", "{ a: 0..6, b: bool }"),
            ("r", "swap", "-"),
            ("lows", "high_set", "set of 0..6"),
            ("lows", "{}", "set of 0..1"),
            ("lows", "flags", "-"),
            ("lows", "items", "-"),
            ("table", "{}", "-"),
            ("items", "longer", "list of 0..1 max 3"),
            ("high_list", "longer", "list of 0..6 max 3"),
            ("items", "flag_list", "-"),
            ("table", "high_map", "map 0..1 to 0..6"),
            ("table", "high_keys", "partial map 0..6 to 0..1"),
            ("table", "flag_map", "-"),
            ("table", "flag_keys", "-"),
            ("pair", "high_pair", "(0..6, bool)"),
            ("pair", "bad_pair", "-"),
            ("pair", "three", "-"),
            ("mix", "pair", "(0..2, bool)"),
        ];
        let show = |a: &str, b: &str| {
            let t = join(&types.0, &types.get(a), &types.get(b));
            t.map_or("-".to_string(), |t| t.show(&types.0))
        };
        let mut wrong = vec![];
        for (a, b, want) in cases {
            for got in [show(a, b), show(b, a)] {
                // Variants come in the order in which they were found.
                if got != want && !(a == "v" && want != "-") {
                    wrong.push(format!("{a} and {b}: {got}, not {want}"));
                }
            }
            if show(a, b) != want {
                wrong.push(format!("{a} and {b}: {}, not {want}", show(a, b)));
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    }

    /// Values of several types side by side, with names as constants or not.
    #[test]
    fn puts_types_side_by_side() {
        let mut types = Types::new();
        let cases = [
            // Records are told apart by their fields.
            ("r", "t", "{ a: 0..1, b: bool } or { a: 0..1, c: bool }", ""),
            ("r", "one", "{ a: 0..1, b: bool } or { a: 0..1 }", ""),
            (
                "r",
                "v",
                "{ a: 0..1, b: bool } or (Full(n: 0..1) | Bare)",
                "",
            ),
            (
                "maybe_one",
                "r",
                "{ a: 0..1 } or { a: 0..1, b: bool } or none",
                "",
            ),
            ("one", "b_and_a", "-", ""),
            ("tagged", "v", "-", ""),
            ("n_rec", "v", "-", ""),
            // Names are strings, or else unlike anything.
            ("name", "low", "-", "{ana, ben} or 0..1"),
            ("name", "maybe", "-", "{ana, ben} or 0..1 or none"),
            ("name", "lows", "-", "{ana, ben} or set of 0..1"),
            ("names", "lows", "-", "set of {ana, ben} or 0..1"),
            ("name", "p", "-", "{ana, ben} or P"),
            ("name", "r", "-", "{ana, ben} or { a: 0..1, b: bool }"),
            ("k", "low", "-", "K or 0..1"),
            ("k", "k", "K", "K"),
            ("name_map", "table", "-", "map 0..1 to {ana, ben} or 0..1"),
            (
                "table",
                "name_keys",
                "-",
                "partial map 0..1 or {ana, ben} to 0..1",
            ),
            ("name_pair", "pair", "-", "({ana, ben} or 0..1, bool)"),
            ("from_name", "v", "-", "Full(n: {ana, ben} or 0..1) | Bare"),
        ];
        let mut wrong = vec![];
        for apart in [false, true] {
            types.0.names_apart = apart;
            for (a, b, strings, constants) in cases {
                let want = if apart && !constants.is_empty() {
                    constants
                } else {
                    strings
                };
                let t = join(&types.0, &types.get(a), &types.get(b));
                let got = t.as_ref().map_or("-".to_string(), |t| t.show(&types.0));
                let got = got.replace("(set of 0..1)", "set of 0..1");
                if got != want {
                    wrong.push(format!("{a} and {b}: {got}, not {want}"));
                }
                // The other way round, and again with one of the two.
                let other = join(&types.0, &types.get(b), &types.get(a));
                if t.is_some() != other.is_some() {
                    wrong.push(format!("{b} and {a}: not like {a} and {b}"));
                }
                if let Some(t) = t {
                    if join(&types.0, &t, &types.get(a)).as_ref() != Some(&t) {
                        wrong.push(format!("{a} is not in {got}"));
                    }
                    if has_names_apart(&types.0, &t) != (constants.contains(" or ")) {
                        wrong.push(format!("has {got} names?"));
                    }
                }
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    }

    #[test]
    fn takes_types_apart() {
        let mut types = Types::new();
        types.0.names_apart = true;
        let show = |t: Option<Ty>| t.map_or("-".to_string(), |t| t.show(&types.0));
        for (name, rest, left_out, names, one) in [
            ("low", "0..1", false, "-", "0..1"),
            ("maybe", "0..1", true, "-", "0..1"),
            ("name", "{ana, ben}", false, "-", "-"),
            ("seat", "0..6", true, "{ana, ben}", "-"),
            ("small_seat", "0..1", true, "{ana, ben}", "0..1"),
            ("maybe_one", "{ a: 0..1 }", true, "-", "{ a: 0..1 }"),
            // Copies have fields, also where their keys are names.
            ("k_or_low", "K or 0..1", false, "-", "0..1"),
        ] {
            let ty = types.get(name);
            let (t, some) = main(&types.0, &ty).unwrap();
            assert_eq!((show(Some(t)).as_str(), some), (rest, left_out), "{name}");
            assert_eq!(show(names_in(&types.0, &ty)), names, "{name}");
            assert_eq!(show(one_part(&types.0, &ty)), one, "{name}");
        }
        let first = names_first(&types.0, &types.get("seat"));
        assert_eq!(show(first.first().cloned()), "{ana, ben}");
        assert_eq!(first.len(), 3);
    }

    #[test]
    fn knows_what_one_of_several_types_takes() {
        let mut types = Types::new();
        types.0.names_apart = true;
        types.check(
            &[
                ("low", "seat", true),
                ("high", "seat", true),
                ("low", "small_seat", true),
                ("high", "small_seat", false),
                // One range of both would have 2.
                ("mid", "seat", false),
                ("small_seat", "seat", true),
                ("seat", "small_seat", false),
                ("name", "seat", true),
                ("none", "seat", false),
                ("k", "seat", true),
                ("seat", "low", false),
                ("maybe", "seat", false),
            ],
            fits,
        );
        types.check(
            &[
                ("mid", "seat", true),
                ("flag", "seat", false),
                ("p", "seat", false),
                ("k", "seat", true),
                ("seat", "low", true),
                ("seat", "flag", false),
                ("seat", "name", true),
                ("p", "p_or_name", true),
                ("low", "p_or_name", false),
                ("p_or_name", "low", false),
                ("p_or_name", "name", true),
            ],
            goes,
        );
        types.check(
            &[
                ("p", "seat", true),
                ("seat", "p", true),
                ("k", "seat", false),
                ("p", "p_or_name", false),
                ("q", "p_or_name", true),
                ("low", "p_or_name", true),
                ("p", "mixed_names", true),
                ("k", "mixed", false),
            ],
            |m, a, b| confuses(m, a, b, true),
        );
        let get = |t: &str| types.get(t);
        for (from, to, want) in [
            ("k", "seat", "{ana, ben}"),
            ("k", "k_or_low", "K"),
            ("p", "p_or_name", "P"),
            ("k_or_low", "seat", "{ana, ben} or 0..1"),
        ] {
            let got = placed(&types.0, &get(from), &get(to));
            assert_eq!(got.show(&types.0), want, "{from} in the place of {to}");
        }
        assert_eq!(parts(&get("seat")), 4);
        assert!(mixes(&types.0, &get("bad_seat")) && !mixes(&types.0, &get("seat")));
        types.0.names_apart = false;
        assert!(mixes(&types.0, &types.get("seat")));
    }

    #[test]
    fn knows_what_a_place_makes_of_a_copy() {
        let types = Types::new();
        let cases = [
            ("k", "name", "{ana, ben}"),
            ("k", "k", "K"),
            ("k", "maybe_k", "K"),
            ("k", "maybe_name", "{ana, ben}"),
            ("maybe_k", "name", "{ana, ben} or none"),
            ("maybe_k", "maybe_name", "{ana, ben} or none"),
            ("p", "name", "P"),
            ("low", "name", "0..1"),
            ("ks", "names", "set of {ana, ben}"),
            ("ks", "maybe_names", "set of {ana, ben}"),
            ("ks", "name_list", "set of K"),
            ("k_list", "name_list", "list of {ana, ben} max 2"),
            ("k_map", "name_map", "map 0..1 to {ana, ben}"),
            ("k_keys", "name_keys", "map {ana, ben} to 0..1"),
            ("k_pair", "name_pair", "({ana, ben}, bool)"),
            ("k_pair", "three", "(K, bool)"),
            ("three", "pair", "(0..1, bool, bool)"),
        ];
        for (from, to, want) in cases {
            let got = placed(&types.0, &types.get(from), &types.get(to));
            assert_eq!(got.show(&types.0), want, "{from} in the place of {to}");
        }
    }

    #[test]
    fn counts_the_parts() {
        let types = Types::new();
        let cases = [
            ("low", 1),
            ("maybe", 2),
            ("lows", 2),
            ("items", 2),
            ("table", 3),
            ("pair", 3),
            ("three", 4),
            ("r", 3),
            ("v", 2),
        ];
        for (name, want) in cases {
            assert_eq!(parts(&types.get(name)), want, "{name}");
        }
    }

    #[test]
    fn knows_what_goes_where() {
        let pairs = [
            ("low", "high", true),
            ("low", "flag", false),
            ("nothing", "p", true),
            ("maybe", "high", true),
            ("low", "maybe_high", true),
            ("maybe", "maybe_flag", false),
            ("none", "p", true),
            ("p", "p", true),
            ("p", "q", false),
            ("p", "low", false),
            ("low", "p", false),
            ("k", "name", true),
            ("name", "k", false),
            ("k", "low", false),
            ("j", "low", true),
            ("low", "j", false),
            ("names", "ks", false),
            ("ks", "names", true),
            ("name_list", "k_list", false),
            ("k_list", "name_list", true),
            ("name_map", "k_map", false),
            ("k_map", "name_map", true),
            ("name_keys", "k_keys", false),
            ("k_keys", "name_keys", true),
            ("name_pair", "k_pair", false),
            ("k_pair", "name_pair", true),
            ("by_name", "by_k", false),
            ("by_k", "by_name", true),
            ("from_name", "from_k", false),
            ("from_k", "from_name", true),
            ("lows", "high_set", true),
            ("{}", "ps", true),
            ("lows", "flags", false),
            ("lows", "ps", false),
            ("ps", "lows", false),
            ("items", "high_list", true),
            ("items", "p_list", false),
            ("table", "high_map", true),
            ("table", "p_map", false),
            ("table", "p_keys", false),
            ("p_map", "p_map", true),
            ("pair", "high_pair", true),
            ("pair", "bad_pair", false),
            ("pair", "p_pair", false),
            ("pair", "three", false),
            ("three", "pair", false),
            ("r", "s", true),
            ("r", "t", false),
            ("r", "u", false),
            ("r", "one", false),
            ("one", "r", false),
            ("r", "half", false),
            ("v", "w", true),
            ("v", "here", false),
            ("w", "here", false),
        ];
        Types::new().check(&pairs, goes);
    }

    #[test]
    fn finds_a_type_that_mixes_values() {
        let types = Types::new();
        let one = |v: Vec<Value>| one_of(v);
        let bad = one(vec![Value::Int(0), Value::Bool(true)]);
        let good = one(vec![Value::Int(0), Value::Int(1)]);
        let holds = |t: Ty| {
            let b = |t: &Ty| Box::new(t.clone());
            let field = |t: &Ty| (0, t.clone());
            [
                t.clone(),
                Ty::Optional(b(&t)),
                Ty::Set(b(&t)),
                Ty::List(b(&t), 1),
                Ty::Map(b(&t), b(&Ty::Bool), Keys::All),
                Ty::Map(b(&Ty::Bool), b(&t), Keys::All),
                Ty::Tuple(vec![Ty::Bool, t.clone()]),
                Ty::Record(Arc::new(vec![field(&Ty::Bool), field(&t)])),
                Ty::Union(Arc::new(vec![(0, vec![]), (1, vec![field(&t)])])),
            ]
        };
        assert!(holds(bad).iter().all(|t| mixes(&types.0, t)));
        assert!(!holds(good).iter().any(|t| mixes(&types.0, t)));
    }

    #[test]
    fn knows_what_is_written_the_same() {
        let pairs = [
            ("p", "p", false),
            ("p", "q", true),
            ("p", "low", true),
            ("p", "flag", false),
            ("p", "name", false),
            ("maybe_p", "low", true),
            ("maybe_p", "maybe", true),
            ("maybe_p", "p", false),
            ("k", "name", false),
            ("j", "low", false),
            ("j", "p", true),
            ("p", "some_p", false),
            ("q", "some_p", true),
            ("h", "some_p", false),
            ("ps", "lows", true),
            ("ps", "ps", false),
            ("ps", "flags", false),
            ("p_list", "items", true),
            ("p_list", "flag_list", false),
            ("p_map", "table", true),
            ("p_keys", "table", true),
            ("p_map", "flag_map", false),
            ("p_pair", "pair", true),
            ("pair", "bad_pair", false),
            ("u", "r", true),
            ("r", "s", false),
            ("here", "v", true),
            ("here", "w", true),
            ("v", "w", false),
        ];
        Types::new().check(&pairs, |m, a, b| {
            let one = confuses(m, a, b, true);
            assert_eq!(one, confuses(m, b, a, true));
            one
        });
        // Inside another value a copy of `actor A in S` is not its element.
        let types = Types::new();
        types.check(
            &[
                ("k", "name", true),
                ("k", "nothing", false),
                ("k", "mixed", true),
                ("p", "some_p", false),
                ("h", "some_p", true),
            ],
            |m, a, b| confuses(m, a, b, false),
        );
    }

    #[test]
    fn knows_what_is_explored() {
        let far = 9_000_000_000;
        let (least, most) = (i64::from(i32::MIN), i64::from(i32::MAX));
        for (int, want) in [
            ((-8, 8), Ty::Range(-8, 8)),
            ((-far, 8), Ty::Range(least, 8)),
            ((-8, far), Ty::Range(-8, most)),
            ((least, most), Ty::Int),
            ((-far, far), Ty::Int),
            ((least + 1, far), Ty::Range(least + 1, most)),
            ((-far, most - 1), Ty::Range(least, most - 1)),
        ] {
            let reach = Reach { int, list: 7 };
            assert_eq!(bounded(&Ty::Int, reach), want, "{int:?}");
        }
        let list = |of: Ty, max| Ty::List(Box::new(of), max);
        let reach = Reach {
            int: (0, 1),
            list: 7,
        };
        let long = list(list(Ty::Int, ANY_LENGTH), 9);
        assert_eq!(bounded(&long, reach), list(list(Ty::Range(0, 1), 7), 9));
    }

    #[test]
    fn knows_what_certainly_fits() {
        let pairs = [
            ("nothing", "p", true),
            ("low", "low", true),
            ("low", "int", true),
            ("int", "low", false),
            ("low", "mid", false),
            ("odd", "mid", true),
            ("odd", "low", false),
            ("highs", "mid", false),
            ("odd", "odd", true),
            ("low", "odd", false),
            ("mid", "odd", false),
            ("yes", "flag", true),
            ("flag", "yes", false),
            ("odd", "flag", false),
            ("flag", "odd", false),
            ("low", "maybe", true),
            ("maybe", "low", false),
            ("maybe", "maybe_high", false),
            ("none", "maybe", true),
            ("p", "p", true),
            ("p", "low", false),
            ("k", "name", true),
            ("j", "mid", true),
            ("j", "low", false),
            ("v", "v", true),
            ("v", "w", false),
            ("lows", "lows", true),
            ("{}", "lows", true),
            ("lows", "high_set", false),
            ("items", "longer", true),
            ("longer", "items", false),
            ("items", "high_list", false),
            ("table", "table", true),
            ("table", "high_map", false),
            ("table", "high_keys", false),
            ("pair", "pair", true),
            ("pair", "three", false),
            ("three", "pair", false),
            ("pair", "high_pair", false),
            ("r", "r", true),
            ("r", "s", false),
            ("r", "t", false),
            ("r", "one", false),
            ("one", "r", false),
        ];
        Types::new().check(&pairs, fits);
    }

    /// The types of the variables of a small model, by their names.
    fn types_in(vars: &str) -> (Model, impl Fn(&str) -> Ty) {
        let src = format!(
            "const N = {{ana, ben}}\ntype Col = red | blue\ntype Rec = {{ a: set of 0..1 }}\n\
             type Same = {{ a: Col or none }}\ntype Other = {{ b: 0..1 }}\n\
             type Msg = Go(n: 0..1, s: (set of 0..1) or Col) | Stop\n\
             actor P count 2:\n    var h: 0..1 = 0\nactor Q count 3:\n    var h: 0..1 = 0\n\
             actor K in N:\n    var h: 0..1 = 0\nvar mix: Col or 0..1 = 0\n{vars}"
        );
        let parsed = qedo_core::parse(&src);
        assert!(!parsed.has_errors(), "{:?}", parsed.diagnostics);
        let mut models = crate::compile::compile(&src, &parsed.model).expect("a valid model");
        let mut m = models.remove(0);
        // As the export finds out.
        m.names_apart = true;
        let slots: Vec<_> = m
            .slots
            .iter()
            .map(|s| (s.name.clone(), s.ty.clone()))
            .collect();
        let get = move |name: &str| {
            let found = slots.iter().find(|(n, _)| **n == *name);
            found.unwrap_or_else(|| panic!("no `{name}`")).1.clone()
        };
        (m, get)
    }

    #[test]
    fn knows_the_copies_of_others() {
        let (m, ty) = types_in(
            "var p: P = P[1]\nvar q: Q = Q[1]\nvar p_or_name: P or Col = red\n\
             var q_or_name: Q or Col = red\nvar both: P or Q or Col = red\n\
             var q_or_none: Q or none = none\nvar k: K or 0..1 = 0\nvar number: 1..2 = 1\n",
        );
        let actor = |name: &str| match ty(name) {
            Ty::Actor { actor, .. } => actor,
            t => panic!("{t:?}"),
        };
        for (name, of_p, of_q) in [
            ("p", false, true),
            ("q", true, false),
            ("p_or_name", false, true),
            ("q_or_name", true, false),
            ("both", true, true),
            ("q_or_none", true, false),
            ("k", true, true),
            ("number", false, false),
            ("mix", false, false),
        ] {
            assert_eq!(is_other(&m, &ty(name), actor("p")), of_p, "{name} for P");
            assert_eq!(is_other(&m, &ty(name), actor("q")), of_q, "{name} for Q");
        }
    }

    /// TLC stops when it is asked if a name or `none` is a set, a record, a
    /// list or a function of some kind.
    #[test]
    fn knows_what_tlc_can_ask() {
        let (m, ty) = types_in(
            "var low: 0..1 = 0\nvar low_or_none: 0..1 or none = 0\nvar a_set: set of 0..1 = {}\n\
             var set_or_name: (set of 0..1) or Col = {}\nvar set_or_none: (set of 0..1) or none = {}\n\
             var sets: set of (set of 0..1) = {}\n\
             var sets_or_names: set of ((set of 0..1) or Col) = {}\n\
             var a_list: list of (set of 0..1) max 1 = []\n\
             var list_of_both: list of ((set of 0..1) or Col) max 1 = []\n\
             var a_map: map 0..1 to (set of 0..1) = {0: {}, 1: {}}\n\
             var map_to_both: map 0..1 to ((set of 0..1) or Col) = {0: {}, 1: {}}\n\
             var pair: (0..1, set of 0..1) = (0, {})\n\
             var pair_of_both: (0..1, (set of 0..1) or Col) = (0, {})\n\
             var rec: Rec = Rec { a: {} }\nvar recs: Rec or Same = Rec { a: {} }\n\
             var other: Rec or Other = Rec { a: {} }\nvar msg: Msg = Stop\n\
             var either: Msg or Col = red\nvar k: K or 0..1 = 0\n",
        );
        // Messages with a set only, as a value may be that is just made.
        let ty = |name: &str| match name {
            "mail" => {
                let Ty::Union(vs) = ty("msg") else {
                    panic!("not a union");
                };
                let mut vs = vs.to_vec();
                vs.iter_mut()
                    .flat_map(|v| v.1.last_mut())
                    .for_each(|f| f.1 = ty("a_set"));
                Ty::Union(Arc::new(vs))
            }
            _ => ty(name),
        };
        for (t, all, stops) in [
            ("low", "low", false),
            ("low", "low_or_none", false),
            ("mix", "mix", false),
            ("a_set", "a_set", false),
            ("a_set", "set_or_none", true),
            ("a_set", "set_or_name", true),
            ("set_or_none", "set_or_none", false),
            // Its own names come first.
            ("set_or_name", "set_or_name", false),
            ("sets", "sets", false),
            ("sets", "sets_or_names", true),
            ("a_list", "a_list", false),
            ("a_list", "list_of_both", true),
            ("a_map", "a_map", false),
            ("a_map", "map_to_both", true),
            ("pair", "pair", false),
            ("pair", "pair_of_both", true),
            ("rec", "rec", false),
            ("rec", "recs", true),
            ("rec", "other", false),
            ("msg", "msg", false),
            ("mail", "mail", false),
            ("mail", "msg", true),
            ("msg", "either", true),
            ("either", "either", false),
            ("k", "k", false),
        ] {
            assert_eq!(asks_too_much(&m, &ty(t), &ty(all)), stops, "{t} of {all}");
        }
    }

    /// The copies of an `actor K in N` are written as the names in `N`, other
    /// copies as numbers, which are no names.
    #[test]
    fn knows_the_names_of_copies() {
        let types = Types::new();
        let ty = |name: &str| types.get(name);
        let names = |name: &str| with_names(&types.0, &ty(name));
        assert_eq!(names("k"), ty("name"));
        assert_eq!(names("maybe_k"), ty("maybe_name"));
        for name in ["p", "j", "h", "maybe_p", "low", "name"] {
            assert_eq!(names(name), ty(name), "{name}");
        }
    }

    /// A test for a type with names of its own asks for those first, but `none`
    /// is never among them, and nor are the names of others.
    #[test]
    fn knows_what_is_ruled_out_first() {
        let (m, ty) = types_in(
            "var both: (set of 0..1) or Col = red\n\
             var or_none: (set of 0..1) or Col or none = red\n\
             var other: (set of 0..1) or N = ana\nvar sets: set of 0..1 = {}\n",
        );
        let looked = |t: &str, all: &str| looked_at(&m, &ty(t), &ty(all));
        assert_eq!(looked("both", "both"), (ty("sets"), false));
        assert_eq!(looked("both", "or_none"), (ty("or_none"), false));
        assert_eq!(looked("both", "other"), (ty("other"), false));
        assert_eq!(looked("sets", "both"), (ty("sets"), true));
        assert_eq!(looked("sets", "sets"), (ty("sets"), false));
        assert_eq!(looked("or_none", "or_none"), (ty("both"), false));
    }

    #[test]
    fn empty_maps_next_to_maps() {
        let src = "type N = ana | ben\nvar q: partial map 0..1 to 0..1 = {}\n\
                   var name: N = ana\n";
        let model = qedo_core::parse(src).model;
        let mut m = crate::compile::compile(src, &model).unwrap().remove(0);
        m.names_apart = true;
        let m = &m;
        let (map, names) = (&m.slots[0].ty, &m.slots[1].ty);
        let (empty, low) = (Ty::Set(Box::new(nothing())), Ty::Range(0, 1));
        let pair = |a: &Ty| Ty::Tuple(vec![a.clone(), low.clone()]);
        let three = |a: &Ty| Ty::Tuple(vec![a.clone(), low.clone(), low.clone()]);
        let or_name = |a: &Ty| Ty::either([a.clone(), names.clone()]);
        let as_map = |a: &Ty, b: &Ty| with_maps(m, a, b);
        let no_key = no_keys(map);
        assert_eq!(as_map(&empty, map), no_key);
        assert_eq!(as_map(&pair(&empty), &pair(map)), pair(&no_key));
        assert_eq!(as_map(&three(&empty), &pair(map)), three(&empty));
        assert_eq!(as_map(&pair(&empty), &three(map)), pair(&empty));
        assert_eq!(as_map(&or_name(&empty), map), or_name(&no_key));
        assert_eq!(as_map(&empty, &or_name(map)), no_key);
    }

    #[test]
    fn maps_with_fewer_keys_fit() {
        let map =
            |keys: &Ty, to: &Ty, some| Ty::Map(Box::new(keys.clone()), Box::new(to.clone()), some);
        let (low, mid) = (&Ty::Range(0, 1), &Ty::Range(0, 6));
        let Types(m) = &Types::new();
        let into = map(low, low, Keys::Some);
        for (keys, to, fit) in [
            (low, low, true),
            (mid, low, false),
            (low, mid, false),
            (mid, mid, false),
        ] {
            for some in [Keys::All, Keys::Some] {
                assert_eq!(fits(m, &map(keys, to, some), &into), fit);
            }
            let wide = map(mid, mid, Keys::Some);
            assert!(fits(m, &map(keys, to, Keys::Some), &wide));
        }
        assert!(!fits(m, &into, &map(low, low, Keys::All)));
    }
}
