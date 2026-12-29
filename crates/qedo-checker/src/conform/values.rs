//! Values as plain JSON, the way code logs them (§8.5 of the spec): numbers,
//! booleans, `null` for `none`, strings for enum constants and actor copies,
//! `{"Name": {fields}}` for variants with fields, objects for records and
//! maps, arrays for lists, tuples and sets.

use super::jsonv::Json;
use crate::ir::Model;
use crate::sorted::{SortedMap as BTreeMap, SortedSet as BTreeSet};
use crate::ty::{Keys, Misfit, Reach, Ty};
use crate::value::{Names, Sym, Value};
use std::sync::Arc;

/// Writes a value as plain JSON. `{}` is an empty array: see [`encode_as`].
pub fn encode(m: &Model, v: &Value) -> Json {
    write(m, None, v)
}

/// Writes a value of type `t` as plain JSON. An empty map is an empty object,
/// as other maps are objects.
pub fn encode_as(m: &Model, t: &Ty, v: &Value) -> Json {
    write(m, Some(t), v)
}

fn write(m: &Model, t: Option<&Ty>, v: &Value) -> Json {
    let t = match t {
        Some(Ty::Optional(t)) => return write(m, Some(t), v),
        Some(Ty::Either(e)) => {
            let first = e.types.iter().find(|t| t.check(v, Reach::ALL).is_ok());
            return write(m, first, v);
        }
        t => t,
    };
    let fields =
        |names: &[Sym], types: Option<&[(Sym, Ty)]>, vals: &mut dyn Iterator<Item = &Value>| {
            let ty = |i: usize| types.and_then(|ts| ts.get(i)).map(|(_, t)| t);
            let all = names.iter().zip(vals).enumerate();
            let all = all.map(|(i, (f, x))| (m.syms.name(*f).to_string(), write(m, ty(i), x)));
            Json::Obj(all.collect())
        };
    match v {
        Value::Bool(b) => Json::Bool(*b),
        Value::Int(i) => Json::Int(*i),
        Value::None => Json::Null,
        Value::Sym(s) => Json::Str(m.syms.name(*s).to_string()),
        Value::Variant(name, vals) => {
            let types = match t {
                Some(Ty::Union(vs)) => vs.iter().find(|(n, _)| n == name).map(|(_, fs)| &fs[..]),
                _ => None,
            };
            let names = m.variant_fields(*name).unwrap_or(&[]);
            let fields = fields(names, types, &mut vals.iter());
            Json::Obj(vec![(m.syms.name(*name).to_string(), fields)])
        }
        Value::Actor(a, c) => Json::Str(m.actor_copy(*a, *c)),
        Value::Set(xs) if xs.is_empty() && matches!(t, Some(Ty::Map(..))) => Json::Obj(vec![]),
        Value::Tuple(xs) => {
            let ty = |i: usize| match t {
                Some(Ty::Tuple(ts)) => ts.get(i),
                _ => None,
            };
            Json::Arr(
                xs.iter()
                    .enumerate()
                    .map(|(i, x)| write(m, ty(i), x))
                    .collect(),
            )
        }
        Value::List(_) | Value::Set(_) => {
            let of = match t {
                Some(Ty::List(of, _) | Ty::Set(of)) => Some(&**of),
                _ => None,
            };
            let all = match v {
                Value::List(xs) => xs.as_slice(),
                Value::Set(xs) => xs.as_slice(),
                _ => unreachable!("a list or a set"),
            };
            Json::Arr(all.iter().map(|x| write(m, of, x)).collect())
        }
        Value::Record(all) => {
            let types = match t {
                Some(Ty::Record(fs)) => Some(&fs[..]),
                _ => None,
            };
            let names: Vec<Sym> = all.iter().map(|(f, _)| *f).collect();
            fields(&names, types, &mut all.iter().map(|(_, x)| x))
        }
        Value::Map(entries) => {
            let (keys, of) = match t {
                Some(Ty::Map(k, x, _)) => (Some(&**k), Some(&**x)),
                _ => (None, None),
            };
            let all = entries.iter();
            Json::Obj(
                all.map(|(k, x)| (key_text(m, keys, k), write(m, of, x)))
                    .collect(),
            )
        }
    }
}

/// A map key as an object key: strings stay as they are, anything else is its
/// JSON text (`1`, `true`, `[1,2]`).
fn key_text(m: &Model, t: Option<&Ty>, k: &Value) -> String {
    match write(m, t, k) {
        Json::Str(s) => s,
        other => other.text(),
    }
}

/// A type as the test file describes it, so runners can compare sets without
/// regard to order.
pub fn describe(m: &Model, t: &Ty) -> Json {
    let s = |x: &str| Json::Str(x.to_string());
    let one = |k: &str, v: Json| Json::Obj(vec![(k.to_string(), v)]);
    match t {
        Ty::Bool => s("bool"),
        Ty::Int | Ty::Range(..) => s("int"),
        Ty::OneOf(vals) => {
            if vals.iter().all(|v| matches!(v, Value::Int(_))) {
                s("int")
            } else if vals.iter().all(|v| matches!(v, Value::Sym(_))) {
                s("enum")
            } else {
                s("value")
            }
        }
        Ty::Union(variants) => one(
            "variant",
            Json::Obj(
                variants
                    .iter()
                    .map(|(name, fields)| {
                        (
                            m.syms.name(*name).to_string(),
                            Json::Obj(
                                fields
                                    .iter()
                                    .map(|(f, ft)| (m.syms.name(*f).to_string(), describe(m, ft)))
                                    .collect(),
                            ),
                        )
                    })
                    .collect(),
            ),
        ),
        Ty::Record(fields) => one(
            "record",
            Json::Obj(
                fields
                    .iter()
                    .map(|(f, ft)| (m.syms.name(*f).to_string(), describe(m, ft)))
                    .collect(),
            ),
        ),
        Ty::Tuple(ts) => one(
            "tuple",
            Json::Arr(ts.iter().map(|x| describe(m, x)).collect()),
        ),
        Ty::Set(x) => one("set", describe(m, x)),
        Ty::List(x, _) => one("list", describe(m, x)),
        Ty::Map(k, v, _) => one("map", Json::Arr(vec![describe(m, k), describe(m, v)])),
        Ty::Optional(x) => one("optional", describe(m, x)),
        Ty::Actor { .. } => s("actor"),
        // There is no set in it, so runners compare it as it is. `same_text`
        // finds other values that are written the same way.
        Ty::Either(_) => s("value"),
    }
}

/// Why a logged value cannot be used.
#[derive(Clone, Debug, PartialEq)]
pub enum Unread {
    /// It is no value of the type.
    Other(String),
    /// It can be more than one value of the type.
    Several(String),
}

/// Whether `test` holds for the type or one inside it.
fn within(t: &Ty, test: &dyn Fn(&Ty) -> bool) -> bool {
    let any = |mut ts: &mut dyn Iterator<Item = &Ty>| (&mut ts).any(|t| within(t, test));
    test(t)
        || match t {
            Ty::Bool | Ty::Int | Ty::Range(..) | Ty::OneOf(_) | Ty::Actor { .. } => false,
            Ty::Union(vs) => any(&mut vs.iter().flat_map(|(_, fs)| fs.iter().map(|(_, t)| t))),
            Ty::Record(fs) => any(&mut fs.iter().map(|(_, t)| t)),
            Ty::Tuple(ts) => any(&mut ts.iter()),
            Ty::Either(e) => any(&mut e.types.iter()),
            Ty::Set(t) | Ty::List(t, _) | Ty::Optional(t) => within(t, test),
            Ty::Map(k, v, _) => within(k, test) || within(v, test),
        }
}

/// Whether a value of a type like `A or B` may have a set in it. A test cannot
/// tell from a logged array whether its order counts.
pub fn mixes_sets(t: &Ty) -> bool {
    let of_sets = |t: &Ty| match t {
        Ty::Set(_) => true,
        Ty::OneOf(all) => all.iter().any(holds_a_set),
        _ => false,
    };
    within(t, &|t| matches!(t, Ty::Either(_)) && within(t, &of_sets))
}

/// Whether two values of the type may be written the same way: a list and a
/// tuple, or a map and a record.
pub fn may_look_alike(t: &Ty) -> bool {
    within(t, &|t| match t {
        Ty::Either(_) => true,
        Ty::OneOf(all) => !all
            .iter()
            .all(|v| matches!(v, Value::Int(_) | Value::Sym(_))),
        _ => false,
    })
}

/// Two of `values`, or two keys of a map in one of them, that are written the
/// same way, and how. `t` is the type of the values, if it is known. The order
/// of the fields of an object does not count.
pub fn same_text(
    m: &Model,
    t: Option<&Ty>,
    values: impl IntoIterator<Item = Value>,
) -> Option<(Value, Value, String)> {
    let mut seen = std::collections::HashMap::new();
    values.into_iter().find_map(|v| {
        let keys = same_keys(m, &v);
        keys.or_else(|| {
            let json = write(m, t, &v);
            let text = json.text();
            let any_order = in_order(json).text();
            let first = seen.entry(any_order).or_insert_with(|| v.clone());
            (*first != v).then(|| (first.clone(), v, text))
        })
    })
}

fn same_keys(m: &Model, v: &Value) -> Option<(Value, Value, String)> {
    let any = |all: &[Value]| all.iter().find_map(|v| same_keys(m, v));
    match v {
        Value::Map(entries) => same_text(m, None, entries.keys().cloned())
            .or_else(|| entries.values().find_map(|v| same_keys(m, v))),
        Value::Set(all) => any(all.as_slice()),
        Value::Tuple(all) | Value::List(all) | Value::Variant(_, all) => any(all),
        Value::Record(fields) => fields.iter().find_map(|(_, v)| same_keys(m, v)),
        Value::Bool(_) | Value::Int(_) | Value::None | Value::Sym(_) | Value::Actor(..) => None,
    }
}

/// The same JSON with an empty array for each empty object, as [`encode`] has it.
fn empty_arrays(j: Json) -> Json {
    match j {
        Json::Obj(fields) if fields.is_empty() => Json::Arr(vec![]),
        Json::Obj(fields) => {
            let fields = fields.into_iter().map(|(k, v)| (k, empty_arrays(v)));
            Json::Obj(fields.collect())
        }
        Json::Arr(all) => Json::Arr(all.into_iter().map(empty_arrays).collect()),
        j => j,
    }
}

/// The same JSON with the fields of each object in the order of their names.
fn in_order(j: Json) -> Json {
    match j {
        Json::Arr(all) => Json::Arr(all.into_iter().map(in_order).collect()),
        Json::Obj(fields) => {
            let mut fields: Vec<_> = fields.into_iter().map(|(k, v)| (k, in_order(v))).collect();
            fields.sort_by(|a, b| a.0.cmp(&b.0));
            Json::Obj(fields)
        }
        j => j,
    }
}

fn holds_a_set(v: &Value) -> bool {
    match v {
        Value::Set(_) => true,
        Value::Tuple(vs) | Value::List(vs) => vs.iter().any(holds_a_set),
        Value::Variant(_, vs) => vs.iter().any(holds_a_set),
        Value::Record(fs) => fs.iter().any(|(_, v)| holds_a_set(v)),
        Value::Map(m) => m.iter().any(|(k, v)| holds_a_set(k) || holds_a_set(v)),
        Value::Bool(_) | Value::Int(_) | Value::None | Value::Sym(_) | Value::Actor(..) => false,
    }
}

/// Reads a logged value as a value of type `t`.
pub fn decode(m: &Model, t: &Ty, j: &Json) -> Result<Value, Unread> {
    let mut unclear = None;
    let v = decode_raw(m, t, j, &mut unclear).map_err(Unread::Other)?;
    match unclear {
        Some(two) if two.can_fit(t, &v) => Err(Unread::Several(two.why)),
        _ if matches!(t.check(&v, Reach::ALL), Err(Misfit::Outside)) => {
            Err(Unread::Other(mismatch(m, t, j)))
        }
        _ => Ok(v),
    }
}

/// A part of a logged value that can mean two things.
struct Unclear {
    why: String,
    /// Two keys of a map were read as the same one, and there are as many as
    /// the map needs. So with the other values that they can mean, it may fit.
    merged: bool,
}

impl Unclear {
    /// Whether one of the values fits the type, where `v` is the first.
    fn can_fit(&self, t: &Ty, v: &Value) -> bool {
        self.merged || t.check(v, Reach::ALL).is_ok()
    }

    /// What is unclear about the keys of a map: `read` different ones from the
    /// `logged` ones, of type `ty`.
    fn of_keys(keys: Option<Unclear>, ty: &Ty, read: usize, logged: usize) -> Option<Unclear> {
        let merged = read < logged && ty.count() == Ok(logged);
        keys.map(|two| Unclear {
            merged: two.merged || merged,
            ..two
        })
    }

    /// Adds another part of the same value to what is unclear.
    fn add(all: &mut Option<Unclear>, more: Option<Unclear>) {
        match (all, more) {
            (Some(first), Some(more)) => first.merged |= more.merged,
            (all, more) => *all = all.take().or(more),
        }
    }
}

fn mismatch(m: &Model, t: &Ty, j: &Json) -> String {
    format!("{} is not a value of type {}", j.text(), t.show(m))
}

/// What is wrong with a value that a log cannot tell from another one.
fn several(m: &Model, t: &Ty, j: &Json) -> Unclear {
    let why = format!(
        "{} can be more than one value of type {}, and a log does not say which",
        j.text(),
        t.show(m)
    );
    Unclear { why, merged: false }
}

/// One value that `j` can mean. If there are more, `unclear` says so. It
/// counts only if the value fits where it stands.
fn decode_raw(m: &Model, t: &Ty, j: &Json, unclear: &mut Option<Unclear>) -> Result<Value, String> {
    let bad = || mismatch(m, t, j);
    match (t, j) {
        (Ty::Optional(_), Json::Null) => Ok(Value::None),
        (Ty::Optional(x), _) => decode_raw(m, x, j, unclear).map_err(|_| bad()),
        (Ty::Either(e), _) => {
            let mut found: Option<Value> = None;
            for part in &e.types {
                let mut within = None;
                let Ok(v) = decode_raw(m, part, j, &mut within) else {
                    continue;
                };
                let fits = match &within {
                    Some(two) => two.can_fit(part, &v),
                    None => part.check(&v, Reach::ALL).is_ok(),
                };
                if !fits {
                    continue;
                }
                let v = t.coerce(v, &|_, _| None, true);
                if found.as_ref().is_some_and(|first| *first != v) {
                    let merged = within.is_some_and(|two| two.merged);
                    within = Some(Unclear {
                        merged,
                        ..several(m, t, j)
                    });
                }
                Unclear::add(unclear, within);
                found = Some(v);
            }
            found.ok_or_else(bad)
        }
        (Ty::Bool, Json::Bool(b)) => Ok(Value::Bool(*b)),
        (Ty::Int | Ty::Range(..), Json::Int(i)) => Ok(Value::Int(*i)),
        (Ty::OneOf(vals), _) => {
            // The set does not say whether its `{}` is an array or an object.
            let logged = empty_arrays(j.clone());
            let mut same = vals.iter().filter(|v| encode(m, v) == logged);
            let first = same.next().cloned().ok_or_else(bad)?;
            if same.next().is_some() {
                Unclear::add(unclear, Some(several(m, t, j)));
            }
            Ok(first)
        }
        (Ty::Union(variants), Json::Str(s)) => variants
            .iter()
            .find(|(n, f)| f.is_empty() && m.syms.name(*n) == s)
            .map(|(n, _)| Value::Sym(*n))
            .ok_or_else(bad),
        (Ty::Union(variants), Json::Obj(fields)) if fields.len() == 1 => {
            let (name, inner) = &fields[0];
            let (sym, ftys) = variants
                .iter()
                .find(|(n, _)| m.syms.name(*n) == name)
                .ok_or_else(bad)?;
            let complete = match inner {
                Json::Obj(given) => given.len() == ftys.len(),
                // How some libraries write a variant without fields.
                Json::Null => ftys.is_empty(),
                Json::Arr(given) => ftys.is_empty() && given.is_empty(),
                _ => false,
            };
            if !complete {
                return Err(bad());
            }
            let vals = ftys
                .iter()
                .map(|(f, ft)| {
                    let x = inner.get(m.syms.name(*f)).ok_or_else(bad)?;
                    decode_raw(m, ft, x, unclear)
                })
                .collect::<Result<Vec<_>, _>>()?;
            if ftys.is_empty() {
                Ok(Value::Sym(*sym))
            } else {
                Ok(Value::Variant(*sym, Arc::new(vals)))
            }
        }
        (Ty::Record(ftys), Json::Obj(fields)) if fields.len() == ftys.len() => {
            let vals = ftys
                .iter()
                .map(|(f, ft)| {
                    let x = j.get(m.syms.name(*f)).ok_or_else(bad)?;
                    Ok((*f, decode_raw(m, ft, x, unclear)?))
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(Value::Record(Arc::new(vals)))
        }
        (Ty::Tuple(ts), Json::Arr(xs)) if xs.len() == ts.len() => Ok(Value::tuple(
            ts.iter()
                .zip(xs)
                .map(|(t, x)| decode_raw(m, t, x, unclear))
                .collect::<Result<_, _>>()?,
        )),
        (Ty::List(x, _), Json::Arr(xs)) => Ok(Value::list(
            xs.iter()
                .map(|e| decode_raw(m, x, e, unclear))
                .collect::<Result<_, _>>()?,
        )),
        (Ty::Set(x), Json::Arr(xs)) => Ok(Value::Set(Arc::new(
            xs.iter()
                .map(|e| decode_raw(m, x, e, unclear))
                .collect::<Result<BTreeSet<_>, _>>()?,
        ))),
        (Ty::Map(k, x, some), Json::Obj(fields)) => {
            let mut keys = None;
            let mut out = BTreeMap::new();
            for (key, val) in fields {
                let key = decode_key(m, k, key, &mut keys)?;
                out.insert(key, decode_raw(m, x, val, unclear)?);
            }
            // A map with all keys would lack one then.
            if *some == Keys::Some && keys.is_none() && out.len() < fields.len() {
                return Err(bad());
            }
            Unclear::add(unclear, Unclear::of_keys(keys, k, out.len(), fields.len()));
            Ok(Value::from_map(out))
        }
        (Ty::Map(k, x, some), Json::Arr(pairs)) => {
            let mut keys = None;
            let mut out = BTreeMap::new();
            for p in pairs {
                let Json::Arr(kv) = p else { return Err(bad()) };
                let [key, val] = kv.as_slice() else {
                    return Err(bad());
                };
                let key = decode_raw(m, k, key, &mut keys)?;
                out.insert(key, decode_raw(m, x, val, unclear)?);
            }
            // A map with all keys would lack one then.
            if *some == Keys::Some && keys.is_none() && out.len() < pairs.len() {
                return Err(bad());
            }
            Unclear::add(unclear, Unclear::of_keys(keys, k, out.len(), pairs.len()));
            Ok(Value::from_map(out))
        }
        (Ty::Actor { actor, copies }, Json::Str(s)) => (0..*copies)
            .find(|c| m.actor_copy(*actor, *c) == *s)
            .map(|c| Value::Actor(*actor, c))
            .ok_or_else(bad),
        _ => Err(bad()),
    }
}

/// A map key written as an object key: as a string first, then as JSON text.
fn decode_key(
    m: &Model,
    k: &Ty,
    key: &str,
    unclear: &mut Option<Unclear>,
) -> Result<Value, String> {
    let mut within = None;
    let as_str = decode_raw(m, k, &Json::Str(key.to_string()), &mut within);
    match (as_str, super::jsonv::parse(key)) {
        (Err(_), Ok(j)) => decode_raw(m, k, &j, unclear),
        (read, _) => {
            Unclear::add(unclear, within);
            read
        }
    }
}
