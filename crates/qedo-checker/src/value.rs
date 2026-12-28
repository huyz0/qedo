//! Runtime values.
//!
//! Collections are reference-counted so that copying a state is cheap; they are
//! copied on write. Sets and maps are ordered, so equal values always look the
//! same and hash the same.

use crate::sorted::{SortedMap as BTreeMap, SortedSet as BTreeSet};
use std::cmp::Ordering;
use std::fmt::Write as _;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// An interned name: enum constants, variant names, record fields, step labels.
pub type Sym = u32;

/// `{}` is one value: the empty map and the empty set are equal, also inside
/// other values. A type stores it in its own form ([`crate::ty::Ty::coerce`]).
#[derive(Clone, Debug)]
pub enum Value {
    Bool(bool),
    Int(i64),
    None,
    /// An enum constant or a variant without fields.
    Sym(Sym),
    /// A variant with fields, in declaration order.
    Variant(Sym, Arc<Vec<Value>>),
    /// A copy of an actor: actor index and copy index (from 0).
    Actor(u32, u32),
    Tuple(Arc<Vec<Value>>),
    /// A record: fields sorted by name symbol.
    Record(Arc<Vec<(Sym, Value)>>),
    Set(Arc<BTreeSet<Value>>),
    List(Arc<Vec<Value>>),
    Map(Arc<BTreeMap<Value, Value>>),
}

/// How many values there are in this one, with itself.
pub(crate) fn size(value: &Value) -> usize {
    let all = |values: &[Value]| values.iter().map(size).sum::<usize>();
    1 + match value {
        Value::Variant(_, values) => all(values),
        Value::Record(fields) => fields.iter().map(|(_, value)| size(value)).sum(),
        Value::Tuple(values) => all(values),
        Value::Set(values) => values.iter().map(size).sum(),
        Value::List(values) => all(values),
        Value::Map(entries) => entries.iter().map(|(k, v)| size(k) + size(v)).sum(),
        _ => 0,
    }
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        use Value::*;
        match (self, other) {
            (Bool(a), Bool(b)) => a == b,
            (Int(a), Int(b)) => a == b,
            (None, None) => true,
            (Sym(a), Sym(b)) => a == b,
            (Variant(a, x), Variant(b, y)) => a == b && x == y,
            (Actor(a, x), Actor(b, y)) => a == b && x == y,
            (Tuple(a), Tuple(b)) | (List(a), List(b)) => a == b,
            (Record(a), Record(b)) => a == b,
            (Set(a), Set(b)) => a == b,
            (Map(a), Map(b)) => a == b,
            (Set(a), Map(b)) | (Map(b), Set(a)) => a.is_empty() && b.is_empty(),
            _ => false,
        }
    }
}

impl Eq for Value {}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// By kind, and then by what is inside.
impl Ord for Value {
    fn cmp(&self, other: &Self) -> Ordering {
        use Value::*;
        match (self, other) {
            (Bool(a), Bool(b)) => a.cmp(b),
            (Int(a), Int(b)) => a.cmp(b),
            (Sym(a), Sym(b)) => a.cmp(b),
            (Variant(a, x), Variant(b, y)) => a.cmp(b).then_with(|| x.cmp(y)),
            (Actor(a, x), Actor(b, y)) => (a, x).cmp(&(b, y)),
            (Tuple(a), Tuple(b)) | (List(a), List(b)) => a.cmp(b),
            (Record(a), Record(b)) => a.cmp(b),
            (Set(a), Set(b)) => a.cmp(b),
            (Map(a), Map(b)) => a.cmp(b),
            // The empty set comes before all other sets.
            (Set(a), Map(b)) if b.is_empty() => a.len().cmp(&0),
            (Map(a), Set(b)) if a.is_empty() => 0.cmp(&b.len()),
            _ => self.kind().cmp(&other.kind()),
        }
    }
}

impl Hash for Value {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.kind().hash(h);
        match self {
            Value::Bool(b) => b.hash(h),
            Value::Int(i) => i.hash(h),
            Value::None => {}
            Value::Sym(s) => s.hash(h),
            Value::Variant(s, x) => (s, x).hash(h),
            Value::Actor(a, c) => (a, c).hash(h),
            Value::Tuple(x) | Value::List(x) => x.hash(h),
            Value::Record(x) => x.hash(h),
            Value::Set(x) => x.hash(h),
            // Without entries, this is the same as a set without values.
            Value::Map(x) => x.hash(h),
        }
    }
}

impl Value {
    /// The place of its kind in the order of all values.
    fn kind(&self) -> isize {
        match self {
            Value::Bool(_) => 0,
            Value::Int(_) => 1,
            Value::None => 2,
            Value::Sym(_) => 3,
            Value::Variant(..) => 4,
            Value::Actor(..) => 5,
            Value::Tuple(_) => 6,
            Value::Record(_) => 7,
            Value::Set(_) => 8,
            Value::Map(m) if m.is_empty() => 8,
            Value::List(_) => 9,
            Value::Map(_) => 10,
        }
    }

    pub fn set(items: impl IntoIterator<Item = Value>) -> Value {
        Value::Set(Arc::new(items.into_iter().collect()))
    }

    pub fn list(items: Vec<Value>) -> Value {
        Value::List(Arc::new(items))
    }

    pub fn tuple(items: Vec<Value>) -> Value {
        Value::Tuple(Arc::new(items))
    }

    pub fn map(items: impl IntoIterator<Item = (Value, Value)>) -> Value {
        Value::Map(Arc::new(items.into_iter().collect()))
    }

    pub fn empty_set() -> Value {
        Value::Set(Arc::new(BTreeSet::new()))
    }
}

/// Names needed to print values.
pub trait Names {
    fn sym(&self, s: Sym) -> &str;
    /// How copy `copy` of actor `actor` is written, e.g. `Phil[2]` or `Server`.
    fn actor_copy(&self, actor: u32, copy: u32) -> String;
    /// The field names of a variant, when it was declared with fields.
    fn variant_fields(&self, variant: Sym) -> Option<&[Sym]>;
    /// The declared name of an actor.
    fn actor_name(&self, actor: u32) -> &str;
}

/// Renders a value the way it would be written in a model.
pub fn show(v: &Value, n: &dyn Names) -> String {
    let mut s = String::new();
    write_value(&mut s, v, n);
    s
}

fn write_value(out: &mut String, v: &Value, n: &dyn Names) {
    match v {
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Int(i) => {
            let _ = write!(out, "{i}");
        }
        Value::None => out.push_str("none"),
        Value::Sym(s) => out.push_str(n.sym(*s)),
        Value::Variant(s, fields) => {
            out.push_str(n.sym(*s));
            out.push('(');
            let names = n.variant_fields(*s);
            for (i, f) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                if let Some(name) = names.and_then(|ns| ns.get(i)) {
                    out.push_str(n.sym(*name));
                    out.push_str(": ");
                }
                write_value(out, f, n);
            }
            out.push(')');
        }
        Value::Actor(a, c) => out.push_str(&n.actor_copy(*a, *c)),
        Value::Tuple(items) => {
            out.push('(');
            for (i, x) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_value(out, x, n);
            }
            if items.len() == 1 {
                out.push(',');
            }
            out.push(')');
        }
        Value::Record(fields) => {
            out.push_str("{ ");
            for (i, (f, x)) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(n.sym(*f));
                out.push_str(": ");
                write_value(out, x, n);
            }
            out.push_str(" }");
        }
        Value::Set(items) => {
            out.push('{');
            for (i, x) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_value(out, x, n);
            }
            out.push('}');
        }
        Value::List(items) => {
            out.push('[');
            for (i, x) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_value(out, x, n);
            }
            out.push(']');
        }
        Value::Map(items) => {
            out.push('{');
            for (i, (k, x)) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_value(out, k, n);
                out.push_str(": ");
                write_value(out, x, n);
            }
            out.push('}');
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Equal values have the same hash and place in the order, and any three
    /// values have one order. `{}` is one value.
    #[test]
    fn order_and_hash_of_all_kinds() {
        let int = Value::Int;
        let mut all = vec![
            Value::Bool(false),
            Value::Bool(true),
            int(-1),
            int(3),
            Value::None,
            Value::Sym(1),
            Value::Sym(2),
            Value::Variant(1, Arc::new(vec![int(1)])),
            Value::Variant(1, Arc::new(vec![int(2)])),
            Value::Variant(2, Arc::new(vec![int(0)])),
            Value::Actor(0, 1),
            Value::Actor(1, 0),
            Value::Actor(1, 1),
            Value::tuple(vec![]),
            Value::tuple(vec![int(1)]),
            Value::Record(Arc::new(vec![(1, int(1))])),
            Value::Record(Arc::new(vec![(1, int(2))])),
            Value::empty_set(),
            Value::set([int(1)]),
            Value::set([Value::empty_set()]),
            Value::list(vec![]),
            Value::list(vec![int(1)]),
            Value::list(vec![Value::empty_set()]),
            Value::map([(int(1), int(1))]),
            Value::map([(int(1), int(2))]),
            Value::map([(int(1), Value::empty_set())]),
        ];
        let hash = |v: &Value| {
            let mut h = std::hash::DefaultHasher::new();
            v.hash(&mut h);
            h.finish()
        };
        for (i, a) in all.iter().enumerate() {
            for (j, b) in all.iter().enumerate() {
                assert_eq!(a == b, i == j, "{a:?} {b:?}");
                assert_eq!(a.cmp(b), i.cmp(&j), "{a:?} {b:?}");
                assert_eq!(a.partial_cmp(b), Some(i.cmp(&j)));
                assert_eq!(hash(a) == hash(b), i == j, "{a:?} {b:?}");
            }
        }
        // The empty map stands where the empty set does.
        let map = || Value::map([]);
        for (with, v) in [
            (map(), Value::empty_set()),
            (Value::set([map()]), Value::set([Value::empty_set()])),
            (
                Value::list(vec![map()]),
                Value::list(vec![Value::empty_set()]),
            ),
        ] {
            assert_eq!((&with, hash(&with)), (&v, hash(&v)));
            for b in &all {
                assert_eq!(with.cmp(b), v.cmp(b), "{with:?} {b:?}");
                assert_eq!(b.cmp(&with), b.cmp(&v), "{with:?} {b:?}");
                assert_eq!((with == *b, *b == with), (v == *b, *b == v));
            }
        }
        all.push(map());
        assert_eq!(
            all.iter().collect::<std::collections::BTreeSet<_>>().len(),
            26
        );
    }
}
