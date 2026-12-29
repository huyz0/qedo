//! How Qedo keeps the values of a type.
//!
//! TLA+ has one kind of function where Qedo has lists, tuples, records and maps. The [`Form`] says
//! which one it is, and depends on the type alone. All code for a term gives its value in the form
//! of its type. Where two terms meet, both are changed into the form of what they have together.

use super::code::*;
use super::names::Locals;
use crate::types::{FunctionOf, Kinds, Name, Plain, TypeId, NOTHING};
use std::rc::Rc;

/// One part for each kind of value.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Form {
    pub bool: bool,
    pub int: bool,
    pub names: bool,
    /// The form of the members.
    pub set: Option<Rc<Form>>,
    pub function: Option<Rc<Function>>,
    /// How many places a map with the keys `1..n` has. Two of them with other lengths are lists
    /// together, so records with such fields are of two kinds.
    pub places: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Function {
    List(Form),
    Tuple(Vec<Form>),
    /// Keys and values.
    Map(Form, Form),
    /// Each has other fields.
    Records(Vec<Rc<Shape>>),
}

/// Why there is no form, or no way from one to the other: a message and a help.
pub type Refused = (&'static str, &'static str);
type Result<T> = std::result::Result<T, Refused>;

pub const MIXED: Refused = (
    "Qedo cannot change these values into the form that they need here",
    "values of several kinds come together in this place, such as lists and records",
);

impl Form {
    pub fn is_nothing(&self) -> bool {
        *self == Form::default()
    }

    pub fn of_set(of: Form) -> Form {
        Form {
            set: Some(Rc::new(of)),
            ..Form::default()
        }
    }

    pub fn of_function(function: Function) -> Form {
        Form {
            function: Some(Rc::new(function)),
            ..Form::default()
        }
    }
}

pub fn form(kinds: &Kinds, id: TypeId) -> Result<Form> {
    let kind = kinds.get(id).clone();
    if kind.is_unknown {
        return Err((
            "Qedo has no values for what this may be",
            "text that is put together, `ToString`, `TLCGet` and the like cannot be imported",
        ));
    }
    if kind.set.is_some() && kind.function.is_some() {
        return Err((
            "this may be a set or a function",
            "Qedo takes the empty set and the empty map as the same value, and TLA+ does not",
        ));
    }
    let set = match &kind.set {
        Some(set) => Some(Rc::new(form(kinds, set.of)?)),
        None => None,
    };
    let function = match &kind.function {
        Some(of) => Some(Rc::new(function(kinds, of)?)),
        None => None,
    };
    let places = kind.function.as_ref().filter(|of| of.is_list);
    let places = places
        .and_then(|of| of.keys.as_ref())
        .map(|keys| keys.len());
    Ok(Form {
        bool: kind.bool != Plain::No,
        int: kind.int != Plain::No,
        names: !kind.names.is_empty(),
        set,
        function,
        places,
    })
}

pub fn function(kinds: &Kinds, of: &FunctionOf) -> Result<Function> {
    let all = |parts: &[TypeId]| -> Result<Vec<_>> {
        parts.iter().map(|part| form(kinds, *part)).collect()
    };
    if let Some(parts) = &of.tuple {
        // Qedo has no type for tuples with one part.
        return Ok(match parts[..] {
            [] => Function::List(Form::default()),
            [one] => Function::List(form(kinds, one)?),
            _ => Function::Tuple(all(parts)?),
        });
    }
    if of.is_list && of.keys.is_none() {
        return Ok(Function::List(form(kinds, of.value)?));
    }
    if let (true, Some(shapes)) = (of.is_record, &of.shapes) {
        if shapes.contains_key(&[][..]) {
            return Err((
                "this may be a record or an empty list",
                "Qedo has no value that is both",
            ));
        }
        let shapes = shapes
            .iter()
            .map(|(names, parts)| Ok(shape(names, all(parts)?)));
        return Ok(Function::Records(shapes.collect::<Result<_>>()?));
    }
    Ok(Function::Map(form(kinds, of.key)?, form(kinds, of.value)?))
}

pub fn shape(names: &Fields, forms: Vec<Form>) -> Rc<Shape> {
    let names = names.clone();
    Rc::new(Shape { names, forms })
}

/// Whether each value that has both forms is the same in both. A kind that only one of them has
/// does not matter.
pub fn is_same(from: &Form, to: &Form) -> bool {
    let set = match (&from.set, &to.set) {
        (Some(from), Some(to)) => is_same(from, to),
        _ => true,
    };
    let function = match (&from.function, &to.function) {
        (Some(from), Some(to)) => match (&**from, &**to) {
            (Function::List(from), Function::List(to)) => is_same(from, to),
            // Tuples of several lengths have the form of a list together.
            (Function::Tuple(from), Function::Tuple(to)) => are_same(from, to),
            (Function::Map(key, value), Function::Map(to_key, to_value)) => {
                is_same(key, to_key) && is_same(value, to_value)
            }
            (Function::Records(from), Function::Records(to)) => {
                let is_same = |own: &Rc<Shape>| {
                    let other = to.iter().find(|other| other.names == own.names);
                    other.is_none_or(|other| are_same(&own.forms, &other.forms))
                };
                from.iter().all(is_same)
            }
            _ => false,
        },
        _ => true,
    };
    set && function
}

/// Whether both have the same kinds of values in the same places, or none yet.
pub fn is_one_kind(a: &Form, b: &Form) -> bool {
    if a.is_nothing() || b.is_nothing() {
        return true;
    }
    let all = |a: &[Form], b: &[Form]| {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| is_one_kind(a, b))
    };
    let sets = match (&a.set, &b.set) {
        (Some(a), Some(b)) => is_one_kind(a, b),
        (a, b) => a == b,
    };
    let functions = match (a.function.as_deref(), b.function.as_deref()) {
        (Some(a), Some(b)) => match (a, b) {
            (Function::List(a), Function::List(b)) => is_one_kind(a, b),
            (Function::Tuple(a), Function::Tuple(b)) => all(a, b),
            (Function::Map(a, to_a), Function::Map(b, to_b)) => {
                is_one_kind(a, b) && is_one_kind(to_a, to_b)
            }
            (Function::Records(a), Function::Records(b)) => {
                let is_like =
                    |a: &Rc<Shape>, b: &Rc<Shape>| a.names == b.names && all(&a.forms, &b.forms);
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| is_like(a, b))
            }
            _ => false,
        },
        (a, b) => a.is_none() && b.is_none(),
    };
    (a.bool, a.int, a.names) == (b.bool, b.int, b.names) && sets && functions
}

fn are_same(from: &[Form], to: &[Form]) -> bool {
    from.iter().zip(to).all(|(from, to)| is_same(from, to))
}

/// How many kinds of values both have.
fn kinds_of_both(from: &Form, to: &Form) -> usize {
    let both = [
        from.bool && to.bool,
        from.int && to.int,
        from.names && to.names,
        from.set.is_some() && to.set.is_some(),
        from.function.is_some() && to.function.is_some(),
    ];
    both.into_iter().filter(|is_there| *is_there).count()
}

/// `code` in another form. Its value has both.
pub fn convert(names: &Locals, code: Code, from: &Form, to: &Form) -> Result<Code> {
    if is_same(from, to) {
        return Ok(code);
    }
    match &*code {
        Node::If([yes, test, no]) => {
            let yes = convert(names, yes.clone(), from, to)?;
            return Ok(choice(
                test.clone(),
                yes,
                convert(names, no.clone(), from, to)?,
            ));
        }
        Node::Def(Callee::Helper(Helper::NoValue), _) => return Ok(code),
        _ => {}
    }
    if kinds_of_both(from, to) > 1 {
        return Err(MIXED);
    }
    if let (Some(from), Some(to)) = (&from.set, &to.set) {
        return members(names, code, from, to);
    }
    let (Some(from), Some(to)) = (&from.function, &to.function) else {
        unreachable!("only sets and functions have several forms");
    };
    match (&**from, &**to) {
        (Function::List(from), _) if from.is_nothing() => Ok(empty(to)),
        (Function::Map(from, _), _) if from.is_nothing() => Ok(empty(to)),
        (Function::List(from), Function::List(to)) => items(names, code, from, to),
        (_, Function::Map(..)) => to_map(names, code, from, to),
        (_, Function::List(to)) => to_list(names, code, from, to),
        (_, Function::Tuple(to)) => bind(names, code, "t", &[], |code| {
            let parts = to.iter().enumerate().map(|(at, to)| {
                let (part, from) = part(code, from, at)?;
                convert(names, part, &from, to)
            });
            Ok(Rc::new(Node::Tuple(parts.collect::<Result<_>>()?)))
        }),
        (_, Function::Records(to)) => {
            let [to] = &to[..] else {
                return Err(MIXED);
            };
            to_record(names, code, from, to)
        }
    }
}

fn empty(to: &Function) -> Code {
    Rc::new(match to {
        Function::List(_) => Node::List(Vec::new()),
        _ => Node::Map(Vec::new()),
    })
}

/// `write` with a name for `code`, if it is too long to stand in several places. It may also use
/// `others`, whose names have to be others.
pub fn bind(
    names: &Locals,
    code: Code,
    word: &str,
    others: &[&Code],
    write: impl FnOnce(&Code) -> Result<Code>,
) -> Result<Code> {
    let is_literal = matches!(
        &*code,
        Node::Tuple(_) | Node::List(_) | Node::Record(..) | Node::Map(_)
    );
    if is_short(&code) || is_literal {
        return write(&code);
    }
    let around: Vec<_> = others.iter().copied().chain([&code]).collect();
    let name = names.fresh(word, &around);
    let body = write(&local(&name))?;
    Ok(with_value(&name, code, body))
}

fn members(names: &Locals, code: Code, from: &Form, to: &Form) -> Result<Code> {
    match &*code {
        Node::Set(items) => {
            let items = items
                .iter()
                .map(|item| convert(names, item.clone(), from, to));
            Ok(Rc::new(Node::Set(items.collect::<Result<_>>()?)))
        }
        Node::Each(Group::Set, None, value, loops) => {
            let value = convert(names, value.clone(), from, to)?;
            Ok(each(Group::Set, None, value, loops.clone()))
        }
        _ => {
            let name = names.fresh("x", &[&code]);
            let value = convert(names, local(&name), from, to)?;
            Ok(each(Group::Set, None, value, vec![over(&name, code)]))
        }
    }
}

fn items(names: &Locals, code: Code, from: &Form, to: &Form) -> Result<Code> {
    match &*code {
        Node::List(items) => {
            let items = items
                .iter()
                .map(|item| convert(names, item.clone(), from, to));
            Ok(Rc::new(Node::List(items.collect::<Result<_>>()?)))
        }
        Node::Each(Group::List, None, value, loops) => {
            let value = convert(names, value.clone(), from, to)?;
            Ok(each(Group::List, None, value, loops.clone()))
        }
        _ => {
            let name = names.fresh("x", &[&code]);
            let value = convert(names, local(&name), from, to)?;
            Ok(each(Group::List, None, value, vec![over(&name, code)]))
        }
    }
}

/// The part of a tuple or a map with the keys `1..n` that stands at a known place, from 0.
fn part(code: &Code, from: &Function, at: usize) -> Result<(Code, Form)> {
    let found = match (&**code, from) {
        (Node::Tuple(items), Function::Tuple(from)) => (items[at].clone(), from[at].clone()),
        (_, Function::Tuple(from)) => (index(code.clone(), int(at as i64)), from[at].clone()),
        (_, Function::Map(_, from)) => (index(code.clone(), int(at as i64 + 1)), from.clone()),
        _ => return Err(MIXED),
    };
    Ok(found)
}

fn to_list(names: &Locals, code: Code, from: &Function, to: &Form) -> Result<Code> {
    if let Function::Tuple(parts) = from {
        return bind(names, code, "t", &[], |code| {
            let parts = (0..parts.len()).map(|at| {
                let (part, from) = part(code, from, at)?;
                convert(names, part, &from, to)
            });
            Ok(Rc::new(Node::List(parts.collect::<Result<_>>()?)))
        });
    }
    let Function::Map(_, from) = from else {
        return Err(MIXED);
    };
    // `{i: e for i in 1..n}` is `[e for i in 1..n]`, as Qedo goes through a set of numbers from the
    // smallest on.
    if let Node::Each(Group::Map, Some(key), value, loops) = &*code {
        if let ([one], Node::Local(name)) = (&loops[..], &**key) {
            let is_range = matches!(&*one.set, Node::Row(Op::To, ends) if *ends[0] == Node::Int(1));
            if is_range && one.test.is_none() && one.names[..] == [name.clone()] {
                let value = convert(names, value.clone(), from, to)?;
                return Ok(each(Group::List, None, value, loops.clone()));
            }
        }
    }
    bind(names, code, "m", &[], |code| {
        let name = names.fresh("i", &[code]);
        let value = index(code.clone(), local(&name));
        let value = convert(names, value, from, to)?;
        let places = range(int(1), call("len", vec![code.clone()]));
        Ok(each(Group::List, None, value, vec![over(&name, places)]))
    })
}

fn to_map(names: &Locals, code: Code, from: &Function, to: &Function) -> Result<Code> {
    let Function::Map(to_key, to) = to else {
        return Err(MIXED);
    };
    match from {
        Function::List(from) => bind(names, code, "l", &[], |code| {
            if let Node::List(items) = &**code {
                let items = items
                    .iter()
                    .zip(1..)
                    .map(|(item, place)| Ok((int(place), convert(names, item.clone(), from, to)?)));
                return Ok(Rc::new(Node::Map(items.collect::<Result<_>>()?)));
            }
            let name = names.fresh("i", &[code]);
            let value = index(code.clone(), add(&local(&name), -1));
            let value = convert(names, value, from, to)?;
            let places = range(int(1), call("len", vec![code.clone()]));
            let loops = vec![over(&name, places)];
            Ok(each(Group::Map, Some(local(&name)), value, loops))
        }),
        Function::Tuple(parts) => bind(names, code, "t", &[], |code| {
            let items = (0..parts.len()).map(|at| {
                let (part, from) = part(code, from, at)?;
                Ok((int(at as i64 + 1), convert(names, part, &from, to)?))
            });
            Ok(Rc::new(Node::Map(items.collect::<Result<_>>()?)))
        }),
        Function::Records(shapes) => {
            let [shape] = &shapes[..] else {
                return Err(MIXED);
            };
            bind(names, code, "r", &[], |code| {
                let items =
                    shape
                        .names
                        .iter()
                        .zip(&shape.forms)
                        .enumerate()
                        .map(|(at, (name, from))| {
                            let key = Rc::new(Node::Name(Name::String(name.clone())));
                            let value = match &**code {
                                Node::Record(_, values) => values[at].clone(),
                                _ => field(code.clone(), name),
                            };
                            Ok((key, convert(names, value, from, to)?))
                        });
                Ok(Rc::new(Node::Map(items.collect::<Result<_>>()?)))
            })
        }
        Function::Map(from_key, from) => match &*code {
            Node::Each(Group::Map, Some(key), value, loops) => {
                let key = convert(names, key.clone(), from_key, to_key)?;
                let value = convert(names, value.clone(), from, to)?;
                Ok(each(Group::Map, Some(key), value, loops.clone()))
            }
            Node::Map(items) => {
                let items = items.iter().map(|(key, value)| {
                    let key = convert(names, key.clone(), from_key, to_key)?;
                    Ok((key, convert(names, value.clone(), from, to)?))
                });
                Ok(Rc::new(Node::Map(items.collect::<Result<_>>()?)))
            }
            _ => bind(names, code, "m", &[], |code| {
                let name = names.fresh("k", &[code]);
                let key = convert(names, local(&name), from_key, to_key)?;
                let value = convert(names, index(code.clone(), local(&name)), from, to)?;
                let keys = call("keys", vec![code.clone()]);
                Ok(each(Group::Map, Some(key), value, vec![over(&name, keys)]))
            }),
        },
    }
}

fn to_record(names: &Locals, code: Code, from: &Function, to: &Rc<Shape>) -> Result<Code> {
    bind(names, code, "r", &[], |code| {
        let parts = to
            .names
            .iter()
            .zip(&to.forms)
            .enumerate()
            .map(|(at, (name, form))| {
                let (value, from) = match from {
                    Function::Map(_, value) => {
                        let key = Rc::new(Node::Name(Name::String(name.clone())));
                        let item = match &**code {
                            Node::Map(items) => items.iter().find(|(own, _)| *own == key),
                            _ => None,
                        };
                        let item = item.map(|(_, item)| item.clone());
                        let item = item.unwrap_or_else(|| index(code.clone(), key));
                        (item, value.clone())
                    }
                    Function::Records(shapes) => {
                        let shape = shapes
                            .iter()
                            .find(|own| own.names == to.names)
                            .ok_or(MIXED)?;
                        let value = match &**code {
                            Node::Record(_, values) => values[at].clone(),
                            _ => field(code.clone(), name),
                        };
                        (value, shape.forms[at].clone())
                    }
                    _ => return Err(MIXED),
                };
                convert(names, value, &from, form)
            });
        let parts = parts.collect::<Result<_>>()?;
        Ok(Rc::new(Node::Record(to.clone(), parts)))
    })
}

/// Whether no value has both types, and whether TLC could tell them apart. It stops with a mistake
/// when it compares a number with a set, but a model value is just another value.
pub fn are_apart(kinds: &Kinds, a: TypeId, b: TypeId) -> Option<bool> {
    let (one, other) = (kinds.get(a), kinds.get(b));
    if a == NOTHING || b == NOTHING {
        return Some(false);
    }
    let is_same_kind = (one.bool != Plain::No && other.bool != Plain::No)
        || (one.int != Plain::No && other.int != Plain::No)
        || (!one.names.is_empty() && !other.names.is_empty())
        || (one.set.is_some() && other.set.is_some())
        || (one.function.is_some() && other.function.is_some())
        || one.is_unknown
        || other.is_unknown;
    let has_model = |names: &std::collections::BTreeSet<Name>| {
        names.iter().any(|name| matches!(name, Name::Model(_)))
    };
    match is_same_kind {
        true => None,
        false => Some(has_model(&one.names) || has_model(&other.names)),
    }
}

/// Whether two values of these types differ for sure, since they are other names or have such parts.
/// Qedo does not accept such a comparison.
pub fn never_equal(kinds: &Kinds, a: TypeId, b: TypeId) -> bool {
    let (one, other) = (kinds.get(a), kinds.get(b));
    if one.is_unknown || other.is_unknown {
        return false;
    }
    let is_same_plain = (one.bool != Plain::No && other.bool != Plain::No)
        || (one.int != Plain::No && other.int != Plain::No)
        || !one.names.is_disjoint(&other.names)
        || (one.set.is_some() && other.set.is_some());
    let differ = |one: &FunctionOf, other: &FunctionOf| {
        let (Some(one), Some(other)) = (&one.tuple, &other.tuple) else {
            return false;
        };
        let mut both = one.iter().zip(other.iter());
        one.len() != other.len() || both.any(|(a, b)| never_equal(kinds, *a, *b))
    };
    let functions = one.function.as_ref().zip(other.function.as_ref());
    !is_same_plain && functions.is_none_or(|(one, other)| differ(one, other))
}

/// Whether a value that is written out is never one of the type `of`, as [`never_equal`].
pub fn is_never(kinds: &Kinds, code: &Code, of: TypeId) -> bool {
    let kind = kinds.get(of);
    match &**code {
        Node::Name(name) => !kind.names.contains(name),
        Node::Tuple(items) => {
            let parts = kind.function.as_ref().and_then(|of| of.tuple.as_ref());
            parts.is_some_and(|parts| {
                let mut both = items.iter().zip(parts.iter());
                items.len() != parts.len() || both.any(|(item, of)| is_never(kinds, item, *of))
            })
        }
        _ => false,
    }
}
