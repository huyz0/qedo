//! What the operators of TLA+ and of its standard modules are in Qedo.

use super::code::*;
use super::expr::{Arg, Env, Writer, Written};
use super::form::{bind, Form, Function, MIXED};
use crate::names::*;
use crate::types::find::Out;
use crate::types::{Constant, Name, Plain, TypeId, NOTHING};
use std::rc::Rc;

/// The operators on two numbers that Qedo has too.
const NUMBERS: &[(&str, Op)] = &[
    ("+", Op::Plus),
    ("-", Op::Minus),
    ("*", Op::Times),
    ("%", Op::Mod),
    ("..", Op::To),
    ("<", Op::Less),
    (">", Op::Greater),
    ("<=", Op::AtMost),
    (">=", Op::AtLeast),
];

impl<'a> Writer<'a> {
    /// An operator whose arguments are all values.
    pub fn operator(
        &mut self,
        name: &str,
        args: Vec<Written>,
        at: &Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let types: Vec<_> = args.iter().map(|arg| arg.of).collect();
        let found = self.find.kinds.operator(name, &types);
        let mut args = args.into_iter();
        let mut next = || args.next().expect("an operator has its arguments");
        let has = |writer: &Self, is_there: fn(&crate::types::Type) -> bool| {
            types.iter().all(|of| is_there(writer.find.kinds.get(*of)))
        };
        let has_numbers = has(self, |kind| kind.int != Plain::No);
        let has_sets = has(self, |kind| kind.set.is_some());
        let has_functions = has(self, |kind| kind.function.is_some());
        if let Some((_, op)) = NUMBERS.iter().find(|(own, _)| *own == name) {
            if !has_numbers {
                return Ok(self.no_value(found));
            }
            let code = row(*op, next().code, next().code);
            return Ok(Written { code, of: found });
        }
        let code = match name {
            "/\\" | "\\/" | "=>" | "<=>" | "~" => {
                if !has(self, |kind| kind.bool != Plain::No) {
                    // The left side may decide alone.
                    let mut items = args.map(|arg| match self.find.kinds.get(arg.of).bool {
                        Plain::No => no_value(),
                        _ => arg.code,
                    });
                    let first = items.next().expect("an operator has its arguments");
                    let code = match (name, items.next()) {
                        ("/\\", Some(other)) => join(Op::And, vec![first, other]),
                        ("\\/", Some(other)) => join(Op::Or, vec![first, other]),
                        ("=>", Some(other)) => row(Op::Implies, first, other),
                        ("<=>", Some(other)) => row(Op::Equal, first, other),
                        _ => not(&first),
                    };
                    return Ok(Written { code, of: found });
                }
                match name {
                    "/\\" => join(Op::And, vec![next().code, next().code]),
                    "\\/" => join(Op::Or, vec![next().code, next().code]),
                    "=>" => row(Op::Implies, next().code, next().code),
                    "<=>" => row(Op::Equal, next().code, next().code),
                    _ => not(&next().code),
                }
            }
            "=" => self.equal(next(), next(), at, env)?,
            "#" => {
                let code = self.equal(next(), next(), at, env)?;
                not(&code)
            }
            "-." => {
                if !has_numbers {
                    return Ok(self.no_value(found));
                }
                let code = next().code;
                match &*code {
                    Node::Int(number) => int(-number),
                    _ => Rc::new(Node::Minus(code)),
                }
            }
            "\\div" => {
                if !has_numbers {
                    return Ok(self.no_value(found));
                }
                let (a, b) = (next(), next());
                let is_simple =
                    self.is_natural(&a) && matches!(self.find.kinds.get(b.of).int, Plain::One(1..));
                match is_simple {
                    true => row(Op::Divide, a.code, b.code),
                    false => helper(Helper::Divide, vec![a.code, b.code]),
                }
            }
            "^" => {
                if !has_numbers {
                    return Ok(self.no_value(found));
                }
                helper(Helper::Power, vec![next().code, next().code])
            }
            "\\cup" | "\\cap" | "\\" => {
                if !has_sets {
                    return Ok(self.no_value(found));
                }
                let (a, b) = (next(), next());
                let both = self.set_of_both(a.of, b.of);
                let own = self.form(both, at, env)?;
                let (a, b) = (self.to(a, both, at, env)?, self.to(b, both, at, env)?);
                let op = match name {
                    "\\cup" => Op::Union,
                    "\\cap" => Op::Both,
                    _ => Op::Minus,
                };
                // `1..3 | {5}` would be read as `1..(3 | {5})`, which the brackets are for.
                return self.fit(row(op, a, b), &own, found, at, env);
            }
            "SUBSET" => {
                if !has_sets {
                    return Ok(self.no_value(found));
                }
                let set = next();
                let own = Form::of_set(self.form(set.of, at, env)?);
                let code = call("powerset", vec![set.code]);
                return self.fit(code, &own, found, at, env);
            }
            "UNION" => {
                let sets = next();
                let inner = self.find.kinds.member(sets.of);
                if !has_sets {
                    return Ok(self.no_value(found));
                }
                if self.find.kinds.set_in(inner).is_none() {
                    // There is no set in it, so nothing is in all of them.
                    let of = found;
                    let code = Rc::new(Node::Set(Vec::new()));
                    return Ok(match inner == NOTHING {
                        true => Written { code, of },
                        false => self.no_value(of),
                    });
                }
                let own = self.form(inner, at, env)?;
                let (set, mut loops) = match &*sets.code {
                    Node::Each(Group::Set, None, value, loops) => (value.clone(), loops.clone()),
                    _ => {
                        let set = self.local("s", env);
                        (local(&set), vec![over(&set, sets.code.clone())])
                    }
                };
                let one = self.locals.fresh("x", &[&set, &sets.code]);
                loops.push(over(&one, set));
                let code = each(Group::Set, None, local(&one), loops);
                return self.fit(code, &own, found, at, env);
            }
            "DOMAIN" => {
                if !has_functions {
                    return Ok(self.no_value(found));
                }
                return self.domain(next(), at, env);
            }
            "Len" => {
                let list = next();
                let known = self.find.kinds.known(list.of);
                if let Some(Constant::Name(Name::String(text))) = known {
                    // TLC counts as Java does.
                    int(text.encode_utf16().count() as i64)
                } else if self.find.kinds.has_strings(list.of) {
                    return Err(self.text(at, env));
                } else if !has_functions {
                    return Ok(self.no_value(found));
                } else {
                    let own = self.form(list.of, at, env)?;
                    match own.function.as_deref() {
                        Some(Function::Tuple(parts)) => int(parts.len() as i64),
                        Some(Function::Records(_)) => return Ok(self.no_value(found)),
                        // Its keys may be others than `1..n`, and then it has no length.
                        Some(Function::Map(..)) => {
                            let list = self.list(list, NOTHING, at, env)?;
                            call("len", vec![list.expect("it has functions").code])
                        }
                        _ => call("len", vec![list.code]),
                    }
                }
            }
            "Head" => {
                let list = self.list(next(), NOTHING, at, env)?;
                let Some(list) = list else {
                    return Ok(self.no_value(found));
                };
                let of = self.find.kinds.function_in(list.of);
                let of = of.expect("it is a list").value;
                let own = self.form(of, at, env)?;
                return self.fit(call("first", vec![list.code]), &own, found, at, env);
            }
            "Tail" => match self.list(next(), NOTHING, at, env)? {
                Some(list) => call("rest", vec![list.code]),
                None => return Ok(self.no_value(found)),
            },
            "Append" => {
                let (list, item) = (next(), next());
                let Some(list) = self.list(list, item.of, at, env)? else {
                    return Ok(self.no_value(found));
                };
                let of = self.find.kinds.function_in(list.of);
                let item = self.to(item, of.expect("it is a list").value, at, env)?;
                match &*list.code {
                    Node::List(items) => {
                        let items = items.iter().cloned().chain([item]);
                        Rc::new(Node::List(items.collect()))
                    }
                    _ => call("append", vec![list.code, item]),
                }
            }
            "\\o" => {
                let (a, b) = (next(), next());
                let more = self.find.kinds.function_in(b.of);
                let Some(more) = more.map(|of| of.value) else {
                    return Ok(self.no_value(found));
                };
                let Some(a) = self.list(a, more, at, env)? else {
                    return Ok(self.no_value(found));
                };
                let b = self.to(b, a.of, at, env)?;
                row(Op::Plus, a.code, b)
            }
            "SubSeq" => {
                let (list, from, to) = (next(), next(), next());
                let numbers = [from.of, to.of].map(|of| self.find.kinds.get(of).int);
                let list = self.list(list, NOTHING, at, env)?;
                let (Some(list), false) = (list, numbers.contains(&Plain::No)) else {
                    return Ok(self.no_value(found));
                };
                let code = bind(
                    &self.locals,
                    list.code,
                    "l",
                    &[&from.code, &to.code],
                    |list| {
                        let name = self.locals.fresh("i", &[list, &from.code, &to.code]);
                        let places = call("range", vec![add(&from.code, -1), to.code.clone()]);
                        let item = index(list.clone(), local(&name));
                        Ok(each(Group::List, None, item, vec![over(&name, places)]))
                    },
                );
                code.map_err(|no| self.refused(at, env, no))?
            }
            "Cardinality" => match has_sets {
                true => call("len", vec![next().code]),
                false => return Ok(self.no_value(found)),
            },
            "IsFiniteSet" => truth(true),
            "TLCEval" => return Ok(next()),
            ":>" => {
                let (key, value) = (next(), next());
                let Some(of) = self.find.kinds.function_in(found) else {
                    return Ok(self.no_value(found));
                };
                let own = Function::Map(self.form(of.key, at, env)?, self.form(of.value, at, env)?);
                let key = self.to(key, of.key, at, env)?;
                let value = self.to(value, of.value, at, env)?;
                let code = Rc::new(Node::Map(vec![(key, value)]));
                return self.fit(code, &Form::of_function(own), found, at, env);
            }
            "@@" => {
                if !has_functions {
                    return Ok(self.no_value(found));
                }
                return self.merge(next(), next(), found, at, env);
            }
            _ => return Err(self.not_yet(name, at, env)),
        };
        Ok(Written { code, of: found })
    }

    pub fn not_yet(&self, name: &str, at: &Term, env: &Env) -> Box<Problem> {
        let help = match name {
            "RandomSubset" | "RandomSetOfSubsets" | "TestRandomSetOfSubsets" => {
                "TLC takes other values in each run; write the whole set, so that Qedo checks each of \
                 its members"
            }
            "TLCGet" | "TLCGetOrDefault" | "TLCGetAndSet" => {
                "this is about the run of TLC, not about the model"
            }
            "ChiSquare" | "Integrate" => "Qedo has only whole numbers",
            _ if standard::is_outside(name) => {
                "a model for Qedo has no texts and sees no files; write the value that it needs"
            }
            _ => "write what it means in another way",
        };
        self.problem(at, env, &format!("Qedo cannot import `{name}`"), help)
    }

    fn text(&self, at: &Term, env: &Env) -> Box<Problem> {
        let help = "Qedo has no text, only names that stand for themselves";
        self.problem(at, env, "this takes a text apart", help)
    }

    /// Whether a number is certainly not below zero.
    fn is_natural(&self, number: &Written) -> bool {
        fn is_natural(code: &Code) -> bool {
            match &**code {
                Node::Int(number) => *number >= 0,
                Node::Call("len", _) => true,
                Node::Row(Op::Plus | Op::Times | Op::Divide, items) => items.iter().all(is_natural),
                _ => false,
            }
        }
        matches!(self.find.kinds.get(number.of).int, Plain::One(0..)) || is_natural(&number.code)
    }

    /// `value` as a list that has room for items of the type `more`. `None` if it is none.
    fn list(&mut self, value: Written, more: TypeId, at: &Term, env: &Env) -> Out<Option<Written>> {
        if self.find.kinds.has_strings(value.of) {
            return Err(self.text(at, env));
        }
        let Some(of) = self.find.kinds.function_in(value.of) else {
            return Ok(None);
        };
        let all = self.find.kinds.join(of.value, more);
        let of = self.find.kinds.list(all);
        let code = self.to(value, of, at, env)?;
        Ok(Some(Written { code, of }))
    }

    /// `DOMAIN f`
    pub fn domain(&mut self, value: Written, at: &Term, env: &Env) -> Out<Written> {
        let found = self.find.kinds.operator("DOMAIN", &[value.of]);
        let own = self.form(value.of, at, env)?;
        let code = match own.function.as_deref() {
            Some(Function::List(_)) => range(int(1), call("len", vec![value.code])),
            Some(Function::Tuple(parts)) => range(int(1), int(parts.len() as i64)),
            Some(Function::Map(key, _)) => {
                let own = Form::of_set(key.clone());
                return self.fit(call("keys", vec![value.code]), &own, found, at, env);
            }
            Some(Function::Records(shapes)) => {
                let [shape] = &shapes[..] else {
                    let write = |writer: &mut Self, value| writer.domain(value, at, env);
                    let all = self.each_record(value, found, &[], at, env, write)?;
                    return all.ok_or_else(|| self.refused(at, env, MIXED));
                };
                let names = shape.names.iter();
                let names = names.map(|name| self.name(Name::String(name.clone())).code);
                Rc::new(Node::Set(names.collect()))
            }
            None => return Ok(self.no_value(found)),
        };
        Ok(Written { code, of: found })
    }

    /// `f @@ g`: all of `f`, and of `g` what `f` does not have.
    fn merge(
        &mut self,
        f: Written,
        g: Written,
        found: TypeId,
        at: &Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let kinds = &mut self.find.kinds;
        let (Some(a), Some(b)) = (kinds.function_in(f.of), kinds.function_in(g.of)) else {
            return Ok(self.no_value(found));
        };
        let to = self.form(found, at, env)?;
        if let Some(Function::Records(shapes)) = to.function.as_deref() {
            // Each value can be of another kind then.
            let ([shape], Some(keys)) = (&shapes[..], &a.keys) else {
                return Err(self.refused(at, env, MIXED));
            };
            // Parts of `g` that nobody sees must not go wrong.
            let is_seen =
                |name: &Rc<str>| !keys.contains(&Constant::Name(Name::String(name.clone())));
            if let (Node::Record(own, first), Node::Record(rest, second)) = (&*f.code, &*g.code) {
                let mut hidden = rest
                    .names
                    .iter()
                    .zip(second)
                    .filter(|(name, _)| !is_seen(name));
                if hidden.all(|(_, value)| is_short(value)) {
                    let parts = shape.names.iter().map(|name| {
                        let (from, values) = if is_seen(name) {
                            (rest, second)
                        } else {
                            (own, first)
                        };
                        let place = from.names.iter().position(|own| own == name);
                        values[place.expect("one of them has it")].clone()
                    });
                    return Ok(Written {
                        code: Rc::new(Node::Record(shape.clone(), parts.collect())),
                        of: found,
                    });
                }
            }
            let mut inner = env.clone();
            let (f, one) = self.with_name(f, "f", &inner);
            inner
                .names
                .push((LocalId(u32::MAX), super::expr::Bound::Value(f.clone())));
            let (g, other) = self.with_name(g, "g", &inner);
            let mut parts = Vec::new();
            for name in shape.names.iter() {
                let key = Name::String(name.clone());
                let from = match keys.contains(&Constant::Name(key.clone())) {
                    true => &f,
                    false => &g,
                };
                let key = self.name(key);
                parts.push(self.index(from.clone(), key, at, env)?.code);
            }
            let record = Written {
                code: Rc::new(Node::Record(shape.clone(), parts)),
                of: found,
            };
            return Ok(one.around(other.around(record)));
        }
        let key = self.find.kinds.join(a.key, b.key);
        let value = self.find.kinds.join(a.value, b.value);
        let own = Function::Map(self.form(key, at, env)?, self.form(value, at, env)?);
        let own = Form::of_function(own);
        let mut both = Vec::new();
        for map in [f, g] {
            let from = self.form(map.of, at, env)?;
            let code = super::form::convert(&self.locals, map.code, &from, &own);
            both.push(code.map_err(|no| self.refused(at, env, no))?);
        }
        let g = both.pop().expect("there are two");
        let f = both.pop().expect("there are two");
        if let (Node::Map(first), Node::Map(rest)) = (&*f, &*g) {
            // `1 :> 2 @@ 3 :> 4`, if the keys are certainly not the same.
            let is_known = |key: &Code| matches!(&**key, Node::Int(_) | Node::Name(_));
            let mut all = first.iter().chain(rest);
            if all.clone().all(|(key, _)| is_known(key)) {
                let mut items: Vec<(Code, Code)> = Vec::new();
                all.by_ref().for_each(|(key, value)| {
                    if !items.iter().any(|(own, _)| own == key) {
                        items.push((key.clone(), value.clone()));
                    }
                });
                return self.fit(Rc::new(Node::Map(items)), &own, found, at, env);
            }
        }
        let code = bind(&self.locals, f, "f", &[&g.clone()], |f| {
            bind(&self.locals, g, "g", &[f], |g| {
                let name = self.locals.fresh("k", &[f, g]);
                let key = local(&name);
                let one = |map: &Code| match &**map {
                    Node::Map(items) if items.len() == 1 => Some(items[0].clone()),
                    _ => None,
                };
                // One key does not need a map of its own.
                let keys = |map: &Code| match one(map) {
                    Some((key, _)) => Rc::new(Node::Set(vec![key])),
                    None => call("keys", vec![map.clone()]),
                };
                let test = match one(f) {
                    Some((own, _)) => row(Op::Equal, key.clone(), own),
                    None => row(Op::In, key.clone(), f.clone()),
                };
                let [first, rest] = [f, g].map(|map| match one(map) {
                    Some((_, value)) => value,
                    None => index(map.clone(), key.clone()),
                });
                let value = choice(test, first, rest);
                let keys = row(Op::Union, keys(f), keys(g));
                Ok(each(Group::Map, Some(key), value, vec![over(&name, keys)]))
            })
        });
        let code = code.map_err(|no| self.refused(at, env, no))?;
        self.fit(code, &own, found, at, env)
    }

    fn is_text(&mut self, arg: &Arg<'a>, env: &Env<'a>) -> Out<bool> {
        let of = match arg {
            Arg::Term(term) => self.type_of(term, env)?,
            Arg::Value(value) => value.of,
            Arg::Endless(..) => return Ok(false),
        };
        Ok(self.find.kinds.has_strings(of))
    }

    /// An operator of a standard module.
    pub fn library(
        &mut self,
        name: &str,
        args: Vec<Arg<'a>>,
        term: &'a Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let mut args = args;
        match name {
            // Such a text is an order to TLC, as in `TLCSet("exit", TRUE)`.
            "TLCSet" if self.is_text(&args[0], env)? => {
                let help =
                    "`TLCSet` with a text is an order to TLC itself. To end a search early, \
                            add a `CONSTRAINT`";
                let message = "Qedo has no such order";
                return Err(self.problem(term, env, message, help));
            }
            "Nat" | "Int" | "Real" | "Seq" => return Err(self.endless(term, env)),
            // What is printed or kept may be a text that Qedo has no value for.
            "PrintT" | "TLCSet" | "JsonSerialize" | "ndJsonSerialize" | "IOSerialize"
            | "CBORSerialize" | "CSVWrite" | "CSVWriteRecord" => {
                self.effects.insert("ignored_output");
                return Ok(self.truth(truth(true)));
            }
            "Print" => {
                self.effects.insert("ignored_output");
                return self.value(args.remove(1), env);
            }
            "RandomElement" => {
                self.effects.insert("random_element");
                let set = self.value(args.remove(0), env)?;
                let of = self.find.kinds.member(set.of);
                let name = self.locals.fresh("sample", &[&set.code]);
                // Evaluate a reproducible sample for each call, including
                // different iterations of a recursive graph generator.
                let list = each(
                    Group::List,
                    None,
                    local(&name),
                    vec![over(&name, set.code.clone())],
                );
                let mut seed = int((term.span.start as i64 + 1) % 32749);
                for (_, bound) in &env.names {
                    let super::expr::Bound::Value(v) = bound else {
                        continue;
                    };
                    let kind = self.find.kinds.get(v.of);
                    let Some(salt) = sample_salt(kind, v.code.clone()) else {
                        continue;
                    };
                    let sum = row(Op::Plus, seed, row(Op::Mod, salt, int(32749)));
                    seed = row(Op::Mod, row(Op::Times, sum, int(16807)), int(32749));
                }
                let offset = row(Op::Mod, seed, call("len", vec![set.code]));
                let code = index(list, offset);
                return Ok(Written { code, of });
            }
            "Assert" => {
                let test = self.value(args.remove(0), env)?;
                let test = match self.find.kinds.get(test.of).bool {
                    Plain::No => no_value(),
                    _ => test.code,
                };
                return Ok(self.truth(choice(test, truth(true), no_value())));
            }
            "SelectSeq" => {
                let Arg::Term(test) = args.remove(1) else {
                    unreachable!("an operator is no value");
                };
                let test = self.closure(test, env);
                let list = self.value(args.remove(0), env)?;
                let list = self.list(list, NOTHING, term, env)?;
                let Some(list) = list else {
                    return Ok(self.no_value(NOTHING));
                };
                let of = self.find.kinds.function_in(list.of);
                let of = of.expect("it is a list").value;
                self.form(of, term, env)?;
                let name = self.local("x", env);
                let code = local(&name);
                let item = Written {
                    code: code.clone(),
                    of,
                };
                let mut inner = env.clone();
                let bound = super::expr::Bound::Value(item.clone());
                inner.names.push((LocalId(u32::MAX), bound));
                let test = self.apply(&test, vec![Arg::Value(item)], term, &inner)?;
                let mut own = over(&name, list.code);
                own.test = Some(test.code);
                return Ok(Written {
                    code: each(Group::List, None, code, vec![own]),
                    of: list.of,
                });
            }
            _ => {}
        }
        let args = self.values(args, env)?;
        self.operator(name, args, term, env)
    }
}

/// Only use a salt when every possible value supports the same operation.
fn sample_salt(kind: &crate::types::Type, code: Code) -> Option<Code> {
    use Plain::No;
    match (
        kind.set.as_ref(),
        kind.function.as_ref(),
        kind.int,
        kind.bool,
        kind.names.len(),
    ) {
        (Some(_), None, No, No, 0) => Some(call("len", vec![code])),
        (None, None, Plain::One(_) | Plain::Any, No, 0) => Some(code),
        (None, None, No, No, 1..=32) => {
            Some(kind.names.iter().enumerate().fold(int(0), |rest, (i, n)| {
                choice(
                    row(Op::Equal, code.clone(), Rc::new(Node::Name(n.clone()))),
                    int(i as i64),
                    rest,
                )
            }))
        }
        _ => None,
    }
}

#[test]
fn samples_only_use_unambiguous_values() {
    use crate::types::{Kinds, NOTHING};
    let mut kinds = Kinds::default();
    let integer = kinds.int(Plain::Any);
    let set = kinds.set(integer);
    let boolean = kinds.bool(Plain::Any);
    let function = kinds.tuple(&[integer]);
    let mut names = NOTHING;
    for i in 0..33 {
        let name = kinds.name(Name::String(i.to_string().into()));
        names = kinds.join(names, name);
        assert_eq!(sample_salt(kinds.get(names), int(1)).is_some(), i < 32);
    }
    let name = kinds.name(Name::String("test".into()));
    assert_eq!(sample_salt(kinds.get(integer), int(1)), Some(int(1)));
    assert_eq!(
        sample_salt(kinds.get(set), int(1)),
        Some(call("len", vec![int(1)]))
    );
    for a in [integer, set, name] {
        for b in [integer, set, name, boolean, function] {
            if a != b {
                let mixed = kinds.join(a, b);
                assert_eq!(sample_salt(kinds.get(mixed), int(1)), None);
            }
        }
    }
    for ty in [NOTHING, boolean, function] {
        assert_eq!(sample_salt(kinds.get(ty), int(1)), None);
    }
}
