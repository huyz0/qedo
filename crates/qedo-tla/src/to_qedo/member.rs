//! `x \in S` and `S \subseteq T`, where the right side may be a set without end.

use super::code::*;
use super::expr::{Arg, Bound, Env, Writer, Written};
use super::form::{form, is_same, kinds_of, never_equal, stops, Function};
use super::share::if_else;
use super::uses::{row_of_sets, Sets};
use crate::flat::FlatBody;
use crate::names::{Names as Binder, *};
use crate::types::find::Out;
use crate::types::{Constant, Name, Plain, Question, TypeId, NOTHING};
use std::collections::BTreeSet;
use std::rc::Rc;

impl<'a> Writer<'a> {
    /// `left \in right` and the like.
    pub fn about_sets(
        &mut self,
        name: &str,
        left: Written,
        right: &'a Term,
        at: &'a Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let code = match name {
            "\\in" => self.member(left, right, at, env)?,
            "\\notin" => not(&self.member(left, right, at, env)?),
            _ if self.is_like(Sets::Large, right, env) => {
                let Some(_) = self.find.kinds.set_in(left.of) else {
                    return Ok(self.no_value(NOTHING));
                };
                self.each_member(left, at, env, |writer, value, env| {
                    writer.member(value, right, at, env)
                })?
            }
            _ => {
                let right = self.write(right, env)?;
                return self.between_sets(name, left, right, at, env);
            }
        };
        Ok(self.truth(code))
    }

    /// The same, if both sides have a value.
    pub fn between_sets(
        &mut self,
        name: &str,
        left: Written,
        right: Written,
        at: &Term,
        env: &Env,
    ) -> Out<Written> {
        let kinds = &self.find.kinds;
        let is_set = |of| kinds.set_in(of).is_some();
        if !is_set(right.of) || (name == "\\subseteq" && !is_set(left.of)) {
            return Ok(self.no_value(NOTHING));
        }
        let code = match name {
            "\\subseteq" => {
                let both = self.set_of_both(left.of, right.of);
                let left = self.to(left, both, at, env)?;
                row(Op::Subset, left, self.to(right, both, at, env)?)
            }
            _ => {
                let found = self.is_in(left, right, at, env)?;
                if name == "\\in" {
                    found
                } else {
                    not(&found)
                }
            }
        };
        Ok(self.truth(code))
    }

    /// Sets with the members of both.
    pub fn set_of_both(&mut self, a: TypeId, b: TypeId) -> TypeId {
        let kinds = &mut self.find.kinds;
        let (a, b) = (kinds.member(a), kinds.member(b));
        let both = kinds.join(a, b);
        kinds.set(both)
    }

    /// `value in set`
    fn is_in(&mut self, value: Written, set: Written, at: &Term, env: &Env) -> Out<Code> {
        let member = self.find.kinds.member(set.of);
        if member == NOTHING {
            // The empty set, but the value may still be a mistake.
            let is_place = matches!(
                &*set.code,
                Node::Symbol(_) | Node::Local(_) | Node::Field(..) | Node::Row(Op::To, _)
            );
            let set = match is_place {
                // Its type says nothing about the members, so Qedo could refuse to compare them.
                // The places of a list without items are no numbers for TLA+.
                true => Rc::new(Node::Set(Vec::new())),
                false => set.code,
            };
            return Ok(row(Op::In, value.code, set));
        }
        if stops(&self.find.kinds, value.of, member) {
            return Ok(self.no_value(NOTHING).code);
        }
        if never_equal(&self.find.kinds, value.of, member) {
            return Ok(truth(false));
        }
        let both = self.find.kinds.join(value.of, member);
        let sets = self.find.kinds.set(both);
        let kind = self.find.kinds.get(value.of).clone();
        let [_, others @ ..] = kinds_of(&kind);
        let is_bool = !others.contains(&true);
        let names = &kind.names;
        let value = self.to(value, both, at, env)?;
        let mut set = self.to(set, sets, at, env)?;
        if let Node::Set(items) = &*set {
            // Qedo does not compare with a name that this never is, as in `x \in DOMAIN r`.
            let is_never =
                |item: &Code| matches!(&**item, Node::Name(name) if !names.contains(name));
            let mut items = items.clone();
            items.retain(|item| !is_never(item));
            if items.is_empty() {
                return Ok(truth(false));
            }
            if let [one] = &items[..] {
                return Ok(row(Op::Equal, value, one.clone()));
            }
            set = Rc::new(Node::Set(items));
        }
        let is_bools = *set == Node::Set(vec![truth(false), truth(true)]);
        if is_bools && is_bool && is_short(&value) {
            return Ok(truth(true));
        }
        if let Node::Call("powerset", args) = &*set {
            return Ok(row(Op::Subset, value, args[0].clone()));
        }
        Ok(row(Op::In, value, set))
    }

    /// `all x in set: test(x)`
    fn each_member(
        &mut self,
        set: Written,
        at: &'a Term,
        env: &Env<'a>,
        test: impl FnOnce(&mut Self, Written, &Env<'a>) -> Out<Code>,
    ) -> Out<Code> {
        let of = self.find.kinds.member(set.of);
        if of == NOTHING {
            // The empty set.
            return Ok(truth(true));
        }
        self.all_in("x", set.code, of, at, env, test)
    }

    /// The two sides of `S \cap Nat` or `S \ Nat`, if only the second is a set without end.
    pub fn with_endless(&self, term: &'a Term, env: &Env<'a>) -> Option<(&'a Term, &'a Term)> {
        let TermKind::Op(op, args) = &*term.kind else {
            return None;
        };
        let [a, b] = &args[..] else {
            return None;
        };
        let is_endless = |set| self.is_endless(set, env);
        match op.name {
            "\\cap" | "\\" if is_endless(b) && !is_endless(a) => Some((a, b)),
            "\\cap" if is_endless(a) && !is_endless(b) => Some((b, a)),
            _ => None,
        }
    }

    /// The members of `set` that are in `other`, or those that are not.
    pub fn filtered(
        &mut self,
        set: Written,
        other: &'a Term,
        is_in: bool,
        at: &'a Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let own = self.find.kinds.member(set.of);
        if self.find.kinds.set_in(set.of).is_none() {
            return Ok(self.no_value(NOTHING));
        }
        if own == NOTHING {
            return Ok(set);
        }
        self.form(own, at, env)?;
        let name = self.local("x", env);
        let value = Written {
            code: local(&name),
            of: own,
        };
        let inner = env.with(LocalId(u32::MAX), Bound::Value(value.clone()));
        let test = self.member(value, other, at, &inner)?;
        let test = if is_in { test } else { not(&test) };
        let mut loops = vec![over(&name, set.code)];
        if *test != Node::Bool(true) {
            loops[0].test = Some(test);
        }
        let code = each(Group::Set, None, local(&name), loops);
        Ok(Written { code, of: set.of })
    }

    fn all_in(
        &mut self,
        word: &str,
        set: Code,
        of: TypeId,
        at: &'a Term,
        env: &Env<'a>,
        test: impl FnOnce(&mut Self, Written, &Env<'a>) -> Out<Code>,
    ) -> Out<Code> {
        self.form(of, at, env)?;
        let name = self.local(word, env);
        let code = local(&name);
        let value = Written { code, of };
        let mut inner = env.clone();
        inner
            .names
            .push((LocalId(u32::MAX), Bound::Value(value.clone())));
        let test = test(self, value, &inner)?;
        Ok(match &*test {
            Node::Bool(true) => test,
            _ => find("all", vec![over(&name, set)], test),
        })
    }

    /// `value \in set`
    pub fn member(
        &mut self,
        value: Written,
        set: &'a Term,
        at: &'a Term,
        env: &Env<'a>,
    ) -> Out<Code> {
        let is_endless = self.is_endless(set, env);
        if value.of == NOTHING {
            return Ok(value.code);
        }
        if let TermKind::Set(items) = &*set.kind {
            return self.is_one_of(value, items, set, env);
        }
        if !self.is_like(Sets::Large, set, env) || self.is_direct(&value, set, env)? {
            let set = self.write(set, env)?;
            return match self.find.kinds.set_in(set.of) {
                Some(_) => self.is_in(value, set, at, env),
                None => Ok(self.no_value(NOTHING).code),
            };
        }
        if !is_short(&value.code) {
            // A name for the value, which is needed in several places.
            let of = value.of;
            let one = std::rc::Rc::new(Node::Set(vec![value.code]));
            return self.all_in("v", one, of, at, env, |writer, value, env| {
                writer.member(value, set, at, env)
            });
        }
        if let Some(code) = self.by_kinds(&value, set, at, env)? {
            return Ok(code);
        }
        let kind = self.find.kinds.get(value.of).clone();
        let mut only = kind.as_ref().clone();
        match &*set.kind {
            TermKind::Local(id, _) => {
                let Some(Bound::Endless(outer, _)) = env.get(*id).cloned() else {
                    unreachable!("only such a set has no end");
                };
                let inner = self.with_all(&outer.env, env, set)?;
                self.member(value, outer.term, at, &inner)
            }
            TermKind::Use { def, args, .. } => {
                let flat = &self.spec.defs[def.at()];
                let body = match &flat.body {
                    FlatBody::Term(body) => body,
                    _ => match &*flat.name {
                        "Seq" => return self.is_list_of(value, &args[0], at, env),
                        "Nat" | "Int" => {
                            if kind.int == Plain::No {
                                return self.never_there(&kind, set, env);
                            }
                            only.int = Plain::No;
                            if !self.is_nothing(only) {
                                return Err(self.mixed(set, env));
                            }
                            return Ok(match &*flat.name {
                                "Nat" => row(Op::AtLeast, value.code, int(0)),
                                _ => truth(true),
                            });
                        }
                        _ => return Err(self.endless(set, env)),
                    },
                };
                let args = args.iter().map(Arg::Term).collect();
                let inner = self.inside(set, *def, args, env)?;
                self.member(value, body, at, &inner)
            }
            TermKind::Word("STRING") => {
                let is_string = |name: &Name| matches!(name, Name::String(_));
                if !kind.names.iter().any(is_string) {
                    return self.never_there(&kind, set, env);
                }
                only.names = Default::default();
                if !self.is_nothing(only) || !kind.names.iter().all(is_string) {
                    return Err(self.mixed(set, env));
                }
                Ok(truth(true))
            }
            TermKind::Op(op, args) if op.name == "SUBSET" => {
                if kind.set.is_none() {
                    return self.never_there(&kind, set, env);
                }
                only.set = None;
                if !self.is_nothing(only) {
                    return Err(self.mixed(set, env));
                }
                self.each_member(value, at, env, |writer, value, env| {
                    writer.member(value, &args[0], at, env)
                })
            }
            TermKind::Op(op, args) if op.name == "UNION" => match &*args[0].kind {
                TermKind::Set(sets) => {
                    let sets = sets.iter();
                    let tests = sets.map(|set| self.member(value.clone(), set, at, env));
                    Ok(join(Op::Or, tests.collect::<Out<_>>()?))
                }
                TermKind::Each { value: own, bounds } => {
                    let mut inner = env.clone();
                    let bound = Bound::Value(value.clone());
                    inner.names.push((LocalId(u32::MAX), bound));
                    let (loops, _) = self.loops(bounds, &mut inner)?;
                    Ok(find("some", loops, self.member(value, own, at, &inner)?))
                }
                _ => Err(self.endless(set, env)),
            },
            TermKind::Op(..) => {
                let (first, rest) = row_of_sets(set);
                let mut is_large = self.is_like(Sets::Large, first, env);
                let mut code = self.member(value.clone(), first, at, env)?;
                for (name, set) in rest {
                    let next = self.member(value.clone(), set, at, env)?;
                    // TLC asks a set that it can list first, so `1 \in STRING \cup {1}` is true.
                    let is_next_large = self.is_like(Sets::Large, set, env);
                    let is_first = is_large && !is_next_large;
                    is_large |= is_next_large;
                    code = match name {
                        "\\cup" if is_first => join(Op::Or, vec![next, code]),
                        "\\cup" => join(Op::Or, vec![code, next]),
                        "\\cap" => join(Op::And, vec![code, next]),
                        _ => join(Op::And, vec![code, not(&next)]),
                    };
                }
                Ok(code)
            }
            TermKind::Filter { names, set, test } => {
                let first = self.member(value.clone(), set, at, env)?;
                let mut inner = env.clone();
                match names {
                    Binder::Each(names) => {
                        inner.names.push((names[0], Bound::Value(value)));
                    }
                    Binder::Tuple(names) => {
                        for (id, place) in names.iter().zip(1..) {
                            let part = self.part(value.clone(), place, at, env)?;
                            inner.names.push((*id, Bound::Value(part)));
                        }
                    }
                }
                let test = self.condition(test, &inner)?;
                Ok(join(Op::And, vec![first, test]))
            }
            TermKind::If([test, yes, no]) => {
                let test = self.condition(test, env)?;
                let yes = self.member(value.clone(), yes, at, env)?;
                Ok(choice(test, yes, self.member(value, no, at, env)?))
            }
            TermKind::Let { body, .. } => self.member(value, body, at, env),
            TermKind::Product(_) | TermKind::Records(_) | TermKind::Functions(..)
                if kind.function.is_none() =>
            {
                self.never_there(&kind, set, env)
            }
            TermKind::Product(sets) => {
                let is_tuple = |of: &crate::types::FunctionOf| {
                    of.tuple
                        .as_ref()
                        .is_some_and(|parts| parts.len() == sets.len())
                };
                only.function = None;
                let is_tuple = kind.function.as_ref().is_some_and(is_tuple);
                if !self.is_nothing(only) || (!is_tuple && !is_endless) {
                    return self.whole(value, set, is_endless, at, env);
                }
                let mut tests = Vec::new();
                if !is_tuple {
                    let places = (1..=sets.len() as i64).map(Constant::Int);
                    match self.has_keys(&value, places, at, env)? {
                        Some(test) => tests.push(test),
                        None => return Ok(truth(false)),
                    }
                }
                for (set, place) in sets.iter().zip(1..) {
                    let part = self.part(value.clone(), place, at, env)?;
                    tests.push(self.member(part, set, at, env)?);
                }
                Ok(join(Op::And, tests))
            }
            TermKind::Records(fields) => {
                only.function = None;
                if !self.is_nothing(only) {
                    return self.whole(value, set, is_endless, at, env);
                }
                let mut names: Vec<_> = fields.iter().map(|(name, _)| name.clone()).collect();
                names.sort();
                let function = kind.function.as_ref();
                let mut tests = Vec::new();
                match function.and_then(|of| of.records().cloned()) {
                    Some(shapes) if !shapes.contains_key(&names[..]) => return Ok(truth(false)),
                    Some(shapes) if shapes.len() == 1 => {}
                    None if is_endless => {
                        let names = names.into_iter().map(Name::String);
                        match self.has_keys(&value, names.map(Constant::Name), at, env)? {
                            Some(test) => tests.push(test),
                            None => return Ok(truth(false)),
                        }
                    }
                    _ => return self.whole(value, set, is_endless, at, env),
                }
                for (name, set) in fields {
                    let key = self.name(Name::String(name.clone()));
                    let part = self.index(value.clone(), key, at, env)?;
                    tests.push(self.member(part, set, at, env)?);
                }
                Ok(join(Op::And, tests))
            }
            TermKind::Functions(from, into) => {
                only.function = None;
                let (true, Some(of)) = (self.is_nothing(only), kind.function.clone()) else {
                    return self.whole(value, set, is_endless, at, env);
                };
                let mut tests = Vec::new();
                let domain = self.domain(value.clone(), at, env)?;
                if self.is_endless(from, env) {
                    // No function in Qedo has so many keys.
                    return Ok(truth(false));
                }
                let from = self.set(from, env)?;
                let known = self.find.kinds.set_in(from.of).and_then(|set| set.exact);
                if known.is_none() || known != of.keys {
                    tests.push(self.equal(domain.clone(), from, at, env)?);
                }
                let key = self.find.kinds.member(domain.of);
                tests.push(
                    self.all_in("k", domain.code, key, at, env, |writer, key, env| {
                        let part = writer.index(value, key, at, env)?;
                        writer.member(part, into, at, env)
                    })?,
                );
                Ok(join(Op::And, tests))
            }
            _ => Err(self.endless(set, env)),
        }
    }

    /// `value \in set` for a value of several kinds, which asks first which one it is.
    fn by_kinds(
        &mut self,
        value: &Written,
        set: &'a Term,
        at: &'a Term,
        env: &Env<'a>,
    ) -> Out<Option<Code>> {
        let parts = self.find.kinds.parts_to_ask(value.of);
        if parts.len() < 2 {
            return Ok(None);
        }
        let mut found: Option<Code> = None;
        // Those that need no question come last.
        for (part, question) in parts.into_iter().rev() {
            let own = Written {
                code: value.code.clone(),
                of: part,
            };
            let code = self.member(own, set, at, env)?;
            let Some(rest) = found else {
                found = Some(code);
                continue;
            };
            let test = self.is_part(value, (part, question), at, env)?;
            found = Some(if_else(&code, &test, &rest));
        }
        Ok(found)
    }

    /// The test that `question` stands for, which is about the kind `of`.
    pub fn is_part(
        &mut self,
        value: &Written,
        (of, question): (TypeId, Question),
        at: &Term,
        env: &Env,
    ) -> Out<Code> {
        let is_one_of = |code: Code, answers: Vec<Code>| match &answers[..] {
            [one] => row(Op::Equal, code, one.clone()),
            _ => row(Op::In, code, Rc::new(Node::Set(answers))),
        };
        let all = |names: &BTreeSet<Name>| {
            let names = names.iter().map(|name| Rc::new(Node::Name(name.clone())));
            names.collect()
        };
        let code = &value.code;
        Ok(match &question {
            Question::Names(names) => is_one_of(code.clone(), all(names)),
            Question::Bool => is_one_of(code.clone(), vec![truth(false), truth(true)]),
            Question::Field(name, names) => is_one_of(field(code.clone(), name), all(names)),
            Question::Fields(first) => {
                let form = self.form(of, at, env)?;
                let Some(Function::Records(shapes)) = form.function.as_deref() else {
                    unreachable!("only records have fields");
                };
                let shape = shapes[0].clone();
                let first = first.iter();
                let mut tests: Vec<_> = first
                    .map(|(path, names)| {
                        is_one_of(path.iter().fold(code.clone(), field), all(names))
                    })
                    .collect();
                let own = shape.names.iter().map(|name| field(code.clone(), name));
                let own = Rc::new(Node::Record(shape.clone(), own.collect()));
                tests.push(row(Op::Equal, code.clone(), own));
                join(Op::And, tests)
            }
        })
    }

    /// `write` for each kind of record that `value` can be, as in [`Writer::each_part`].
    pub fn each_record(
        &mut self,
        value: Written,
        found: TypeId,
        others: &[&Code],
        at: &Term,
        env: &Env,
        write: impl FnMut(&mut Self, Written) -> Out<Written>,
    ) -> Out<Option<Written>> {
        let parts = self.find.kinds.records_to_ask(value.of);

        self.each_part(parts, value, found, others, at, env, write)
    }

    /// `write` for each of the `parts` of a value, with a value of the type `found`. `None` if there
    /// is only one, or if no question can tell them apart. `others` are the texts that `write` uses.
    #[allow(clippy::too_many_arguments)]
    pub fn each_part(
        &mut self,
        parts: Vec<(TypeId, Question)>,
        value: Written,
        found: TypeId,
        others: &[&Code],
        at: &Term,
        env: &Env,
        mut write: impl FnMut(&mut Self, Written) -> Out<Written>,
    ) -> Out<Option<Written>> {
        if parts.len() < 2 {
            return Ok(None);
        }
        let name = match is_short(&value.code) {
            true => None,
            false => {
                let around: Vec<_> = others.iter().copied().chain([&value.code]).collect();
                Some(self.locals.fresh("r", &around))
            }
        };
        let own = Written {
            code: name.as_ref().map_or(value.code.clone(), local),
            of: value.of,
        };
        let mut all: Option<Code> = None;
        for (of, question) in parts.into_iter().rev() {
            let code = own.code.clone();
            let part = write(self, Written { code, of })?;
            let part = self.to(part, found, at, env)?;
            all = Some(match all {
                None => part,
                Some(rest) => choice(self.is_part(&own, (of, question), at, env)?, part, rest),
            });
        }
        let code = all.expect("there are two");
        let code = match name {
            Some(name) => with_value(&name, value.code, code),
            None => code,
        };
        Ok(Some(Written { code, of: found }))
    }

    /// `value \in {a, b}`, without the members that are never this value. Qedo refuses to compare
    /// with them. TLC goes from left to right, up to one that it can't compare with.
    fn is_one_of(
        &mut self,
        value: Written,
        items: &'a [Term],
        at: &'a Term,
        env: &Env<'a>,
    ) -> Out<Code> {
        let mut member = NOTHING;
        let mut left = Vec::new();
        let mut has_end = false;
        for item in items {
            let item = self.write(item, env)?;
            has_end |= stops(&self.find.kinds, value.of, item.of);
            if !has_end && !never_equal(&self.find.kinds, value.of, item.of) {
                member = self.find.kinds.join(member, item.of);
                left.push(item);
            }
        }
        let end = match has_end {
            true => self.no_value(NOTHING).code,
            false => truth(false),
        };
        if let (true, false) = (left.is_empty(), items.is_empty()) {
            return Ok(end);
        }
        let codes = left.into_iter().map(|item| self.to(item, member, at, env));
        let code = Rc::new(Node::Set(codes.collect::<Out<_>>()?));
        let of = self.find.kinds.set(member);
        let found = self.is_in(value, Written { code, of }, at, env)?;
        Ok(join(Op::Or, vec![found, end]))
    }

    /// Whether the keys of a function are these, or nothing if they never are.
    fn has_keys(
        &mut self,
        value: &Written,
        keys: impl Iterator<Item = Constant>,
        at: &Term,
        env: &Env,
    ) -> Out<Option<Code>> {
        if self.find.kinds.function_in(value.of).is_none() {
            return Ok(Some(self.no_value(NOTHING).code));
        }
        let keys: std::collections::BTreeSet<_> = keys.collect();
        let domain = self.domain(value.clone(), at, env)?;
        let known = self.find.kinds.set_in(domain.of);
        if let Some(known) = known.and_then(|set| set.exact) {
            return Ok((*known == keys).then(|| truth(true)));
        }
        let codes = keys.iter().map(|key| match key {
            Constant::Int(number) => int(*number),
            Constant::Name(name) => Rc::new(Node::Name(name.clone())),
            _ => unreachable!("a key is a place or the name of a field"),
        });
        let code = Rc::new(Node::Set(codes.collect()));
        let of = self.find.kinds.constant(&Constant::Set(keys.into()));
        let test = self.equal(domain, Written { code, of }, at, env)?;
        Ok((*test != Node::Bool(false)).then_some(test))
    }

    /// Whether Qedo can ask for the value in the set `[S -> T]` or `SUBSET S` without listing its
    /// members.
    fn is_direct(&mut self, value: &Written, set: &'a Term, env: &Env<'a>) -> Out<bool> {
        let is_large = |set| self.is_like(Sets::Large, set, env);
        let is_direct = match &*set.kind {
            TermKind::Op(op, args) => op.name == "SUBSET" && !is_large(&args[0]),
            TermKind::Functions(from, into) => {
                let own = form(&self.find.kinds, value.of);
                let function = own.ok().and_then(|own| own.function);
                let is_map = matches!(function.as_deref(), Some(Function::Map(..)));
                is_map && !is_large(from) && !is_large(into)
            }
            _ => false,
        };
        if !is_direct {
            return Ok(false);
        }
        // The set must not get another form, since Qedo would list it for that.
        let of = self.type_of(set, env)?;
        let kinds = &mut self.find.kinds;
        let member = kinds.member(of);
        let both = kinds.join(value.of, member);
        let forms = form(kinds, member).and_then(|own| Ok(is_same(&own, &form(kinds, both)?)));
        // Values that are never the same need no look at the set.
        Ok(never_equal(kinds, value.of, member) || forms.unwrap_or(false))
    }

    /// The answer if a value of this kind is never in `set`, which has no name that is a model value.
    /// Only for such a name TLC says so, else it stops.
    fn never_there(&mut self, kind: &crate::types::Type, set: &Term, env: &Env) -> Out<Code> {
        let is_one = kinds_of(kind).into_iter().filter(|is| *is).count() == 1;
        if !is_one {
            return Err(self.mixed(set, env));
        }
        let is_model = |name: &Name| matches!(name, Name::Model(_));
        Ok(match kind.names.iter().any(is_model) {
            true => truth(false),
            false => self.no_value(NOTHING).code,
        })
    }

    fn is_nothing(&mut self, kind: crate::types::Type) -> bool {
        kind == crate::types::Type::default()
    }

    /// The part of a tuple at a place, from 1.
    fn part(&mut self, value: Written, place: i64, at: &Term, env: &Env) -> Out<Written> {
        let key = Written {
            code: int(place),
            of: self.find.kinds.int(Plain::One(place)),
        };
        self.index(value, key, at, env)
    }

    fn whole(
        &mut self,
        value: Written,
        set: &'a Term,
        is_endless: bool,
        at: &'a Term,
        env: &Env<'a>,
    ) -> Out<Code> {
        if is_endless {
            return Err(self.mixed(set, env));
        }
        let set = self.set(set, env)?;
        self.is_in(value, set, at, env)
    }

    fn mixed(&self, set: &Term, env: &Env) -> Box<Problem> {
        let message = "the value that may be in this set can be of several kinds";
        let help = "Qedo can only look into it if all its values are of one kind";
        self.problem(set, env, message, help)
    }

    /// `value \in Seq(S)`
    fn is_list_of(
        &mut self,
        value: Written,
        set: &'a Term,
        at: &'a Term,
        env: &Env<'a>,
    ) -> Out<Code> {
        let kind = self.find.kinds.get(value.of).clone();
        let mut only = kind.as_ref().clone();
        let Some(of) = only.function.take() else {
            return self.never_there(&kind, at, env);
        };
        if !self.is_nothing(only) {
            return Err(self.mixed(at, env));
        }
        let own = self.form(value.of, at, env)?;
        let mut tests = Vec::new();
        let items = match own.function.as_deref() {
            Some(Function::Records(_)) => return Ok(truth(false)),
            Some(Function::Map(..)) => {
                if !of.is_list {
                    let keys = self.domain(value.clone(), at, env)?;
                    let len = call("len", vec![value.code.clone()]);
                    let number = self.find.kinds.number();
                    let places = Written {
                        code: range(int(1), len),
                        of: self.find.kinds.set(number),
                    };
                    tests.push(self.equal(keys, places, at, env)?);
                }
                call("values", vec![value.code])
            }
            _ => {
                let list = self.find.kinds.list(of.value);
                self.to(value, list, at, env)?
            }
        };
        tests.push(
            self.all_in("x", items, of.value, at, env, |writer, value, env| {
                writer.member(value, set, at, env)
            })?,
        );
        Ok(join(Op::And, tests))
    }

    /// The names of `own`, for a set without end that is written out at `term`. Those of `env` cannot
    /// be used, but they may stand in the code, so that new ones have to be others.
    pub fn with_all(&mut self, own: &Env<'a>, env: &Env<'a>, term: &Term) -> Out<Env<'a>> {
        let hidden = env.names.iter();
        let hidden = hidden.map(|(_, bound)| (LocalId(u32::MAX), bound.clone()));
        Ok(Env {
            level: self.next_level(own.level.max(env.level), term, env)?,
            names: hidden.chain(own.names.iter().cloned()).collect(),
            ..own.clone()
        })
    }
}
