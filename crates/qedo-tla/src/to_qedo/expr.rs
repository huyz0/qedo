//! Writes the terms of a flat model as expressions of Qedo.
//!
//! The code for a term always gives its value in the form of its type, see [`super::form`].

use super::code::*;
use super::form::{convert, form, never_equal, shape, stops, Form, Function, Refused};
use super::names::{clean, Global, Locals};
use crate::enabled::Enabled;
use crate::flat::Spec;
use crate::names::{Bound as TlaBound, Names as Binder, *};
use crate::types::find::{Find, Location, Meaning, Out};
use crate::types::{number, Constant, Name, Plain, TypeId, NOTHING};
use crate::write_out::problem_at;
use qedo_core::span::Span;
use std::cell::OnceCell;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

/// How deep the code for a long row of operators may get.
const MAX_DEPTH: usize = 50;

/// How many keys before another one in an `EXCEPT` may be the same key. The value of each has those
/// of all before it in its text.
const MAX_KEYS: usize = 6;

/// The code for a term, and its type.
#[derive(Clone, Debug)]
pub struct Written {
    pub code: Code,
    pub of: TypeId,
}

/// What a name stands for in the text that is written.
#[derive(Clone)]
pub enum Bound<'a> {
    Value(Written),
    /// An operator that is an argument.
    Term(Rc<Closure<'a>>),
    /// A set without end, such as `Nat`. It is written out where it is used.
    Endless(Rc<Closure<'a>>, TypeId),
    /// The name of a recursive function in its own text: the definition for its values, and what
    /// that gets before the key.
    Itself(usize, Vec<Written>, TypeId),
}

/// A term from another place, with the names around it.
pub struct Closure<'a> {
    pub term: &'a Term,
    pub env: Env<'a>,
}

/// The names around a term, and where it stands.
#[derive(Clone)]
pub struct Env<'a> {
    pub names: Vec<(LocalId, Bound<'a>)>,
    pub place: Location,
    /// The definition whose text this is, if it is not written out in another one.
    pub case: Option<CaseKey>,
    /// How many texts of definitions and operators around this are written out.
    pub level: usize,
}

impl<'a> Env<'a> {
    pub fn get(&self, id: LocalId) -> Option<&Bound<'a>> {
        let found = self.names.iter().rev().find(|(name, _)| *name == id);
        found.map(|(_, bound)| bound)
    }

    pub fn with(&self, id: LocalId, bound: Bound<'a>) -> Env<'a> {
        let mut env = self.clone();
        env.names.push((id, bound));
        env
    }
}

/// An argument.
pub enum Arg<'a> {
    Term(&'a Term),
    Value(Written),
    /// A set without end from another place.
    Endless(Rc<Closure<'a>>, TypeId),
}

/// A definition in Qedo.
#[derive(Debug)]
pub struct Def {
    /// Its name in TLA+.
    pub name: String,
    pub params: Vec<(Rc<str>, TypeId)>,
    /// `None` until it is written.
    pub body: Option<Code>,
    pub found: TypeId,
    /// One with the same text, which is used instead.
    pub same: Option<usize>,
    /// Whether it has no parameters in TLA+, as most names of a `LET`.
    pub is_value: bool,
    /// Whether it needs names around it, as in a `LET` of a definition with parameters.
    pub is_inside: bool,
    /// Where it is in TLA+.
    pub place: Option<Place>,
}

/// A definition that needs a text.
pub struct Waiting<'a> {
    pub at: usize,
    pub term: &'a Term,
    pub env: Env<'a>,
    /// If it is for the values of a function, its keys with the sets that they have to be in, and
    /// the names around these.
    pub keys: Vec<(Written, &'a Term)>,
    pub outer: Option<Env<'a>>,
}

/// A case of a definition, whether it is the one for the values of a function, and the
/// definitions of the functions around it that it uses.
pub type CaseKey = (usize, bool, Vec<usize>);

/// A name for a long value that is needed in several places.
pub struct Around(Option<(Rc<str>, Code)>);

impl Around {
    pub fn nothing() -> Around {
        Around(None)
    }

    /// `found` with the value of the name.
    pub fn around(self, found: Written) -> Written {
        let Some((name, value)) = self.0 else {
            return found;
        };
        Written {
            code: with_value(&name, value, found.code),
            of: found.of,
        }
    }
}

pub struct Writer<'a> {
    pub effects: std::collections::BTreeSet<&'static str>,
    pub spec: &'a Spec,
    pub find: Find<'a>,
    pub enabled: &'a Enabled,
    pub global: Global,
    pub defs: Vec<Def>,
    pub cases: HashMap<CaseKey, usize>,
    pub given: HashMap<DefId, usize>,
    /// The definition that is written now, and those that are not written yet.
    pub writing: Option<usize>,
    pub waiting: Vec<Waiting<'a>>,
    /// How many texts of definitions and operators have been written out where they are used.
    pub written_out: usize,
    /// All kinds of records, with what the types of their fields are together.
    pub records: Vec<(Rc<Shape>, Vec<TypeId>)>,
    /// All names that parameters and loops have somewhere.
    pub locals: Rc<Locals>,
    /// Names that are compared or stand in one place are of one type. The set of each name.
    pub groups: HashMap<Name, usize>,
    pub members: Vec<Vec<Name>>,
    pub forms: HashMap<TypeId, Form>,
    /// For definitions about a step, the one that looks back from the state after it.
    pub backs: HashMap<usize, usize>,
    /// Whether `'` is allowed now.
    pub in_step: bool,
    /// For each definition, whether it is about a step.
    pub steps: OnceCell<Vec<bool>>,
}

impl<'a> Writer<'a> {
    pub fn new(spec: &'a Spec, find: Find<'a>, enabled: &'a Enabled) -> Writer<'a> {
        let global = Global::new(spec);
        let locals = Rc::new(Locals::new(&global.taken));
        Writer {
            effects: Default::default(),
            spec,
            find,
            enabled,
            global,
            defs: Vec::new(),
            cases: HashMap::new(),
            given: HashMap::new(),
            writing: None,
            waiting: Vec::new(),
            written_out: 0,
            records: Vec::new(),
            locals,
            groups: HashMap::new(),
            members: Vec::new(),
            forms: HashMap::new(),
            backs: HashMap::new(),
            in_step: false,
            steps: OnceCell::new(),
        }
    }

    // --- mistakes ---

    pub fn problem(&self, at: &Term, env: &Env, message: &str, help: &str) -> Box<Problem> {
        self.problem_at(at.span, env, message, help)
    }

    fn problem_at(&self, span: Span, env: &Env, message: &str, help: &str) -> Box<Problem> {
        let file = env.place.file;
        Box::new(problem_at(self.spec, Place { file, span }, message, help))
    }

    pub fn refused(&self, at: &Term, env: &Env, (message, help): Refused) -> Box<Problem> {
        self.problem(at, env, message, help)
    }

    // --- types and forms ---

    /// The type of a term, as step 7 finds it.
    pub fn type_of(&mut self, term: &'a Term, env: &Env<'a>) -> Out<TypeId> {
        let names = self.meanings(env);
        self.find
            .ask(&names, env.place, term, |find| find.type_of(term))
    }

    pub fn meanings(&mut self, env: &Env<'a>) -> Vec<(LocalId, Meaning)> {
        let names = env.names.iter();
        names
            .map(|(id, bound)| (*id, self.meaning(bound)))
            .collect()
    }

    pub fn meaning(&mut self, bound: &Bound<'a>) -> Meaning {
        match bound {
            Bound::Value(Written { of, .. }) | Bound::Endless(_, of) | Bound::Itself(_, _, of) => {
                Meaning::Value(*of)
            }
            Bound::Term(outer) => {
                let names = self.meanings(&outer.env);
                Meaning::Term(self.find.term(outer.term, &names, outer.env.place))
            }
        }
    }

    pub fn form(&mut self, of: TypeId, at: &Term, env: &Env) -> Out<Form> {
        if let Some(form) = self.forms.get(&of) {
            return Ok(form.clone());
        }
        if self.find.kinds.is_too_deep {
            let help = "Qedo needs a type for them, so write it with fewer brackets";
            return Err(self.problem(at, env, "this has too many values inside of values", help));
        }
        let found = form(&self.find.kinds, of).map_err(|no| self.refused(at, env, no))?;
        self.forms.insert(of, found.clone());
        self.note(of);
        Ok(found)
    }

    /// Of a type that is one kind of record.
    fn shape(&mut self, of: TypeId, at: &Term, env: &Env) -> Out<Rc<Shape>> {
        let form = self.form(of, at, env)?;
        let Some(Function::Records(shapes)) = form.function.as_deref() else {
            unreachable!("this is a record");
        };
        Ok(shapes[0].clone())
    }

    /// Remembers the names and the records in a type.
    fn note(&mut self, of: TypeId) {
        let kind = self.find.kinds.get(of).clone();
        let mut names = kind.names.iter();
        if let Some(first) = names.next() {
            let first = self.group(first);
            for name in names {
                let other = self.group(name);
                let first = self.groups[&self.members[first][0].clone()];
                if other != first {
                    let moved = std::mem::take(&mut self.members[other]);
                    for name in &moved {
                        self.groups.insert(name.clone(), first);
                    }
                    self.members[first].extend(moved);
                }
            }
        }
        let mut inside: Vec<_> = kind.set.iter().map(|set| set.of).collect();
        if let Some(function) = &kind.function {
            let shapes = function.records();
            match &shapes {
                None => inside.push(function.key),
                Some(shapes) => {
                    for (names, parts) in shapes.iter() {
                        inside.extend(&**parts);
                        let kinds = &mut self.find.kinds;
                        let forms = parts.iter().map(|part| form(kinds, *part));
                        let Ok(forms) = forms.collect::<Result<Vec<_>, _>>() else {
                            continue;
                        };
                        let own = shape(names, forms);
                        let known = self.records.iter().position(|(shape, _)| *shape == own);
                        let at = known.unwrap_or(self.records.len());
                        if at == self.records.len() {
                            self.records.push((own, parts.to_vec()));
                        }
                        // The parts have to be of one type then.
                        for (old, new) in self.records[at].1.iter_mut().zip(&**parts) {
                            *old = kinds.join(*old, *new);
                            inside.push(*old);
                        }
                    }
                }
            }
            // The values of a record each have their own type.
            inside.extend(shapes.is_none().then_some(function.value));
            inside.extend(function.tuple.iter().flat_map(|parts| parts.iter()));
        }
        for of in inside {
            if self.forms.contains_key(&of) {
                continue;
            }
            if let Ok(found) = form(&self.find.kinds, of) {
                self.forms.insert(of, found);
                self.note(of);
            }
        }
    }

    pub fn group(&mut self, name: &Name) -> usize {
        let next = self.members.len();
        let group = *self.groups.entry(name.clone()).or_insert(next);
        if group == next {
            self.members.push(vec![name.clone()]);
        }
        group
    }

    /// `code` has the form `own`, and gets the one of the type `of`.
    pub fn fit(
        &mut self,
        code: Code,
        own: &Form,
        of: TypeId,
        at: &Term,
        env: &Env,
    ) -> Out<Written> {
        let to = self.form(of, at, env)?;
        let code = convert(&self.locals, code, own, &to).map_err(|no| self.refused(at, env, no))?;
        Ok(Written { code, of })
    }

    /// The code of `value` in the form of the type `to`.
    pub fn to(&mut self, value: Written, to: TypeId, at: &Term, env: &Env) -> Out<Code> {
        let own = self.form(value.of, at, env)?;
        let form = self.form(to, at, env)?;
        let no = match convert(&self.locals, value.code.clone(), &own, &form) {
            Ok(code) => return Ok(code),
            Err(no) => no,
        };
        // Each kind of value may have a way of its own.
        let parts = self.find.kinds.parts_to_ask(value.of);
        let write = |writer: &mut Self, part: Written| {
            let code = writer.to(part, to, at, env)?;
            Ok(Written { code, of: to })
        };
        let found = self.each_part(parts, value, to, &[], at, env, write)?;
        let found = found.ok_or_else(|| self.refused(at, env, no))?;
        Ok(found.code)
    }

    pub fn truth(&mut self, code: Code) -> Written {
        Written {
            code,
            of: self.find.kinds.truth(),
        }
    }

    pub fn no_value(&mut self, of: TypeId) -> Written {
        Written {
            code: no_value(),
            of,
        }
    }

    // --- names ---

    /// A name for a parameter or a loop that nothing in `env` uses.
    pub fn local(&mut self, word: &str, env: &Env) -> Rc<str> {
        fn codes<'b>(bound: &'b Bound, all: &mut Vec<&'b Code>) {
            match bound {
                Bound::Value(value) => all.push(&value.code),
                Bound::Term(outer) | Bound::Endless(outer, _) => {
                    let names = outer.env.names.iter();
                    names.for_each(|(_, bound)| codes(bound, all));
                }
                Bound::Itself(_, args, _) => all.extend(args.iter().map(|arg| &arg.code)),
            }
        }
        let mut used = Vec::new();
        for (_, bound) in &env.names {
            codes(bound, &mut used);
        }
        self.locals.fresh(&clean(word), &used)
    }

    pub fn name_of(&self, id: LocalId) -> Rc<str> {
        self.spec.locals[id.at()].name.clone()
    }

    /// Names for the members of a set.
    pub fn members(
        &mut self,
        names: &Binder,
        set: &Written,
        at: &Term,
        env: &mut Env<'a>,
    ) -> Out<(Vec<Loop>, Vec<Written>)> {
        let of = self.find.kinds.member(set.of);
        self.form(of, at, env)?;
        let (mut loops, mut all) = (Vec::new(), Vec::new());
        match names {
            Binder::Each(names) => {
                for id in names {
                    let name = self.local(&self.name_of(*id), env);
                    let code = local(&name);
                    let value = Written { code, of };
                    env.names.push((*id, Bound::Value(value.clone())));
                    loops.push(over(&name, set.code.clone()));
                    all.push(value);
                }
            }
            Binder::Tuple(names) => {
                let words: Vec<_> = names.iter().map(|id| self.name_of(*id)).collect();
                let word = words.concat();
                let name = self.local(if word.len() < 12 { &word } else { "t" }, env);
                let code = local(&name);
                let tuple = Written { code, of };
                loops.push(over(&name, set.code.clone()));
                // The name is taken from now on, also if no name in the tuple is used.
                let mut parts = Vec::new();
                for (id, place) in names.iter().zip(1..) {
                    let of = self.find.kinds.int(Plain::One(place));
                    let key = Written {
                        code: int(place),
                        of,
                    };
                    let part = self.index(tuple.clone(), key, at, env)?;
                    parts.push((*id, Bound::Value(part)));
                }
                env.names.extend(parts);
                all.push(tuple);
            }
        }
        Ok((loops, all))
    }

    /// The loops for some names, which are new in `env`. All sets come first, as none of them can
    /// use these names.
    pub fn loops(
        &mut self,
        bounds: &'a [TlaBound],
        env: &mut Env<'a>,
    ) -> Out<(Vec<Loop>, Vec<Written>)> {
        let mut sets = Vec::new();
        for bound in bounds {
            sets.push(self.set(&bound.set, env)?);
        }
        let (mut loops, mut all) = (Vec::new(), Vec::new());
        for (bound, set) in bounds.iter().zip(sets) {
            let (own, names) = self.members(&bound.names, &set, &bound.set, env)?;
            loops.extend(own);
            all.extend(names);
        }
        // `all a in S: all b in S: …` is `all a, b in S: …`.
        let mut merged: Vec<Loop> = Vec::new();
        for own in loops {
            match merged.last_mut() {
                Some(last) if last.set == own.set => last.names.extend(own.names),
                _ => merged.push(own),
            }
        }
        Ok((merged, all))
    }

    /// A term that has to be a set whose members can be listed.
    pub fn set(&mut self, term: &'a Term, env: &Env<'a>) -> Out<Written> {
        let set = self.write(term, env)?;
        Ok(match self.find.kinds.get(set.of).set {
            Some(_) => set,
            None => self.no_value(set.of),
        })
    }

    // --- terms ---

    pub fn write(&mut self, term: &'a Term, env: &Env<'a>) -> Out<Written> {
        // Rows of operators may be long, so they are not walked by recursion.
        let mut order = Vec::new();
        let mut waiting = vec![term];
        while let Some(term) = waiting.pop() {
            order.push(term);
            match &*term.kind {
                TermKind::Op(op, _) if op.name == "ENABLED" => {}
                TermKind::Op(op, args) if is_about_sets(op.name) => waiting.push(&args[0]),
                TermKind::Op(..) if self.with_endless(term, env).is_some() => {
                    waiting.extend(self.with_endless(term, env).map(|(set, _)| set));
                }
                TermKind::Op(_, args) => waiting.extend(args),
                TermKind::Index(base, _) if !self.is_function(base, env) => {
                    waiting.push(base);
                }
                TermKind::Field(base, _) => waiting.push(base),
                _ => {}
            }
        }
        let mut done: Vec<(Written, usize)> = Vec::new();
        for term in order.into_iter().rev() {
            let (found, depth) = match &*term.kind {
                TermKind::Op(op, args) if is_about_sets(op.name) => {
                    let (left, depth) = done.pop().expect("the operand comes first");
                    let found = self.about_sets(op.name, left, &args[1], term, env)?;
                    (found, depth + 1)
                }
                TermKind::Op(op, _) if self.with_endless(term, env).is_some() => {
                    let (left, depth) = done.pop().expect("the operand comes first");
                    let (_, endless) = self.with_endless(term, env).expect("there is one");
                    let found = self.filtered(left, endless, op.name == "\\cap", term, env)?;
                    (found, depth + 1)
                }
                TermKind::Op(op, _) if ["UNCHANGED", "'"].contains(&op.name) => {
                    if !self.in_step {
                        return Err(self.not_a_value(term, env));
                    }
                    let (value, depth) = done.pop().expect("the operand comes first");
                    let found = match op.name {
                        "'" => Written {
                            code: Rc::new(Node::Next(value.code)),
                            of: value.of,
                        },
                        _ => self.truth(unchanged(&value.code)),
                    };
                    (found, depth)
                }
                TermKind::Op(op, args) if op.name == "ENABLED" => {
                    let code = self.enabled(&args[0], env)?;
                    (self.truth(code), 0)
                }
                TermKind::Op(op, args) => {
                    let parts = done.split_off(done.len() - args.len());
                    // `a /\ b /\ c` is one row in Qedo too.
                    let is_row = |arg: &Term| {
                        ["/\\", "\\/"].contains(&op.name)
                            && matches!(&*arg.kind, TermKind::Op(inner, _) if inner.name == op.name)
                    };
                    let depths = (args.iter().zip(&parts))
                        .map(|(arg, (_, depth))| depth + usize::from(!is_row(arg)));
                    let depth = depths.max().unwrap_or(0);
                    let args = parts.into_iter().map(|(value, _)| value).collect();
                    (self.operator(op.name, args, term, env)?, depth)
                }
                TermKind::Index(base, keys) if self.is_function(base, env) => {
                    (self.value_at(base, keys, term, env)?, 0)
                }
                // `r.a.b.c` is no deeper than the type of `r`, which has a limit of its own.
                TermKind::Index(_, keys) => {
                    let (base, depth) = done.pop().expect("the base comes first");
                    let key = self.key(keys, env)?;
                    (self.index(base, key, term, env)?, depth)
                }
                TermKind::Field(_, name) => {
                    let (base, depth) = done.pop().expect("the base comes first");
                    let key = self.name(Name::String(name.clone()));
                    (self.index(base, key, term, env)?, depth)
                }
                _ => (self.other(term, env)?, 0),
            };
            if depth > MAX_DEPTH {
                let help = "Qedo has a limit for brackets inside of brackets; give a part of it a \
                            name";
                return Err(self.problem(term, env, "this expression is too deep for Qedo", help));
            }
            done.push((found, depth));
        }
        Ok(done.pop().expect("a row has a term").0)
    }

    fn not_a_value(&self, term: &Term, env: &Env) -> Box<Problem> {
        let help = "only a step or a rule about time can have it. If `ENABLED` asks for it \
                    through a parameter, write it in the place of the parameter";
        self.problem(term, env, "this is about a step, not a value", help)
    }

    pub fn name(&mut self, name: Name) -> Written {
        let of = self.find.kinds.name(name.clone());
        Written {
            code: Rc::new(Node::Name(name)),
            of,
        }
    }

    /// `f[a, b]` is `f[<<a, b>>]`.
    pub fn key(&mut self, keys: &'a [Term], env: &Env<'a>) -> Out<Written> {
        if let [key] = keys {
            return self.write(key, env);
        }
        let mut parts = Vec::new();
        for key in keys {
            parts.push(self.write(key, env)?);
        }
        Ok(self.tuple(parts))
    }

    /// `<<a, b>>`
    pub fn tuple(&mut self, parts: Vec<Written>) -> Written {
        let types: Vec<_> = parts.iter().map(|part| part.of).collect();
        let codes: Vec<_> = parts.into_iter().map(|part| part.code).collect();
        Written {
            of: self.find.kinds.tuple(&types),
            code: Rc::new(match codes.len() {
                0 | 1 => Node::List(codes),
                _ => Node::Tuple(codes),
            }),
        }
    }

    /// `base[key]`
    pub fn index(&mut self, base: Written, key: Written, at: &Term, env: &Env) -> Out<Written> {
        let found = self.find.kinds.apply(base.of, key.of);
        let Some(of) = self.find.kinds.function_in(base.of) else {
            return Ok(self.no_value(found));
        };
        let known = self.find.kinds.known(key.of);
        let own = self.form(base.of, at, env)?;
        let own = own.function.expect("it has functions");
        let code = base.code;
        let place = match (&known, &*key.code) {
            (Some(Constant::Int(place)), _) => add(&int(*place), -1),
            _ => add(&key.code, -1),
        };
        let (code, own) = match &*own {
            Function::List(own) => (index(code, place), own.clone()),
            Function::Tuple(parts) => match &known {
                Some(Constant::Int(place)) => {
                    let part = usize::try_from(place - 1).ok();
                    match part.and_then(|part| parts.get(part)) {
                        Some(own) => match (&*code, part) {
                            (Node::Tuple(items), Some(part)) => (items[part].clone(), own.clone()),
                            _ => (index(code, int(place - 1)), own.clone()),
                        },
                        None => return Ok(self.no_value(found)),
                    }
                }
                _ if parts.iter().all(|part| *part == parts[0]) => {
                    (index(code, place), parts[0].clone())
                }
                _ => {
                    let list = self.find.kinds.list(of.value);
                    let base = Written { code, of: base.of };
                    let code = self.to(base, list, at, env)?;
                    (index(code, place), self.form(of.value, at, env)?)
                }
            },
            Function::Map(_, value) => {
                if key.of == NOTHING {
                    return Ok(self.no_value(found));
                }
                let key = self.to(key, of.key, at, env)?;
                (index(code, key), value.clone())
            }
            Function::Records(shapes) => match &known {
                Some(Constant::Name(Name::String(name))) => {
                    let parts = shapes.iter().filter_map(|shape| {
                        let at = shape.names.binary_search(name).ok()?;
                        Some(&shape.forms[at])
                    });
                    let parts: Vec<_> = parts.collect();
                    match &parts[..] {
                        [] => return Ok(self.no_value(found)),
                        [first, rest @ ..] if rest.iter().all(|part| part == first) => {
                            (field(code, name), (*first).clone())
                        }
                        _ => {
                            let base = Written { code, of: base.of };
                            let around = [&key.code];
                            let write =
                                |writer: &mut Self, base| writer.index(base, key.clone(), at, env);
                            let all = self.each_record(base, found, &around, at, env, write)?;
                            return all.ok_or_else(|| self.refused(at, env, super::form::MIXED));
                        }
                    }
                }
                _ if shapes.len() > 1 => {
                    let base = Written { code, of: base.of };
                    let around = [&key.code];
                    let write = |writer: &mut Self, base| writer.index(base, key.clone(), at, env);
                    let all = self.each_record(base, found, &around, at, env, write)?;
                    return all.ok_or_else(|| self.refused(at, env, super::form::MIXED));
                }
                _ => {
                    let map = Form::of_function(Function::Map(
                        self.form(of.key, at, env)?,
                        self.form(of.value, at, env)?,
                    ));
                    let own = self.form(base.of, at, env)?;
                    let code = convert(&self.locals, code, &own, &map)
                        .map_err(|no| self.refused(at, env, no))?;
                    let key = self.to(key, of.key, at, env)?;
                    (index(code, key), self.form(of.value, at, env)?)
                }
            },
        };
        self.fit(code, &own, found, at, env)
    }

    /// `a = b`
    pub fn equal(&mut self, a: Written, b: Written, at: &Term, env: &Env) -> Out<Code> {
        if stops(&self.find.kinds, a.of, b.of) {
            return Ok(self.no_value(NOTHING).code);
        }
        if never_equal(&self.find.kinds, a.of, b.of) {
            return Ok(truth(false));
        }
        let both = self.find.kinds.join(a.of, b.of);
        let a = self.to(a, both, at, env)?;
        Ok(row(Op::Equal, a, self.to(b, both, at, env)?))
    }

    /// The types of terms that all become `of`.
    fn all_to(&mut self, terms: &'a [Term], of: TypeId, env: &Env<'a>) -> Out<Vec<Code>> {
        let mut all = Vec::new();
        for term in terms {
            let value = self.write(term, env)?;
            all.push(self.to(value, of, term, env)?);
        }
        Ok(all)
    }

    /// A term that is no row.
    fn other(&mut self, term: &'a Term, env: &Env<'a>) -> Out<Written> {
        Ok(match &*term.kind {
            TermKind::Number(text) => match number(text) {
                Some(number) => Written {
                    code: int(number),
                    of: self.find.kinds.int(Plain::One(number)),
                },
                None => {
                    let help = "Qedo has whole numbers only, as TLC";
                    return Err(self.problem(term, env, "Qedo cannot read this number", help));
                }
            },
            TermKind::String(text) => self.name(Name::String(text.clone())),
            TermKind::Word(word) => match *word {
                "TRUE" | "FALSE" => Written {
                    code: truth(*word == "TRUE"),
                    of: self.type_of(term, env)?,
                },
                "BOOLEAN" => Written {
                    code: Rc::new(Node::Set(vec![truth(false), truth(true)])),
                    of: self.type_of(term, env)?,
                },
                _ => return Err(self.endless(term, env)),
            },
            TermKind::Symbol(id, args) => {
                if !args.is_empty() {
                    return self.given_symbol(*id, args, term, env);
                }
                let of = self.type_of(term, env)?;
                let code = match self.global.symbol_name(*id) {
                    Some(name) => Rc::new(Node::Name(name.clone())),
                    None => Rc::new(Node::Symbol(*id)),
                };
                Written { code, of }
            }
            TermKind::Local(id, args) => match env.get(*id).cloned() {
                None => {
                    let help = "nothing gives this parameter of an instance a value";
                    return Err(self.problem(term, env, "this has no value", help));
                }
                Some(Bound::Value(value)) => value,
                Some(Bound::Term(outer)) => {
                    let args = args.iter().map(Arg::Term).collect();
                    self.apply(&outer, args, term, env)?
                }
                Some(Bound::Endless(..)) => return Err(self.endless(term, env)),
                Some(Bound::Itself(..)) => {
                    let help = "Qedo can only take one of its values here, as in `f[x]`";
                    let message = "this uses a function as a whole inside of its own definition";
                    return Err(self.problem(term, env, message, help));
                }
            },
            TermKind::Use { def, args, .. } => {
                let args = args.iter().map(Arg::Term).collect();
                self.call(term, *def, args, env)?
            }
            TermKind::Lambda(..) => unreachable!("only an argument is a `LAMBDA`"),
            TermKind::Op(..) | TermKind::Index(..) | TermKind::Field(..) => {
                unreachable!("this is a row")
            }
            TermKind::Product(sets) => {
                let mut all = Vec::new();
                for set in sets {
                    all.push(self.set(set, env)?);
                }
                self.product(all, term, env)?
            }
            TermKind::List { and, items } => {
                let mut all = Vec::new();
                for item in items {
                    all.push(self.condition(item, env)?);
                }
                self.truth(join(if *and { Op::And } else { Op::Or }, all))
            }
            TermKind::If([test, yes, no]) => {
                let of = self.type_of(term, env)?;
                let test = self.condition(test, env)?;
                let value = self.write(yes, env)?;
                let one = self.to(value, of, yes, env)?;
                let value = self.write(no, env)?;
                let other = self.to(value, of, no, env)?;
                Written {
                    code: choice(test, one, other),
                    of,
                }
            }
            TermKind::Case { arms, other } => {
                let of = self.type_of(term, env)?;
                let mut code = match other {
                    Some(other) => {
                        let value = self.write(other, env)?;
                        self.to(value, of, other, env)?
                    }
                    // TLC stops with a mistake then.
                    None => self.no_value(of).code,
                };
                for (test, value) in arms.iter().rev() {
                    let test = self.condition(test, env)?;
                    let written = self.write(value, env)?;
                    code = choice(test, self.to(written, of, value, env)?, code);
                }
                Written { code, of }
            }
            TermKind::Let { body, .. } => self.write(body, env)?,
            TermKind::Quantified { all, bounds, body } => {
                let mut env = env.clone();
                let (loops, _) = self.loops(bounds, &mut env)?;
                let body = self.condition(body, &env)?;
                self.truth(find(if *all { "all" } else { "some" }, loops, body))
            }
            TermKind::Unbounded { .. } | TermKind::Choose { set: None, .. } => {
                let help = "write a set after the name, as in `x \\in S`. TLC cannot compute this \
                            either";
                return Err(self.problem(term, env, "this goes through all values", help));
            }
            TermKind::Choose {
                names,
                set: Some(set),
                body,
            } => {
                let from = self.set(set, env)?;
                let mut inner = env.clone();
                let (loops, all) = self.members(names, &from, set, &mut inner)?;
                let test = self.condition(body, &inner)?;
                Written {
                    code: find("choose", loops, test),
                    of: all[0].of,
                }
            }
            TermKind::Set(items) => {
                let of = self.type_of(term, env)?;
                let member = self.find.kinds.member(of);
                Written {
                    code: Rc::new(Node::Set(self.all_to(items, member, env)?)),
                    of,
                }
            }
            TermKind::Filter { names, set, test } => {
                let of = self.type_of(term, env)?;
                let from = self.set(set, env)?;
                let own = self.form(from.of, set, env)?;
                let mut inner = env.clone();
                let (mut loops, all) = self.members(names, &from, set, &mut inner)?;
                let test = self.condition(test, &inner)?;
                loops[0].test = Some(test).filter(|test| **test != Node::Bool(true));
                let value = all[0].code.clone();
                self.fit(each(Group::Set, None, value, loops), &own, of, term, env)?
            }
            TermKind::Each { value, bounds } => {
                let of = self.type_of(term, env)?;
                let member = self.find.kinds.member(of);
                let mut inner = env.clone();
                let (loops, _) = self.loops(bounds, &mut inner)?;
                let written = self.write(value, &inner)?;
                let value = self.to(written, member, value, &inner)?;
                Written {
                    code: each(Group::Set, None, value, loops),
                    of,
                }
            }
            TermKind::Tuple(items) => {
                let mut parts = Vec::new();
                for item in items {
                    parts.push(self.write(item, env)?);
                }
                self.tuple(parts)
            }
            TermKind::Function { bounds, value, .. } => {
                self.function_of(bounds, value, term, env)?
            }
            TermKind::Functions(from, into) => {
                let of = self.type_of(term, env)?;
                let (from, into) = (self.set(from, env)?, self.set(into, env)?);
                self.functions(from, into, of, term, env)?
            }
            TermKind::Record(fields) => {
                let of = self.type_of(term, env)?;
                let mut all = BTreeMap::new();
                for (name, value) in fields {
                    all.insert(name.clone(), self.write(value, env)?.code);
                }
                let shape = self.shape(of, term, env)?;
                Written {
                    code: Rc::new(Node::Record(shape, all.into_values().collect())),
                    of,
                }
            }
            TermKind::Records(fields) => {
                let of = self.type_of(term, env)?;
                self.form(of, term, env)?;
                let (mut all, mut loops) = (BTreeMap::new(), Vec::new());
                let mut inner = env.clone();
                let mut sets = Vec::new();
                for (name, set) in fields {
                    sets.push((name, self.set(set, env)?));
                }
                for (name, set) in sets {
                    let own = self.local(name, &inner);
                    // Nothing uses this name, but the next ones must not be the same.
                    let value = Written {
                        code: local(&own),
                        of: NOTHING,
                    };
                    inner
                        .names
                        .push((LocalId(u32::MAX), Bound::Value(value.clone())));
                    loops.push(over(&own, set.code));
                    all.insert(name.clone(), value.code);
                }
                let form = self.form(of, term, env)?;
                let shapes = form.set.as_ref().and_then(|of| of.function.as_deref());
                let code = match shapes {
                    Some(Function::Records(shapes)) => {
                        let values = all.into_values().collect();
                        let record = Rc::new(Node::Record(shapes[0].clone(), values));
                        each(Group::Set, None, record, loops)
                    }
                    // One of the sets is empty.
                    _ => Rc::new(Node::Set(Vec::new())),
                };
                Written { code, of }
            }
            TermKind::Except { base, changes } => self.except(base, changes, term, env)?,
            // `[A]_v` or `<<A>>_v`
            TermKind::Action {
                changes,
                action,
                sub,
            } => {
                if !self.in_step {
                    return Err(self.not_a_value(term, env));
                }
                let same = unchanged(&self.write(sub, env)?.code);
                let action = self.condition(action, env)?;
                self.truth(match changes {
                    true => join(Op::And, vec![not(&same), action]),
                    false => join(Op::Or, vec![same, action]),
                })
            }
            // [`crate::enabled`] knows the names that have a new value of their own in it.
            TermKind::Free { body, .. } => return self.write(body, env),
            TermKind::Fair { .. } => return Err(self.not_a_value(term, env)),
        })
    }

    pub fn endless(&self, term: &Term, env: &Env) -> Box<Problem> {
        let help = "Qedo can only ask what is in it, with `\\in` or `\\subseteq`. The `.cfg` file \
                    can put a smaller set in its place, as in `Nat <- MCNat`";
        self.problem(term, env, "this set has no end", help)
    }

    /// A term that has to be true or false.
    pub fn condition(&mut self, term: &'a Term, env: &Env<'a>) -> Out<Code> {
        let value = self.write(term, env)?;
        Ok(match self.find.kinds.get(value.of).bool {
            Plain::No => self.no_value(value.of).code,
            _ => value.code,
        })
    }

    /// `S \X T`
    pub fn product(&mut self, sets: Vec<Written>, term: &Term, env: &Env<'a>) -> Out<Written> {
        let types: Vec<_> = sets.iter().map(|set| set.of).collect();
        let of = self.find.kinds.operator("\\X", &types);
        let (mut loops, mut parts, mut forms) = (Vec::new(), Vec::new(), Vec::new());
        let mut inner = env.clone();
        for set in sets {
            let name = self.local("a", &inner);
            let value = Written {
                code: local(&name),
                of: NOTHING,
            };
            parts.push(value.code.clone());
            inner.names.push((LocalId(u32::MAX), Bound::Value(value)));
            let member = self.find.kinds.member(set.of);
            forms.push(self.form(member, term, env)?);
            loops.push(over(&name, set.code));
        }
        let own = Form::of_set(Form::of_function(Function::Tuple(forms)));
        let code = each(Group::Set, None, Rc::new(Node::Tuple(parts)), loops);
        self.fit(code, &own, of, term, env)
    }

    /// `[S -> T]`
    fn functions(
        &mut self,
        from: Written,
        into: Written,
        of: TypeId,
        term: &Term,
        env: &Env,
    ) -> Out<Written> {
        let key = self.find.kinds.member(from.of);
        let value = self.find.kinds.member(into.of);
        let own = Function::Map(self.form(key, term, env)?, self.form(value, term, env)?);
        let own = Form::of_set(Form::of_function(own));
        self.fit(
            call("maps", vec![from.code, into.code]),
            &own,
            of,
            term,
            env,
        )
    }

    /// `[x \in S |-> value]`
    fn function_of(
        &mut self,
        bounds: &'a [TlaBound],
        value: &'a Term,
        term: &'a Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let of = self.type_of(term, env)?;
        let Some(function) = self.find.kinds.function_in(of) else {
            return Ok(self.no_value(of));
        };
        let mut inner = env.clone();
        let (loops, keys) = self.loops(bounds, &mut inner)?;
        let own_keys = keys.clone();
        let key = match keys.len() {
            1 => keys.into_iter().next().expect("there is one"),
            _ => self.tuple(keys),
        };
        let key = self.to(key, function.key, term, &inner)?;
        let value = match self.values_inside(term, of, env)? {
            Some((def, mut args)) => {
                args.extend(own_keys.into_iter().map(|key| key.code));
                Written {
                    code: Rc::new(Node::Def(Callee::Def(def), args)),
                    of: self.defs[def].found,
                }
            }
            None => self.write(value, &inner)?,
        };
        let value = self.to(value, function.value, term, &inner)?;
        let own = Function::Map(
            self.form(function.key, term, env)?,
            self.form(function.value, term, env)?,
        );
        let code = each(Group::Map, Some(key), value, loops);
        self.fit(code, &Form::of_function(own), of, term, env)
    }

    /// `[f EXCEPT ![1] = 2]`
    fn except(
        &mut self,
        base: &'a Term,
        changes: &'a [Changed],
        term: &'a Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let old = self.write(base, env)?;
        if self.find.kinds.function_in(old.of).is_none() {
            return Ok(self.no_value(NOTHING));
        }
        let (old, outer) = self.with_name(old, "f", env);
        let mut inner = env.clone();
        inner
            .names
            .push((LocalId(u32::MAX), Bound::Value(old.clone())));
        let mut paths = Vec::new();
        for change in changes {
            let mut path = Vec::new();
            for step in &change.path {
                path.push(match step {
                    crate::names::Step::Index(keys) => self.key(keys, &inner)?,
                    crate::names::Step::Field(name) => self.name(Name::String(name.clone())),
                });
            }
            paths.push((path, change));
        }
        let found = self.changed(old, &paths, 0, term, &inner)?;
        Ok(outer.around(found))
    }

    /// `value` with a short name, and what has to stand around the code that uses it.
    pub fn with_name(&mut self, value: Written, word: &str, env: &Env) -> (Written, Around) {
        if is_short(&value.code) {
            return (value, Around(None));
        }
        let name = self.local(word, env);
        let short = Written {
            code: local(&name),
            of: value.of,
        };
        (short, Around(Some((name, value.code))))
    }

    /// `old` with several changes, whose paths are looked at from the place `depth` on.
    fn changed(
        &mut self,
        old: Written,
        changes: &[(Vec<Written>, &'a Changed)],
        depth: usize,
        at: &'a Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        if let Some(found) = self.changed_records(&old, changes, depth, at, env)? {
            return Ok(found);
        }
        // Each key that gets a new value, with that. The later ones count.
        let mut news: Vec<(Written, Written)> = Vec::new();
        let mut of = old.of;
        for (path, change) in changes {
            let key = path[depth].clone();
            let mut maybe = 0;
            let mut before = {
                let base = Written {
                    code: old.code.clone(),
                    of: old.of,
                };
                self.index(base, key.clone(), at, env)?
            };
            for (other, new) in &news {
                let is_same = self.is_same_key(&key, other, at, env)?;
                if *is_same == Node::Bool(false) {
                    continue;
                }
                maybe += usize::from(*is_same != Node::Bool(true));
                let all = self.find.kinds.join(before.of, new.of);
                let (one, two) = (new.clone(), before);
                let new = self.to(one, all, at, env)?;
                before = match &*is_same {
                    Node::Bool(true) => Written { code: new, of: all },
                    _ => Written {
                        code: choice(is_same, new, self.to(two, all, at, env)?),
                        of: all,
                    },
                };
            }
            if maybe > MAX_KEYS {
                let help = "write several `EXCEPT` inside of each other, with a name for each";
                let message = "this changes too many keys that may be the same";
                return Err(self.problem(at, env, message, help));
            }
            let new = if depth + 1 < path.len() {
                if self.find.kinds.function_in(before.of).is_none() {
                    self.no_value(NOTHING)
                } else {
                    let (short, outer) = self.with_name(before, "g", env);
                    let mut inner = env.clone();
                    let bound = Bound::Value(short.clone());
                    inner.names.push((LocalId(u32::MAX), bound));
                    let one = [(path.clone(), *change)];
                    let found = self.changed(short, &one, depth + 1, at, &inner)?;
                    outer.around(found)
                }
            } else {
                let inner = env.with(change.old, Bound::Value(before));
                self.write(&change.value, &inner)?
            };
            of = self.find.kinds.except(of, &[key.of], new.of);
            news.push((key, new));
        }
        // The old values may also need a place in the new type, as if a record can be `<<>>` too.
        let all = self.find.kinds.join(old.of, of);
        let found = self.rebuild(old.clone(), news.clone(), of, at, env);
        found.or_else(|no| self.rebuild(old, news, all, at, env).map_err(|_| no))
    }

    /// The same if `old` can be records with several sets of fields. As in TLC, a record stays as it
    /// is without the field that changes. `None` if there is one set of fields only.
    fn changed_records(
        &mut self,
        old: &Written,
        changes: &[(Vec<Written>, &'a Changed)],
        depth: usize,
        at: &'a Term,
        env: &Env<'a>,
    ) -> Out<Option<Written>> {
        let shapes = |writer: &Self, of| {
            let function = writer.find.kinds.function_in(of)?;
            function.records().cloned()
        };
        let Some(all) = shapes(self, old.of).filter(|all| all.len() > 1) else {
            return Ok(None);
        };
        let keys = changes.iter().map(|(path, _)| path[depth].of);
        let keys: Vec<_> = keys.map(|key| self.find.kinds.known(key)).collect();
        let has_key = |names: &[Rc<str>]| {
            let is_one = |key: &Option<Constant>| match key {
                Some(Constant::Name(Name::String(name))) => names.contains(name),
                _ => true,
            };
            keys.iter().any(is_one)
        };
        let mut parts = self.find.kinds.parts_to_ask(old.of);
        if parts.len() == 1 {
            // Only one of them can change. If the value is another one, Qedo stops with a mistake.
            let mut with_key = all.iter().filter(|(names, _)| has_key(names));
            let (Some((names, types)), None) = (with_key.next(), with_key.next()) else {
                return Ok(None);
            };
            let fields = names.iter().cloned().zip(types.iter().copied());
            parts[0].0 = self.find.kinds.record(&fields.collect());
        }
        let mut found: Option<Written> = None;
        for (of, question) in parts.into_iter().rev() {
            let own_of = of;
            let own = Written {
                code: old.code.clone(),
                of,
            };
            let is_same =
                shapes(self, of).is_some_and(|all| !all.keys().any(|names| has_key(names)));
            let new = if is_same {
                own
            } else if self.find.kinds.function_in(of).is_none() {
                self.no_value(NOTHING)
            } else {
                self.changed(own, changes, depth, at, env)?
            };
            let Some(rest) = found else {
                found = Some(new);
                continue;
            };
            let test = self.is_part(old, (own_of, question), at, env)?;
            let of = self.find.kinds.join(new.of, rest.of);
            let new = self.to(new, of, at, env)?;
            let rest = self.to(rest, of, at, env)?;
            found = Some(Written {
                code: choice(test, new, rest),
                of,
            });
        }
        Ok(found)
    }

    /// Whether two keys are the same: known, or a condition.
    fn is_same_key(&mut self, a: &Written, b: &Written, at: &Term, env: &Env) -> Out<Code> {
        if a.code == b.code {
            return Ok(truth(true));
        }
        let (one, other) = (self.find.kinds.known(a.of), self.find.kinds.known(b.of));
        match (one, other) {
            (Some(one), Some(other)) => Ok(truth(one == other)),
            _ => self.equal(a.clone(), b.clone(), at, env),
        }
    }

    /// `old` with new values for some keys.
    fn rebuild(
        &mut self,
        old: Written,
        news: Vec<(Written, Written)>,
        of: TypeId,
        at: &Term,
        env: &Env,
    ) -> Out<Written> {
        let own = self.form(old.of, at, env)?;
        let own = own.function.expect("it has functions");
        let to = self.form(of, at, env)?;
        let to = to.function.expect("it still has functions");
        let base = old.code.clone();
        // The value of one key: the last change that is for it, or the old one.
        let value = |writer: &mut Self, key: Written, before: Code, from: &Form, to: &Form| {
            let refused = |no| writer.refused(at, env, no);
            let mut code = convert(&writer.locals, before, from, to).map_err(refused)?;
            for (changed, new) in &news {
                let is_same = writer.is_same_key(&key, changed, at, env)?;
                if *is_same == Node::Bool(false) {
                    continue;
                }
                let own = writer.form(new.of, at, env)?;
                let new = convert(&writer.locals, new.code.clone(), &own, to);
                let new = new.map_err(|no| writer.refused(at, env, no))?;
                code = match &*is_same {
                    Node::Bool(true) => new,
                    _ => choice(is_same, new, code),
                };
            }
            Ok::<_, Box<Problem>>(code)
        };
        let codes: Vec<_> = news
            .iter()
            .flat_map(|(key, new)| [&key.code, &new.code])
            .chain([&base])
            .cloned()
            .collect();
        let codes: Vec<_> = codes.iter().collect();
        let code = match (&*own, &*to) {
            (Function::List(from), Function::List(to)) => {
                let name = self.locals.fresh("i", &codes);
                // The place from 0. The key is one more.
                let place = local(&name);
                let key = Written {
                    code: add(&place, 1),
                    of: self.find.kinds.number(),
                };
                let before = index(base.clone(), place.clone());
                let new = value(self, key, before, from, to)?;
                let is_number = |key: &Written| {
                    let kinds = super::form::kinds_of(self.find.kinds.get(key.of));
                    kinds == [false, true, false, false, false]
                };
                let new = match news.iter().all(|(key, _)| is_number(key)) {
                    true => without_one(&new, &place),
                    false => new,
                };
                let places = call("range", vec![int(0), call("len", vec![base])]);
                each(Group::List, None, new, vec![over(&name, places)])
            }
            (Function::Map(from_key, from), Function::Map(to_key, to)) => {
                let function = self
                    .find
                    .kinds
                    .function_in(old.of)
                    .expect("it has functions");
                let name = self.locals.fresh("k", &codes);
                let key = Written {
                    code: local(&name),
                    of: function.key,
                };
                let before = index(base.clone(), key.code.clone());
                let new = value(self, key.clone(), before, from, to)?;
                let keys = call("keys", vec![base]);
                let key = convert(&self.locals, key.code, from_key, to_key)
                    .map_err(|no| self.refused(at, env, no))?;
                each(Group::Map, Some(key), new, vec![over(&name, keys)])
            }
            (Function::Tuple(from), Function::Tuple(to)) => {
                let mut parts = Vec::new();
                for (at, (from, to)) in from.iter().zip(to).enumerate() {
                    let place = at as i64 + 1;
                    let key = Written {
                        code: int(place),
                        of: self.find.kinds.int(Plain::One(place)),
                    };
                    let before = index(base.clone(), int(place - 1));
                    parts.push(value(self, key, before, from, to)?);
                }
                Rc::new(Node::Tuple(parts))
            }
            (Function::Records(from), Function::Records(to)) => {
                let ([from], [to]) = (&from[..], &to[..]) else {
                    return Err(self.refused(at, env, super::form::MIXED));
                };
                let mut parts = Vec::new();
                let forms = from.forms.iter().zip(&to.forms);
                for (name, (from, to)) in from.names.iter().zip(forms) {
                    let key = self.name(Name::String(name.clone()));
                    let before = field(base.clone(), name);
                    parts.push(value(self, key, before, from, to)?);
                }
                Rc::new(Node::Record(to.clone(), parts))
            }
            // The empty list has no key that could change.
            _ => {
                let own = self.form(old.of, at, env)?;
                return self.fit(base, &own, of, at, env);
            }
        };
        Ok(Written { code, of })
    }
}

/// `UNCHANGED v`
pub fn unchanged(value: &Code) -> Code {
    match &**value {
        Node::Tuple(items) | Node::List(items) => {
            join(Op::And, items.iter().map(unchanged).collect())
        }
        _ => row(Op::Equal, value.clone(), Rc::new(Node::Next(value.clone()))),
    }
}

/// The operators whose right side may be a set without end.
pub fn is_about_sets(name: &str) -> bool {
    ["\\in", "\\notin", "\\subseteq"].contains(&name)
}

/// `i + 1 == k` is `i == k - 1`.
fn without_one(code: &Code, place: &Code) -> Code {
    let Node::If([yes, test, no]) = &**code else {
        return code.clone();
    };
    let test = match &**test {
        // The key is always at the left.
        Node::Row(Op::Equal, sides) => row(Op::Equal, place.clone(), add(&sides[1], -1)),
        _ => test.clone(),
    };
    choice(test, yes.clone(), without_one(no, place))
}
