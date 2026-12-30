//! Definitions and their uses.
//!
//! Each case of a definition, see [`crate::types`], is a definition in Qedo: it may keep its values
//! in other forms. Those that say the same become one.

use super::code::*;
use super::expr::{is_about_sets, Around};
use super::expr::{Arg, Bound, CaseKey, Closure, Def, Env, Waiting, Writer, Written};
use super::form::{form, is_one_kind};
use super::names::short;
use crate::cfg::Value;
use crate::flat::{FlatBody, Given, Spec};
use crate::names::*;
use crate::types::find::{Location, Meaning, Out};
use crate::types::{Name, Plain, TypeId, NOTHING};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// How many texts can be written out inside of each other, and in all.
const MAX_LEVEL: usize = 40;
/// One more than what is used, so that those are refused by their number.
const MAX_LOOK: usize = MAX_LEVEL + 1;
const MAX_WRITTEN_OUT: usize = 5_000;

/// How many parts the value of a parameter may have that is written at each of its places.
const MAX_SIZE: usize = 10_000;

/// A use of a definition: the names in its text, and what the parameters get.
struct Entered<'a> {
    case: usize,
    found: TypeId,
    params: Vec<(Rc<str>, TypeId)>,
    args: Vec<Written>,
    functions: Vec<usize>,
    inner: Env<'a>,
}

impl<'a> Writer<'a> {
    // --- uses of definitions ---

    /// Whether a term is a function whose values have a definition of their own, as Qedo cannot
    /// make all of it: it uses itself, or has no end.
    pub fn is_function(&self, term: &'a Term, env: &Env<'a>) -> bool {
        match &*term.kind {
            TermKind::Local(id, _) => matches!(env.get(*id), Some(Bound::Itself(..))),
            TermKind::Use { def, .. } => {
                let FlatBody::Term(body) = &self.spec.defs[def.at()].body else {
                    return false;
                };
                let TermKind::Function { itself, bounds, .. } = &*body.kind else {
                    return false;
                };
                itself.is_some() || bounds.iter().any(|one| self.is_endless(&one.set, env))
            }
            _ => false,
        }
    }

    /// Whether a term is about a step, as `x' + 1`.
    pub fn is_step(&self, term: &'a Term, env: &Env<'a>) -> bool {
        let mut waiting = vec![term];
        while let Some(term) = waiting.pop() {
            let is_own = match &*term.kind {
                TermKind::Op(op, _) if op.name == "ENABLED" => continue,
                TermKind::Op(op, _) => ["'", "UNCHANGED"].contains(&op.name),
                TermKind::Action { .. } => true,
                TermKind::Use { def, .. } => self.is_step_def(*def),
                TermKind::Local(id, _) => match env.get(*id) {
                    Some(Bound::Term(outer)) => self.is_step(outer.term, &outer.env),
                    _ => false,
                },
                _ => false,
            };
            if is_own {
                return true;
            }
            waiting.extend(term.kind.inside());
        }
        false
    }

    /// Whether the text of a definition has something about a step in it, maybe through others. Its
    /// level may be lower, as the one of `F(1)` with `F(a) == 2`, if the argument is about a step.
    fn is_step_def(&self, def: DefId) -> bool {
        self.steps.get_or_init(|| {
            let mut found = vec![false; self.spec.defs.len()];
            let mut users = vec![Vec::new(); found.len()];
            for (at, def) in self.spec.defs.iter().enumerate() {
                let FlatBody::Term(body) = &def.body else {
                    continue;
                };
                let mut waiting = vec![body];
                while let Some(term) = waiting.pop() {
                    match &*term.kind {
                        TermKind::Op(op, _) if op.name == "ENABLED" => continue,
                        TermKind::Op(op, _) => {
                            found[at] |= ["'", "UNCHANGED"].contains(&op.name);
                        }
                        TermKind::Action { .. } => found[at] = true,
                        TermKind::Use { def, .. } => users[def.at()].push(at),
                        _ => {}
                    }
                    waiting.extend(term.kind.inside());
                }
            }
            let mut waiting: Vec<_> = (0..found.len()).filter(|at| found[*at]).collect();
            while let Some(at) = waiting.pop() {
                for user in std::mem::take(&mut users[at]) {
                    if !std::mem::replace(&mut found[user], true) {
                        waiting.push(user);
                    }
                }
            }
            found
        })[def.at()]
    }

    /// Whether the text of a definition is about a step, maybe because of an operator that it gets
    /// or that is around it. It is written out where it is used: `F(a) == a' = a` with a variable
    /// for `a` is about both of its values.
    fn is_about_step(&mut self, def: DefId, args: &[Arg<'a>], env: &Env<'a>) -> bool {
        if !self.in_step {
            return false;
        }
        let flat = &self.spec.defs[def.at()];
        let is_given = flat.params.iter().zip(args).any(|(id, arg)| match arg {
            Arg::Term(arg) => self.spec.locals[id.at()].args > 0 && self.is_step(arg, env),
            _ => false,
        });
        let mut around = self.find.names_around_def(def).into_iter();
        self.is_step_def(def)
            || is_given
            || around.any(|id| match env.get(id) {
                Some(Bound::Term(outer)) => self.is_step(outer.term, &outer.env),
                _ => false,
            })
    }

    /// `f[key]`, where `f` is such a function.
    pub fn value_at(
        &mut self,
        base: &'a Term,
        keys: &'a [Term],
        term: &'a Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let (def, mut args) = match &*base.kind {
            TermKind::Local(id, _) => match env.get(*id) {
                Some(Bound::Itself(def, args, _)) => {
                    (*def, args.iter().map(|arg| arg.code.clone()).collect())
                }
                _ => unreachable!("this is no function"),
            },
            TermKind::Use { def, args, .. } => {
                let args = args.iter().map(Arg::Term).collect();
                let entered = self.enter(base, *def, args, env)?;
                let args: Vec<_> = entered.args.iter().map(|arg| arg.code.clone()).collect();
                (self.values_def(*def, entered)?, args)
            }
            _ => unreachable!("this is no function"),
        };
        let params = self.defs[def].params[args.len()..].iter();
        let params: Vec<_> = params.map(|(_, of)| *of).collect();
        let mut own = Vec::new();
        for key in keys {
            own.push(self.write(key, env)?);
        }
        if own.len() == 1 && params.len() > 1 {
            // `f[t]` where `f` has several names.
            let key = own.remove(0);
            for place in 1..=params.len() as i64 {
                let place = Written {
                    code: int(place),
                    of: self.find.kinds.int(Plain::One(place)),
                };
                own.push(self.index(key.clone(), place, term, env)?);
            }
        } else if own.len() > 1 && params.len() == 1 {
            // `f[a, b]` where `f` has one name.
            own = vec![self.tuple(own)];
        }
        let found = self.defs[def].found;
        if own.len() != params.len() {
            return Ok(self.no_value(found));
        }
        for (key, of) in own.into_iter().zip(params) {
            args.push(self.to(key, of, term, env)?);
        }
        Ok(Written {
            code: Rc::new(Node::Def(Callee::Def(def), args)),
            of: found,
        })
    }

    /// The definition for the values of `term`, a function that uses itself and is the text of the
    /// definition that is written now, and what it gets before the key.
    pub fn values_inside(
        &mut self,
        term: &'a Term,
        found: TypeId,
        env: &Env<'a>,
    ) -> Out<Option<(usize, Vec<Code>)>> {
        let TermKind::Function {
            itself: Some(_), ..
        } = &*term.kind
        else {
            return Ok(None);
        };
        let (Some(key), Some(def)) = (env.case.clone(), self.writing) else {
            let message = "Qedo cannot take this function that uses itself apart";
            let help = "it stands in a definition that gets a set without end";
            return Err(self.problem(term, env, message, help));
        };
        let params = self.defs[def].params.clone();
        let args = params.iter().map(|(name, of)| Written {
            code: local(name),
            of: *of,
        });
        let (case, _, functions) = key;
        let entered = Entered {
            case,
            found,
            args: args.collect(),
            params,
            functions,
            inner: env.clone(),
        };
        let args = entered.args.iter().map(|arg| arg.code.clone()).collect();
        let def = self.find.def_of(case);
        Ok(Some((self.values_def(def, entered)?, args)))
    }

    /// The definition for the values of a function. Its parameters are those of the definition
    /// `def` of the function, and then the keys.
    fn values_def(&mut self, def: DefId, entered: Entered<'a>) -> Out<usize> {
        let case = (entered.case, true, entered.functions.clone());
        if let Some(def) = self.cases.get(&case) {
            return Ok(*def);
        }
        let FlatBody::Term(term) = &self.spec.defs[def.at()].body else {
            unreachable!("this is no function");
        };
        let TermKind::Function {
            itself,
            bounds,
            value,
        } = &*term.kind
        else {
            unreachable!("this is no function");
        };
        let Entered {
            found,
            mut params,
            inner,
            ..
        } = entered;
        let function = self.find.kinds.function_in(found);
        let of = function.map_or(NOTHING, |function| function.value);
        let next = self.defs.len();
        let mut env = inner.clone();
        if let Some(id) = itself {
            let args = params.iter().map(|(name, of)| Written {
                code: local(name),
                of: *of,
            });
            env.names
                .push((*id, Bound::Itself(next, args.collect(), found)));
        }
        let mut keys = Vec::new();
        for bound in bounds {
            // The set may have no end, so there is no code for it.
            let of = self.type_of(&bound.set, &inner)?;
            let set = Written { code: int(0), of };
            let (_, own) = self.members(&bound.names, &set, &bound.set, &mut env)?;
            keys.extend(own.into_iter().map(|key| (key, &bound.set)));
        }
        let is_inside = params.len() > self.spec.defs[def.at()].params.len();
        for (key, _) in &keys {
            let Node::Local(name) = &*key.code else {
                unreachable!("a key is a name");
            };
            params.push((name.clone(), key.of));
        }
        let term = value;
        self.begin(def, params, of, case);
        self.defs[next].is_inside = is_inside;
        self.waiting.push(Waiting {
            at: next,
            term,
            env,
            keys,
            outer: Some(inner),
        });
        Ok(next)
    }

    fn begin(&mut self, def: DefId, params: Vec<(Rc<str>, TypeId)>, found: TypeId, case: CaseKey) {
        let flat = &self.spec.defs[def.at()];
        let is_value = !case.1 && flat.params.is_empty();
        let is_inside = params.len() > flat.params.len();
        self.cases.insert(case, self.defs.len());
        self.defs.push(Def {
            name: short(&flat.name).to_string(),
            params,
            body: None,
            found,
            same: None,
            is_value,
            is_inside,
            place: flat.place,
        });
    }

    /// Gives all definitions their texts. They wait in a list, as one can use another through
    /// thousands of others.
    pub fn write_defs(&mut self) -> Out<()> {
        while let Some(own) = self.waiting.pop() {
            let Waiting { at, term, env, .. } = own;
            self.writing = Some(at);
            for (_, of) in self.defs[at].params.clone() {
                self.form(of, term, &env)?;
            }
            let found = self.defs[at].found;
            self.form(found, term, &env)?;
            let mut tests = Vec::new();
            for (key, set) in own.keys {
                let outer = own.outer.as_ref().expect("a function has names around it");
                tests.push(self.member(key, set, term, outer)?);
            }
            let written = self.write(term, &env)?;
            let mut code = self.to(written, found, term, &env)?;
            // TLC stops with a mistake for other keys.
            let test = join(Op::And, tests);
            if *test != Node::Bool(true) {
                code = choice(test, code, self.no_value(found).code);
            }
            self.defs[at].body = Some(code);
        }
        self.writing = None;
        Ok(())
    }

    /// Definitions with the same name that say the same become one. Two that use each other or
    /// themselves say the same if they only differ in which of such definitions they use. The first
    /// use of a definition that uses itself often has a case of its own, as more is known about its
    /// arguments.
    pub fn join_defs(&mut self) {
        let like = self.defs_of_one_kind();
        let mut groups = vec![0; self.defs.len()];
        let mut count = 0;
        loop {
            let mut known = HashMap::new();
            let mut next = Vec::new();
            for (def, like) in self.defs.iter().zip(&like) {
                let code = def.body.as_ref().expect("it is written");
                let code = code.with_defs(&|def| groups[def]);
                let new = known.len();
                next.push(*known.entry((code, like)).or_insert(new));
            }
            let new = known.len();
            groups = next;
            // Each round splits groups or changes nothing.
            if new == count {
                break;
            }
            count = new;
        }
        let mut firsts = HashMap::new();
        for (at, group) in groups.into_iter().enumerate() {
            let first = *firsts.entry(group).or_insert(at);
            if first == at {
                continue;
            }
            self.defs[at].same = Some(first);
            for own in 0..self.defs[at].params.len() {
                let both = [first, at].map(|def| self.defs[def].params[own].1);
                self.defs[first].params[own].1 = self.find.kinds.join(both[0], both[1]);
            }
        }
        for at in 0..self.defs.len() {
            let first = |def: usize| self.defs[def].same.unwrap_or(def);
            let code = self.defs[at].body.as_ref();
            self.defs[at].body = code.map(|code| code.with_defs(&first));
        }
    }

    /// For each definition, the first one with the same name and the same kinds of values.
    fn defs_of_one_kind(&mut self) -> Vec<usize> {
        // The first definition of each kind, with the types of all of them together.
        let mut kinds: Vec<(usize, Vec<TypeId>)> = Vec::new();
        let mut all = Vec::new();
        for at in 0..self.defs.len() {
            let def = &self.defs[at];
            let own: Vec<_> = def.params.iter().map(|(_, of)| *of).collect();
            let own = [vec![def.found], own].concat();
            let place = kinds.iter().position(|(first, of)| {
                let first = &self.defs[*first];
                let names = first.params.iter().zip(&def.params);
                first.name == def.name
                    && of.len() == own.len()
                    && names.into_iter().all(|(a, b)| a.0 == b.0)
                    && of.iter().zip(&own).all(|(a, b)| self.is_one_form(*a, *b))
            });
            let Some(place) = place else {
                all.push(at);
                kinds.push((at, own));
                continue;
            };
            let (first, of) = &mut kinds[place];
            all.push(*first);
            for (of, own) in of.iter_mut().zip(own) {
                *of = self.find.kinds.join(*of, own);
            }
        }
        all
    }

    fn is_one_form(&self, a: TypeId, b: TypeId) -> bool {
        let [a, b] = [a, b].map(|of| form(&self.find.kinds, of));
        matches!((a, b), (Ok(a), Ok(b)) if is_one_kind(&a, &b))
    }

    /// `F(1)`
    pub fn call(
        &mut self,
        term: &'a Term,
        def: DefId,
        args: Vec<Arg<'a>>,
        env: &Env<'a>,
    ) -> Out<Written> {
        self.find.uses(def, term, env.place.file);
        let flat = &self.spec.defs[def.at()];
        let body = match &flat.body {
            FlatBody::Standard(takes)
                if &*flat.name != "SelectSeq" && takes.iter().any(|count| *count > 0) =>
            {
                return Err(self.not_yet(&flat.name, term, env));
            }
            FlatBody::Standard(_) => return self.library(&flat.name, args, term, env),
            FlatBody::Given(given) => {
                let args = self.values(args, env)?;
                return self.given(given.clone(), Some(def), args, term, env);
            }
            FlatBody::Term(body) => body,
        };
        if self.is_about_step(def, &args, env) {
            if flat.recursive {
                let message = "Qedo cannot look at a step in a definition that uses itself";
                let help = "take the parts with `'` out of it";
                return Err(self.problem(term, env, message, help));
            }
            let inner = self.inside(term, def, args, env)?;
            // The values of the parameters stand at each of their places.
            let is_long = |(_, bound): &(_, Bound)| match bound {
                Bound::Value(value) => value.code.is_longer(MAX_SIZE),
                _ => false,
            };
            if inner.names[env.names.len()..].iter().any(is_long) {
                let help = "Qedo writes out a definition about a step at each use";
                return Err(self.problem(term, env, "this is too long for Qedo", help));
            }
            return self.write(body, &inner);
        }
        let is_endless = |arg: &Arg<'a>| match arg {
            Arg::Term(arg) => self.is_endless(arg, env),
            Arg::Value(_) => false,
            Arg::Endless(..) => true,
        };
        if args.iter().any(is_endless) || self.needs_endless(def, &args, env) {
            let inner = self.inside(term, def, args, env)?;
            return self.write(body, &inner);
        }
        let entered = self.enter(term, def, args, env)?;
        let found = entered.found;
        let key = (entered.case, false, entered.functions.clone());
        let at = match self.cases.get(&key) {
            Some(at) => *at,
            None => {
                let next = self.defs.len();
                self.begin(def, entered.params, found, key);
                self.waiting.push(Waiting {
                    at: next,
                    term: body,
                    env: entered.inner,
                    keys: Vec::new(),
                    outer: None,
                });
                next
            }
        };
        let args = entered.args.into_iter().map(|arg| arg.code).collect();
        Ok(Written {
            code: Rc::new(Node::Def(Callee::Def(at), args)),
            of: found,
        })
    }

    /// Whether a definition uses a set without end from around it, or in an operator that it gets.
    fn needs_endless(&mut self, def: DefId, args: &[Arg<'a>], env: &Env<'a>) -> bool {
        fn has<'a>(writer: &mut Writer<'a>, names: &[LocalId], env: &Env<'a>) -> bool {
            names.iter().any(|id| match env.get(*id) {
                Some(Bound::Endless(..)) => true,
                Some(Bound::Term(outer)) => {
                    let names = writer.find.names_around(outer.term);
                    has(writer, &names, &outer.env)
                }
                _ => false,
            })
        }
        let mut names = self.find.names_around_def(def);
        for (id, arg) in self.spec.defs[def.at()].params.iter().zip(args) {
            if let (Arg::Term(arg), 1..) = (arg, self.spec.locals[id.at()].args) {
                names.extend(self.find.names_around(arg));
            }
        }
        has(self, &names, env)
    }

    pub fn values(&mut self, args: Vec<Arg<'a>>, env: &Env<'a>) -> Out<Vec<Written>> {
        let mut all = Vec::new();
        for arg in args {
            all.push(self.value(arg, env)?);
        }
        Ok(all)
    }

    pub fn value(&mut self, arg: Arg<'a>, env: &Env<'a>) -> Out<Written> {
        match arg {
            Arg::Term(term) => self.write(term, env),
            Arg::Value(value) => Ok(value),
            Arg::Endless(outer, _) => Err(self.endless(outer.term, &outer.env)),
        }
    }

    /// An operator that is an argument.
    pub fn closure(&self, term: &'a Term, env: &Env<'a>) -> Rc<Closure<'a>> {
        if let TermKind::Local(id, args) = &*term.kind {
            if let (true, Some(Bound::Term(outer))) = (args.is_empty(), env.get(*id)) {
                return outer.clone();
            }
        }
        let env = env.clone();
        Rc::new(Closure { term, env })
    }

    /// What the parameters of a definition stand for.
    fn bounds(
        &mut self,
        def: DefId,
        args: Vec<Arg<'a>>,
        env: &Env<'a>,
    ) -> Out<Vec<(LocalId, Bound<'a>)>> {
        let mut all = Vec::new();
        for (id, arg) in self.spec.defs[def.at()].params.iter().zip(args) {
            let bound = match arg {
                Arg::Term(term) if self.spec.locals[id.at()].args > 0 => {
                    Bound::Term(self.closure(term, env))
                }
                Arg::Term(term) if self.is_endless(term, env) => {
                    let of = self.type_of(term, env)?;
                    Bound::Endless(self.closure(term, env), of)
                }
                Arg::Endless(outer, of) => Bound::Endless(outer, of),
                arg => Bound::Value(self.value(arg, env)?),
            };
            all.push((*id, bound));
        }
        Ok(all)
    }

    /// The names inside of a definition that is written out where it is used.
    pub fn inside(
        &mut self,
        term: &Term,
        def: DefId,
        args: Vec<Arg<'a>>,
        env: &Env<'a>,
    ) -> Out<Env<'a>> {
        let flat = &self.spec.defs[def.at()];
        if flat.recursive {
            let message = "this gives a set without end to a definition that uses itself";
            let help = "Qedo cannot write that out. The `.cfg` file can put a smaller set in its \
                        place, as in `Nat <- MCNat`";
            return Err(self.problem(term, env, message, help));
        }
        let mut inner = env.clone();
        inner.names.extend(self.bounds(def, args, env)?);
        inner.case = None;
        inner.level = self.next_level(env.level, term, env)?;
        inner.place = Location {
            file: flat.place.expect("it has a text").file,
            ring: None,
        };
        Ok(inner)
    }

    fn enter(
        &mut self,
        term: &'a Term,
        def: DefId,
        args: Vec<Arg<'a>>,
        env: &Env<'a>,
    ) -> Out<Entered<'a>> {
        let bounds = self.bounds(def, args, env)?;
        let mut args = Vec::new();
        for (_, bound) in &bounds {
            args.push(self.meaning(bound));
        }
        let names = self.meanings(env);
        let case = self.find.ask(&names, env.place, term, |find| {
            find.case_of(term, def, &args)
        })?;
        let (names, place, found) = self.find.case(case);
        let mut entered = Entered {
            case,
            found,
            params: Vec::new(),
            args: Vec::new(),
            functions: Vec::new(),
            inner: Env {
                level: 0,
                names: Vec::new(),
                place,
                case: None,
            },
        };
        // The parameters in their order, and then the names around the definition.
        let params = &self.spec.defs[def.at()].params;
        let around = names.iter().filter(|(id, _)| !params.contains(id));
        let around: Vec<_> = around.map(|(id, _)| *id).collect();
        for id in params.iter().chain(&around) {
            let own = bounds.iter().find(|(own, _)| own == id);
            let Some(bound) = own.map(|(_, bound)| bound).or(env.get(*id)) else {
                continue;
            };
            let found = names.iter().find(|(own, _)| own == id);
            let meaning = found.expect("a case has all its names").1;
            let bound = self.pass(*id, &bound.clone(), meaning, &mut entered, term, env)?;
            entered.inner.names.push((*id, bound));
        }
        entered.inner.case = Some((case, false, entered.functions.clone()));
        Ok(entered)
    }

    /// Makes parameters for all values that `bound` needs, and gives what it is inside.
    fn pass(
        &mut self,
        id: LocalId,
        bound: &Bound<'a>,
        meaning: Meaning,
        entered: &mut Entered<'a>,
        term: &Term,
        env: &Env,
    ) -> Out<Bound<'a>> {
        Ok(match (bound, meaning) {
            (Bound::Value(value), Meaning::Value(of)) => {
                let word = self.name_of(id);
                Bound::Value(self.parameter(&word, value, of, entered, term, env)?)
            }
            (Bound::Itself(def, args, own), _) => {
                let mut all = Vec::new();
                for (arg, at) in args.iter().zip(0..) {
                    let word = self.defs[*def].params.get(at).map(|(name, _)| name.clone());
                    let word = word.unwrap_or_else(|| "a".into());
                    all.push(self.parameter(&word, arg, arg.of, entered, term, env)?);
                }
                entered.functions.push(*def);
                Bound::Itself(*def, all, *own)
            }
            (Bound::Term(outer), Meaning::Term(own)) => {
                let mut names = Vec::new();
                for (id, meaning) in self.find.names_of(own).iter() {
                    if let Some(bound) = outer.env.get(*id).cloned() {
                        let bound = self.pass(*id, &bound, *meaning, entered, term, env)?;
                        names.push((*id, bound));
                        // The next parameter needs another name.
                        let last = names.last().expect("there is one").clone();
                        entered.inner.names.push((LocalId(u32::MAX), last.1));
                    }
                }
                let inner = Env {
                    level: 0,
                    names,
                    place: outer.env.place,
                    case: None,
                };
                Bound::Term(Rc::new(Closure {
                    term: outer.term,
                    env: inner,
                }))
            }
            (Bound::Endless(outer, _), _) => return Err(self.endless(outer.term, &outer.env)),
            _ => unreachable!("a value stays a value"),
        })
    }

    fn parameter(
        &mut self,
        word: &str,
        value: &Written,
        of: TypeId,
        entered: &mut Entered<'a>,
        term: &Term,
        env: &Env,
    ) -> Out<Written> {
        let code = self.to(value.clone(), of, term, env)?;
        entered.args.push(Written { code, of });
        let name = self.local(word, &entered.inner);
        entered.params.push((name.clone(), of));
        let code = local(&name);
        Ok(Written { code, of })
    }

    /// The level inside of a text that is written out at `level`.
    pub fn next_level(&mut self, level: usize, term: &Term, env: &Env) -> Out<usize> {
        self.written_out += 1;
        if level < MAX_LEVEL && self.written_out <= MAX_WRITTEN_OUT {
            return Ok(level + 1);
        }
        let help =
            "Qedo has no operators as arguments and no sets without end, so the definitions \
                    that get them are written out at each use";
        Err(self.problem(
            term,
            env,
            "this needs too many definitions inside of others",
            help,
        ))
    }

    /// An operator that is an argument, with its own arguments.
    pub fn apply(
        &mut self,
        outer: &Closure<'a>,
        args: Vec<Arg<'a>>,
        term: &'a Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let mut all = Vec::new();
        for arg in args {
            all.push(match arg {
                Arg::Term(term) if self.is_endless(term, env) => {
                    let of = self.type_of(term, env)?;
                    Arg::Endless(self.closure(term, env), of)
                }
                Arg::Term(term) => Arg::Value(self.write(term, env)?),
                arg => arg,
            });
        }
        let args = all;
        let level = self.next_level(env.level.max(outer.env.level), term, env)?;
        let mut inner = outer.env.clone();
        inner.level = level;
        match &*outer.term.kind {
            TermKind::Lambda(params, body) => {
                // What the arguments use must not be hidden by a loop in the text.
                inner.names.extend(
                    env.names
                        .iter()
                        .map(|(_, bound)| (LocalId(u32::MAX), bound.clone())),
                );
                let mut names = Vec::new();
                for (id, arg) in params.iter().zip(args) {
                    let arg = match arg {
                        Arg::Endless(outer, of) => {
                            inner.names.push((*id, Bound::Endless(outer, of)));
                            continue;
                        }
                        arg => self.value(arg, env)?,
                    };
                    // A name would hide what `'` is about.
                    let (short, around) = match self.in_step {
                        true => (arg, Around::nothing()),
                        false => self.with_name(arg, &self.name_of(*id), &inner),
                    };
                    inner.names.push((*id, Bound::Value(short)));
                    names.push(around);
                }
                let mut found = self.write(body, &inner)?;
                for around in names.into_iter().rev() {
                    found = around.around(found);
                }
                Ok(found)
            }
            TermKind::Use { def, .. } => self.call(outer.term, *def, args, &inner),
            TermKind::Op(op, _) => {
                if let (true, [Arg::Value(left), Arg::Endless(set, _)]) =
                    (is_about_sets(op.name), &args[..])
                {
                    let inner = self.with_all(&set.env, env, term)?;
                    return self.about_sets(op.name, left.clone(), set.term, set.term, &inner);
                }
                let args = self.values(args, env)?;
                match (is_about_sets(op.name), &args[..]) {
                    (true, [a, b]) => self.between_sets(op.name, a.clone(), b.clone(), term, env),
                    _ => self.operator(op.name, args, term, env),
                }
            }
            TermKind::Symbol(id, _) => {
                let given = self.spec.constants.iter().find(|(own, _)| own == id);
                let given = given.expect("a constant has a value").1.clone();
                let args = self.values(args, env)?;
                self.given(given, None, args, term, env)
            }
            _ => unreachable!("this is no operator"),
        }
    }

    // --- values from the `.cfg` file ---

    pub fn given_symbol(
        &mut self,
        id: SymbolId,
        args: &'a [Term],
        term: &'a Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let args = self.values(args.iter().map(Arg::Term).collect(), env)?;
        let given = self.spec.constants.iter().find(|(own, _)| *own == id);
        let given = given.expect("a constant has a value").1.clone();
        self.given(given, None, args, term, env)
    }

    /// `def` is the definition that has the value, if it is one.
    fn given(
        &mut self,
        given: Rc<Given>,
        def: Option<DefId>,
        args: Vec<Written>,
        term: &Term,
        env: &Env,
    ) -> Out<Written> {
        let lines = match &*given {
            Given::Value(value) => {
                let value = self.constant(value, term, env)?;
                let own = def.map(|def| short(&self.spec.defs[def.at()].name));
                let (Some(def), Some(own)) = (def, own) else {
                    return Ok(value);
                };
                // `None == CHOOSE x : x \notin S` with `None = None` needs no definition.
                if matches!(&*value.code, Node::Name(Name::Model(name)) if **name == *own) {
                    return Ok(value);
                }
                let next = self.defs.len();
                let at = *self.given.entry(def).or_insert(next);
                if at == next {
                    self.defs.push(Def {
                        name: own.to_string(),
                        params: Vec::new(),
                        body: Some(value.code),
                        found: value.of,
                        same: None,
                        is_value: true,
                        is_inside: false,
                        place: self.spec.defs[def.at()].place,
                    });
                }
                return Ok(Written {
                    code: Rc::new(Node::Def(Callee::Def(at), Vec::new())),
                    of: value.of,
                });
            }
            Given::Table(lines) => lines,
        };
        let mut all = Vec::new();
        let mut of = NOTHING;
        for (keys, value) in lines {
            let mut tests = Vec::new();
            for (key, arg) in keys.iter().zip(&args) {
                let key = self.constant(key, term, env)?;
                tests.push(self.equal(arg.clone(), key, term, env)?);
            }
            let value = self.constant(value, term, env)?;
            of = self.find.kinds.join(of, value.of);
            all.push((join(Op::And, tests), value));
        }
        // TLC stops with a mistake for other arguments.
        let mut code = self.no_value(of).code;
        for (test, value) in all.into_iter().rev() {
            code = choice(test, self.to(value, of, term, env)?, code);
        }
        Ok(Written { code, of })
    }

    pub fn constant(&mut self, value: &Value, term: &Term, env: &Env) -> Out<Written> {
        let of = self.find.kinds.constant(&crate::types::constant(value));
        let code = match value {
            Value::Bool(value) => truth(*value),
            Value::Int(value) => int((*value).into()),
            Value::String(text) => Rc::new(Node::Name(Name::String(text.as_str().into()))),
            Value::Model(text) => Rc::new(Node::Name(Name::Model(text.as_str().into()))),
            Value::Set(members) => {
                let member = self.find.kinds.member(of);
                let mut codes = Vec::new();
                for value in members {
                    let value = self.constant(value, term, env)?;
                    codes.push(self.to(value, member, term, env)?);
                }
                Rc::new(Node::Set(codes))
            }
        };
        self.form(of, term, env)?;
        Ok(Written { code, of })
    }

    // --- sets without end ---

    /// Whether a set has no end, so that it can only stand at the right of `\in`.
    pub fn is_endless(&self, term: &Term, env: &Env<'a>) -> bool {
        self.is_like(Sets::Endless, term, env)
    }

    pub fn is_like(&self, what: Sets, term: &Term, env: &Env<'a>) -> bool {
        let mut look = Look {
            what,
            spec: self.spec,
            env,
            params: BTreeSet::new(),
            seen: HashMap::new(),
            level: 0,
        };
        look.is(term)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Sets {
    Endless,
    /// Also those whose members may be many: sets of records, tuples, functions and sets. Whether a
    /// value is in such a set is found faster by a look at its parts.
    Large,
}

/// The first set of `A \cup B \ C`, and then each next one with the operator before it. Such rows may
/// be long.
pub fn row_of_sets(term: &Term) -> (&Term, Vec<(&'static str, &Term)>) {
    let (mut first, mut rest) = (term, Vec::new());
    while let TermKind::Op(op, args) = &*first.kind {
        let ("\\cup" | "\\cap" | "\\", [a, b]) = (op.name, &args[..]) else {
            break;
        };
        rest.push((op.name, b));
        first = a;
    }
    rest.reverse();
    (first, rest)
}

/// Looks for such sets.
struct Look<'b, 'a> {
    what: Sets,
    spec: &'a Spec,
    env: &'b Env<'a>,
    /// Parameters of definitions that get such a set.
    params: BTreeSet<LocalId>,
    /// The answers for definitions, for the parameters of that time. One that uses itself has none
    /// by that.
    seen: HashMap<(DefId, BTreeSet<LocalId>), bool>,
    /// How many definitions are looked at inside of each other.
    level: usize,
}

impl Look<'_, '_> {
    fn is(&mut self, term: &Term) -> bool {
        match &*term.kind {
            TermKind::Word("STRING") => true,
            TermKind::Local(id, _) => {
                let bound = self.env.get(*id);
                self.params.contains(id) || matches!(bound, Some(Bound::Endless(..)))
            }
            TermKind::Use { def, args, .. } => {
                let flat = &self.spec.defs[def.at()];
                let body = match &flat.body {
                    FlatBody::Standard(_) => {
                        return ["Nat", "Int", "Real", "Seq"].contains(&&*flat.name);
                    }
                    FlatBody::Given(_) => return false,
                    // Only what is no recursive definition can be written out.
                    FlatBody::Term(_) if flat.recursive && self.what == Sets::Large => {
                        return false;
                    }
                    FlatBody::Term(body) => body,
                };
                let outer = self.params.clone();
                for (id, arg) in flat.params.iter().zip(args) {
                    if self.is(arg) {
                        self.params.insert(*id);
                    }
                }
                let key = (*def, self.params.clone());
                let known = self.seen.get(&key).copied();
                let is_endless = known.unwrap_or_else(|| {
                    self.seen.insert(key.clone(), false);
                    // More of them are refused, see `next_level`.
                    if self.level >= MAX_LOOK {
                        return false;
                    }
                    self.level += 1;
                    let is_endless = self.is(body);
                    self.level -= 1;
                    self.seen.insert(key, is_endless);
                    is_endless
                });
                self.params = outer;
                is_endless
            }
            TermKind::Op(op, args) => match op.name {
                // An operator that is an argument has none itself.
                _ if args.is_empty() => false,
                "\\cup" | "\\cap" | "\\" => {
                    let (first, rest) = row_of_sets(term);
                    let mut is_first = self.is(first);
                    for (name, set) in rest {
                        is_first = match name {
                            "\\cup" => is_first || self.is(set),
                            "\\cap" => is_first && self.is(set),
                            _ => is_first,
                        };
                    }
                    is_first
                }
                "SUBSET" if self.what == Sets::Large => true,
                "SUBSET" => self.is(&args[0]),
                "UNION" => match &*args[0].kind {
                    TermKind::Set(sets) => sets.iter().any(|set| self.is(set)),
                    TermKind::Each { value, .. } => self.is(value),
                    _ => false,
                },
                _ => false,
            },
            TermKind::Product(_) | TermKind::Records(_) | TermKind::Functions(..)
                if self.what == Sets::Large =>
            {
                true
            }
            TermKind::Product(sets) => sets.iter().any(|set| self.is(set)),
            TermKind::Functions(from, into) => self.is(from) || self.is(into),
            TermKind::Records(fields) => fields.iter().any(|(_, set)| self.is(set)),
            TermKind::Filter { set, .. } => self.is(set),
            TermKind::If([_, yes, no]) => self.is(yes) || self.is(no),
            TermKind::Let { body, .. } => self.is(body),
            _ => false,
        }
    }
}
