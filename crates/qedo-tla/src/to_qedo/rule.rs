//! Writes the properties and the limits of the `.cfg` file as rules.
//!
//! A rule about a step, such as `[][x' > x]_x`, is a rule about each state in Qedo, which looks back
//! with `was`: `always (x == was x or x > was x)`. In the first state, `was x` is `x`.

use super::code::*;
use super::expr::{unchanged, Bound, Def, Env, Writer, Written};
use super::names::Text;
use crate::names::{Bound as TlaBound, Names as Binder, *};
use crate::time::{self, Act, Fair, FormulaKind, Kind, Promise, Property, Scope, Time};
use crate::types::find::{Location, Out};
use crate::types::{Constant, Plain, NOTHING};
use crate::write_out::{problem_at, Bounds, Part};
use std::rc::Rc;

/// How many parts a formula may have after `\A` and `\E` are written out.
const MAX_PARTS: usize = 1000;

/// An `expect` line.
pub struct Rule {
    pub name: String,
    pub place: Place,
    /// `for each x in S:` in front of it.
    pub each: Vec<Loop>,
    pub formula: Formula,
}

/// What a rule says about a run.
#[derive(Clone, Debug, PartialEq)]
pub enum Formula {
    /// About the state now, and the step to it.
    State(Code),
    Not(Box<Formula>),
    /// `and`, `or` or `implies`
    Row(Op, Vec<Formula>),
    Always(Box<Formula>),
    Eventually(Box<Formula>),
    LeadsTo(Box<[Formula; 2]>),
}

impl Rule {
    /// The line, without its end.
    pub fn text(&self, names: &Text) -> String {
        let mut text = format!("expect \"{}\": ", self.name);
        let own = |one: &Loop| {
            let set = names.code(&one.set);
            format!("for each {} in {set}", one.names.join(", "))
        };
        let each: Vec<_> = self.each.iter().map(own).collect();
        if !each.is_empty() {
            text.push_str(&format!("{}: ", each.join(": ")));
        }
        let formula = self.formula.text(names, text.len(), false);
        text + &formula
    }

    pub fn codes(&mut self) -> Vec<&mut Code> {
        let mut all = Vec::new();
        for own in &mut self.each {
            all.push(&mut own.set);
            all.extend(&mut own.test);
        }
        self.formula.codes(&mut all);
        all
    }
}

fn always(formula: Formula) -> Formula {
    Formula::Always(Box::new(formula))
}

fn eventually(formula: Formula) -> Formula {
    Formula::Eventually(Box::new(formula))
}

impl Formula {
    fn codes<'b>(&'b mut self, all: &mut Vec<&'b mut Code>) {
        match self {
            Formula::State(code) => all.push(code),
            Formula::Not(one) | Formula::Always(one) | Formula::Eventually(one) => one.codes(all),
            Formula::Row(_, more) => more.iter_mut().for_each(|one| one.codes(all)),
            Formula::LeadsTo(both) => both.iter_mut().for_each(|one| one.codes(all)),
        }
    }

    /// The opposite.
    fn not(self) -> Formula {
        match self {
            Formula::State(code) => Formula::State(not(&code)),
            Formula::Not(one) => *one,
            other => Formula::Not(Box::new(other)),
        }
    }

    /// `a and b`, `a or b`. Parts about one state are one condition.
    fn row(op: Op, all: Vec<Formula>) -> Formula {
        let mut rest: Vec<Formula> = Vec::new();
        for one in all {
            match (one, rest.last_mut()) {
                (Formula::State(code), Some(Formula::State(last))) => {
                    *last = join(op, vec![last.clone(), code]);
                }
                (one, _) => rest.push(one),
            }
        }
        match rest.len() {
            0 => Formula::State(truth(op == Op::And)),
            1 => rest.remove(0),
            _ => Formula::Row(op, rest),
        }
    }

    fn implies(a: Formula, b: Formula) -> Formula {
        match (a, b) {
            (Formula::State(a), Formula::State(b)) => Formula::State(row(Op::Implies, a, b)),
            (a, b) => Formula::Row(Op::Implies, vec![a, b]),
        }
    }

    /// The text after `before` characters of a line. `is_part` is whether words stand around it.
    pub fn text(&self, names: &Text, before: usize, is_part: bool) -> String {
        let brackets = |text: String| match is_part {
            true => format!("({text})"),
            false => text,
        };
        match self {
            Formula::State(code) => {
                let level = if is_part { ALONE } else { 0 };
                names.block(code, level, 0, before)
            }
            Formula::Not(one) => brackets(format!("not {}", one.text(names, before + 4, true))),
            Formula::Always(one) => brackets(format!("always {}", one.word(names, before + 7))),
            Formula::Eventually(one) => {
                brackets(format!("eventually {}", one.word(names, before + 11)))
            }
            Formula::Row(op, all) => {
                let all: Vec<_> = all.iter().map(|one| one.text(names, 0, true)).collect();
                brackets(all.join(&format!(" {} ", word(*op))))
            }
            Formula::LeadsTo(both) => {
                let [a, b] = &**both;
                let first = a.text(names, before, true);
                brackets(format!("{first} leads to {}", b.text(names, 0, true)))
            }
        }
    }

    /// What stands after `always` or `eventually`.
    fn word(&self, names: &Text, before: usize) -> String {
        let is_part = matches!(self, Formula::Row(..) | Formula::LeadsTo(_));
        self.text(names, before, is_part)
    }
}

impl<'a> Writer<'a> {
    /// The properties of the `.cfg` file.
    /// `open` are the promises for which there is no `fair` line.
    pub fn rules(&mut self, time: &'a Time, open: &[&'a Promise]) -> Out<Vec<Rule>> {
        let mut assumed = Vec::new();
        for one in &time.assumed {
            assumed.push(self.formula(one, &around(one.place))?);
        }
        let is_time = |property: &Property| matches!(property.kind, Kind::Time(_));
        if time.properties.iter().any(is_time) {
            for promise in open {
                let env = around(promise.fair.place);
                let promise = self.promise(&promise.scope, &promise.fair, &env)?;
                if promise != Formula::State(truth(true)) {
                    assumed.push(promise);
                }
            }
        }
        // Expanded fairness conditions have no free parameters. Give large
        // state predicates their own definitions so each property stays small.
        let mut predicates = Vec::new();
        for formula in &mut assumed {
            formula.codes(&mut predicates);
        }
        for code in to_extract(predicates) {
            let id = self.defs.len();
            let call = Rc::new(Node::Def(Callee::Def(id), Vec::new()));
            self.defs.push(Def {
                name: "fair_condition".into(),
                params: vec![],
                body: Some(std::mem::replace(code, call)),
                found: self.find.kinds.bool(Plain::Any),
                same: None,
                is_value: false,
                is_inside: false,
                place: time.properties.first().map(|p| p.place),
            });
        }
        let mut all = Vec::new();
        for property in &time.properties {
            let mut env = around(property.place);
            let mut each = Vec::new();
            for bounds in &property.scope {
                env.place.file = bounds.file;
                each.extend(self.loops(&bounds.bounds, &mut env)?.0);
            }
            let formula = match &property.kind {
                Kind::Start(part) => self.state(part, &env)?,
                Kind::Always(part) => always(self.state(part, &env)?),
                Kind::Steps(act) => always(self.allowed(act, &env)?),
                Kind::Time(formula) => {
                    let formula = self.formula(formula, &env)?;
                    match assumed.is_empty() {
                        true => formula,
                        false => Formula::implies(Formula::row(Op::And, assumed.clone()), formula),
                    }
                }
            };
            all.push(Rule {
                name: property.name.clone(),
                place: property.place,
                each,
                formula,
            });
        }
        Ok(all)
    }

    /// `CONSTRAINT` and `ACTION_CONSTRAINT`
    pub fn limits(&mut self) -> Out<Vec<(Code, Place)>> {
        let spec = self.spec;
        let mut all = Vec::new();
        for (rules, is_step) in [(&spec.constraints, false), (&spec.action_constraints, true)] {
            for rule in rules {
                let flat = &spec.defs[rule.def.at()];
                let (crate::flat::FlatBody::Term(body), Some(place)) = (&flat.body, flat.place)
                else {
                    continue;
                };
                let code = match is_step {
                    true => {
                        let code = self.step(body, &around(place))?;
                        self.of_steps(code)
                    }
                    false => self.condition(body, &around(place))?,
                };
                if *code != Node::Bool(true) {
                    all.push((code, place));
                }
            }
        }
        Ok(all)
    }

    /// A limit on steps never says something about the first state. Qedo takes a part without `was`,
    /// as in `x' > 0`, for one about all states, unless it stands behind an `or`.
    fn of_steps(&self, code: Code) -> Code {
        let is_clear = match &*code {
            Node::Bool(_) => return code,
            Node::Row(Op::And, _) | Node::Def(..) => false,
            _ => has_was(&code),
        };
        if is_clear {
            return code;
        }
        let variables = self.spec.variables.iter();
        let written = variables.filter(|id| self.find.variables[id] != NOTHING);
        let same = written.map(|id| {
            let now: Code = Rc::new(Node::Symbol(*id));
            row(Op::Equal, Rc::new(Node::Was(now.clone())), now)
        });
        join(Op::Or, vec![join(Op::And, same.collect()), code])
    }

    fn state(&mut self, part: &'a Part, env: &Env<'a>) -> Out<Formula> {
        let mut env = env.clone();
        env.place.file = part.file;
        Ok(Formula::State(self.condition(&part.term, &env)?))
    }

    /// `[A]_v`. The step that changes nothing comes first, as TLC does not compute `A` for the first
    /// state.
    fn allowed(&mut self, act: &'a Act, env: &Env<'a>) -> Out<Formula> {
        let (action, same) = self.act(act, env)?;
        Ok(Formula::State(join(Op::Or, vec![same, action])))
    }

    /// `<<A>>_v`
    fn happens(&mut self, act: &'a Act, env: &Env<'a>) -> Out<Formula> {
        let (action, same) = self.act(act, env)?;
        Ok(Formula::State(join(Op::And, vec![not(&same), action])))
    }

    /// The code for `A` and for `UNCHANGED v`.
    fn act(&mut self, act: &'a Act, env: &Env<'a>) -> Out<(Code, Code)> {
        let mut env = env.clone();
        env.place.file = act.action.file;
        let action = self.step(&act.action.term, &env)?;
        env.place.file = act.sub.file;
        self.in_step = true;
        let sub = self.write(&act.sub.term, &env);
        self.in_step = false;
        Ok((action, self.looking_back(&unchanged(&sub?.code))?))
    }

    fn formula(&mut self, formula: &'a time::Formula, env: &Env<'a>) -> Out<Formula> {
        self.part_of(formula, env, &mut 0)
    }

    fn part_of(
        &mut self,
        formula: &'a time::Formula,
        env: &Env<'a>,
        parts: &mut usize,
    ) -> Out<Formula> {
        *parts += 1;
        if *parts > MAX_PARTS {
            let message = "this rule is too long for Qedo";
            let help =
                "each `\\A` and `\\E` with something about time in it is written out for all \
                        members of its set";
            return Err(self.time_problem(formula.place, message, help));
        }
        let mut one =
            |writer: &mut Self, formula: &'a time::Formula| writer.part_of(formula, env, parts);
        Ok(match &formula.kind {
            FormulaKind::State(part) => self.state(part, env)?,
            FormulaKind::Not(inner) => one(self, inner)?.not(),
            FormulaKind::And(all) | FormulaKind::Or(all) => {
                let is_and = matches!(formula.kind, FormulaKind::And(_));
                let all = all.iter().map(|inner| one(self, inner));
                let all = all.collect::<Out<Vec<_>>>()?;
                Formula::row(if is_and { Op::And } else { Op::Or }, all)
            }
            FormulaKind::Implies(both) => {
                let [a, b] = &**both;
                Formula::implies(one(self, a)?, one(self, b)?)
            }
            FormulaKind::If(all) => {
                let [test, yes, no] = &**all;
                let (test, yes, no) = (one(self, test)?, one(self, yes)?, one(self, no)?);
                let other = Formula::implies(test.clone().not(), no);
                Formula::row(Op::And, vec![Formula::implies(test, yes), other])
            }
            FormulaKind::Always(inner) => always(one(self, inner)?),
            FormulaKind::Eventually(inner) => eventually(one(self, inner)?),
            FormulaKind::LeadsTo(both) => {
                let [a, b] = &**both;
                Formula::LeadsTo(Box::new([one(self, a)?, one(self, b)?]))
            }
            FormulaKind::Often(act) => always(eventually(self.happens(act, env)?)),
            FormulaKind::AtLast(act) => eventually(always(self.allowed(act, env)?)),
            FormulaKind::Each { all, bounds, body } => {
                self.each_of(*all, bounds, body, env, parts)?
            }
            FormulaKind::Fair(fair) => self.kept(fair, env)?,
            FormulaKind::Steps(_) | FormulaKind::Once(_) => {
                unreachable!("`time::read` leaves none of these")
            }
        })
    }

    /// The promise `WF_v(A)` or `SF_v(A)` as a rule: such a step happens again and again, or it is not
    /// possible again and again, or for good.
    pub fn kept(&mut self, fair: &'a Fair, env: &Env<'a>) -> Out<Formula> {
        let possible = self.state(&fair.enabled, env)?;
        if matches!(&possible, Formula::State(code) if **code == Node::Bool(false)) {
            return Ok(Formula::State(truth(true)));
        }
        let happens = self.happens(&fair.act, env)?;
        Ok(match fair.strong {
            false => always(eventually(Formula::row(
                Op::Or,
                vec![possible.not(), happens],
            ))),
            true => {
                let never = eventually(always(possible.not()));
                Formula::row(Op::Or, vec![never, always(eventually(happens))])
            }
        })
    }

    pub fn time_problem(&self, place: Place, message: &str, help: &str) -> Box<Problem> {
        Box::new(problem_at(self.spec, place, message, help))
    }

    /// `\A` or `\E` with something about time in it: one part for each member of the sets.
    fn each_of(
        &mut self,
        all: bool,
        bounds: &'a Bounds,
        body: &'a time::Formula,
        env: &Env<'a>,
        parts: &mut usize,
    ) -> Out<Formula> {
        let mut env = env.clone();
        env.place.file = bounds.file;
        let mut found = Vec::new();
        for env in &self.each_value(bounds, &env)? {
            found.push(self.part_of(body, env, parts)?);
        }
        Ok(Formula::row(if all { Op::And } else { Op::Or }, found))
    }

    /// The names of `bounds` with each of their values.
    fn each_value(&mut self, bounds: &'a Bounds, env: &Env<'a>) -> Out<Vec<Env<'a>>> {
        let mut envs = vec![env.clone()];
        for bound in &bounds.bounds[..] {
            let members = self.all_members(bound, bounds, env)?;
            // `<<a, b>>` is one name for all.
            let (count, parts) = match &bound.names {
                Binder::Each(names) => (names.len(), None),
                Binder::Tuple(names) => (1, Some(names)),
            };
            for at in 0..count {
                let mut next = Vec::new();
                for env in &envs {
                    for value in &members {
                        next.push(match (&bound.names, parts) {
                            (_, Some(names)) => self.apart(names, value, &bound.set, env)?,
                            (Binder::Each(names) | Binder::Tuple(names), None) => {
                                env.with(names[at], Bound::Value(value.clone()))
                            }
                        });
                    }
                    if next.len() > MAX_PARTS {
                        let message = "this rule is too long for Qedo";
                        let help = "it is written out for all members of these sets";
                        return Err(self.time_problem(formula_place(bounds), message, help));
                    }
                }
                envs = next;
            }
        }
        Ok(envs)
    }

    /// The names of `<<a, b>>` for one value.
    fn apart(
        &mut self,
        names: &[LocalId],
        value: &Written,
        at: &Term,
        env: &Env<'a>,
    ) -> Out<Env<'a>> {
        let mut env = env.clone();
        for (name, place) in names.iter().zip(1..) {
            let key = Written {
                code: int(place),
                of: self.find.kinds.int(Plain::One(place)),
            };
            let part = self.index(value.clone(), key, at, &env)?;
            env.names.push((*name, Bound::Value(part)));
        }
        Ok(env)
    }

    /// A promise for all values of the names around it.
    fn promise(&mut self, scope: &'a [Scope], fair: &'a Fair, env: &Env<'a>) -> Out<Formula> {
        let mut env = env.clone();
        Ok(match scope {
            [] => self.kept(fair, &env)?,
            [Scope::When(test), rest @ ..] => {
                let test = self.state(test, &env)?;
                Formula::implies(test, self.promise(rest, fair, &env)?)
            }
            [Scope::Each(bounds), rest @ ..] => {
                env.place.file = bounds.file;
                let mut all = Vec::new();
                for env in &self.each_value(bounds, &env)? {
                    all.push(self.promise(rest, fair, env)?);
                }
                Formula::row(Op::And, all)
            }
        })
    }

    /// The members of a set that only the constants decide.
    fn all_members(
        &mut self,
        bound: &'a TlaBound,
        bounds: &Bounds,
        env: &Env<'a>,
    ) -> Out<Vec<Written>> {
        let set = self.set(&bound.set, env)?;
        let known = self.find.kinds.get(set.of).set.as_ref();
        let Some(known) = known.and_then(|set| set.exact.clone()) else {
            let message = "Qedo cannot list the members of this set for a rule about time";
            let help = "it can list ranges and sets that are written out, and `SUBSET`, `\\X` and \
                        records of them, if only constants are in them";
            let place = Place {
                file: bounds.file,
                span: bound.set.span,
            };
            return Err(self.time_problem(place, message, help));
        };
        let mut all = Vec::new();
        for member in known.iter() {
            all.push(self.known(member, set.of, &bound.set, env)?);
        }
        Ok(all)
    }

    /// The code for a member of a set of the type `of`.
    fn known(
        &mut self,
        member: &Constant,
        of: crate::types::TypeId,
        at: &Term,
        env: &Env<'a>,
    ) -> Out<Written> {
        let one = std::iter::once(member.clone()).collect();
        let of_set = self.find.kinds.exact(one);
        let member_of = self.find.kinds.member(of_set);
        self.form(of, at, env)?;
        let form = self.form(member_of, at, env)?;
        let code = super::model::value(member, &form);
        let code = code.map_err(|no| self.refused(at, env, no))?;
        Ok(Written {
            code,
            of: member_of,
        })
    }

    // --- steps ---

    /// A condition on a step, which looks back from the state after it.
    fn step(&mut self, term: &'a Term, env: &Env<'a>) -> Out<Code> {
        // What is not about a step is written with the other definitions.
        self.in_step = true;
        let code = self.condition(term, env);
        self.in_step = false;
        self.looking_back(&code?)
    }

    /// `code`, in which `Next` has the new values, from the state after the step.
    fn looking_back(&mut self, code: &Code) -> Out<Code> {
        self.write_defs()?;
        Ok(Back::new(self).code(code))
    }
}

/// The names of the model, at a place.
pub fn around<'a>(place: Place) -> Env<'a> {
    Env {
        level: 0,
        names: Vec::new(),
        place: Location {
            file: place.file,
            ring: None,
        },
        case: None,
    }
}

fn formula_place(bounds: &Bounds) -> Place {
    Place {
        file: bounds.file,
        span: bounds.span,
    }
}

fn has_was(code: &Code) -> bool {
    matches!(&**code, Node::Was(_)) || code.inside().into_iter().any(has_was)
}

fn word(op: Op) -> &'static str {
    match op {
        Op::And => "and",
        Op::Or => "or",
        _ => "implies",
    }
}

/// Turns conditions on a step around: from the state before it to the one after it.
struct Back<'w, 'a> {
    writer: &'w mut Writer<'a>,
    /// Whether each definition reads a variable, maybe through others.
    reads: Vec<bool>,
}

impl<'w, 'a> Back<'w, 'a> {
    fn new(writer: &'w mut Writer<'a>) -> Self {
        let mut reads = vec![false; writer.defs.len()];
        let mut users = vec![Vec::new(); writer.defs.len()];
        for (at, def) in writer.defs.iter().enumerate() {
            let mut codes: Vec<_> = def.body.iter().collect();
            while let Some(code) = codes.pop() {
                match &**code {
                    Node::Symbol(id) => reads[at] |= writer.find.variables.contains_key(id),
                    Node::Def(Callee::Def(used), _) => users[*used].push(at),
                    _ => {}
                }
                codes.extend(code.inside());
            }
        }
        let mut waiting: Vec<_> = (0..reads.len()).filter(|at| reads[*at]).collect();
        while let Some(at) = waiting.pop() {
            for user in std::mem::take(&mut users[at]) {
                if !reads[user] {
                    reads[user] = true;
                    waiting.push(user);
                }
            }
        }
        Back { writer, reads }
    }

    /// Whether `code` has a value from before the step, and one from after it.
    fn looks(&self, code: &Code) -> (bool, bool) {
        let (mut at_old, mut at_new) = (false, false);
        let mut waiting = vec![code];
        while let Some(code) = waiting.pop() {
            match &**code {
                Node::Symbol(id) => at_old |= self.writer.find.variables.contains_key(id),
                Node::Next(_) => {
                    at_new = true;
                    continue;
                }
                Node::Def(Callee::Def(def), _) => at_old |= self.reads[*def],
                _ => {}
            }
            waiting.extend(code.inside());
        }
        (at_old, at_new)
    }

    fn code(&mut self, code: &Code) -> Code {
        if let Node::Next(inner) = &**code {
            return inner.clone();
        }
        if self.looks(code) == (true, false) {
            return Rc::new(Node::Was(code.clone()));
        }
        Rc::new(match code.with(&mut |inner| self.code(inner)) {
            Node::Def(Callee::Def(def), args) if self.reads[def] => {
                Node::Def(Callee::Def(self.def(def)), args)
            }
            found => found,
        })
    }

    /// The definition that says about the state before the step what `def` says about the state now.
    fn def(&mut self, def: usize) -> usize {
        if let Some(known) = self.writer.backs.get(&def) {
            return *known;
        }
        let new = self.writer.defs.len();
        self.writer.backs.insert(def, new);
        self.reads.push(true);
        let own = &self.writer.defs[def];
        let body = own.body.clone().expect("it is written");
        self.writer.defs.push(Def {
            name: own.name.clone(),
            params: own.params.clone(),
            body: None,
            found: own.found,
            same: None,
            is_value: own.is_value,
            is_inside: own.is_inside,
            place: own.place,
        });
        let body = self.before(&body);
        self.writer.defs[new].body = Some(body);
        new
    }

    /// The same for its text.
    fn before(&mut self, code: &Code) -> Code {
        match &**code {
            Node::Symbol(id) if self.writer.find.variables.contains_key(id) => {
                Rc::new(Node::Was(code.clone()))
            }
            Node::Def(Callee::Def(def), args) if self.reads[*def] => {
                let args = args.iter().map(|arg| self.before(arg)).collect();
                Rc::new(Node::Def(Callee::Def(self.def(*def)), args))
            }
            _ => Rc::new(code.with(&mut |inner| self.before(inner))),
        }
    }
}

fn to_extract(predicates: Vec<&mut Code>) -> Vec<&mut Code> {
    if predicates.iter().any(|code| code.is_longer(250)) || predicates.len() > 12 {
        predicates
            .into_iter()
            .filter(|code| code.is_longer(25))
            .collect()
    } else {
        Vec::new()
    }
}

#[test]
fn split_only_large_fairness_conditions() {
    let count = |n, size| {
        let mut codes = vec![call("len", vec![int(1); size]); n];
        codes.push(truth(true));
        to_extract(codes.iter_mut().collect()).len()
    };
    assert_eq!(count(11, 249), 0);
    assert_eq!(count(12, 25), 12);
    assert_eq!(count(12, 24), 0);
    assert_eq!(count(1, 250), 1);
}
