//! Writes the promises `WF_v(A)` and `SF_v(A)` of the specification as `fair` lines.
//!
//! Such a line names actions of the model, maybe for some values and under a condition:
//!
//! ```text
//! \A p \in Procs : WF_vars(Leave(p))    fair for each p in Procs: Leave(p)
//! WF_vars(open /\ \E p \in Procs : Enter(p))    fair: Enter when open
//! ```
//!
//! So each branch of `A` has to be one of `Next`, but for the values of its names and for conditions
//! that `A` has in addition. The lines of both are compared to find that out. If this finds no action,
//! the promise stands in front of each rule about time, see [`super::rule`].

use super::action::{given, Action, Known, Line, Param, Values};
use super::code::*;
use super::expr::Writer;
use super::names::Text;
use super::rule::around;
use crate::flat::{Given, Source};
use crate::names::{Place, SymbolId};
use crate::steps::Plain as Step;
use crate::time::{Promise, Scope};
use crate::types::find::Out;
use crate::types::{constant, Constant, Constants, Name, Plain, TypeId};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

/// How many lines and parts of them may be compared for one promise.
const MAX_WORK: usize = 200_000;

/// How many values a set may have that gets a name in the model for such a line.
pub const MAX_VALUES: usize = 200;

/// A `fair` line.
#[derive(Debug)]
pub struct Fair {
    pub strong: bool,
    pub place: Place,
    /// `for each x in S:`
    each: Vec<(Rc<str>, Code)>,
    /// One of these has to happen.
    all: Vec<Named>,
}

/// What a promise needs.
pub enum Kept {
    Line(Fair),
    /// Nothing, as its step never changes anything.
    Always,
    /// No line can say it.
    Open,
}

/// An action in such a line.
#[derive(Clone, Debug, PartialEq)]
struct Named {
    /// `some x in S:`
    some: Vec<(Rc<str>, Code)>,
    action: usize,
    /// The values of the parameters that matter.
    values: Vec<(Rc<str>, Code)>,
    when: Code,
}

impl Fair {
    pub fn codes(&mut self) -> Vec<&mut Code> {
        let mut all: Vec<_> = self.each.iter_mut().map(|(_, set)| set).collect();
        for own in &mut self.all {
            all.extend(own.some.iter_mut().map(|(_, set)| set));
            all.extend(own.values.iter_mut().map(|(_, value)| value));
            all.push(&mut own.when);
        }
        all
    }

    pub fn text(&self, names: &Text, actions: &[Action]) -> String {
        let mut text = if self.strong { "strongly fair" } else { "fair" }.to_string();
        let each: Vec<_> = (self.each.iter())
            .map(|(name, set)| format!(" for each {name} in {}", names.at(set, SET)))
            .collect();
        text.push_str(&each.join(":"));
        text.push_str(": ");
        let is_alone = self.all.len() == 1;
        let all = self.all.iter();
        let all: Vec<_> = all
            .map(|own| own.text(names, &actions[own.action], is_alone))
            .collect();
        text + &all.join(" or ")
    }
}

impl Named {
    fn text(&self, names: &Text, action: &Action, is_alone: bool) -> String {
        let some = self.some.iter();
        let some = some.map(|(name, set)| format!("some {name} in {}: ", names.at(set, SET)));
        let mut text = some.collect::<String>() + &action.name;
        if !self.values.is_empty() {
            let values = action.params.iter().map(|(name, _)| {
                let own = self.values.iter().find(|(own, _)| own == name);
                own.map_or("_".to_string(), |(_, value)| names.code(value))
            });
            text.push_str(&format!("({})", values.collect::<Vec<_>>().join(", ")));
        }
        let is_plain = self.some.is_empty() && *self.when == Node::Bool(true);
        if *self.when != Node::Bool(true) {
            let when = names.code(&self.when);
            // Else it is not clear what belongs to the condition.
            text.push_str(&match &*self.when {
                Node::Row(Op::Or | Op::Implies, _) | Node::If(_) => format!(" when ({when})"),
                _ => format!(" when {when}"),
            });
        }
        match is_alone || is_plain {
            true => text,
            false => format!("({text})"),
        }
    }
}

impl<'a> Writer<'a> {
    /// How the model says a promise. `steps` are the branches of its action, and `all_lines` is from
    /// [`Self::compared`]. This gives the actions parameters that the line needs.
    pub fn fair(
        &mut self,
        promise: &'a Promise,
        steps: &'a [Step],
        actions: &mut [Action],
        all_lines: &[Vec<Line>],
    ) -> Out<Kept> {
        let mut env = around(promise.fair.place);
        let (mut known, mut scope, mut when) = (Known::new(), Vec::new(), Vec::new());
        for own in &promise.scope {
            match own {
                Scope::Each(bounds) => {
                    env.place.file = bounds.file;
                    self.names(&bounds.bounds, &mut env, &mut known, &mut scope)?;
                }
                Scope::When(part) => {
                    env.place.file = part.file;
                    when.push(self.condition(&part.term, &env)?);
                }
            }
        }
        let mut lets = Vec::new();
        let scope = without_lets(&scope, &mut lets);
        let mut each = Vec::new();
        for line in scope {
            let Line::Pick(name, set) = line else {
                unreachable!("these are names");
            };
            each.push((name, set));
        }
        let when = when.iter().map(|code| with_lets(code, &lets)).collect();
        let when = join(Op::And, when);
        env.place.file = promise.fair.act.sub.file;
        let sub = self.write(&promise.fair.act.sub.term, &env)?.code;
        self.write_defs()?;
        let Some(sub) = self.variables_of(&sub) else {
            return Ok(Kept::Open);
        };
        let mut all: Vec<Named> = Vec::new();
        for step in steps {
            let mut known = known.clone();
            let lines = self.plain_lines(step, &env, &mut known)?;
            self.write_defs()?;
            let mut changes = BTreeSet::new();
            given(&lines, &mut changes);
            if !changes.is_subset(&sub) {
                return Ok(Kept::Open);
            }
            // A step that changes nothing is none that anyone waits for.
            if changes.is_empty() && !lines.iter().any(|line| matches!(line, Line::Fail(_))) {
                continue;
            }
            let arguments = self.arguments();
            let lines = without_lets(&lines, &mut lets.clone());
            let lines = self.without_defs(&lines, &arguments);
            let found = self.named(&lines, &known, &each, &when, actions, all_lines);
            let Some(found) = found else {
                return Ok(Kept::Open);
            };
            if !all.contains(&found) {
                all.push(found);
            }
        }
        if all.is_empty() {
            return Ok(Kept::Always);
        }
        for own in &all {
            let action = &mut actions[own.action];
            action.is_promised = true;
            for (name, _) in &own.values {
                action.make_param(name);
            }
        }
        Ok(Kept::Line(Fair {
            strong: promise.fair.strong,
            place: promise.fair.place,
            each,
            all,
        }))
    }

    /// The variables of `<<x, y>>`.
    fn variables_of(&self, code: &Code) -> Option<BTreeSet<SymbolId>> {
        let mut all = BTreeSet::new();
        let mut waiting = vec![code];
        while let Some(code) = waiting.pop() {
            match &**code {
                // Constants do not matter, as no step changes them.
                Node::Symbol(id) => {
                    all.insert(*id);
                }
                Node::Int(_) | Node::Bool(_) | Node::Name(_) => {}
                Node::Tuple(items) | Node::List(items) => waiting.extend(items),
                Node::Def(Callee::Def(def), _) => {
                    waiting.push(self.defs[*def].body.as_ref()?);
                }
                _ => return None,
            }
        }
        Some(all)
    }

    /// The definitions that only stand for an argument.
    fn arguments(&self) -> HashSet<usize> {
        let all = self.cases.iter().filter(|((case, is_values, _), _)| {
            let def = self.find.def_of(*case);
            !is_values && self.spec.defs[def.at()].source == Source::Argument
        });
        all.map(|(_, at)| *at).collect()
    }

    /// `code` with the texts of these definitions, so that it is compared as if they were not there.
    /// This stops when there is nothing in `left`.
    fn expanded(&self, code: &Code, arguments: &HashSet<usize>, left: &Cell<usize>) -> Code {
        if left.get() == 0 {
            return code.clone();
        }
        left.set(left.get() - 1);
        let code = Rc::new(code.with(&mut |inner| self.expanded(inner, arguments, left)));
        let Node::Def(Callee::Def(def), args) = &*code else {
            return code;
        };
        let own = &self.defs[*def];
        let (true, Some(body)) = (arguments.contains(def), &own.body) else {
            return code;
        };
        let mut body = body.clone();
        let mut params: Vec<_> = own.params.iter().map(|(name, _)| name.clone()).collect();
        let is_same = params
            .iter()
            .zip(args)
            .all(|(name, arg)| *arg == local(name));
        if !is_same {
            // No name in the text may hide one of an argument.
            let mut names = names_in(&body);
            names.extend(params.iter().cloned());
            let is_used = |name: &str, all: &[Rc<str>]| {
                all.iter().any(|own| **own == *name) || args.iter().any(|arg| arg.uses(name))
            };
            for at in 0..names.len() {
                let name = names[at].clone();
                if !args.iter().any(|arg| arg.uses(&name)) {
                    continue;
                }
                let mut new = (2..).map(|count| format!("{name}_{count}"));
                let new = new.find(|new| !is_used(new, &names)).expect("one is free");
                let new: Rc<str> = new.into();
                body = body.renamed(&name, &new);
                for own in names.iter_mut().chain(&mut params) {
                    if *own == name {
                        *own = new.clone();
                    }
                }
            }
        }
        let params = params.iter().zip(args);
        let body = params.fold(body, |body, (name, arg)| body.with_value(name, arg));
        self.expanded(&body, arguments, left)
    }

    /// The value of `code`, if the constants decide it and it is short.
    fn constant_of(&self, code: &Code) -> Option<Constant> {
        let list = |items: &[Code]| {
            let items = items.iter().zip(1..);
            let items = items.map(|(item, at)| Some((Constant::Int(at), self.constant_of(item)?)));
            Some(Constant::Function(Rc::new(items.collect::<Option<_>>()?)))
        };
        Some(match &**code {
            Node::Int(number) => Constant::Int(*number),
            Node::Bool(is_true) => Constant::Bool(*is_true),
            Node::Name(name) => Constant::Name(name.clone()),
            Node::Symbol(id) => {
                let given = self.spec.constants.iter().find(|(own, _)| own == id);
                match &*given?.1 {
                    Given::Value(value) => constant(value),
                    Given::Table(_) => return None,
                }
            }
            Node::Def(Callee::Def(def), _) => {
                return self.constant_of(self.defs[*def].body.as_ref()?);
            }
            Node::Row(op @ (Op::Plus | Op::Minus), items) => {
                let mut sum = None;
                for item in items {
                    let Constant::Int(own) = self.constant_of(item)? else {
                        return None;
                    };
                    sum = Some(match (sum, op) {
                        (None, _) => own,
                        (Some(sum), Op::Plus) => i64::checked_add(sum, own)?,
                        (Some(sum), _) => i64::checked_sub(sum, own)?,
                    });
                }
                Constant::Int(sum?)
            }
            Node::Tuple(items) | Node::List(items) => return list(items),
            Node::Record(shape, items) => {
                let names = shape.names.iter().cloned();
                let names = names.map(|name| Constant::Name(Name::String(name)));
                let items = names.zip(items);
                let items = items.map(|(name, item)| Some((name, self.constant_of(item)?)));
                Constant::Function(Rc::new(items.collect::<Option<_>>()?))
            }
            _ => return None,
        })
    }

    /// Whether the values that a place such as `x[p]` can have are all in this set.
    fn is_always_in(&self, place: &Node, all: &Constants) -> bool {
        let mut place = place;
        let mut path = Vec::new();
        while let Node::Index(base, _) = place {
            path.push(());
            place = base;
        }
        let Node::Symbol(id) = place else {
            return false;
        };
        let Some(mut of) = self.find.variables.get(id).copied() else {
            return false;
        };
        for () in path {
            of = match &self.find.kinds.get(of).function {
                Some(function) => function.value,
                None => return false,
            };
        }
        let found = self.all_of(of, all.len());
        found.is_some_and(|found| found.iter().all(|one| all.contains(one)))
    }

    /// The values of a type, if it has no more than `most`.
    pub fn all_of(&self, of: TypeId, most: usize) -> Option<Vec<Constant>> {
        let kind = self.find.kinds.get(of);
        if kind.is_unknown {
            return None;
        }
        let mut found = Vec::new();
        match kind.bool {
            Plain::No => {}
            Plain::One(is_true) => found.push(Constant::Bool(is_true)),
            Plain::Any => found.extend([false, true].map(Constant::Bool)),
        }
        match kind.int {
            Plain::No => {}
            Plain::One(number) => found.push(Constant::Int(number)),
            Plain::Any => return None,
        }
        found.extend(kind.names.iter().cloned().map(Constant::Name));
        if let Some(function) = &kind.function {
            for (names, types) in function.shapes.iter().flat_map(|all| &**all) {
                let mut records = vec![BTreeMap::new()];
                for (name, of) in names.iter().zip(&**types) {
                    let values = self.all_of(*of, most)?;
                    if records.len() * values.len() > most {
                        return None;
                    }
                    let name = Constant::Name(Name::String(name.clone()));
                    let with = |record: &BTreeMap<_, _>| {
                        let record = record.clone();
                        let values = values.clone().into_iter();
                        let name = name.clone();
                        values.map(move |value| {
                            let mut record = record.clone();
                            record.insert(name.clone(), value);
                            record
                        })
                    };
                    records = records.iter().flat_map(with).collect();
                }
                let records = records.into_iter().map(Rc::new);
                found.extend(records.map(Constant::Function));
            }
            function.shapes.as_ref()?;
        }
        if let Some(set) = &kind.set {
            let mut sets = vec![BTreeSet::new()];
            for member in self.all_of(set.of, most)? {
                for at in 0..sets.len() {
                    let own = sets[at].iter().cloned().chain([member.clone()]);
                    sets.push(own.collect());
                }
                if sets.len() > most {
                    return None;
                }
            }
            found.extend(sets.into_iter().map(|set| Constant::Set(set.into())));
        }
        (found.len() <= most).then_some(found)
    }

    /// Whether no set in it depends on the state.
    fn is_constant(&self, own: &Named) -> bool {
        let mut reads = BTreeSet::new();
        (own.some.iter()).for_each(|(_, set)| self.reads_of(set, &mut reads));
        reads.is_disjoint(&self.find.variables.keys().copied().collect())
    }

    /// The lines of all actions, as they are compared.
    pub fn compared(&self, actions: &[Action]) -> Vec<Vec<Line>> {
        let arguments = self.arguments();
        let all = actions.iter();
        all.map(|action| self.lines_of(action, &arguments))
            .collect()
    }

    fn lines_of(&self, action: &Action, arguments: &HashSet<usize>) -> Vec<Line> {
        let own = action.params.iter().map(|(name, set)| match set {
            Param::Code(set) | Param::Exact(set, _) => Line::Pick(name.clone(), set.clone()),
        });
        let own = own.chain(action.lines.iter().cloned());
        self.without_defs(
            &without_lets(&own.collect::<Vec<_>>(), &mut Vec::new()),
            arguments,
        )
    }

    /// The lines without the definitions in `arguments`. They have no `let`: the names in the texts of
    /// those may be the same.
    fn without_defs(&self, lines: &[Line], arguments: &HashSet<usize>) -> Vec<Line> {
        let left = Cell::new(MAX_WORK);
        let lines = lines.iter();
        let lines = lines.map(|line| line.with(&|code| self.expanded(code, arguments, &left)));
        lines.collect()
    }

    /// The action that a step with these lines is.
    fn named(
        &self,
        lines: &[Line],
        known: &Known,
        each: &[(Rc<str>, Code)],
        when: &Code,
        actions: &[Action],
        all_lines: &[Vec<Line>],
    ) -> Option<Named> {
        let mut compare = Compare {
            writer: self,
            work: 0,
            same: HashSet::new(),
        };
        actions.iter().enumerate().find_map(|(at, action)| {
            let found = compare.lines(lines, &all_lines[at], Found::default(), true)?;
            let step = Lines {
                step: lines,
                own: &all_lines[at],
                each,
            };
            let own = named(at, action, found, known, when, &step, &mut compare);
            own.filter(|own| self.is_constant(own))
        })
    }
}

/// What is compared, and the names around the step.
struct Lines<'b> {
    step: &'b [Line],
    own: &'b [Line],
    each: &'b [(Rc<str>, Code)],
}

impl Lines<'_> {
    /// Whether the value of a name of the action always is in the set of that name, or the step has
    /// this as a condition.
    fn is_in_set(&self, name: &str, value: &Code, found: &Found, compare: &mut Compare) -> bool {
        let set = self.own.iter().find_map(|line| match line {
            Line::Pick(own, set) if **own == *name => Some(set),
            _ => None,
        });
        let Some(set) = set else {
            return false;
        };
        // The step and the action may have the same word for different names, so the sets are not
        // compared as text. A name of the action without a value could be any.
        let mut is_set = |from: &Code| {
            let mut own = found.clone();
            compare.is_same(from, set, &mut own) && own.names == found.names
        };
        let mut picks = self.each.iter().chain(&found.picks);
        picks.any(|(own, from)| *value == local(own) && is_set(from))
            || self.step.iter().any(|line| match line {
                Line::When(code) => match &**code {
                    Node::Row(Op::In, parts) => parts[0] == *value && is_set(&parts[1]),
                    _ => false,
                },
                _ => false,
            })
    }
}

/// `found` as a part of a `fair` line, if that can say it.
fn named(
    at: usize,
    action: &Action,
    found: Found,
    known: &Known,
    when: &Code,
    lines: &Lines,
    compare: &mut Compare,
) -> Option<Named> {
    let when = join(Op::And, [vec![when.clone()], found.more.clone()].concat());
    let is_pair = |name: &Rc<str>, value: &Code| match &**value {
        Node::Local(own) => found.pairs.contains(&(own.clone(), name.clone())),
        _ => false,
    };
    // A name of the step that only has to have some value is `_`.
    let mut asked = vec![when.clone()];
    let mut values = Vec::new();
    for (name, value) in &found.names {
        let Some(value) = value else {
            // The action does not use it, so there only has to be a value.
            if !has_values(action.known.get(name)) {
                return None;
            }
            continue;
        };
        if !is_pair(name, value) {
            asked.push(value.clone());
            values.push((name.clone(), value.clone()));
        }
    }
    // The set of a later name may need an earlier one.
    for (name, set) in found.picks.iter().rev() {
        if asked.iter().any(|code| code.uses(name)) {
            asked.push(set.clone());
        }
    }
    for (own, name) in &found.pairs {
        if asked.iter().any(|code| code.uses(own)) {
            values.push((name.clone(), local(own)));
        }
    }
    // Each value has to be one that the action can take, and that a line can say. All names in them
    // are from `for each` or `some`, as no other name of the step has known values.
    for (name, value) in &values {
        let own = action.known.get(name);
        let all = own.map(|own| &own.all);
        let param = action.params.iter().find(|(own, _)| own == name);
        if param.is_none() && all.is_none_or(|all| all.len() > MAX_VALUES) {
            return None;
        }
        if is_pair(name, value) || lines.is_in_set(name, value, &found, compare) {
            continue;
        }
        if own.is_none_or(|own| !own.is_exact) {
            return None;
        }
        let is_in = match (&**value, all) {
            (Node::Local(own), Some(all)) => {
                (known.get(own)).is_some_and(|own| own.all.is_subset(all))
            }
            (place, Some(all)) => match compare.writer.constant_of(value) {
                Some(value) => all.contains(&value),
                None => compare.writer.is_always_in(place, all),
            },
            _ => false,
        };
        if !is_in {
            return None;
        }
    }
    let mut some = Vec::new();
    for (name, set) in &found.picks {
        let is_asked = asked.iter().any(|code| code.uses(name));
        let has_pair = found.pairs.iter().any(|(own, _)| own == name);
        if !is_asked && has_pair {
            continue;
        }
        if is_asked {
            some.push((name.clone(), set.clone()));
        } else if !has_values(known.get(name)) {
            return None;
        }
    }
    Some(Named {
        some,
        action: at,
        values,
        when,
    })
}

/// Whether there always is a value.
fn has_values(all: Option<&Values>) -> bool {
    all.is_some_and(|all| all.is_exact && !all.all.is_empty())
}

/// The names that loops in `code` bind.
fn names_in(code: &Code) -> Vec<Rc<str>> {
    let mut all = Vec::new();
    let mut waiting = vec![code];
    while let Some(own) = waiting.pop() {
        if let Node::Each(.., loops) | Node::Find(_, loops, _) = &**own {
            all.extend(loops.iter().flat_map(|own| own.names.iter().cloned()));
        }
        waiting.extend(own.inside());
    }
    all
}

/// `lines` with the value of each `let` in the place of its name.
fn without_lets(lines: &[Line], lets: &mut Vec<(Rc<str>, Code)>) -> Vec<Line> {
    let mut all = Vec::new();
    for line in lines {
        match line {
            Line::Let(name, value) => lets.push((name.clone(), with_lets(value, lets))),
            Line::If(test, then, other) => all.push(Line::If(
                with_lets(test, lets),
                without_lets(then, &mut lets.clone()),
                without_lets(other, &mut lets.clone()),
            )),
            _ => all.push(line.with(&|code| with_lets(code, lets))),
        }
    }
    all
}

fn with_lets(code: &Code, lets: &[(Rc<str>, Code)]) -> Code {
    // No value has a name that comes later.
    let lets = lets.iter().rev();
    lets.fold(code.clone(), |code, (name, value)| {
        code.with_value(name, value)
    })
}

/// How the lines of a step are those of an action.
#[derive(Clone, Default)]
struct Found {
    /// The names of the action with their values in the step, if these are known.
    names: Vec<(Rc<str>, Option<Code>)>,
    /// A name of the step and one of the action for a value from the same set.
    pairs: Vec<(Rc<str>, Rc<str>)>,
    /// All names of the step for a value from a set.
    picks: Vec<(Rc<str>, Code)>,
    /// Conditions that only the step has.
    more: Vec<Code>,
    /// The names of the loops around the code that is compared now.
    loops: Vec<(Rc<str>, Rc<str>)>,
}

struct Compare<'b, 'a> {
    writer: &'b Writer<'a>,
    work: usize,
    /// Definitions that say the same, or that are being compared.
    same: HashSet<(usize, usize)>,
}

impl Compare<'_, '_> {
    /// Whether the lines `step` are the lines `own` of an action, with names and conditions on top if
    /// `is_outside`.
    fn lines(
        &mut self,
        step: &[Line],
        own: &[Line],
        mut found: Found,
        is_outside: bool,
    ) -> Option<Found> {
        self.work += 1;
        if self.work > MAX_WORK {
            return None;
        }
        let Some((first, rest)) = own.split_first() else {
            return step.is_empty().then_some(found);
        };
        if let (Line::Pick(name, set), Some((Line::Pick(other, from), more))) =
            (first, step.split_first())
        {
            let mut found = found.clone();
            if self.is_same(from, set, &mut found) {
                found.names.push((name.clone(), Some(local(other))));
                found.pairs.push((other.clone(), name.clone()));
                found.picks.push((other.clone(), from.clone()));
                if let Some(found) = self.lines(more, rest, found, is_outside) {
                    return Some(found);
                }
            }
        }
        if let (Line::Pick(name, _), true) = (first, is_outside) {
            let mut found = found.clone();
            found.names.push((name.clone(), None));
            if let Some(found) = self.lines(step, rest, found, is_outside) {
                return Some(found);
            }
        }
        let (line, more) = step.split_first()?;
        let mut next = found.clone();
        if self.is_same_line(line, first, &mut next) {
            if let Some(found) = self.lines(more, rest, next, is_outside) {
                return Some(found);
            }
        }
        match line {
            _ if !is_outside => return None,
            Line::When(code) => found.more.push(code.clone()),
            Line::Pick(name, set) => found.picks.push((name.clone(), set.clone())),
            _ => return None,
        }
        self.lines(more, own, found, is_outside)
    }

    fn is_same_line(&mut self, step: &Line, own: &Line, found: &mut Found) -> bool {
        match (step, own) {
            (Line::When(a), Line::When(b)) => self.is_same(a, b, found),
            (Line::Assert(a, one), Line::Assert(b, two)) => one == two && self.is_same(a, b, found),
            (Line::Fail(one), Line::Fail(two)) => one == two,
            (
                Line::Set { place, value, .. },
                Line::Set {
                    place: own,
                    value: new,
                    ..
                },
            ) => self.is_same(place, own, found) && self.is_same(value, new, found),
            (Line::If(a, then, other), Line::If(b, yes, no)) => {
                if !self.is_same(a, b, found) {
                    return false;
                }
                for (step, own) in [(then, yes), (other, no)] {
                    match self.lines(step, own, found.clone(), false) {
                        Some(next) => *found = next,
                        None => return false,
                    }
                }
                true
            }
            _ => false,
        }
    }

    /// Whether `step` is `own`, with the values of its names. This finds values.
    fn is_same(&mut self, step: &Code, own: &Code, found: &mut Found) -> bool {
        self.work += 1;
        if self.work > MAX_WORK {
            return false;
        }
        if let Node::Local(name) = &**own {
            if let Some((other, _)) = found.loops.iter().rev().find(|(_, own)| own == name) {
                return matches!(&**step, Node::Local(own) if own == other);
            }
            let is_inside = found.loops.iter().any(|(own, _)| step.uses(own));
            let known = found.names.iter_mut().rev().find(|(own, _)| own == name);
            return !is_inside
                && match known {
                    Some((_, Some(value))) => value == step,
                    Some((_, value)) => {
                        *value = Some(step.clone());
                        true
                    }
                    // All names of the action are from its lines or loops.
                    None => false,
                };
        }
        match (&**step, &**own) {
            (Node::Def(Callee::Def(a), args), Node::Def(Callee::Def(b), own)) => {
                self.is_same_def(*a, *b) && self.all_same(args.iter().zip(own), found)
            }
            (Node::Each(a, key, value, loops), Node::Each(b, own_key, own_value, own)) => {
                let count = found.loops.len();
                let is_same = a == b
                    && key.is_some() == own_key.is_some()
                    && self.same_loops(loops, own, found)
                    && self.all_same(key.iter().zip(own_key), found)
                    && self.is_same(value, own_value, found);
                found.loops.truncate(count);
                is_same
            }
            (Node::Find(a, loops, body), Node::Find(b, own, own_body)) => {
                let count = found.loops.len();
                let is_same = a == b
                    && self.same_loops(loops, own, found)
                    && self.is_same(body, own_body, found);
                found.loops.truncate(count);
                is_same
            }
            _ => {
                let nothing = |code: &Code| Rc::new(code.with(&mut |_| truth(true)));
                nothing(step) == nothing(own)
                    && self.all_same(step.inside().into_iter().zip(own.inside()), found)
            }
        }
    }

    fn all_same<'b>(
        &mut self,
        mut parts: impl Iterator<Item = (&'b Code, &'b Code)>,
        found: &mut Found,
    ) -> bool {
        parts.all(|(step, own)| self.is_same(step, own, found))
    }

    /// The names of the loops are known then.
    fn same_loops(&mut self, step: &[Loop], own: &[Loop], found: &mut Found) -> bool {
        step.len() == own.len()
            && step.iter().zip(own).all(|(step, own)| {
                if step.names.len() != own.names.len() || step.test.is_some() != own.test.is_some()
                {
                    return false;
                }
                let is_same = self.is_same(&step.set, &own.set, found);
                let names = step.names.iter().cloned();
                found.loops.extend(names.zip(own.names.iter().cloned()));
                is_same && self.all_same(step.test.iter().zip(&own.test), found)
            })
    }

    /// Whether two definitions say the same. The branches of a step have copies of those of a `LET`.
    fn is_same_def(&mut self, a: usize, b: usize) -> bool {
        if a == b || self.same.contains(&(a, b)) {
            return true;
        }
        let before = self.same.clone();
        self.same.insert((a, b));
        let (step, own) = (&self.writer.defs[a], &self.writer.defs[b]);
        let is_same = step.params.len() == own.params.len()
            && match (&step.body, &own.body) {
                (Some(body), Some(own_body)) => {
                    let names = step.params.iter().zip(&own.params);
                    let mut found = Found {
                        loops: names
                            .map(|((a, _), (b, _))| (a.clone(), b.clone()))
                            .collect(),
                        ..Found::default()
                    };
                    self.is_same(body, own_body, &mut found)
                }
                _ => false,
            };
        if !is_same {
            // Others may only be the same if these are.
            self.same = before;
        }
        is_same
    }
}
