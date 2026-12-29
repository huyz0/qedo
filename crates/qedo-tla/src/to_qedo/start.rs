//! Writes the start of a model as the first values of its variables.
//!
//! In Qedo each variable has a first value or a set of them, which may read the variables above it. A
//! start that says no more than this gets just that. Any other one becomes a definition with the
//! set of all starts, and the variables take their values from it, one after the other.

use super::action::{Known, Line};
use super::code::*;
use super::expr::{Bound, Def, Env, Writer, Written};
use super::model::{First, Parts};
use crate::names::{Names as Binder, *};
use crate::steps::{Body, Item, New, Plain};
use crate::types::find::{Location, Out};
use crate::types::NOTHING;
use crate::write_out::problem_at;
use std::collections::BTreeSet;
use std::rc::Rc;

/// The value of one variable.
struct Value<'a> {
    id: SymbolId,
    file: FileId,
    term: &'a Term,
    /// Whether it can be any member of `term`.
    is_set: bool,
    /// The name that the rest of the start has for it.
    name: Option<LocalId>,
}

impl<'a> Writer<'a> {
    /// The variables with their first values, and what must hold at the start.
    pub fn start(&mut self, starts: &'a [Plain], parts: &mut Parts) -> Out<()> {
        for start in starts {
            let Some(Item::Fail(place, message)) = start.body.items.last() else {
                continue;
            };
            // Else TLC only stops if the conditions hold.
            let mut items = start.body.items.iter();
            if starts.len() == 1 || !items.any(|item| matches!(item, Item::When(_))) {
                let help = "TLC stops here too; give each variable a value with `=` or `\\in`";
                return Err(Box::new(problem_at(self.spec, *place, message, help)));
            }
        }
        match starts {
            [start] => match self.own_values(&start.body) {
                Some(values) => self.one_start(&start.body, values, parts),
                None => self.all_starts(starts, parts),
            },
            _ => self.all_starts(starts, parts),
        }
    }

    /// The value of a variable, or the set of its values.
    fn first(&mut self, id: SymbolId, term: &'a Term, env: &Env<'a>) -> Out<Written> {
        let value = self.write(term, env)?;
        if self.find.variables[&id] != NOTHING {
            return Ok(value);
        }
        let help = "it cannot be computed from what the modules say, so TLC most likely stops here";
        Err(self.problem(term, env, "this never has a value", help))
    }

    /// The value of each variable, in the order in which TLC takes them. `None` if there are other
    /// names too.
    fn own_values(&self, body: &'a Body) -> Option<Vec<Value<'a>>> {
        let mut changes: Vec<_> = body.changes.iter().collect();
        let mut values = Vec::new();
        for item in &body.items {
            let Item::Some(bounds) = item else {
                continue;
            };
            let [crate::names::Bound {
                names: Binder::Each(names),
                set,
            }] = &bounds.bounds[..]
            else {
                return None;
            };
            // The first one that uses the name is what it is for.
            let at = changes.iter().position(|change| match change {
                New::Value(_, part) => {
                    matches!(&*part.term.kind, TermKind::Local(name, _) if *name == names[0])
                }
                New::If(_) => false,
            })?;
            let New::Value(id, _) = changes.remove(at) else {
                return None;
            };
            let (term, is_set) = match &*set.kind {
                TermKind::Set(items) if items.len() == 1 => (&items[0], false),
                _ => (set, true),
            };
            values.push(Value {
                id: *id,
                file: bounds.file,
                term,
                is_set,
                name: Some(names[0]),
            });
        }
        for change in changes {
            let New::Value(id, part) = change else {
                return None;
            };
            values.push(Value {
                id: *id,
                file: part.file,
                term: &part.term,
                is_set: false,
                name: None,
            });
        }
        Some(values)
    }

    /// Each variable with its own value or set. A condition is asked as soon as the variables that it
    /// reads have a value, if that is a set.
    fn one_start(&mut self, body: &'a Body, values: Vec<Value<'a>>, parts: &mut Parts) -> Out<()> {
        let mut env = empty();
        for value in &values {
            if let Some(name) = value.name {
                let of = self.find.variables[&value.id];
                let code = Rc::new(Node::Symbol(value.id));
                env.names.push((name, Bound::Value(Written { code, of })));
            }
        }
        let mut firsts = Vec::new();
        for value in &values {
            env.place.file = value.file;
            let of = self.find.variables[&value.id];
            firsts.push(if value.is_set {
                self.first(value.id, value.term, &env)?;
                let set = self.set(value.term, &env)?;
                let name = self.spec.symbols[value.id.at()].name.clone();
                let member = Written {
                    code: local(&self.local(&name, &env)),
                    of: self.find.kinds.member(set.of),
                };
                let code = self.to(member.clone(), of, value.term, &env)?;
                Any::Of(set.code, member, code)
            } else {
                let found = self.first(value.id, value.term, &env)?;
                Any::One(self.to(found, of, value.term, &env)?)
            });
        }
        let mut conditions = Vec::new();
        for item in &body.items {
            if let Item::When(part) = item {
                env.place.file = part.file;
                let code = self.condition(&part.term, &env)?;
                if *code != Node::Bool(true) {
                    conditions.push((part, code));
                }
            }
        }
        self.write_defs()?;
        let reads = firsts.iter().map(|first| {
            let mut reads = BTreeSet::new();
            match first {
                Any::One(code) | Any::Of(code, ..) => self.reads_of(code, &mut reads),
            }
            reads
        });
        let order = self.order(&values, reads.collect(), !conditions.is_empty());
        let mut tests = vec![Vec::new(); values.len()];
        // No condition moves in front of one that TLC asks before it.
        let mut last = 0;
        for (part, code) in conditions {
            let mut reads = BTreeSet::new();
            self.reads_of(&code, &mut reads);
            let places = (0..order.len()).filter(|at| reads.contains(&values[order[*at]].id));
            last = places.max().unwrap_or(0).max(last);
            let Some(own) = order.get(last).copied() else {
                parts.starts.push(code);
                continue;
            };
            match (&firsts[own], values[own].name) {
                (Any::Of(_, member, _), Some(name)) => {
                    env.place.file = part.file;
                    let env = env.with(name, Bound::Value(member.clone()));
                    tests[own].push(self.condition(&part.term, &env)?);
                }
                _ => {
                    last = order.len();
                    parts.starts.push(code);
                }
            }
        }
        for at in order {
            let first = match &firsts[at] {
                Any::One(code) => First::Value(code.clone()),
                Any::Of(set, member, code) => {
                    let test = std::mem::take(&mut tests[at]).into_iter();
                    let test = test.reduce(|a, b| row(Op::And, a, b));
                    let Node::Local(name) = &*member.code else {
                        unreachable!("it is a name");
                    };
                    let one = Loop {
                        test,
                        ..over(name, set.clone())
                    };
                    First::Any(set_of(code.clone(), vec![one]))
                }
            };
            let id = values[at].id;
            parts.variables.push((id, self.find.variables[&id], first));
        }
        Ok(())
    }

    /// The order of the module, but each value below those that it reads. If there are conditions,
    /// the values that have names keep their order, as one of them may not exist if a condition does
    /// not hold.
    fn order(
        &self,
        values: &[Value],
        reads: Vec<BTreeSet<SymbolId>>,
        has_conditions: bool,
    ) -> Vec<usize> {
        let mut left = Vec::new();
        for id in &self.spec.variables {
            left.extend(values.iter().position(|value| value.id == *id));
        }
        let mut order: Vec<usize> = Vec::new();
        while !left.is_empty() {
            let is_free = |at: &usize| {
                let needs = |other: &usize| {
                    let is_before = has_conditions
                        && values[*at].name.is_some()
                        && values[*other].name.is_some()
                        && other < at;
                    is_before || other != at && reads[*at].contains(&values[*other].id)
                };
                !left.iter().any(needs)
            };
            let next = left.iter().position(is_free);
            order.push(left.remove(next.expect("a value reads only earlier ones")));
        }
        order
    }

    /// A definition with the values of all variables in each start.
    fn all_starts(&mut self, starts: &'a [Plain], parts: &mut Parts) -> Out<()> {
        let mut all: Vec<Code> = Vec::new();
        // Those without conditions and other names are one set.
        let mut plain = Vec::new();
        for start in starts {
            let (first, loops, value) = self.values_of(&start.body)?;
            if first.is_none() && loops.is_empty() {
                plain.push(value);
                continue;
            }
            let set = match loops.is_empty() {
                true => Rc::new(Node::Set(vec![value])),
                false => set_of(value, loops),
            };
            all.push(match first {
                Some(test) => choice(test, set, Rc::new(Node::Set(Vec::new()))),
                None => set,
            });
        }
        if !plain.is_empty() {
            all.insert(0, Rc::new(Node::Set(plain)));
        }
        let body = match &all[..] {
            [one] => one.clone(),
            _ => Rc::new(Node::Row(Op::Union, all)),
        };
        let def = self.defs.len();
        self.defs.push(Def {
            name: "starts".to_string(),
            params: Vec::new(),
            body: Some(body),
            found: NOTHING,
            same: None,
            is_value: true,
            is_inside: false,
            place: Some(starts[0].place),
        });
        let set: Code = Rc::new(Node::Def(Callee::Def(def), Vec::new()));
        let variables = &self.spec.variables;
        if let [id] = variables[..] {
            parts
                .variables
                .push((id, self.find.variables[&id], First::Any(set)));
            return Ok(());
        }
        let start = local(&self.local("s", &empty()));
        let Node::Local(name) = &*start else {
            unreachable!("it is a name");
        };
        let part = |at: usize| Rc::new(Node::Index(start.clone(), int(at as i64)));
        for (at, id) in variables.iter().enumerate() {
            let same =
                |(at, id): (usize, &SymbolId)| row(Op::Equal, part(at), Rc::new(Node::Symbol(*id)));
            let above = variables[..at].iter().enumerate().map(same);
            let one = Loop {
                test: above.reduce(|a, b| row(Op::And, a, b)),
                ..over(name, set.clone())
            };
            let first = First::Any(set_of(part(at), vec![one]));
            parts.variables.push((*id, self.find.variables[id], first));
        }
        Ok(())
    }

    /// A condition in front of everything, the names with their sets and conditions, and the values
    /// of all variables.
    fn values_of(&mut self, body: &'a Body) -> Out<(Option<Code>, Vec<Loop>, Code)> {
        let mut env = empty();
        let mut first = None;
        let mut loops: Vec<Loop> = Vec::new();
        for line in self.items(body, &mut env, &mut Known::new())? {
            let line = match line {
                // It ends the run if it does not hold.
                Line::Assert(test, _) => Line::When(choice(test, truth(true), no_value())),
                line => line,
            };
            match line {
                Line::Pick(name, set) => loops.push(over(&name, set)),
                Line::Let(name, value) => {
                    loops.push(over(&name, Rc::new(Node::Set(vec![value]))));
                }
                Line::When(code) => {
                    let test = match loops.last_mut() {
                        Some(last) => &mut last.test,
                        None => &mut first,
                    };
                    *test = Some(match test.take() {
                        Some(before) => row(Op::And, before, code),
                        None => code,
                    });
                }
                Line::Fail(_) => return Ok((first, loops, no_value())),
                Line::Assert(..) | Line::Set { .. } | Line::If(..) => {
                    unreachable!("these are no conditions")
                }
            }
        }
        let mut values = Vec::new();
        for id in &self.spec.variables {
            let mut changes = body.changes.iter();
            let value = changes.find_map(|change| match change {
                New::Value(own, part) if own == id => Some(part),
                _ => None,
            });
            let part = value.expect("each variable has a value");
            env.place.file = part.file;
            let value = self.first(*id, &part.term, &env)?;
            values.push(self.to(value, self.find.variables[id], &part.term, &env)?);
        }
        let value = match &values[..] {
            [one] => one.clone(),
            _ => Rc::new(Node::Tuple(values)),
        };
        Ok((first, loops, value))
    }
}

/// The first value of a variable, or a set with a name for its members and what they are as values of
/// the variable.
enum Any {
    One(Code),
    Of(Code, Written, Code),
}

fn set_of(value: Code, loops: Vec<Loop>) -> Code {
    if let (
        [Loop {
            set, test: None, ..
        }],
        Node::Local(name),
    ) = (&loops[..], &*value)
    {
        if loops[0].names[..] == [name.clone()] {
            return set.clone();
        }
    }
    Rc::new(Node::Each(Group::Set, None, value, loops))
}

/// No names. Each part sets the file.
fn empty<'a>() -> Env<'a> {
    Env {
        level: 0,
        names: Vec::new(),
        place: Location {
            file: FileId(0),
            ring: None,
        },
        case: None,
    }
}
