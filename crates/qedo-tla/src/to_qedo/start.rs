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

/// How many starts one definition has.
const MAX_STARTS: usize = 10;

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
            // Else TLC only stops if the conditions hold and the sets have members.
            if starts.len() == 1 || start.body.items.len() == 1 {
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
        let help = "the modules give it none, so TLC stops here, or finds no first state";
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
        // Those with a name that TLC takes before the condition.
        let mut above = BTreeSet::new();
        for item in &body.items {
            if let Item::Some(bounds) = item {
                let own = |value: &&Value| matches!(&bounds.bounds[0].names, Binder::Each(names) if value.name == Some(names[0]));
                above.extend(values.iter().find(own).map(|value| value.id));
            }
            if let Item::When(part) = item {
                env.place.file = part.file;
                let code = self.condition(&part.term, &env)?;
                if *code != Node::Bool(true) {
                    let mut read = BTreeSet::new();
                    if self.assertion(&part.term).is_some() {
                        // It ends the run, but not if there is no value for one of those above.
                        read.clone_from(&above);
                    }
                    conditions.push((part, code, read));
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
        let reads: Vec<_> = reads.collect();
        let is_safe: Vec<_> = firsts.iter().map(Any::is_safe).collect();
        let mut order = Order {
            all: Vec::new(),
            tests: vec![Vec::new(); values.len()],
            fronts: vec![Vec::new(); values.len()],
            waiting: Vec::new(),
        };
        // Each condition is asked as soon as what it reads has a value. A value below it may only
        // exist if it holds.
        for (part, code, mut read) in conditions {
            self.reads_of(&code, &mut read);
            self.take(&read, &values, &reads, &firsts, &is_safe, &mut order);
            let last = order.all.last().copied();
            match last.map(|own| (own, &firsts[own], values[own].name)) {
                Some((own, Any::Of(_, member, _), Some(name))) => {
                    env.place.file = part.file;
                    let env = env.with(name, Bound::Value(member.clone()));
                    order.tests[own].push(self.condition(&part.term, &env)?);
                }
                _ => order.waiting.push(code),
            }
        }
        let all = self.spec.variables.iter().copied().collect();
        self.take(&all, &values, &reads, &firsts, &is_safe, &mut order);
        parts.starts = order.waiting;
        for at in order.all {
            let first = match &firsts[at] {
                Any::One(code) => First::Value(code.clone()),
                Any::Of(set, member, code) => {
                    let Node::Local(name) = &*member.code else {
                        unreachable!("it is a name");
                    };
                    let one = Loop {
                        test: all_of(&order.tests[at]),
                        ..over(name, set.clone())
                    };
                    First::Any(set_of(code.clone(), vec![one]))
                }
            };
            let first = match (all_of(&order.fronts[at]), first) {
                (None, first) => first,
                (Some(test), First::Any(set)) => {
                    First::Any(choice(test, set, Rc::new(Node::Set(Vec::new()))))
                }
                (Some(test), First::Value(code)) => {
                    let one = Rc::new(Node::Set(vec![code]));
                    First::Any(choice(test, one, Rc::new(Node::Set(Vec::new()))))
                }
            };
            let id = values[at].id;
            parts.variables.push((id, self.find.variables[&id], first));
        }
        Ok(())
    }

    /// Puts the variables in `ids` in the order, in that of the module, but each below those that its
    /// value reads.
    fn take(
        &self,
        ids: &BTreeSet<SymbolId>,
        values: &[Value],
        reads: &[BTreeSet<SymbolId>],
        firsts: &[Any],
        is_safe: &[bool],
        order: &mut Order,
    ) {
        for id in &self.spec.variables {
            let at = values.iter().position(|value| value.id == *id);
            let Some(at) = at.filter(|at| ids.contains(id) && !order.all.contains(at)) else {
                continue;
            };
            self.take(&reads[at], values, reads, firsts, is_safe, order);
            order.all.push(at);
            match (is_safe[at], &firsts[at]) {
                (true, Any::One(_)) => {}
                (true, Any::Of(..)) => order.tests[at] = std::mem::take(&mut order.waiting),
                (false, _) => order.fronts[at] = std::mem::take(&mut order.waiting),
            }
        }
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
        let place = starts[0].place;
        if all.chunks(MAX_STARTS).nth(1).is_some() {
            // Qedo has a limit for the length of one definition.
            let parts = all.chunks(MAX_STARTS);
            let parts = parts.enumerate().map(|(at, part)| {
                let name = format!("starts_{}", at + 1);
                self.set_of_starts(&name, part.to_vec(), place)
            });
            all = parts.collect();
        }
        let set = self.set_of_starts("starts", all, place);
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

    fn set_of_starts(&mut self, name: &str, all: Vec<Code>, place: Place) -> Code {
        let body = match &all[..] {
            [one] => one.clone(),
            _ => Rc::new(Node::Row(Op::Union, all)),
        };
        self.defs.push(Def {
            name: name.to_string(),
            params: Vec::new(),
            body: Some(body),
            found: NOTHING,
            same: None,
            is_value: true,
            is_inside: false,
            place: Some(place),
        });
        Rc::new(Node::Def(Callee::Def(self.defs.len() - 1), Vec::new()))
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

/// The variables in the order of the text, with the conditions in between.
struct Order {
    all: Vec<usize>,
    /// The conditions for each member of the set of a variable.
    tests: Vec<Vec<Code>>,
    /// Those that must hold before the value or the set of a variable is computed.
    fronts: Vec<Vec<Code>>,
    /// Those that are not asked yet.
    waiting: Vec<Code>,
}

/// The first value of a variable, or a set with a name for its members and what they are as values of
/// the variable.
enum Any {
    One(Code),
    Of(Code, Written, Code),
}

impl Any {
    /// Whether it surely has a value.
    fn is_safe(&self) -> bool {
        match self {
            Any::One(code) | Any::Of(code, ..) => is_safe(code),
        }
    }
}

/// Whether this surely has a value, also where a condition does not hold.
fn is_safe(code: &Code) -> bool {
    let is_own = match &**code {
        Node::Int(_) | Node::Bool(_) | Node::Name(_) | Node::Symbol(_) | Node::Local(_) => true,
        Node::Tuple(_) | Node::List(_) | Node::Set(_) | Node::Record(..) => true,
        Node::Row(op, _) => matches!(op, Op::To | Op::Plus | Op::Minus | Op::Union),
        Node::Each(..) => true,
        Node::Call(name, _) => *name == "maps",
        _ => false,
    };
    is_own && code.inside().into_iter().all(is_safe)
}

fn all_of(tests: &[Code]) -> Option<Code> {
    tests.iter().cloned().reduce(|a, b| row(Op::And, a, b))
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
