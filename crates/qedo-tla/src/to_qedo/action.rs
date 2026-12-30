//! Writes the plain branches of a step as actions.
//!
//! In Qedo, each line of an action sees what the lines above it did. In TLA+, all values that a step
//! gives are about the state before it. So a change that reads `x` stands above the one of `x` where
//! that works, and else it reads `was x`.

use super::code::*;
use super::expr::{Bound, Env, Writer, Written};
use super::names::{short, Taken, Text};
use crate::cfg::Value;
use crate::flat::{FlatBody, Given};
use crate::names::{Bound as TlaBound, Names as Binder, *};
use crate::steps::{Body, If, Item, New, Plain};
use crate::types::find::{Location, Out};
use crate::types::{Constant, Constants, Name, TypeId, NOTHING};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// What `@` is until the place of the value is known. No name in Qedo looks like this.
const OLD: &str = "@";

/// One action of the model.
#[derive(Debug)]
pub struct Action {
    pub name: String,
    pub place: Place,
    /// Each parameter with its values.
    pub params: Vec<(Rc<str>, Code)>,
    pub lines: Vec<Line>,
}

#[derive(Clone, Debug)]
pub enum Line {
    When(Code),
    Pick(Rc<str>, Code),
    Let(Rc<str>, Code),
    Assert(Code, String),
    Fail(String),
    /// A variable, or a place in it, gets a value. If it is a number, `x = x + 1` is `x += 1`.
    Set {
        place: Code,
        value: Code,
        is_number: bool,
    },
    If(Code, Vec<Line>, Vec<Line>),
}

/// The names of a branch whose values are all known, as for `\E n \in 1..3`.
pub type Known = HashMap<Rc<str>, Constants>;

/// A change with the variables that it reads and gives a value.
struct Change {
    line: Line,
    reads: BTreeSet<SymbolId>,
    gives: BTreeSet<SymbolId>,
}

impl Action {
    pub fn codes(&mut self) -> Vec<&mut Code> {
        let mut all: Vec<_> = self.params.iter_mut().map(|(_, set)| set).collect();
        self.lines.iter_mut().for_each(|line| line.codes(&mut all));
        all
    }

    /// The text, without a line at the end.
    pub fn text(&self, names: &Text) -> String {
        let params = self.params.iter();
        let params = params.map(|(name, set)| format!("{name}: {}", names.code(set)));
        let params = params.collect::<Vec<_>>().join(", ");
        let params = match params.is_empty() {
            true => params,
            false => format!("({params})"),
        };
        let mut text = format!("action {}{params} (unfair):", self.name);
        write_lines(&self.lines, names, 4, &mut text);
        text
    }
}

fn write_lines(lines: &[Line], names: &Text, space: usize, text: &mut String) {
    let start = format!("\n{}", " ".repeat(space));
    if lines.is_empty() {
        // There is always a line, and this one says that nothing changes.
        text.push_str(&format!("{start}when true"));
    }
    for line in lines {
        line.write(names, space, text);
    }
}

/// The key and its new value, if `value` is the map `place` with this key, which may be a new one.
fn one_key(place: &Code, value: &Code) -> Option<(Code, Code)> {
    let Node::Each(Group::Map, Some(name), new, loops) = &**value else {
        return None;
    };
    let ([only], Node::Local(own)) = (&loops[..], &**name) else {
        return None;
    };
    let Node::Row(Op::Union, sets) = &*only.set else {
        return None;
    };
    let Node::If([new, test, old]) = &**new else {
        return None;
    };
    let ([keys, others], Node::Row(Op::Equal, sides)) = (&sets[..], &**test) else {
        return None;
    };
    let Node::Set(keys) = &**keys else {
        return None;
    };
    let ([key], [left, right]) = (&keys[..], &sides[..]) else {
        return None;
    };
    let is_it = left == name
        && right == key
        && *others == call("keys", vec![place.clone()])
        && *old == index(place.clone(), name.clone())
        && only.test.is_none()
        && !new.uses(own);
    is_it.then(|| (key.clone(), new.clone()))
}

/// The keys in `x[key].name`, which are all that is computed for it.
fn keys_of<'b>(mut place: &'b mut Code, all: &mut Vec<&'b mut Code>) {
    loop {
        place = match Rc::make_mut(place) {
            Node::Index(base, key) => {
                all.push(key);
                base
            }
            Node::Field(base, _) => base,
            _ => break,
        };
    }
}

impl Line {
    fn codes<'b>(&'b mut self, all: &mut Vec<&'b mut Code>) {
        match self {
            Line::When(code) | Line::Pick(_, code) | Line::Let(_, code) | Line::Assert(code, _) => {
                all.push(code);
            }
            Line::Fail(_) => {}
            Line::Set { place, value, .. } => {
                keys_of(place, all);
                all.push(value);
            }
            Line::If(test, then, other) => {
                all.push(test);
                then.iter_mut().for_each(|line| line.codes(all));
                other.iter_mut().for_each(|line| line.codes(all));
            }
        }
    }

    fn write(&self, names: &Text, space: usize, text: &mut String) {
        let start = format!("\n{}", " ".repeat(space));
        let line = |word: String, code: &Code| {
            let code = names.block(code, 0, space, word.len());
            format!("{start}{word}{code}")
        };
        match self {
            Line::When(code) => text.push_str(&line("when ".to_string(), code)),
            Line::Pick(name, set) => text.push_str(&line(format!("pick {name} from "), set)),
            Line::Let(name, value) => text.push_str(&line(format!("let {name} = "), value)),
            Line::Assert(test, message) => {
                text.push_str(&line("assert ".to_string(), test));
                text.push_str(&format!(", {}", quoted(message)));
            }
            Line::Fail(message) => text.push_str(&format!("{start}fail {}", quoted(message))),
            Line::Set {
                place,
                value,
                is_number,
            } => {
                let (sign, value) = match &**value {
                    Node::Row(op @ (Op::Plus | Op::Minus), items)
                        if *is_number && items[0] == *place =>
                    {
                        let rest = match &items[1..] {
                            [one] => one.clone(),
                            more => Rc::new(Node::Row(*op, more.to_vec())),
                        };
                        (if *op == Op::Plus { "+=" } else { "-=" }, rest)
                    }
                    _ => ("=", value.clone()),
                };
                text.push_str(&line(format!("{} {sign} ", names.code(place)), &value));
            }
            Line::If(test, then, other) => {
                let mut word = "if ";
                let (mut test, mut then, mut other) = (test, then, other);
                loop {
                    text.push_str(&line(word.to_string(), test));
                    text.push(':');
                    write_lines(then, names, space + 4, text);
                    match &other[..] {
                        [] => break,
                        [Line::If(next, yes, no)] => {
                            (test, then, other) = (next, yes, no);
                            word = "elif ";
                        }
                        _ => {
                            text.push_str(&format!("{start}else:"));
                            write_lines(other, names, space + 4, text);
                            break;
                        }
                    }
                }
            }
        }
    }
}

/// A text for a message, in one line.
fn quoted(text: &str) -> String {
    let text = text.replace('\\', "\\\\").replace('"', "\\\"");
    format!("\"{}\"", text.replace(['\n', '\r'], " "))
}

impl<'a> Writer<'a> {
    pub fn actions(&mut self, steps: &'a [Plain]) -> Out<Vec<Action>> {
        let mut all = Vec::new();
        for step in steps {
            let env = Env {
                level: 0,
                names: Vec::new(),
                place: Location {
                    file: step.place.file,
                    ring: None,
                },
                case: None,
            };
            let mut lines = self.lines(&step.body, env, Known::new())?;
            let is_param = |line: &Line| matches!(line, Line::Pick(_, set) if self.is_param(set));
            let count = lines.iter().take_while(|line| is_param(line)).count();
            let params = lines.drain(..count).map(|line| match line {
                Line::Pick(name, set) => (name, set),
                _ => unreachable!("these are `pick`"),
            });
            all.push(Action {
                name: self.name_of_action(step),
                place: step.place,
                params: params.collect(),
                lines,
            });
        }
        Ok(all)
    }

    /// The last definition that leads to this branch, but for one that only has all of them.
    fn name_of_action(&self, step: &Plain) -> String {
        let names = step.path.iter().rev();
        let mut names = names.map(|call| short(&self.spec.defs[call.def.at()].name));
        names.next().unwrap_or("Next").to_string()
    }

    /// The conditions and names of a branch, which `env` has then.
    pub fn items(
        &mut self,
        body: &'a Body,
        env: &mut Env<'a>,
        known: &mut Known,
    ) -> Out<Vec<Line>> {
        let mut lines = Vec::new();
        for item in &body.items {
            match item {
                Item::Some(bounds) => {
                    env.place.file = bounds.file;
                    self.names(&bounds.bounds, env, known, &mut lines)?;
                }
                Item::When(part) => {
                    env.place.file = part.file;
                    match self.assertion(&part.term) {
                        Some((test, message)) => {
                            let test = self.condition(test, env)?;
                            lines.push(Line::Assert(test, message));
                        }
                        None => match self.condition(&part.term, env)? {
                            code if *code == Node::Bool(true) => {}
                            code => lines.push(Line::When(code)),
                        },
                    }
                }
                Item::Fail(_, message) => lines.push(Line::Fail(message.clone())),
            }
        }
        Ok(lines)
    }

    fn lines(&mut self, body: &'a Body, mut env: Env<'a>, mut known: Known) -> Out<Vec<Line>> {
        let mut lines = self.items(body, &mut env, &mut known)?;
        let mut changes = Vec::new();
        for change in &body.changes {
            match change {
                New::Value(id, part) => {
                    env.place.file = part.file;
                    self.change(*id, &part.term, &env, &known, &mut changes)?;
                }
                New::If(one) => {
                    let choice = self.choice(one, &env, &known)?;
                    if !matches!(&choice.line, Line::If(_, then, other) if then.is_empty() && other.is_empty())
                    {
                        changes.push(choice);
                    }
                }
            }
        }
        lines.extend(self.in_order(changes));
        Ok(lines)
    }

    /// `Assert(test, "message")`
    pub fn assertion(&self, term: &'a Term) -> Option<(&'a Term, String)> {
        let TermKind::Use { def, args, .. } = &*term.kind else {
            return None;
        };
        let def = &self.spec.defs[def.at()];
        match (&def.body, &args[..]) {
            (FlatBody::Standard(_), [test, message]) if *def.name == *"Assert" => {
                let message = match &*message.kind {
                    TermKind::String(text) => text.to_string(),
                    _ => "an assertion of the model does not hold".to_string(),
                };
                Some((test, message))
            }
            _ => None,
        }
    }

    /// `\E x \in S, …`
    fn names(
        &mut self,
        bounds: &'a [TlaBound],
        env: &mut Env<'a>,
        known: &mut Known,
        lines: &mut Vec<Line>,
    ) -> Out<()> {
        if let [TlaBound {
            names: Binder::Each(names),
            set,
        }] = bounds
        {
            if let (TermKind::Set(items), [name]) = (&*set.kind, &names[..]) {
                if let [value] = &items[..] {
                    let value = self.write(value, env)?;
                    if let Node::Int(_) | Node::Bool(_) | Node::Name(_) = &*value.code {
                        env.names.push((*name, Bound::Value(value)));
                        return Ok(());
                    }
                    let local_name = self.local(&self.name_of(*name), env);
                    known.remove(&local_name);
                    lines.push(Line::Let(local_name.clone(), value.code));
                    let code = local(&local_name);
                    env.names
                        .push((*name, Bound::Value(Written { code, of: value.of })));
                    return Ok(());
                }
            }
        }
        let mut sets = Vec::new();
        for bound in bounds {
            sets.push(self.set(&bound.set, env)?);
        }
        for (bound, set) in bounds.iter().zip(sets) {
            let exact = self.find.kinds.get(set.of).set.as_ref();
            let exact = exact.and_then(|set| set.exact.clone());
            let (loops, _) = self.members(&bound.names, &set, &bound.set, env)?;
            for own in loops {
                for name in own.names {
                    // The name may have had other values before.
                    match &exact {
                        Some(exact) => known.insert(name.clone(), exact.clone()),
                        None => known.remove(&name),
                    };
                    lines.push(Line::Pick(name, own.set.clone()));
                }
            }
        }
        Ok(())
    }

    fn choice(&mut self, one: &'a If, env: &Env<'a>, known: &Known) -> Out<Change> {
        let mut env = env.clone();
        env.place.file = one.test.file;
        let test = self.condition(&one.test.term, &env)?;
        let then = self.lines(&one.then, env.clone(), known.clone())?;
        let other = self.lines(&one.other, env, known.clone())?;
        let line = match then.is_empty() && !other.is_empty() {
            true => Line::If(not(&test), other, then),
            false => Line::If(test, then, other),
        };
        let mut gives = BTreeSet::new();
        given(std::slice::from_ref(&line), &mut gives);
        self.with_reads(line, gives)
    }

    fn with_reads(&mut self, mut line: Line, gives: BTreeSet<SymbolId>) -> Out<Change> {
        // The texts of definitions say what they read.
        self.write_defs()?;
        let mut codes = Vec::new();
        line.codes(&mut codes);
        let mut reads = BTreeSet::new();
        for code in codes {
            self.reads_of(code, &mut reads);
        }
        Ok(Change { line, reads, gives })
    }

    /// The variables and constants that `code` reads, also through definitions.
    pub fn reads_of(&self, code: &Code, reads: &mut BTreeSet<SymbolId>) {
        let mut known = BTreeSet::new();
        let mut waiting = vec![code];
        while let Some(code) = waiting.pop() {
            match &**code {
                Node::Symbol(id) => drop(reads.insert(*id)),
                Node::Def(Callee::Def(def), _) if known.insert(*def) => {
                    waiting.extend(&self.defs[*def].body);
                }
                _ => {}
            }
            waiting.extend(code.inside());
        }
    }

    /// Whether a parameter can have this as its values: a constant, or a range with members.
    fn is_param(&self, set: &Code) -> bool {
        let number = |code: &Code| match &**code {
            Node::Int(number) => Some(*number),
            Node::Symbol(id) => {
                let mut constants = self.spec.constants.iter();
                constants.find_map(|(own, given)| match &**given {
                    Given::Value(Value::Int(number)) if own == id => Some(i64::from(*number)),
                    _ => None,
                })
            }
            _ => None,
        };
        match &**set {
            Node::Row(Op::To, ends) => {
                matches!((number(&ends[0]), number(&ends[1])), (Some(a), Some(b)) if a <= b)
            }
            Node::Symbol(id) => !self.find.variables.contains_key(id),
            _ => false,
        }
    }

    // --- changes ---

    /// `x' = value`, as one change or as one for each key of an `EXCEPT`.
    fn change(
        &mut self,
        id: SymbolId,
        value: &'a Term,
        env: &Env<'a>,
        known: &Known,
        all: &mut Vec<Change>,
    ) -> Out<()> {
        let of = self.find.variables[&id];
        if of == NOTHING {
            return Ok(());
        }
        let place: Code = Rc::new(Node::Symbol(id));
        let mut lines = Vec::new();
        if let TermKind::Except { base, changes } = &*value.kind {
            if matches!(&*base.kind, TermKind::Symbol(own, _) if *own == id) {
                for one in changes {
                    match self.key_change(id, one, value, env, known)? {
                        // The old value is what the changes above this one left.
                        Some((line, is_free)) if is_free || lines.is_empty() => lines.push(line),
                        _ => {
                            lines.clear();
                            break;
                        }
                    }
                }
            }
        }
        if lines.is_empty() {
            let new = self.write(value, env)?;
            let new = self.to(new, of, value, env)?;
            lines.push(self.set_line(place, new, of));
        }
        // They stay together, so only the first ones may read what they change.
        for line in lines {
            all.push(self.with_reads(line, BTreeSet::from([id]))?);
        }
        Ok(())
    }

    fn set_line(&self, mut place: Code, mut value: Code, mut of: TypeId) -> Line {
        while let (Some((key, new)), Some(function)) =
            (one_key(&place, &value), self.find.kinds.function_in(of))
        {
            (place, value, of) = (index(place, key), new, function.value);
        }
        let [_, is_number, ..] = super::form::kinds_of(self.find.kinds.get(of));
        Line::Set {
            place,
            value,
            is_number,
        }
    }

    /// `x[key] = value` for `![key] = value`, if there surely is such a key. The second is whether this
    /// may stand below other changes of `x`: it reads nothing of `x` but `@`, and that not together
    /// with older values in one definition.
    fn key_change(
        &mut self,
        id: SymbolId,
        change: &'a Changed,
        at: &'a Term,
        env: &Env<'a>,
        known: &Known,
    ) -> Out<Option<(Line, bool)>> {
        let mut place = Written {
            code: Rc::new(Node::Symbol(id)),
            of: self.find.variables[&id],
        };
        let mut reads = BTreeSet::new();
        for step in &change.path {
            let key = match step {
                Step::Index(keys) => self.key(keys, env)?,
                Step::Field(name) => self.name(Name::String(name.clone())),
            };
            if !self.is_key(place.of, &key, known) {
                return Ok(None);
            }
            self.reads_of(&key.code, &mut reads);
            let next = self.index(place.clone(), key, at, env)?;
            let is_place = match &*next.code {
                Node::Index(base, _) | Node::Field(base, _) => *base == place.code,
                _ => false,
            };
            if !is_place {
                return Ok(None);
            }
            place = next;
        }
        let old = Written {
            code: local(&OLD.into()),
            of: place.of,
        };
        // `@` becomes this place at the end, so a loop around it may not hide a name of its keys.
        self.locals.keep_free(Some(place.code.clone()));
        let new = self.write(&change.value, &env.with(change.old, Bound::Value(old)))?;
        let new = self.to(new, place.of, &change.value, env)?;
        self.write_defs()?;
        self.locals.keep_free(None);
        self.reads_of(&new, &mut reads);
        let is_free = !reads.contains(&id) && !self.has_both(&new);
        let new = with_old(&new, &place.code);
        let line = self.set_line(place.code, new, place.of);
        Ok(Some((line, is_free)))
    }

    /// Whether a definition reads variables and has `@` in an argument. All of its text is about one
    /// state, so `@` can't be the value that a change above left, and the rest be from before.
    fn has_both(&self, code: &Code) -> bool {
        let is_one = match &**code {
            Node::Def(Callee::Def(def), args) => {
                let mut reads = BTreeSet::new();
                self.defs[*def]
                    .body
                    .iter()
                    .for_each(|body| self.reads_of(body, &mut reads));
                reads.iter().any(|id| self.find.variables.contains_key(id))
                    && args.iter().any(|arg| arg.uses(OLD))
            }
            _ => false,
        };
        is_one || code.inside().into_iter().any(|inner| self.has_both(inner))
    }

    /// Whether all functions of a type have `key` in their domain.
    fn is_key(&mut self, of: TypeId, key: &Written, known: &Known) -> bool {
        let Some(function) = self.find.kinds.get(of).function.clone() else {
            return false;
        };
        let Some(keys) = &function.keys else {
            return false;
        };
        if let Node::Local(name) = &*key.code {
            if let Some(values) = known.get(name) {
                return values.is_subset(keys);
            }
        }
        if let Some(one) = self.find.kinds.known(key.of) {
            return keys.contains(&one);
        }
        let kind = self.find.kinds.get(key.of);
        let is_name = super::form::kinds_of(kind)
            .into_iter()
            .filter(|is| *is)
            .count()
            == 1;
        let mut names = kind.names.iter().peekable();
        is_name
            && names.peek().is_some()
            && names.all(|name| keys.contains(&Constant::Name(name.clone())))
    }

    // --- order ---

    /// The lines of all changes. One that reads a variable stands above the change of it, or reads
    /// the value from before.
    fn in_order(&self, mut changes: Vec<Change>) -> Vec<Line> {
        let mut lines = Vec::new();
        let mut done = BTreeSet::new();
        while !changes.is_empty() {
            // One with conditions in it can only be the first.
            let is_first = |change: &Change| lines.is_empty() && change.line.has_conditions();
            let is_free = |at: usize| {
                let gives = &changes[at].gives;
                let mut others = changes.iter().enumerate();
                !others.any(|(other, change)| match change.gives == *gives {
                    // The parts of one change stay in their order.
                    true => other < at,
                    false => !change.reads.is_disjoint(gives),
                })
            };
            let at = changes.iter().position(is_first);
            let at = at.or_else(|| (0..changes.len()).find(|at| is_free(*at)));
            let change = changes.remove(at.unwrap_or(0));
            // What a change above it left of its own variable is what it goes on with.
            let own: BTreeSet<_> = done.intersection(&change.gives).copied().collect();
            lines.push(self.with_was(change.line, &done, &own));
            done.extend(change.gives);
        }
        lines
    }

    /// `line`, where the variables in `done` have their new values already, and only the values of
    /// those in `own` are still needed.
    fn with_was(
        &self,
        mut line: Line,
        done: &BTreeSet<SymbolId>,
        own: &BTreeSet<SymbolId>,
    ) -> Line {
        let was = |code: &mut Code| *code = self.was(code, done, own);
        match &mut line {
            Line::When(code) | Line::Pick(_, code) | Line::Let(_, code) | Line::Assert(code, _) => {
                was(code);
            }
            Line::Fail(_) => {}
            Line::Set { place, value, .. } => {
                keys_with(place, &was);
                was(value);
            }
            Line::If(test, then, other) => {
                was(test);
                for lines in [then, other] {
                    let mut own = own.clone();
                    for line in lines {
                        let mut gives = BTreeSet::new();
                        given(std::slice::from_ref(line), &mut gives);
                        *line = self.with_was(line.clone(), done, &own);
                        own.extend(gives);
                    }
                }
            }
        }
        line
    }

    /// The same for a value.
    fn was(&self, code: &Code, done: &BTreeSet<SymbolId>, own: &BTreeSet<SymbolId>) -> Code {
        let mut reads = BTreeSet::new();
        self.reads_of(code, &mut reads);
        if reads.is_disjoint(done) || reads.is_subset(own) {
            return code.clone();
        }
        if reads.is_disjoint(own) {
            return Rc::new(Node::Was(code.clone()));
        }
        Rc::new(code.with(&mut |inner| self.was(inner, done, own)))
    }
}

/// Changes the keys in `x[key].name`, but not `x`.
fn keys_with(place: &mut Code, was: &dyn Fn(&mut Code)) {
    let new = match &**place {
        Node::Index(base, key) => {
            let (mut base, mut key) = (base.clone(), key.clone());
            keys_with(&mut base, was);
            was(&mut key);
            Node::Index(base, key)
        }
        Node::Field(base, name) => {
            let mut base = base.clone();
            keys_with(&mut base, was);
            Node::Field(base, name.clone())
        }
        _ => return,
    };
    *place = Rc::new(new);
}

fn with_old(code: &Code, old: &Code) -> Code {
    match &**code {
        Node::Local(name) if **name == *OLD => old.clone(),
        _ => Rc::new(code.with(&mut |code| with_old(code, old))),
    }
}

/// The variables that get a value in these lines.
fn given(lines: &[Line], all: &mut BTreeSet<SymbolId>) {
    for line in lines {
        match line {
            Line::Set { place, .. } => {
                let mut place = place;
                while let Node::Index(base, _) | Node::Field(base, _) = &**place {
                    place = base;
                }
                if let Node::Symbol(id) = &**place {
                    all.insert(*id);
                }
            }
            Line::If(_, then, other) => {
                given(then, all);
                given(other, all);
            }
            _ => {}
        }
    }
}

impl Line {
    /// Whether the step may be impossible because of this.
    fn has_conditions(&self) -> bool {
        match self {
            Line::When(_) | Line::Pick(..) | Line::Fail(_) | Line::Assert(..) => true,
            Line::If(_, then, other) => then.iter().chain(other).any(Line::has_conditions),
            Line::Let(..) | Line::Set { .. } => false,
        }
    }
}

/// Gives each action a name that nothing else has.
pub fn take_names(actions: &mut [Action], taken: &mut Taken) {
    for action in actions {
        action.name = taken.take_def(&action.name);
    }
}
