//! Expressions of Qedo, as far as the import needs them, and how they are written.

use super::form::Form;
use super::names::Text;
use crate::names::SymbolId;
use crate::types::Name;
use std::rc::Rc;

pub type Code = Rc<Node>;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Int(i64),
    Bool(bool),
    /// A parameter or a bound name.
    Local(Rc<str>),
    /// A constant or a variable.
    Symbol(SymbolId),
    /// A string or a model value.
    Name(Name),
    /// A definition, by its place in [`super::Model::defs`], or itself in its own text.
    Def(Callee, Vec<Code>),
    /// A function of Qedo.
    Call(&'static str, Vec<Code>),
    Not(Code),
    Minus(Code),
    /// The value before the step.
    Was(Code),
    /// The value after the step, as `x'`. The text never has it, see [`super::rule`].
    Next(Code),
    /// `and`, `or` and the like, in a row.
    Row(Op, Vec<Code>),
    /// `then if test else other`
    If([Code; 3]),
    Tuple(Vec<Code>),
    List(Vec<Code>),
    Set(Vec<Code>),
    Map(Vec<(Code, Code)>),
    Record(Rc<Shape>, Vec<Code>),
    /// `[value for x in S]` and the like. For a map the first is the key.
    Each(Group, Option<Code>, Code, Vec<Loop>),
    /// `all x in S: body`, or with `some` or `choose`.
    Find(&'static str, Vec<Loop>, Code),
    Index(Code, Code),
    Field(Code, Rc<str>),
}

/// The names of the fields of a record, sorted.
pub type Fields = Rc<[Rc<str>]>;

/// Which record it is: its fields and their forms.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Shape {
    pub names: Fields,
    pub forms: Vec<Form>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Callee {
    Def(usize),
    /// A definition that Qedo needs beside those of the model.
    Helper(Helper),
}

/// Definitions that the import adds if they are used.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Helper {
    /// Ends the run with a mistake, as TLC does.
    NoValue,
    /// `\div`, which rounds down.
    Divide,
    /// `^`
    Power,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Group {
    Set,
    List,
    Map,
}

/// `for names in set if test`
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Loop {
    pub names: Vec<Rc<str>>,
    pub set: Code,
    pub test: Option<Code>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Implies,
    Or,
    And,
    Equal,
    Unequal,
    In,
    NotIn,
    Subset,
    Less,
    AtMost,
    Greater,
    AtLeast,
    To,
    Plus,
    Minus,
    Union,
    Times,
    Divide,
    Mod,
    Both,
}

/// How strong each kind of expression holds its parts, as the table in the docs says.
const IF: u8 = 1;
/// What the set in `for x in S` has to be, as `if` may follow it.
pub const SET: u8 = IF + 1;
const NOT: u8 = 5;
const NEGATIVE: u8 = 10;
const STRONGEST: u8 = 11;
/// What holds stronger than all words.
pub const ALONE: u8 = STRONGEST;

/// Lines are not longer than this, if they can be broken.
const WIDTH: usize = 92;

/// A row of more than `MAX_LINES` parts that are not longer than `SHORT` does not get a line for
/// each.
const MAX_LINES: usize = 10;
const SHORT: usize = 20;

impl Op {
    fn text(self) -> (&'static str, u8) {
        match self {
            Op::Implies => ("implies", 2),
            Op::Or => ("or", 3),
            Op::And => ("and", 4),
            Op::Equal => ("==", 6),
            Op::Unequal => ("!=", 6),
            Op::In => ("in", 6),
            Op::NotIn => ("not in", 6),
            Op::Subset => ("subset of", 6),
            Op::Less => ("<", 6),
            Op::AtMost => ("<=", 6),
            Op::Greater => (">", 6),
            Op::AtLeast => (">=", 6),
            Op::To => ("..", 7),
            Op::Plus => ("+", 8),
            Op::Minus => ("-", 8),
            Op::Union => ("|", 8),
            Op::Times => ("*", 9),
            Op::Divide => ("/", 9),
            Op::Mod => ("mod", 9),
            Op::Both => ("&", 9),
        }
    }
}

// --- making them ---

pub fn int(number: i64) -> Code {
    Rc::new(Node::Int(number))
}

pub fn truth(is_true: bool) -> Code {
    Rc::new(Node::Bool(is_true))
}

pub fn local(name: &Rc<str>) -> Code {
    Rc::new(Node::Local(name.clone()))
}

pub fn helper(helper: Helper, args: Vec<Code>) -> Code {
    Rc::new(Node::Def(Callee::Helper(helper), args))
}

pub fn no_value() -> Code {
    helper(Helper::NoValue, Vec::new())
}

pub fn call(function: &'static str, args: Vec<Code>) -> Code {
    Rc::new(Node::Call(function, args))
}

pub fn row(op: Op, a: Code, b: Code) -> Code {
    // `a and b and c`, so that long ones are not deep.
    let mut items = match &*a {
        Node::Row(own, items) if *own == op && matches!(op, Op::And | Op::Or | Op::Plus) => {
            items.clone()
        }
        _ => vec![a],
    };
    items.push(b);
    Rc::new(Node::Row(op, items))
}

/// A row such as `a and b`, where `and` and `or` can also have one part or none.
pub fn join(op: Op, items: Vec<Code>) -> Code {
    let own = |item: Code| match &*item {
        Node::Row(inner, items) if *inner == op => items.clone(),
        Node::Bool(is_true) if *is_true == (op == Op::And) => Vec::new(),
        _ => vec![item],
    };
    let mut items: Vec<_> = items.into_iter().flat_map(own).collect();
    match items.len() {
        0 => truth(op == Op::And),
        1 => items.remove(0),
        _ => Rc::new(Node::Row(op, items)),
    }
}

pub fn not(code: &Code) -> Code {
    match &**code {
        Node::Row(op, items) => {
            let other = match op {
                Op::Equal => Op::Unequal,
                Op::Unequal => Op::Equal,
                Op::In => Op::NotIn,
                Op::NotIn => Op::In,
                _ => return Rc::new(Node::Not(code.clone())),
            };
            Rc::new(Node::Row(other, items.clone()))
        }
        Node::Not(inner) => inner.clone(),
        Node::Bool(is_true) => truth(!is_true),
        _ => Rc::new(Node::Not(code.clone())),
    }
}

/// `a..b`
pub fn range(from: Code, to: Code) -> Code {
    row(Op::To, from, to)
}

/// `code + by`, also if one of them is negative or both are known.
pub fn add(code: &Code, by: i64) -> Code {
    match &**code {
        Node::Int(number) => int(number + by),
        Node::Row(op @ (Op::Plus | Op::Minus), items) => {
            let (Node::Int(last), rest) = (&*items[items.len() - 1], &items[..items.len() - 1])
            else {
                return plus(code, by);
            };
            let sum = if *op == Op::Plus { *last } else { -last } + by;
            plus(&join(*op, rest.to_vec()), sum)
        }
        _ => plus(code, by),
    }
}

fn plus(code: &Code, by: i64) -> Code {
    match by {
        0 => code.clone(),
        1.. => row(Op::Plus, code.clone(), int(by)),
        _ => row(Op::Minus, code.clone(), int(-by)),
    }
}

pub fn index(base: Code, key: Code) -> Code {
    Rc::new(Node::Index(base, key))
}

pub fn field(base: Code, name: &Rc<str>) -> Code {
    Rc::new(Node::Field(base, name.clone()))
}

pub fn choice(test: Code, yes: Code, no: Code) -> Code {
    if yes == no {
        return yes;
    }
    Rc::new(Node::If([yes, test, no]))
}

pub fn each(group: Group, key: Option<Code>, value: Code, loops: Vec<Loop>) -> Code {
    Rc::new(Node::Each(group, key, value, loops))
}

pub fn over(name: &Rc<str>, set: Code) -> Loop {
    Loop {
        names: vec![name.clone()],
        set,
        test: None,
    }
}

/// `all x in S: body`, with several loops one in the other.
pub fn find(word: &'static str, loops: Vec<Loop>, body: Code) -> Code {
    if loops.is_empty() {
        return body;
    }
    Rc::new(Node::Find(word, loops, body))
}

/// Whether it costs nothing to write this twice.
pub fn is_short(code: &Code) -> bool {
    match &**code {
        Node::Int(_) | Node::Bool(_) | Node::Local(_) | Node::Symbol(_) | Node::Name(_) => true,
        Node::Index(base, key) => is_short(base) && is_short(key),
        Node::Field(base, _) => is_short(base),
        Node::Row(Op::Plus | Op::Minus, items) => items.iter().all(is_short),
        _ => false,
    }
}

impl Node {
    /// What is directly inside.
    pub fn inside(&self) -> Vec<&Code> {
        fn in_loops(loops: &[Loop]) -> impl Iterator<Item = &Code> {
            loops
                .iter()
                .flat_map(|own| std::iter::once(&own.set).chain(&own.test))
        }
        match self {
            Node::Int(_) | Node::Bool(_) | Node::Local(_) | Node::Symbol(_) | Node::Name(_) => {
                Vec::new()
            }
            Node::Def(_, all)
            | Node::Call(_, all)
            | Node::Row(_, all)
            | Node::Tuple(all)
            | Node::List(all)
            | Node::Set(all)
            | Node::Record(_, all) => all.iter().collect(),
            Node::Not(one)
            | Node::Minus(one)
            | Node::Was(one)
            | Node::Next(one)
            | Node::Field(one, _) => vec![one],
            Node::If(all) => all.iter().collect(),
            Node::Map(all) => all.iter().flat_map(|(key, value)| [key, value]).collect(),
            Node::Each(_, key, value, loops) => {
                key.iter().chain([value]).chain(in_loops(loops)).collect()
            }
            Node::Find(_, loops, body) => in_loops(loops).chain([body]).collect(),
            Node::Index(base, key) => vec![base, key],
        }
    }

    /// The same with other parts.
    pub fn with(&self, change: &mut dyn FnMut(&Code) -> Code) -> Node {
        fn all(codes: &[Code], change: &mut dyn FnMut(&Code) -> Code) -> Vec<Code> {
            codes.iter().map(change).collect()
        }
        fn all_loops(loops: &[Loop], change: &mut dyn FnMut(&Code) -> Code) -> Vec<Loop> {
            let own = loops.iter().map(|own| Loop {
                names: own.names.clone(),
                set: change(&own.set),
                test: own.test.as_ref().map(&mut *change),
            });
            own.collect()
        }
        match self {
            Node::Int(_) | Node::Bool(_) | Node::Local(_) | Node::Symbol(_) | Node::Name(_) => {
                self.clone()
            }
            Node::Def(own, args) => Node::Def(*own, all(args, change)),
            Node::Call(name, args) => Node::Call(name, all(args, change)),
            Node::Not(code) => Node::Not(change(code)),
            Node::Minus(code) => Node::Minus(change(code)),
            Node::Was(code) => Node::Was(change(code)),
            Node::Next(code) => Node::Next(change(code)),
            Node::Row(op, items) => Node::Row(*op, all(items, change)),
            Node::If([yes, test, no]) => Node::If([change(yes), change(test), change(no)]),
            Node::Tuple(items) => Node::Tuple(all(items, change)),
            Node::List(items) => Node::List(all(items, change)),
            Node::Set(items) => Node::Set(all(items, change)),
            Node::Map(items) => {
                let items = items.iter();
                Node::Map(
                    items
                        .map(|(key, value)| (change(key), change(value)))
                        .collect(),
                )
            }
            Node::Record(shape, values) => Node::Record(shape.clone(), all(values, change)),
            Node::Each(group, key, value, loops) => {
                let key = key.as_ref().map(&mut *change);
                Node::Each(*group, key, change(value), all_loops(loops, change))
            }
            Node::Find(word, loops, body) => {
                Node::Find(word, all_loops(loops, change), change(body))
            }
            Node::Index(base, key) => Node::Index(change(base), change(key)),
            Node::Field(base, name) => Node::Field(change(base), name.clone()),
        }
    }

    /// The same with other definitions of the model.
    pub fn with_defs(&self, change: &dyn Fn(usize) -> usize) -> Code {
        let found = self.with(&mut |code| code.with_defs(change));
        Rc::new(match found {
            Node::Def(Callee::Def(own), args) => Node::Def(Callee::Def(change(own)), args),
            found => found,
        })
    }

    /// The same with `value` for a name.
    pub fn with_value(self: &Code, name: &str, value: &Code) -> Code {
        match &**self {
            Node::Local(own) if **own == *name => value.clone(),
            _ => Rc::new(self.with(&mut |code| code.with_value(name, value))),
        }
    }

    /// The same with another name, also in the loops that bind it.
    pub fn renamed(self: &Code, name: &str, new: &Rc<str>) -> Code {
        if matches!(&**self, Node::Local(own) if **own == *name) {
            return Rc::new(Node::Local(new.clone()));
        }
        let mut code = self.with(&mut |code| code.renamed(name, new));
        if let Node::Each(.., loops) | Node::Find(_, loops, _) = &mut code {
            let names = loops.iter_mut().flat_map(|own| &mut own.names);
            names
                .filter(|own| ***own == *name)
                .for_each(|own| *own = new.clone());
        }
        Rc::new(code)
    }

    /// How often this looks at a name, where 2 stands for any larger number.
    pub fn uses_of(&self, name: &str) -> usize {
        let again = |loops: &[Loop]| {
            let first = loops.first().map_or(0, |own| own.set.uses_of(name));
            let all = self.inside().into_iter();
            let all: usize = all.map(|code| code.uses_of(name)).sum();
            // All but the first set is looked at once for each member.
            if all > first {
                2
            } else {
                first
            }
        };
        match self {
            Node::Local(own) => usize::from(**own == *name),
            Node::Each(_, _, _, loops) | Node::Find(_, loops, _) => again(loops),
            _ => {
                let all = self.inside().into_iter();
                all.map(|code| code.uses_of(name)).sum::<usize>().min(2)
            }
        }
    }

    /// Whether it has more than `most` parts.
    pub fn is_longer(&self, most: usize) -> bool {
        let mut waiting = vec![self];
        let mut count = 0;
        while let Some(code) = waiting.pop() {
            count += 1;
            if count > most {
                return true;
            }
            waiting.extend(code.inside().into_iter().map(|code| &**code));
        }
        false
    }

    pub fn uses(&self, name: &str) -> bool {
        match self {
            Node::Local(own) => **own == *name,
            _ => self.inside().iter().any(|code| code.uses(name)),
        }
    }
}

/// Short parts of a long row, with as many on a line as fit.
fn filled(parts: &[String], space: usize) -> String {
    let mut text = String::new();
    let mut length = space;
    for (at, part) in parts.iter().enumerate() {
        match at {
            0 => {}
            // With the comma behind it and the space before it.
            _ if length + part.len() + 2 > WIDTH => {
                text.push_str(&format!("\n{}", " ".repeat(space)));
                length = space;
            }
            _ => {
                text.push(' ');
                length += 1;
            }
        }
        text.push_str(part);
        length += part.len();
        if at + 1 < parts.len() {
            text.push(',');
            length += 1;
        }
    }
    text
}

/// `body` with `value` for `name`. It is computed once at most, as in TLC.
pub fn with_value(name: &Rc<str>, value: Code, body: Code) -> Code {
    if body.uses_of(name) < 2 {
        return body.with_value(name, &value);
    }
    let one = Rc::new(Node::List(vec![value]));
    let list = each(Group::List, None, body, vec![over(name, one)]);
    index(list, int(0))
}

// --- writing them ---

impl Text<'_> {
    /// The text, in brackets if what is around it holds stronger than `level`.
    pub fn at(&self, code: &Code, level: u8) -> String {
        let (text, own) = self.with_level(code);
        if own < level {
            format!("({text})")
        } else {
            text
        }
    }

    pub fn code(&self, code: &Code) -> String {
        self.at(code, 0)
    }

    fn all(&self, items: &[Code]) -> String {
        let items: Vec<_> = items.iter().map(|item| self.code(item)).collect();
        items.join(", ")
    }

    fn with_level(&self, code: &Code) -> (String, u8) {
        let text = match &**code {
            Node::Int(number) => number.to_string(),
            Node::Bool(is_true) => is_true.to_string(),
            Node::Local(name) => name.to_string(),
            Node::Symbol(id) => self.symbol(*id),
            Node::Name(name) => self.name(name),
            Node::Def(def, args) if args.is_empty() => self.def(*def),
            Node::Def(def, args) => format!("{}({})", self.def(*def), self.all(args)),
            Node::Call(function, args) => format!("{function}({})", self.all(args)),
            Node::Not(inner) => return (format!("not {}", self.at(inner, NOT)), NOT),
            Node::Minus(inner) => return (format!("-{}", self.at(inner, STRONGEST)), NEGATIVE),
            Node::Was(inner) => return (format!("was {}", self.at(inner, STRONGEST)), NEGATIVE),
            Node::Next(_) => unreachable!("only a step has this, and it is turned around"),
            Node::Row(op, items) => {
                let (word, level) = op.text();
                let mut text = String::new();
                for (at, item) in items.iter().enumerate() {
                    // Rows go from left to right, and `a == b == c` is not allowed. `and` and `or`
                    // side by side are easy to read wrongly.
                    let is_easy = !matches!(&**item, Node::Row(Op::And | Op::Or, _));
                    let is_first = at == 0 && !matches!(level, 6 | 7 | 2) && is_easy;
                    let inner = self.at(item, if is_first { level } else { level + 1 });
                    match at {
                        0 => {}
                        _ if *op == Op::To => text.push_str(word),
                        _ => text.push_str(&format!(" {word} ")),
                    }
                    let is_mixed = matches!(op, Op::And | Op::Or) && !is_easy;
                    match is_mixed && !inner.starts_with('(') {
                        true => text.push_str(&format!("({inner})")),
                        false => text.push_str(&inner),
                    }
                }
                return (text, level);
            }
            Node::If([yes, test, no]) => {
                let (yes, test) = (self.at(yes, IF + 1), self.at(test, IF + 1));
                return (format!("{yes} if {test} else {}", self.at(no, IF)), IF);
            }
            Node::Tuple(items) => format!("({})", self.all(items)),
            Node::List(items) => format!("[{}]", self.all(items)),
            Node::Set(items) => format!("{{{}}}", self.all(items)),
            Node::Map(items) => {
                let items = items
                    .iter()
                    .map(|(key, value)| format!("{}: {}", self.code(key), self.code(value)));
                format!("{{{}}}", items.collect::<Vec<_>>().join(", "))
            }
            Node::Record(shape, values) => {
                let items = shape
                    .names
                    .iter()
                    .zip(values)
                    .map(|(name, value)| format!("{}: {}", self.field(name), self.code(value)));
                let items = items.collect::<Vec<_>>().join(", ");
                format!("{} {{ {items} }}", self.record(shape))
            }
            Node::Each(group, key, value, loops) => {
                let mut text = match key {
                    Some(key) => format!("{}: {}", self.code(key), self.at(value, 1)),
                    None => self.at(value, 1),
                };
                for Loop { names, set, test } in loops {
                    text.push_str(&format!(
                        " for {} in {}",
                        names.join(", "),
                        self.at(set, SET)
                    ));
                    if let Some(test) = test {
                        text.push_str(&format!(" if {}", self.at(test, IF + 1)));
                    }
                }
                match group {
                    Group::List => format!("[{text}]"),
                    _ => format!("{{{text}}}"),
                }
            }
            Node::Find(word, loops, body) => {
                return (self.header(word, loops) + &self.code(body), 0);
            }
            Node::Index(base, key) => {
                format!("{}[{}]", self.at(base, STRONGEST), self.code(key))
            }
            Node::Field(base, name) => {
                format!("{}.{}", self.at(base, STRONGEST), self.field(name))
            }
        };
        (text, STRONGEST)
    }

    /// The text after `before` characters of a line, over several lines if it is long. The next
    /// lines start with `space`, and all is in brackets if needed.
    pub fn block(&self, code: &Code, level: u8, space: usize, before: usize) -> String {
        let text = self.at(code, level);
        if space + before + text.len() <= WIDTH {
            return text;
        }
        if let Node::Was(inner) = &**code {
            return "was ".to_string() + &self.block(inner, STRONGEST, space, WIDTH);
        }
        let is_call = matches!(
            &**code,
            Node::Def(..) | Node::Call(..) | Node::Index(..) | Node::Field(..)
        );
        let is_short = space + 4 + text.len() <= WIDTH;
        if let (Some(text), false) = (self.in_own_brackets(code, space), is_call && is_short) {
            return text;
        }
        let is_long = is_call
            || matches!(&**code, Node::If(_) | Node::Find(..) | Node::Not(_))
            || matches!(&**code, Node::Row(op, _) if *op != Op::To);
        if !is_long {
            return text;
        }
        let inner = " ".repeat(space + 4);
        let lines = self.lines(code, space + 4);
        format!("(\n{inner}{lines}\n{})", " ".repeat(space))
    }

    /// `f(…)`, `{…}` and the like with each part on its own line.
    fn in_own_brackets(&self, code: &Code, space: usize) -> Option<String> {
        let own = |item: &Code| self.block(item, 0, space + 4, 1);
        let all = |items: &[Code]| items.iter().map(own).collect::<Vec<_>>();
        let (open, parts, close) = match &**code {
            Node::Def(def, args) if !args.is_empty() => (self.def(*def) + "(", all(args), ")"),
            Node::Call(function, args) => (format!("{function}("), all(args), ")"),
            Node::Tuple(items) => ("(".to_string(), all(items), ")"),
            Node::List(items) => ("[".to_string(), all(items), "]"),
            Node::Set(items) => ("{".to_string(), all(items), "}"),
            Node::Map(items) => {
                let items = items.iter().map(|(key, value)| {
                    let key = self.code(key) + ": ";
                    let value = self.block(value, 1, space + 4, key.len());
                    key + &value
                });
                ("{".to_string(), items.collect(), "}")
            }
            Node::Record(shape, values) => {
                let items = shape.names.iter().zip(values).map(|(name, value)| {
                    let name = self.field(name) + ": ";
                    let value = self.block(value, 0, space + 4, name.len());
                    name + &value
                });
                (self.record(shape) + " {", items.collect(), "}")
            }
            Node::Each(group, key, value, loops) => {
                let key = key.as_ref().map(|key| self.code(key) + ": ");
                let key = key.unwrap_or_default();
                let value = self.block(value, 1, space + 4, key.len());
                let mut parts = vec![key + &value];
                for Loop { names, set, test } in loops {
                    let start = format!("for {} in ", names.join(", "));
                    parts.push(start.clone() + &self.block(set, IF + 1, space + 4, start.len()));
                    if let Some(test) = test {
                        parts.push("if ".to_string() + &self.block(test, IF + 1, space + 4, 3));
                    }
                }
                let new = format!("\n{}", " ".repeat(space + 4));
                let (open, close) = match group {
                    Group::List => ("[", "]"),
                    _ => ("{", "}"),
                };
                (open.to_string(), vec![parts.join(&new)], close)
            }
            Node::Index(base, key) => {
                let base = self.in_own_brackets(base, space)?;
                return Some(format!("{base}[{}]", self.code(key)));
            }
            Node::Field(base, name) => {
                let base = self.in_own_brackets(base, space)?;
                return Some(format!("{base}.{}", self.field(name)));
            }
            _ => return None,
        };
        let new = format!("\n{}", " ".repeat(space + 4));
        let is_plain = matches!(&**code, Node::Tuple(_) | Node::List(_) | Node::Set(_));
        let is_long_row = is_plain && parts.len() > MAX_LINES;
        let parts = match is_long_row && parts.iter().all(|part| part.len() <= SHORT) {
            true => filled(&parts, space + 4),
            false => parts.join(&format!(",{new}")),
        };
        Some(format!("{open}{new}{parts}\n{}{close}", " ".repeat(space)))
    }

    /// The text over several lines, which stands in brackets.
    fn lines(&self, code: &Code, space: usize) -> String {
        let new = format!("\n{}", " ".repeat(space));
        let text = self.code(code);
        if space + text.len() <= WIDTH {
            return text;
        }
        match &**code {
            Node::Row(op, items) if op.text().1 == 6 => {
                let start = format!("{} {} ", self.at(&items[0], 7), op.text().0);
                let last = &items[1];
                let is_first_short = space + start.len() < WIDTH / 2;
                match self.in_own_brackets(last, space).filter(|_| is_first_short) {
                    Some(text) => start + &text,
                    None => {
                        let first = self.block(&items[0], 7, space, 0);
                        let start = format!("{first}{new}{} ", op.text().0);
                        let last = self.block(last, 7, space, op.text().0.len() + 1);
                        start + &last
                    }
                }
            }
            Node::Row(op, items) => {
                let (word, level) = op.text();
                let mut lines = String::new();
                for (at, item) in items.iter().enumerate() {
                    let start = match at {
                        0 => String::new(),
                        _ => format!("{word} "),
                    };
                    let is_first = at == 0 && !matches!(level, 6 | 2);
                    // `and` and `or` side by side are easy to read wrongly.
                    let level = match op {
                        Op::And | Op::Or => NOT,
                        _ if is_first => level,
                        _ => level + 1,
                    };
                    if at > 0 {
                        lines.push_str(&new);
                    }
                    lines.push_str(&start);
                    lines.push_str(&self.block(item, level, space, start.len()));
                }
                lines
            }
            Node::If([yes, test, no]) => {
                let yes = self.block(yes, IF + 1, space, 0);
                let test = self.block(test, IF + 1, space, 3);
                let no = match &**no {
                    Node::If(_) => self.lines(no, space),
                    _ => self.block(no, IF, space, 5),
                };
                // This is never so if one of them takes several lines.
                let between = match space + yes.len() + test.len() + 9 <= WIDTH {
                    true => " ",
                    false => &new,
                };
                format!("{yes}{between}if {test}{new}else {no}")
            }
            Node::Find(word, loops, body) => {
                let mut start = self.header(word, loops);
                let mut body = body;
                while let Node::Find(word, loops, inner) = &**body {
                    let next = self.header(word, loops);
                    if space + start.len() + next.len() > WIDTH {
                        break;
                    }
                    start.push_str(&next);
                    body = inner;
                }
                let body = self.block(body, 0, space, start.len());
                start + &body
            }
            Node::Not(inner) => format!("not {}", self.block(inner, NOT, space, 4)),
            _ => self.in_own_brackets(code, space).unwrap_or(text),
        }
    }

    /// `all x in S: `
    fn header(&self, word: &str, loops: &[Loop]) -> String {
        let mut text = String::new();
        for Loop { names, set, test } in loops {
            let names = names.join(", ");
            text.push_str(&format!("{word} {names} in {}", self.at(set, SET)));
            if let Some(test) = test {
                text.push_str(&format!(" where {}", self.at(test, IF + 1)));
            }
            text.push_str(": ");
        }
        text
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A name and the loops that bind it get the new name, and no other loop.
    #[test]
    fn renamed() {
        let of = |x: &str, y: &str| {
            let (x, y) = (x.into(), y.into());
            let mut own = over(&x, int(1));
            own.names.push(y);
            let body = row(Op::Less, local(&own.names[0]), local(&own.names[1]));
            Rc::new(Node::Find("some", vec![own], body))
        };
        assert_eq!(of("x", "y").renamed("x", &"z".into()), of("z", "y"));
        assert_eq!(of("x", "y").renamed("w", &"z".into()), of("x", "y"));
    }
}
