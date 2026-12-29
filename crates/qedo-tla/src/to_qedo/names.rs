//! What everything is called in Qedo. No two things of the model have the same name, as some of
//! them share one space in Qedo and not in TLA+, such as strings and variables.

use super::code::*;
use crate::cfg::Value;
use crate::flat::{FlatBody, Given, Spec};
use crate::names::{SymbolId, Term, TermKind};
use crate::types::Name;
use qedo_core::lexer::{lex, TokenKind};
use qedo_core::modules::FUNCTIONS;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::iter;
use std::rc::Rc;

/// Words that mean something only in some places, or are the names of types.
const WORDS: &[&str] = &["bool", "int", "me", "id", "partial"];

/// A name that Qedo can read.
pub fn clean(name: &str) -> String {
    let word = |c: char| if c.is_ascii_alphanumeric() { c } else { '_' };
    let mut name: String = name.chars().map(word).collect();
    if !name.starts_with(|c: char| c.is_ascii_alphabetic()) {
        name.insert(0, 'n');
    }
    match is_word(&name) {
        true => name + "_",
        false => name,
    }
}

fn is_word(name: &str) -> bool {
    let is_name = matches!(&lex(name).0[..], [one, ..] if one.kind == TokenKind::Ident);
    !is_name || FUNCTIONS.contains(&name) || WORDS.contains(&name)
}

/// Names that are taken.
#[derive(Clone, Debug, Default)]
pub struct Taken(HashSet<String>);

impl Taken {
    pub fn has(&self, name: &str) -> bool {
        self.0.contains(name)
    }

    /// As [`Taken::take`], for a definition. `Read` is better than `read_2`.
    pub fn take_def(&mut self, name: &str) -> String {
        let name = clean(name);
        let mut chars = name.chars();
        let first = chars.next().map(|c| c.to_ascii_uppercase());
        let other: String = first.into_iter().chain(chars).collect();
        match self.has(&name) && !self.has(&other) {
            true => self.take(&other),
            false => self.take(&name),
        }
    }

    /// `name`, or one like it that is free.
    pub fn take(&mut self, name: &str) -> String {
        let name = clean(name);
        let names = iter::once(name.clone()).chain((2..).map(|at| format!("{name}_{at}")));
        let mut names = names.filter(|name| !self.has(name));
        let name = names.next().expect("there are names without end");
        self.0.insert(name.clone());
        name
    }
}

/// The names of parameters and loops.
#[derive(Debug)]
pub struct Locals {
    /// The names of the model, which no loop can have.
    global: Taken,
    /// All that were given.
    given: RefCell<HashSet<String>>,
    /// What gets into the text only after the names are chosen. No loop may hide a name in it.
    later: RefCell<Option<Code>>,
}

impl Locals {
    pub fn new(global: &Taken) -> Locals {
        Locals {
            global: global.clone(),
            given: RefCell::default(),
            later: RefCell::default(),
        }
    }

    /// Keeps the names in `code` free until the next call.
    pub fn keep_free(&self, code: Option<Code>) {
        *self.later.borrow_mut() = code;
    }

    /// A name for a new loop around these that none of them uses.
    pub fn fresh(&self, word: &str, around: &[&Code]) -> Rc<str> {
        let is_free = |name: &str| {
            let later = self.later.borrow();
            let is_used = around
                .iter()
                .copied()
                .chain(&*later)
                .any(|code| code.uses(name));
            !is_used && !self.global.has(name)
        };
        let names = iter::once(word.to_string()).chain((2..).map(|at| format!("{word}_{at}")));
        let mut names = names.filter(|name| is_free(name));
        let name = names.next().expect("there are names without end");
        self.given.borrow_mut().insert(name.clone());
        name.into()
    }

    /// The names that are left for definitions and types.
    pub fn others(&self) -> Taken {
        let mut taken = self.global.clone();
        taken.0.extend(self.given.borrow().iter().cloned());
        taken
    }
}

/// The names of the model, which nothing inside of an expression may have.
#[derive(Debug)]
pub struct Global {
    pub taken: Taken,
    pub symbols: HashMap<SymbolId, String>,
    /// Constants that are a model value with the same name, as in `CONSTANT None = None`.
    values: HashMap<SymbolId, Name>,
    pub names: HashMap<Name, String>,
    pub fields: HashMap<Rc<str>, String>,
    /// The place of each name in the text.
    pub order: HashMap<Name, usize>,
}

impl Global {
    pub fn new(spec: &Spec) -> Global {
        let mut taken = Taken::default();
        let own = spec.constants.iter().filter_map(|(id, given)| {
            let Given::Value(Value::Model(value)) = &**given else {
                return None;
            };
            let is_same = *value == *spec.symbols[id.at()].name;
            is_same.then(|| (*id, Name::Model(value.as_str().into())))
        });
        let values: HashMap<_, _> = own.collect();
        let constants = spec.constants.iter().map(|(id, _)| id);
        let constants = constants.filter(|id| !values.contains_key(id));
        let symbols = constants.chain(&spec.variables);
        let symbols = symbols.map(|id| (*id, taken.take(&spec.symbols[id.at()].name)));
        let symbols = symbols.collect();
        // Definitions get their names at the end.
        let mut names = Words::default();
        for def in &spec.defs {
            match &def.body {
                FlatBody::Term(term) => names.term(term),
                FlatBody::Given(given) => names.given(given),
                FlatBody::Standard(_) => {}
            }
        }
        for (_, given) in &spec.constants {
            names.given(given);
        }
        let mut own = HashMap::new();
        let order = names.names.iter().cloned().zip(0..).collect();
        for name in names.names {
            let (Name::String(text) | Name::Model(text)) = &name;
            let text = taken.take(text);
            own.insert(name, text);
        }
        // Hardly any field is ever a value too, so parameters can have these names.
        for name in &names.fields {
            let own_name = Name::String(name.clone());
            if let std::collections::hash_map::Entry::Vacant(place) = own.entry(own_name) {
                let text = taken.take(&format!("{name}_name"));
                place.insert(text);
            }
        }
        let mut in_records = Taken::default();
        let fields = names.fields.into_iter();
        let fields = fields.map(|name| (name.clone(), in_records.take(&name)));
        let fields = fields.collect();
        Global {
            taken,
            symbols,
            values,
            names: own,
            fields,
            order,
        }
    }
}

impl Global {
    /// The model value that a constant with the same name stands for.
    pub fn symbol_name(&self, id: SymbolId) -> Option<&Name> {
        self.values.get(&id)
    }
}

/// The last part of `I!J!F`.
pub fn short(name: &str) -> &str {
    match name.rsplit_once('!') {
        Some((_, last)) if !last.is_empty() => last,
        _ => name,
    }
}

/// The strings, model values and fields in a model, in the order of the text.
#[derive(Default)]
struct Words {
    names: Vec<Name>,
    fields: Vec<Rc<str>>,
    seen: HashSet<Name>,
    seen_fields: HashSet<Rc<str>>,
}

impl Words {
    fn name(&mut self, name: Name) {
        if self.seen.insert(name.clone()) {
            self.names.push(name);
        }
    }

    fn field(&mut self, name: &Rc<str>) {
        if self.seen_fields.insert(name.clone()) {
            self.fields.push(name.clone());
        }
    }

    /// A field that no record gets here needs no name, as no value has it.
    fn term(&mut self, term: &Term) {
        let mut waiting = vec![term];
        while let Some(term) = waiting.pop() {
            match &*term.kind {
                TermKind::String(text) => {
                    self.name(Name::String(text.clone()));
                    // `"a" :> 1` is a record too.
                    self.field(text);
                }
                TermKind::Record(all) | TermKind::Records(all) => {
                    all.iter().for_each(|(name, _)| self.field(name));
                }
                _ => {}
            }
            waiting.extend(term.kind.inside().into_iter().rev());
        }
    }

    fn given(&mut self, given: &Given) {
        match given {
            Given::Value(value) => self.value(value),
            Given::Table(lines) => {
                for (args, value) in lines {
                    args.iter().for_each(|arg| self.value(arg));
                    self.value(value);
                }
            }
        }
    }

    fn value(&mut self, value: &Value) {
        match value {
            Value::String(text) => {
                self.name(Name::String(text.as_str().into()));
                self.field(&text.as_str().into());
            }
            Value::Model(text) => self.name(Name::Model(text.as_str().into())),
            Value::Set(members) => members.iter().for_each(|member| self.value(member)),
            Value::Bool(_) | Value::Int(_) => {}
        }
    }
}

/// What is needed to write expressions as text.
pub struct Text<'a> {
    pub global: &'a Global,
    pub defs: &'a [String],
    pub helpers: &'a BTreeMap<Helper, String>,
    pub types: &'a super::model::Types,
}

impl Text<'_> {
    pub fn symbol(&self, id: SymbolId) -> String {
        // A constant can be the type of its members.
        self.types.uses(&self.global.symbols[&id])
    }

    pub fn name(&self, name: &Name) -> String {
        self.types.name(name);
        self.global.names[name].clone()
    }

    pub fn field(&self, name: &Rc<str>) -> String {
        self.global.fields[name].clone()
    }

    pub fn record(&self, shape: &Shape) -> String {
        self.types.record(shape)
    }

    pub fn def(&self, def: Callee) -> String {
        match def {
            Callee::Def(at) => self.defs[at].clone(),
            Callee::Helper(helper) => self.helpers[&helper].clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_names() {
        assert_eq!(short("F"), "F");
        assert_eq!(short("I!J!F"), "F");
        // An operator that is written `a !! b`.
        assert_eq!(short("!!"), "!!");
    }
}
