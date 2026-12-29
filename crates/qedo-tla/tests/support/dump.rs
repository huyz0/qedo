//! Reads the states that `tlc2.TLC -dump` writes, and looks whether their values are in a type.

use qedo_tla::types::*;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Each variable with its values in the states, each value once.
pub fn values(dump: &str) -> BTreeMap<String, BTreeSet<Constant>> {
    let mut all: BTreeMap<String, BTreeSet<Constant>> = BTreeMap::new();
    for state in dump.split("\n\n") {
        let Some((title, state)) = state.trim_start().split_once('\n') else {
            continue;
        };
        assert!(title.starts_with("State "), "{title}");
        let mut reader = Reader { rest: state };
        loop {
            reader.skip("/\\");
            let name = reader.word();
            if name.is_empty() {
                break;
            }
            assert!(reader.skip("="), "{:.80}", reader.rest);
            let value = reader.value();
            all.entry(name).or_default().insert(value);
        }
    }
    all
}

struct Reader<'a> {
    rest: &'a str,
}

impl Reader<'_> {
    fn skip(&mut self, text: &str) -> bool {
        self.rest = self.rest.trim_start();
        let rest = self.rest.strip_prefix(text);
        self.rest = rest.unwrap_or(self.rest);
        rest.is_some()
    }

    fn word(&mut self) -> String {
        self.rest = self.rest.trim_start();
        let is_end = |c: char| !c.is_alphanumeric() && c != '_' && c != '!';
        let end = self.rest.find(is_end).unwrap_or(self.rest.len());
        let (word, rest) = self.rest.split_at(end);
        self.rest = rest;
        word.to_string()
    }

    fn list(&mut self, end: &str) -> Vec<Constant> {
        let mut items = Vec::new();
        while !self.skip(end) {
            items.push(self.value());
            self.skip(",");
        }
        items
    }

    fn value(&mut self) -> Constant {
        let first = self.one();
        if self.skip("..") {
            let (Constant::Int(from), Constant::Int(to)) = (&first, &self.one()) else {
                panic!("a range of numbers");
            };
            return Constant::Set(Rc::new((*from..=*to).map(Constant::Int).collect()));
        }
        first
    }

    fn one(&mut self) -> Constant {
        let function = |pairs: BTreeMap<_, _>| Constant::Function(Rc::new(pairs));
        if self.skip("<<") {
            return function((1..).map(Constant::Int).zip(self.list(">>")).collect());
        }
        if self.skip("{") {
            return Constant::Set(Rc::new(self.list("}").into_iter().collect()));
        }
        if self.skip("[") {
            let mut fields = BTreeMap::new();
            while !self.skip("]") {
                let name = self.word();
                assert!(self.skip("|->"), "{:.80}", self.rest);
                let value = self.value();
                fields.insert(Constant::Name(Name::String(name.as_str().into())), value);
                self.skip(",");
            }
            return function(fields);
        }
        if self.skip("(") {
            let mut pairs = BTreeMap::new();
            while !self.skip(")") {
                let key = self.value();
                assert!(self.skip(":>"), "{:.80}", self.rest);
                let value = self.value();
                pairs.insert(key, value);
                self.skip("@@");
            }
            return function(pairs);
        }
        if self.skip("\"") {
            let mut text = String::new();
            let mut chars = self.rest.char_indices();
            while let Some((at, c)) = chars.next() {
                match c {
                    '"' => {
                        self.rest = &self.rest[at + 1..];
                        break;
                    }
                    '\\' => text.extend(chars.next().map(|(_, c)| c)),
                    c => text.push(c),
                }
            }
            return Constant::Name(Name::String(text.as_str().into()));
        }
        let sign = if self.skip("-") { -1 } else { 1 };
        let word = self.word();
        assert!(!word.is_empty(), "{:.80}", self.rest);
        match &*word {
            "TRUE" => Constant::Bool(true),
            "FALSE" => Constant::Bool(false),
            _ => match word.parse::<i64>() {
                Ok(number) => Constant::Int(sign * number),
                Err(_) => Constant::Name(Name::Model(word.as_str().into())),
            },
        }
    }
}

/// Whether `value` is in the type, also in each single fact of it.
pub fn is_in(kinds: &Kinds, id: TypeId, value: &Constant) -> bool {
    let kind = kinds.get(id);
    if kind.is_unknown {
        return true;
    }
    match value {
        Constant::Bool(value) => kind.bool == Plain::Any || kind.bool == Plain::One(*value),
        Constant::Int(value) => kind.int == Plain::Any || kind.int == Plain::One(*value),
        Constant::Name(name) => kind.names.contains(name),
        Constant::Set(members) => kind.set.as_ref().is_some_and(|set| {
            members.iter().all(|member| is_in(kinds, set.of, member))
                && set.exact.as_ref().is_none_or(|exact| exact == members)
                && (!set.is_from_one || is_from_one(members))
        }),
        Constant::Function(function) => kind.function.as_ref().is_some_and(|of| {
            let keys: BTreeSet<_> = function.keys().cloned().collect();
            let has_all = |parts: &[TypeId]| {
                let mut pairs = parts.iter().zip(function.values());
                parts.len() == keys.len() && pairs.all(|(part, value)| is_in(kinds, *part, value))
            };
            let has_shape = |shapes: &Rc<Shapes>| {
                let name = |key: &Constant| match key {
                    Constant::Name(Name::String(name)) => Some(name.clone()),
                    _ => None,
                };
                let names: Option<Rc<[_]>> = keys.iter().map(name).collect();
                let values = names.and_then(|names| shapes.get(&names));
                values.is_some_and(|values| has_all(values))
            };
            keys.iter().all(|key| is_in(kinds, of.key, key))
                && function.values().all(|value| is_in(kinds, of.value, value))
                && of.keys.as_ref().is_none_or(|own| **own == keys)
                && (!of.is_list || is_from_one(&keys))
                && of.tuple.as_ref().is_none_or(|parts| has_all(parts))
                && of.shapes.as_ref().is_none_or(has_shape)
        }),
    }
}

fn is_from_one(members: &BTreeSet<Constant>) -> bool {
    let places = (1..).map(Constant::Int);
    members.iter().zip(places).all(|(own, place)| *own == place)
}
