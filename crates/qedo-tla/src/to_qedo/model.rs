//! Puts a model together: its constants, types, variables, definitions and rules.

use super::action::{take_names, Action, Param};
use super::code::*;
use super::expr::{Env, Writer, Written};
use super::fair::Fair;
use super::form::{form, is_same, Form, Refused};
use super::names::{clean, Taken, Text};
use super::rule::Rule;
use crate::flat::{Behavior, Given};
use crate::names::{Place, SymbolId, Term};
use crate::types::find::Out;
use crate::types::{Constant, Constants, Name, Plain, TypeId};
use crate::write_out::problem_at;
use qedo_core::diagnostic::Diagnostic;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// What stands in the model beside the definitions.
#[derive(Default)]
pub struct Parts {
    pub name: String,
    /// The variables with their types and first values.
    pub variables: Vec<(SymbolId, TypeId, First)>,
    /// What must hold in the first state.
    pub starts: Vec<Code>,
    /// The rules that hold in all states, and where they come from.
    pub always: Vec<(String, Code, Place)>,
    /// Those that only the constants decide.
    pub once: Vec<(String, Code, Place)>,
    /// The properties of the `.cfg` file.
    pub rules: Vec<Rule>,
    /// What holds in all states that are looked at.
    pub limits: Vec<(Code, Place)>,
    pub actions: Vec<Action>,
    pub fair: Vec<Fair>,
    /// The only thing that tells states apart, if there is one.
    pub view: Option<(Code, Place)>,
}

/// What a variable is at the start.
pub enum First {
    Value(Code),
    /// Any member of this set.
    Any(Code),
}

impl Parts {
    /// All expressions, in the order of the text.
    pub fn codes(&mut self) -> Vec<&mut Code> {
        let firsts = self.variables.iter_mut().map(|(.., first)| match first {
            First::Value(code) | First::Any(code) => code,
        });
        let mut all: Vec<_> = firsts.collect();
        all.extend(&mut self.starts);
        all.extend(self.actions.iter_mut().flat_map(Action::codes));
        let rules = self.once.iter_mut().chain(&mut self.always);
        all.extend(rules.map(|(_, code, _)| code));
        all.extend(self.fair.iter_mut().flat_map(Fair::codes));
        all.extend(self.rules.iter_mut().flat_map(Rule::codes));
        all.extend(self.limits.iter_mut().map(|(code, _)| code));
        all.extend(self.view.iter_mut().map(|(code, _)| code));
        all
    }
}

/// The names of types and of sets of keys.
#[derive(Debug, Default)]
pub struct Types {
    taken: Taken,
    /// For each group of names, the name of its type.
    groups: BTreeMap<usize, String>,
    of_names: HashMap<Name, String>,
    /// Constants that are sets, and sets that the import names.
    sets: HashMap<Constants, String>,
    records: HashMap<Rc<Shape>, String>,
    /// Sets that need a name.
    new_sets: Vec<(String, Constants, TypeId)>,
    /// What the text uses of all this.
    used: RefCell<BTreeSet<String>>,
}

impl Types {
    pub fn uses(&self, name: &str) -> String {
        self.used.borrow_mut().insert(name.to_string());
        name.to_string()
    }

    /// The name stands in the text, so its type is needed.
    pub fn name(&self, name: &Name) {
        self.uses(&self.of_names[name]);
    }

    pub fn record(&self, shape: &Shape) -> String {
        self.uses(&self.records[shape])
    }
}

/// A type or a constant, which is only written if something uses it.
struct Declared {
    name: String,
    text: String,
    uses: BTreeSet<String>,
}

/// Records that have one type, with the types of their fields.
struct Records {
    shapes: Vec<Rc<Shape>>,
    parts: Vec<TypeId>,
}

impl<'a> Writer<'a> {
    /// The text of the model. `at` is for mistakes that belong to no place of their own.
    pub fn model(&mut self, mut parts: Parts, at: &Term, env: &Env<'a>) -> Out<String> {
        let constants = self.constants(at, env)?;
        self.join_defs();
        self.share_values(&mut parts);
        self.look_at_all(&mut parts, at, env);
        let records = self.kinds_of_records(at, env)?;
        let mut taken = self.locals.others();
        let (order, helpers) = self.needed_defs(&mut parts);
        let defs = self.names_of_defs(&order, &mut taken);
        let helpers = helpers
            .into_iter()
            .map(|helper| (helper, taken.take(helper.word())));
        let helpers: BTreeMap<_, _> = helpers.collect();
        take_names(&mut parts.actions, &mut taken);
        let parts = &parts;
        let mut types = self.types(&constants, parts, &records, taken);

        let mut variables = Vec::new();
        for (id, of, _) in &parts.variables {
            let kind = self.type_text(*of, &mut types).map_err(|(message, help)| {
                let place = self.spec.symbols[id.at()].place;
                Box::new(problem_at(self.spec, place, message, help))
            })?;
            variables.push(kind);
        }
        let params = self.texts_of_params(&order, &mut types);
        let sets: Vec<_> = (parts.actions.iter())
            .map(|action| self.texts_of_sets(action, &mut types))
            .collect();
        let fields = self.texts_of_fields(&records, &mut types, at, env)?;
        let names = Text {
            global: &self.global,
            defs: &defs,
            helpers: &helpers,
            types: &types,
        };
        let mut body = String::new();
        for ((id, _, first), of) in parts.variables.iter().zip(variables) {
            let name = &self.global.symbols[id];
            let (word, code) = match first {
                First::Value(code) => ("", code),
                First::Any(set) => ("any of ", set),
            };
            let start = format!("var {name}: {of} = {word}");
            let first = names.block(code, 0, 0, start.len());
            self.is_not_too_deep(&first, self.spec.symbols[id.at()].place.into())?;
            body.push_str(&format!("{start}{first}\n"));
        }
        for code in &parts.starts {
            let start = "assume ";
            let code = names.block(code, 0, 0, start.len());
            body.push_str(&format!("\n{start}{code}\n"));
        }
        for (helper, name) in &helpers {
            body.push_str(&helper.text(name));
        }
        for (at, params) in order.iter().zip(params) {
            let def = &self.defs[*at];
            let start = format!("def {}{params} = ", defs[*at]);
            let code = def.body.as_ref().expect("it is written");
            let code = names.block(code, 0, 0, start.len());
            self.is_not_too_deep(&code, def.place)?;
            body.push_str(&format!("\n{start}{code}\n"));
        }
        for (action, sets) in parts.actions.iter().zip(&sets) {
            let text = action.text(&names, sets);
            self.is_short(
                &qedo_core::parser::parse(&text).diagnostics,
                Some(action.place),
            )?;
            body.push_str(&format!("\n{text}\n"));
        }
        for fair in &parts.fair {
            let text = fair.text(&names, &parts.actions);
            self.is_short(
                &qedo_core::parser::parse(&text).diagnostics,
                Some(fair.place),
            )?;
            body.push_str(&format!("\n{text}\n"));
        }
        for (all, always) in [(&parts.once, ""), (&parts.always, "always ")] {
            for (name, code, place) in all {
                let code = self.rule(code, &order);
                let start = format!("expect \"{name}\": {always}");
                let code = names.block(&code, 0, 0, start.len());
                self.is_not_too_deep(&code, Some(*place))?;
                body.push_str(&format!("\n{start}{code}\n"));
            }
        }
        for rule in &parts.rules {
            let text = rule.text(&names);
            self.is_short(
                &qedo_core::parser::parse(&text).diagnostics,
                Some(rule.place),
            )?;
            body.push_str(&format!("\n{text}\n"));
        }
        // The numbers of TLC.
        let mut check = "check:\n    int in -2147483648..2147483647\n".to_string();
        let has_steps = !matches!(self.spec.behavior, Behavior::None);
        if !has_steps || !self.spec.check_deadlock {
            check.push_str("    deadlock off\n");
        }
        for (code, place) in &parts.limits {
            let start = "explore only where ";
            let code = names.block(&self.rule(code, &order), 0, 4, start.len());
            self.is_not_too_deep(&code, Some(*place))?;
            check.push_str(&format!("    {start}{code}\n"));
        }
        if let Some((code, place)) = &parts.view {
            let start = "ignore all but ";
            let code = names.block(&self.rule(code, &order), 0, 4, start.len());
            self.is_not_too_deep(&code, Some(*place))?;
            check.push_str(&format!("    {start}{code}\n"));
        }
        // Only once all the rest is written it is known what that uses.
        let text = self.declarations(&constants, &records, fields, &names, at, env)?;
        let name = format!("model \"{}\"\n", parts.name);
        let parts = [name.as_str(), text.as_str(), body.trim_start(), &check];
        let parts: Vec<_> = parts.into_iter().filter(|part| !part.is_empty()).collect();
        Ok(parts.join("\n"))
    }

    /// The constants that have a value of their own.
    fn constants(&mut self, at: &Term, env: &Env<'a>) -> Out<Vec<(SymbolId, Written, Constant)>> {
        let mut all = Vec::new();
        for (id, given) in &self.spec.constants {
            if self.global.symbol_name(*id).is_some() {
                continue;
            }
            if let (Given::Value(value), 0) = (&**given, self.spec.symbols[id.at()].args) {
                let written = self.constant(value, at, env)?;
                all.push((*id, written, crate::types::constant(value)));
            }
        }
        Ok(all)
    }

    fn names_of_defs(&self, order: &[usize], taken: &mut Taken) -> Vec<String> {
        let mut defs = vec![String::new(); self.defs.len()];
        for at in order {
            defs[*at] = taken.take_def(&self.defs[*at].name);
        }
        for (at, def) in self.defs.iter().enumerate() {
            if let Some(first) = def.same {
                defs[at] = defs[first].clone();
            }
        }
        defs
    }

    /// `(n: int, s: set of int)` for each definition. The types are notes for the reader, which
    /// Qedo does not check.
    fn texts_of_params(&self, order: &[usize], types: &mut Types) -> Vec<String> {
        let mut all = Vec::new();
        for def in order.iter().map(|at| &self.defs[*at]) {
            let mut own = Vec::new();
            for (name, of) in &def.params {
                let of = self.type_text(*of, types);
                own.push(format!("{name}: {}", of.unwrap_or_else(|_| "int".into())));
            }
            all.push(match own.is_empty() {
                true => String::new(),
                false => format!("({})", own.join(", ")),
            });
        }
        all
    }

    /// The types of the parameters whose values have no name yet.
    fn texts_of_sets(&self, action: &Action, types: &mut Types) -> HashMap<Rc<str>, String> {
        let params = action.params.iter();
        let sets = params.filter_map(|(name, set)| match set {
            Param::Exact(_, own) => {
                let is_bool = |value: &Constant| matches!(value, Constant::Bool(_));
                let text = match own.all.len() == 2 && own.all.iter().all(is_bool) {
                    true => "bool".to_string(),
                    false => {
                        let word = format!("{}_values", capital(name));
                        self.set_text(&own.all, own.of, &word, types)
                    }
                };
                Some((name.clone(), text))
            }
            Param::Code(_) => None,
        });
        sets.collect()
    }

    /// The fields of each kind of record, and what their types use.
    fn texts_of_fields(
        &self,
        records: &[Records],
        types: &mut Types,
        at: &Term,
        env: &Env,
    ) -> Out<Vec<(String, BTreeSet<String>)>> {
        let mut all = Vec::new();
        let used = types.used.take();
        for record in records {
            let mut own = Vec::new();
            for (name, of) in record.shapes[0].names.iter().zip(&record.parts) {
                let of = self.type_text(*of, types);
                let of = of.map_err(|no| self.refused(at, env, no))?;
                own.push(format!("{}: {of}", self.global.fields[name]));
            }
            all.push((own.join(", "), types.used.take()));
        }
        types.used.replace(used);
        Ok(all)
    }

    /// A rule that is a definition too does not need its text twice.
    fn rule(&self, code: &Code, order: &[usize]) -> Code {
        let code = code.with_defs(&|def| self.defs[def].same.unwrap_or(def));
        let own = order.iter().find(|at| {
            let def = &self.defs[**at];
            def.params.is_empty() && def.body.as_ref() == Some(&code)
        });
        match own {
            Some(at) => Rc::new(Node::Def(Callee::Def(*at), Vec::new())),
            None => code,
        }
    }

    /// The constants, and the types and sets that the rest of the text uses.
    fn declarations(
        &self,
        constants: &[(SymbolId, Written, Constant)],
        records: &[Records],
        fields: Vec<(String, BTreeSet<String>)>,
        names: &Text,
        at: &Term,
        env: &Env,
    ) -> Out<String> {
        let types = names.types;
        let mut text = String::new();
        // This also has what the constants use then.
        for (id, value, constant) in constants {
            let name = &self.global.symbols[id];
            if types.groups.values().any(|group| group == name) {
                continue;
            }
            let value = match constant {
                Constant::Set(members) => range_of(members).unwrap_or_else(|| value.code.clone()),
                _ => value.code.clone(),
            };
            text.push_str(&format!("const {name} = {}\n", names.code(&value)));
        }
        let used = types.used.take();
        let mut declared = Vec::new();
        for (name, members, of) in &types.new_sets {
            let value = literal(self, members, *of);
            let value = value.map_err(|no| self.refused(at, env, no))?;
            let text = format!("const {name} = {}\n", names.code(&value));
            declared.push(Declared {
                name: name.clone(),
                text,
                uses: types.used.take(),
            });
        }
        for (group, name) in &types.groups {
            // The members in their order in the text.
            let mut members = self.members[*group].clone();
            members.sort_by_key(|name| self.global.order.get(name));
            let members = members.iter().map(|name| self.global.names[name].clone());
            let members: Vec<_> = members.collect();
            // `type A = B` is another name for the type `B`.
            let text = match &members[..] {
                [one] => format!("const {name} = {{{one}}}\n"),
                _ => format!("type {name} = {}\n", members.join(" | ")),
            };
            declared.push(Declared {
                name: name.clone(),
                text,
                uses: BTreeSet::new(),
            });
        }
        for (record, (fields, uses)) in records.iter().zip(fields) {
            let name = types.records[&record.shapes[0]].clone();
            let text = format!("type {name} = {{ {fields} }}\n");
            declared.push(Declared { name, text, uses });
        }
        let needed = needed(&declared, used);
        let own = declared.iter().filter(|own| needed.contains(&own.name));
        text.extend(own.map(|own| own.text.as_str()));
        Ok(text)
    }

    /// Qedo has a limit for brackets and operators inside of others.
    fn is_not_too_deep(&self, code: &str, place: Option<Place>) -> Out<()> {
        self.is_short(&qedo_core::parser::parse_expr(code).1, place)
    }

    /// Whether none of these problems is about such a limit.
    fn is_short(&self, problems: &[Diagnostic], place: Option<Place>) -> Out<()> {
        let found = problems.iter().find_map(|problem| {
            let has = |text: &str| problem.message.contains(text);
            (has("nested too deeply").then_some("this is nested too deeply for Qedo"))
                .or(has("too long").then_some("this is too long for Qedo"))
        });
        match (place, found) {
            (Some(place), Some(message)) => Err(Box::new(problem_at(
                self.spec,
                place,
                message,
                "split it up into several definitions",
            ))),
            _ => Ok(()),
        }
    }

    /// All names and records in the model have to be known before the types get their names.
    fn look_at_all(&mut self, parts: &mut Parts, at: &Term, env: &Env) {
        // A type that has no form is refused later, or is only a note.
        let variables = parts.variables.iter().map(|(_, of, _)| *of);
        let params = self.defs.iter().flat_map(|def| &def.params);
        let all: Vec<_> = variables.chain(params.map(|(_, of)| *of)).collect();
        for of in all {
            let _ = self.form(of, at, env);
        }
        // Names that no variable can have.
        let bodies = self.defs.iter().filter_map(|def| def.body.clone());
        let mut waiting: Vec<_> = bodies.collect();
        waiting.extend(parts.codes().into_iter().map(|code| code.clone()));
        while let Some(code) = waiting.pop() {
            if let Node::Name(name) = &*code {
                self.group(name);
            }
            waiting.extend(code.inside().into_iter().cloned());
        }
    }

    /// The definitions that the model uses, each after the first one that uses it, and the helpers.
    fn needed_defs(&self, parts: &mut Parts) -> (Vec<usize>, BTreeSet<Helper>) {
        let mut waiting: Vec<_> = parts.codes().into_iter().map(|code| &*code).collect();
        waiting.reverse();
        let (mut order, mut helpers) = (Vec::new(), BTreeSet::new());
        let mut known = HashSet::new();
        while let Some(code) = waiting.pop() {
            waiting.extend(code.inside().into_iter().rev());
            match &**code {
                Node::Def(Callee::Helper(helper), _) => {
                    helpers.insert(*helper);
                }
                Node::Def(Callee::Def(def), _) => {
                    let def = self.defs[*def].same.unwrap_or(*def);
                    if known.insert(def) {
                        order.push(def);
                        waiting.extend(&self.defs[def].body);
                    }
                }
                _ => {}
            }
        }
        (order, helpers)
    }

    /// Puts records with the same fields together, as long as each field has values of one kind.
    fn kinds_of_records(&mut self, at: &Term, env: &Env) -> Out<Vec<Records>> {
        let mut found: Vec<Records> = Vec::new();
        let mut next = 0;
        while let Some((own, of)) = self.records.get(next).cloned() {
            next += 1;
            let mut place = None;
            for (at_kind, kind) in found.iter().enumerate() {
                if kind.shapes[0].names != own.names {
                    continue;
                }
                let kinds = &mut self.find.kinds;
                let both = kind.parts.iter().zip(&of);
                let both: Vec<_> = both.map(|(a, b)| kinds.join(*a, *b)).collect();
                let forms = both.iter().map(|part| form(kinds, *part));
                let Ok(forms) = forms.collect::<Result<Vec<_>, _>>() else {
                    continue;
                };
                let is_like = |shape: &Rc<Shape>| {
                    let mut pairs = shape.forms.iter().zip(&forms);
                    pairs.all(|(own, both)| is_same(own, both))
                };
                let is_one = both.iter().all(|part| self.is_one_kind(*part));
                let is_one = is_one && !self.is_in_itself(&own, at_kind, &both, &found);
                if is_one && is_like(&own) && kind.shapes.iter().all(is_like) {
                    place = Some((at_kind, both));
                    break;
                }
            }
            let Some((at_kind, both)) = place else {
                found.push(Records {
                    shapes: vec![own],
                    parts: of,
                });
                continue;
            };
            // There may be new records in these, which come at the end of the list.
            for part in &both {
                self.form(*part, at, env)?;
            }
            found[at_kind].shapes.push(own);
            found[at_kind].parts = both;
        }
        found.sort_by(|a, b| a.shapes[0].names.cmp(&b.shapes[0].names));
        Ok(found)
    }

    /// Whether a kind of record would have records of its own kind in it, with one more shape and
    /// these types of its fields. Qedo has no such types.
    fn is_in_itself(
        &self,
        own: &Rc<Shape>,
        at: usize,
        parts: &[TypeId],
        found: &[Records],
    ) -> bool {
        let mut waiting = parts.to_vec();
        let mut known = HashSet::new();
        while let Some(of) = waiting.pop() {
            if !known.insert(of) {
                continue;
            }
            let kind = self.find.kinds.get(of);
            waiting.extend(kind.set.iter().map(|set| set.of));
            let Some(function) = &kind.function else {
                continue;
            };
            waiting.extend([function.key, function.value]);
            waiting.extend(function.tuple.iter().flat_map(|parts| parts.iter()));
            waiting.extend(
                function
                    .shapes
                    .iter()
                    .flat_map(|all| all.values())
                    .flat_map(|parts| parts.iter()),
            );
            let form = self.form_of(function);
            let Ok(super::form::Function::Records(shapes)) = form else {
                continue;
            };
            for shape in &shapes {
                if shape == own || found[at].shapes.contains(shape) {
                    return true;
                }
                let kind = found.iter().find(|kind| kind.shapes.contains(shape));
                waiting.extend(kind.iter().flat_map(|kind| &kind.parts));
            }
        }
        false
    }

    /// Whether Qedo has a type for this.
    fn is_one_kind(&self, of: TypeId) -> bool {
        use super::form::Function;
        let kind = self.find.kinds.get(of);
        let kinds = super::form::kinds_of(kind);
        let set = kind.set.as_ref();
        let function = kind.function.as_ref().map(|of| match self.form_of(of) {
            Err(_) => false,
            Ok(Function::List(_)) => self.is_one_kind(of.value),
            Ok(Function::Map(..)) => self.is_one_kind(of.key) && self.is_one_kind(of.value),
            Ok(Function::Tuple(_)) => {
                let mut parts = of.tuple.iter().flat_map(|parts| parts.iter());
                parts.all(|part| self.is_one_kind(*part))
            }
            Ok(Function::Records(shapes)) => {
                let parts = of.shapes.iter().flat_map(|shapes| shapes.values());
                let mut parts = parts.flat_map(|parts| parts.iter());
                shapes.len() == 1 && parts.all(|part| self.is_one_kind(*part))
            }
        });
        kinds.into_iter().filter(|is_there| *is_there).count() <= 1
            && set.is_none_or(|set| self.is_one_kind(set.of))
            && function.unwrap_or(true)
    }

    fn types(
        &mut self,
        constants: &[(SymbolId, Written, Constant)],
        parts: &Parts,
        records: &[Records],
        mut taken: Taken,
    ) -> Types {
        let mut groups = BTreeMap::new();
        let mut sets = HashMap::new();
        for (id, _, constant) in constants {
            let Constant::Set(members) = constant else {
                continue;
            };
            let name = &self.global.symbols[id];
            sets.entry(members.clone()).or_insert_with(|| name.clone());
            // A constant with all names of a group is their type.
            let names = members.iter().map(|member| match member {
                Constant::Name(name) => Some(name),
                _ => None,
            });
            let Some(names) = names.collect::<Option<Vec<_>>>() else {
                continue;
            };
            let Some(group) = names.first().and_then(|name| self.groups.get(name)) else {
                continue;
            };
            if self.members[*group].len() == names.len() {
                groups.entry(*group).or_insert_with(|| name.clone());
            }
        }
        for (group, members) in self.members.iter().enumerate() {
            if members.is_empty() || groups.contains_key(&group) {
                continue;
            }
            // By the first variable that can have such a value.
            let own = parts.variables.iter().find(|(_, of, _)| {
                let names = self.names_in(*of);
                names.is_some_and(|name| self.groups.get(&name) == Some(&group))
            });
            let name = match own {
                Some((id, ..)) => format!("{}_value", self.global.symbols[id]),
                None => "names".to_string(),
            };
            groups.insert(group, taken.take(&capital(&name)));
        }
        let all = self.groups.iter();
        let of_names = all.map(|(name, group)| (name.clone(), groups[group].clone()));
        let of_names = of_names.collect();
        let mut names = HashMap::new();
        for record in records {
            let name = taken.take(&capital(&record.shapes[0].names.join("_")));
            names.extend(
                record
                    .shapes
                    .iter()
                    .map(|shape| (shape.clone(), name.clone())),
            );
        }
        Types {
            taken,
            groups,
            sets,
            records: names,
            of_names,
            ..Types::default()
        }
    }

    /// A name that a value of this type may be or have in it.
    fn names_in(&self, of: TypeId) -> Option<Name> {
        let kind = self.find.kinds.get(of);
        if let Some(name) = kind.names.first() {
            return Some(name.clone());
        }
        let set = kind.set.as_ref().and_then(|set| self.names_in(set.of));
        let function = || {
            let of = kind.function.as_ref()?;
            self.names_in(of.value)
        };
        set.or_else(function)
    }

    fn type_text(&self, of: TypeId, types: &mut Types) -> Result<String, Refused> {
        let kind = self.find.kinds.get(of).clone();
        let mut all = Vec::new();
        if kind.bool != Plain::No {
            all.push("bool".to_string());
        }
        if kind.int != Plain::No {
            all.push("int".to_string());
        }
        if let Some(name) = kind.names.first() {
            all.push(types.uses(&types.groups[&self.groups[name]]));
        }
        if let Some(set) = &kind.set {
            all.push(format!("set of {}", self.type_text(set.of, types)?));
        }
        if let Some(of) = &kind.function {
            all.push(match self.form_of(of)? {
                super::form::Function::List(_) => {
                    format!("list of {}", self.type_text(of.value, types)?)
                }
                super::form::Function::Tuple(_) => {
                    let parts = of.tuple.iter().flat_map(|parts| parts.iter());
                    let parts: Result<Vec<_>, _> =
                        parts.map(|part| self.type_text(*part, types)).collect();
                    format!("({})", parts?.join(", "))
                }
                super::form::Function::Records(shapes) => {
                    let texts = shapes.iter().map(|shape| types.record(shape));
                    let texts: Vec<_> = texts.collect();
                    texts.join(" or ")
                }
                super::form::Function::Map(..) => {
                    let keys = match &of.keys {
                        Some(keys) => format!("map {}", self.set_text(keys, of.key, "Keys", types)),
                        // Its keys can be others in each state.
                        None => match self.type_text(of.key, types)? {
                            keys if keys.contains(" or ") => format!("partial map ({keys})"),
                            keys => format!("partial map {keys}"),
                        },
                    };
                    format!("{keys} to {}", self.type_text(of.value, types)?)
                }
            });
        }
        match &all[..] {
            // No value ever gets there.
            [] => Ok("int".to_string()),
            [one] => Ok(one.clone()),
            _ => {
                // `set of A or B` is a set of both.
                let is_open = |text: &String| {
                    let words = ["set of ", "list of ", "map ", "partial map "];
                    words.iter().any(|word| text.starts_with(word))
                };
                let all = all.into_iter().map(|text| match is_open(&text) {
                    true => format!("({text})"),
                    false => text,
                });
                Ok(all.collect::<Vec<_>>().join(" or "))
            }
        }
    }

    fn form_of(&self, of: &crate::types::FunctionOf) -> Result<super::form::Function, Refused> {
        super::form::function(&self.find.kinds, of)
    }

    /// The type of the keys that are these. `word` is a name for it, if it has none.
    fn set_text(&self, keys: &Constants, of: TypeId, word: &str, types: &mut Types) -> String {
        if let Some(name) = types.sets.get(keys) {
            return types.uses(name);
        }
        let first = keys.first();
        if let (Some(Constant::Int(first)), Some(_)) = (first, range_of(keys)) {
            return format!("{first}..{}", first + keys.len() as i64 - 1);
        }
        if let Some(Constant::Name(name)) = first {
            let group = self.groups[name];
            let is_name = |key: &Constant| matches!(key, Constant::Name(_));
            if self.members[group].len() == keys.len() && keys.iter().all(is_name) {
                return types.uses(&types.groups[&group]);
            }
        }
        let name = types.taken.take(word);
        types.sets.insert(keys.clone(), name.clone());
        types.new_sets.push((name.clone(), keys.clone(), of));
        types.uses(&name)
    }
}

impl Helper {
    fn word(self) -> &'static str {
        match self {
            Helper::NoValue => "no_value",
            Helper::Divide => "divide",
            Helper::Power => "power",
        }
    }

    fn text(self, name: &str) -> String {
        match self {
            Helper::NoValue => {
                format!("\n# ends the run with a mistake\ndef {name} = first([])\n")
            }
            Helper::Divide => format!(
                "\n# divides and rounds down\ndef {name}(a: int, b: int) = \
                 (a - a mod b) / b if b > 0 else {name}(-a, -b) if b < 0 else a / b\n"
            ),
            Helper::Power => format!(
                "\n# `a` times itself, `b` times\ndef {name}(a: int, b: int) = \
                 fold t from 1 for i in 1..b: t * a\n"
            ),
        }
    }
}

/// These and what they use.
fn needed(declared: &[Declared], mut found: BTreeSet<String>) -> BTreeSet<String> {
    let mut waiting: Vec<_> = found.iter().cloned().collect();
    while let Some(name) = waiting.pop() {
        for own in declared.iter().filter(|own| own.name == name) {
            for inner in &own.uses {
                if found.insert(inner.clone()) {
                    waiting.push(inner.clone());
                }
            }
        }
    }
    found
}

/// `1..3` for these numbers.
fn range_of(members: &Constants) -> Option<Code> {
    let numbers = members.iter().map(|member| match member {
        Constant::Int(number) => Some(*number),
        _ => None,
    });
    let numbers: Vec<_> = numbers.collect::<Option<_>>()?;
    let (first, last) = (*numbers.first()?, *numbers.last()?);
    let is_all = last.checked_sub(first) == Some(numbers.len() as i64 - 1) && numbers.len() > 1;
    is_all.then(|| range(int(first), int(last)))
}

fn capital(name: &str) -> String {
    let name = clean(name);
    let mut chars = name.chars();
    let first = chars.next().map(|c| c.to_ascii_uppercase());
    first.into_iter().chain(chars).collect()
}

/// A set of values that are known, whose members have the type `of`.
fn literal(writer: &Writer, members: &Constants, of: TypeId) -> Result<Code, Refused> {
    let to = super::form::form(&writer.find.kinds, of)?;
    let items: Result<_, _> = members.iter().map(|member| value(member, &to)).collect();
    Ok(Rc::new(Node::Set(items?)))
}

pub fn value(constant: &Constant, to: &Form) -> Result<Code, Refused> {
    use super::form::Function;
    Ok(match constant {
        Constant::Bool(value) => truth(*value),
        Constant::Int(value) => int(*value),
        Constant::Name(name) => Rc::new(Node::Name(name.clone())),
        Constant::Set(members) => {
            let to = to.set.as_ref().ok_or(super::form::MIXED)?;
            let items: Result<_, _> = members.iter().map(|member| value(member, to)).collect();
            Rc::new(Node::Set(items?))
        }
        Constant::Function(map) => {
            let to = to.function.as_ref().ok_or(super::form::MIXED)?;
            Rc::new(match &**to {
                Function::List(to) => {
                    let items: Result<_, _> = map.values().map(|item| value(item, to)).collect();
                    Node::List(items?)
                }
                Function::Tuple(to) => {
                    let items = map.values().zip(to).map(|(item, to)| value(item, to));
                    Node::Tuple(items.collect::<Result<_, _>>()?)
                }
                Function::Map(key, to) => {
                    let mut items = Vec::new();
                    for (own, item) in map.iter() {
                        items.push((value(own, key)?, value(item, to)?));
                    }
                    Node::Map(items)
                }
                Function::Records(shapes) => {
                    let is_own = |shape: &&Rc<Shape>| {
                        let own = map.keys().map(|key| match key {
                            Constant::Name(Name::String(name)) => Some(name),
                            _ => None,
                        });
                        own.eq(shape.names.iter().map(Some))
                    };
                    let shape = shapes.iter().find(is_own).ok_or(super::form::MIXED)?;
                    let items = map
                        .values()
                        .zip(&shape.forms)
                        .map(|(item, to)| value(item, to));
                    Node::Record(shape.clone(), items.collect::<Result<_, _>>()?)
                }
            })
        }
    })
}
