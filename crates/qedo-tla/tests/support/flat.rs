//! Prints the flat model as one module without instances, and a `.cfg` file without
//! replacements. TLC must find the same with it as with the files that the model comes from.

use qedo_tla::cfg::Value;
use qedo_tla::flat::*;
use qedo_tla::names::*;
use qedo_tla::ops::{Fix, OPS};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::rc::Rc;

/// How to print a definition.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Mode {
    Plain,
    /// Inside `ENABLED`, where these definitions have a free next value. A variable of the printed
    /// module stands for it.
    Free(Rc<[DefId]>),
    /// The next value of a term in there.
    Next(Rc<[DefId]>),
    /// The formula after `SPECIFICATION`, which also has to say that the added variables never
    /// change.
    Spec,
}

type Key = (DefId, Mode);

/// The arguments for the parameters of definitions that are printed in the place of their use,
/// each with those for the names in it.
#[derive(Clone, Default)]
struct Args(Rc<HashMap<LocalId, (Term, Args)>>);

/// The definitions that are printed in one place.
#[derive(Default)]
struct Place {
    own: HashSet<DefId>,
    out: String,
    done: HashSet<Key>,
}

struct Printer<'a> {
    spec: &'a Spec,
    places: Vec<Place>,
    modes: HashMap<Mode, usize>,
    /// The variables that stand for free values.
    added: Vec<DefId>,
    models: HashSet<String>,
    mode: Mode,
    args: Args,
}

/// The module `Flat` and its `.cfg` file.
pub fn print(spec: &Spec) -> (String, String) {
    // The added variables have to be known before the formula is printed.
    let (_, _, added) = print_with(spec, Vec::new());
    let (module, config, _) = print_with(spec, added);
    (module, config)
}

fn print_with(spec: &Spec, added: Vec<DefId>) -> (String, String, Vec<DefId>) {
    let mut printer = Printer {
        spec,
        places: vec![Place::default()],
        modes: HashMap::new(),
        added,
        models: HashSet::new(),
        mode: Mode::Plain,
        args: Args::default(),
    };
    let mut config = String::new();
    let mut constants = String::new();
    for (id, given) in &spec.constants {
        let name = printer.symbol(*id);
        let params = params(&vec![0; spec.symbols[id.at()].args]);
        writeln!(constants, "CONSTANT {name}{params}").unwrap();
        match &**given {
            Given::Value(value) => {
                writeln!(config, "CONSTANT {name} = {}", printer.value(value)).unwrap()
            }
            Given::Table(lines) => {
                for (args, value) in lines {
                    let args = args.iter().map(|arg| printer.value(arg));
                    let args: Vec<_> = args.collect();
                    let value = printer.value(value);
                    writeln!(config, "CONSTANT {name}({}) = {value}", args.join(", ")).unwrap();
                }
            }
        }
    }
    let variables = spec.variables.iter().map(|id| printer.symbol(*id));
    let mut variables: Vec<_> = variables.collect();
    let known = printer.added.clone();
    variables.extend(known.iter().map(|id| free(*id)));
    for def in &spec.assumes {
        let text = printer.used(*def, &[]);
        writeln!(printer.places[0].out, "ASSUME {text}").unwrap();
    }
    let mut rule = |word: &str, rule: &Rule, mode: Mode, more: String| {
        printer.mode = mode;
        let text = printer.used(rule.def, &[]);
        let name = format!("R_{}_{word}", rule.span.start);
        writeln!(printer.places[0].out, "{name} == {text}{more}").unwrap();
        writeln!(config, "{word} {name}").unwrap();
    };
    let starts: String = known
        .iter()
        .map(|id| format!(" /\\ {} = 0", free(*id)))
        .collect();
    let same: String = known
        .iter()
        .map(|id| format!(" /\\ {0}' = {0}", free(*id)))
        .collect();
    match &spec.behavior {
        Behavior::None => {}
        Behavior::Specification(spec) => {
            // A second copy only where it differs.
            let mode = if known.is_empty() {
                Mode::Plain
            } else {
                Mode::Spec
            };
            rule("SPECIFICATION", spec, mode, starts)
        }
        Behavior::InitNext(init, next) => {
            rule("INIT", init, Mode::Plain, starts);
            rule("NEXT", next, Mode::Plain, same);
        }
    }
    for (word, rules) in [
        ("INVARIANT", &spec.invariants),
        ("PROPERTY", &spec.properties),
        ("CONSTRAINT", &spec.constraints),
        ("ACTION_CONSTRAINT", &spec.action_constraints),
        ("POSTCONDITION", &spec.postconditions),
    ] {
        for one in rules {
            rule(word, one, Mode::Plain, String::new());
        }
    }
    for (word, one) in [
        ("VIEW", &spec.view),
        ("SYMMETRY", &spec.symmetry),
        ("ALIAS", &spec.alias),
    ] {
        if let Some(one) = one {
            rule(word, one, Mode::Plain, String::new());
        }
    }
    if !spec.check_deadlock {
        config += "CHECK_DEADLOCK FALSE\n";
    }
    let mut module = "---- MODULE Flat ----\n".to_string();
    module += "EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC\n";
    module += &constants;
    let mut models: Vec<_> = printer.models.iter().collect();
    models.sort();
    for name in models {
        writeln!(module, "CONSTANT {name}").unwrap();
        writeln!(config, "CONSTANT {name} = {name}").unwrap();
    }
    if !variables.is_empty() {
        writeln!(module, "VARIABLES {}", variables.join(", ")).unwrap();
    }
    module += &printer.places[0].out;
    module += "====\n";
    (module, config, printer.added)
}

/// The variable that stands for the free value of a definition.
fn free(id: DefId) -> String {
    format!("free_{}", id.0)
}

/// `(_, _(_))`
fn params(takes: &[usize]) -> String {
    let one = |takes: &usize| match takes {
        0 => "_".to_string(),
        takes => format!("_({})", vec!["_"; *takes].join(", ")),
    };
    match takes {
        [] => String::new(),
        _ => format!("({})", takes.iter().map(one).collect::<Vec<_>>().join(", ")),
    }
}

fn string(text: &str) -> String {
    let text = text.replace('\\', "\\\\").replace('"', "\\\"");
    let text = text.replace('\n', "\\n").replace('\t', "\\t");
    format!("\"{}\"", text.replace('\r', "\\r").replace('\u{c}', "\\f"))
}

/// Letters and digits only.
fn plain(name: &str) -> String {
    name.chars().filter(|c| c.is_ascii_alphanumeric()).collect()
}

impl Printer<'_> {
    fn symbol(&self, id: SymbolId) -> String {
        format!("{}_{}", plain(&self.spec.symbols[id.at()].name), id.0)
    }

    fn local(&self, id: LocalId) -> String {
        let name = &self.spec.locals[id.at()].name;
        match &**name {
            "@" => name.to_string(),
            _ => format!("l{}_{}", plain(name), id.0),
        }
    }

    fn names(&self, names: &[LocalId]) -> String {
        let names: Vec<_> = names.iter().map(|id| self.local(*id)).collect();
        names.join(", ")
    }

    fn value(&self, value: &Value) -> String {
        match value {
            Value::Bool(value) => value.to_string().to_uppercase(),
            Value::Int(value) => value.to_string(),
            Value::String(text) => string(text),
            Value::Model(name) => name.clone(),
            Value::Set(items) => {
                let items: Vec<_> = items.iter().map(|item| self.value(item)).collect();
                format!("{{{}}}", items.join(", "))
            }
        }
    }

    fn find_models(&mut self, value: &Value) {
        match value {
            Value::Model(name) => drop(self.models.insert(name.clone())),
            Value::Set(items) => items.iter().for_each(|item| self.find_models(item)),
            _ => {}
        }
    }

    // --- definitions ---

    /// The use of a definition with arguments, which are printed already.
    fn used(&mut self, id: DefId, args: &[String]) -> String {
        let spec = self.spec;
        let def = &spec.defs[id.at()];
        if let Mode::Next(defs) = &self.mode {
            if defs.contains(&id) {
                if !self.added.contains(&id) {
                    self.added.push(id);
                }
                return format!("{}'", free(id));
            }
        }
        let call = |name: &str| match args {
            [] => name.to_string(),
            _ => format!("{name}({})", args.join(", ")),
        };
        match &def.body {
            FlatBody::Standard(_) => {
                let op = OPS.iter().find(|op| op.name == def.name);
                match (op.map(|op| op.fix), args) {
                    (Some(Fix::Prefix), [a]) => format!("(-({a}))"),
                    (Some(Fix::Infix), [a, b]) => format!("(({a}) {} ({b}))", def.name),
                    (Some(Fix::Postfix), [a]) => format!("(({a}){})", def.name),
                    _ => call(&def.name),
                }
            }
            FlatBody::Given(given) => match &**given {
                Given::Value(value) => {
                    self.find_models(value);
                    self.value(value)
                }
                Given::Table(lines) => {
                    let mut arms = Vec::new();
                    for (keys, value) in lines {
                        keys.iter()
                            .chain([value])
                            .for_each(|value| self.find_models(value));
                        let keys: Vec<_> = keys.iter().map(|key| self.value(key)).collect();
                        let (args, keys) = (args.join(", "), keys.join(", "));
                        arms.push(format!("<<{args}>> = <<{keys}>> -> {}", self.value(value)));
                    }
                    format!("(CASE {})", arms.join(" [] "))
                }
            },
            FlatBody::Term(body) => {
                let key = (id, self.mode.clone());
                let place = self
                    .places
                    .iter()
                    .rposition(|place| place.own.contains(&id));
                let place = place.unwrap_or(0);
                let name = self.name(&key);
                if self.places[place].done.insert(key) {
                    self.define(place, &name, def, body);
                }
                call(&name)
            }
        }
    }

    fn name(&mut self, (id, mode): &Key) -> String {
        let count = self.modes.len();
        let mode = *self.modes.entry(mode.clone()).or_insert(count);
        format!("D{}_{}_{mode}", id.0, plain(&self.spec.defs[id.at()].name))
    }

    /// `ENABLED` with free values also changes what its parameters stand for. So a definition
    /// where this matters is printed in the place of its use, with its arguments. This leaves out
    /// parameters that take arguments, and recursive definitions.
    fn is_inline(&self, def: &Flat) -> bool {
        let is_value = |id: &LocalId| self.spec.locals[id.at()].args == 0;
        if def.params.is_empty() || def.recursive || !def.params.iter().all(is_value) {
            return false;
        }
        match (&self.mode, &def.body) {
            (Mode::Free(_), FlatBody::Term(body)) => self.has(body, &|kind| match kind {
                TermKind::Op(op, _) => ["'", "UNCHANGED"].contains(&op.name),
                TermKind::Action { .. } => true,
                _ => false,
            }),
            (Mode::Plain | Mode::Spec, FlatBody::Term(body)) => {
                self.has(body, &|kind| matches!(kind, TermKind::Free { .. }))
            }
            _ => false,
        }
    }

    /// Whether `is_it` for a part of `term`, or of a definition that it gives arguments to.
    fn has(&self, term: &Term, is_it: &dyn Fn(&TermKind) -> bool) -> bool {
        let in_def = |id: &DefId| {
            let def = &self.spec.defs[id.at()];
            match &def.body {
                FlatBody::Term(body) if !def.recursive => self.has(body, is_it),
                _ => false,
            }
        };
        let in_defs = match &*term.kind {
            TermKind::Use { def, args, .. } => !args.is_empty() && in_def(def),
            TermKind::Let { defs, .. } => defs.iter().any(in_def),
            _ => false,
        };
        in_defs || is_it(&term.kind) || term.kind.inside().iter().any(|term| self.has(term, is_it))
    }

    /// `def` with its arguments in the place of its parameters.
    fn inline(&mut self, def: &Flat, args: &[Term]) -> String {
        let FlatBody::Term(body) = &def.body else {
            panic!("only a term can be printed in place");
        };
        let mut all = (*self.args.0).clone();
        for (name, arg) in def.params.iter().zip(args) {
            all.insert(*name, (arg.clone(), self.args.clone()));
        }
        let before = std::mem::replace(&mut self.args, Args(Rc::new(all)));
        let text = self.term(body);
        self.args = before;
        format!("({text})")
    }

    fn define(&mut self, place: usize, name: &str, def: &Flat, body: &Term) {
        let takes = |id: &LocalId| self.spec.locals[id.at()].args;
        let takes: Vec<_> = def.params.iter().map(takes).collect();
        if def.recursive {
            let line = format!("RECURSIVE {name}{}\n", params(&takes));
            self.places[place].out += &line;
        }
        // Outside of a `LET` nothing can see what is in it.
        let inner = self.places.split_off(place + 1);
        let args = self.args.clone();
        if place == 0 {
            self.args = Args::default();
        }
        let body = self.term(body);
        self.args = args;
        let with_args =
            |(id, takes): (&LocalId, &usize)| self.local(*id) + &params(&vec![0; *takes]);
        let names: Vec<_> = def.params.iter().zip(&takes).map(with_args).collect();
        let names = match &names[..] {
            [] => String::new(),
            _ => format!("({})", names.join(", ")),
        };
        self.places[place].out += &format!("{name}{names} == {body}\n");
        self.places.extend(inner);
    }

    // --- terms ---

    fn with(&mut self, mode: Mode, term: &Term) -> String {
        let before = std::mem::replace(&mut self.mode, mode);
        let text = self.term(term);
        self.mode = before;
        text
    }

    fn terms(&mut self, terms: &[Term]) -> Vec<String> {
        terms.iter().map(|term| self.term(term)).collect()
    }

    fn list(&mut self, terms: &[Term]) -> String {
        self.terms(terms).join(", ")
    }

    fn bound(&mut self, names: &Names, set: &Term) -> String {
        let set = self.term(set);
        match names {
            Names::Each(names) => format!("{} \\in {set}", self.names(names)),
            Names::Tuple(names) => format!("<<{}>> \\in {set}", self.names(names)),
        }
    }

    fn bounds(&mut self, bounds: &[Bound]) -> String {
        let bounds: Vec<_> = bounds
            .iter()
            .map(|b| self.bound(&b.names, &b.set))
            .collect();
        bounds.join(", ")
    }

    fn fields(&mut self, fields: &[(Rc<str>, Term)], sign: &str) -> String {
        let field = |(name, value): &(Rc<str>, Term)| format!("{name} {sign} {}", self.term(value));
        let fields: Vec<_> = fields.iter().map(field).collect();
        format!("[{}]", fields.join(", "))
    }

    fn op(&mut self, name: &str, fix: Fix, operands: &[Term]) -> String {
        let mode = self.mode.clone();
        match (name, fix, operands) {
            (_, _, []) => name.to_string(),
            ("'", _, [term]) => match mode {
                Mode::Free(defs) => self.with(Mode::Next(defs), term),
                _ => format!("({})'", self.term(term)),
            },
            ("UNCHANGED", _, [term]) => match mode {
                Mode::Free(defs) => self.unchanged(term, defs),
                _ => format!("(UNCHANGED ({}))", self.term(term)),
            },
            (_, Fix::Prefix, [a]) => format!("({name} ({}))", self.term(a)),
            (_, Fix::Infix, [a, b]) => format!("(({}) {name} ({}))", self.term(a), self.term(b)),
            (_, Fix::Postfix, [a]) => format!("(({}){name})", self.term(a)),
            _ => panic!("{name} with {} operands", operands.len()),
        }
    }

    /// TLC finds the next value of each variable only if each has its own `=`.
    fn unchanged(&mut self, term: &Term, defs: Rc<[DefId]>) -> String {
        match &*term.kind {
            TermKind::Tuple(items) if !items.is_empty() => {
                let one = |item| self.unchanged(item, defs.clone());
                let items: Vec<_> = items.iter().map(one).collect();
                return format!("({})", items.join(" /\\ "));
            }
            TermKind::Use { def, args, .. } if args.is_empty() && !defs.contains(def) => {
                let spec = self.spec;
                if let FlatBody::Term(body) = &spec.defs[def.at()].body {
                    return self.unchanged(body, defs);
                }
            }
            _ => {}
        }
        let next = self.with(Mode::Next(defs), term);
        format!("({next} = {})", self.term(term))
    }

    /// `[action]_sub`, or `<<action>>_sub`
    fn action(&mut self, changes: bool, action: &Term, sub: &Term) -> String {
        let (mut text, mut now) = (self.term(action), self.term(sub));
        if let Mode::Free(defs) = self.mode.clone() {
            if !changes {
                return format!("(({text}) \\/ {})", self.unchanged(sub, defs));
            }
            let next = self.with(Mode::Next(defs), sub);
            return format!("(({text}) /\\ ({next}) # ({now}))");
        }
        if self.mode == Mode::Spec && !changes {
            for id in &self.added {
                let name = free(*id);
                text = format!("({text}) /\\ {name}' = {name}");
                now = format!("<<{now}, {name}>>");
            }
        }
        match changes {
            true => format!("<<{text}>>_({now})"),
            false => format!("[{text}]_({now})"),
        }
    }

    fn open_let(&mut self, defs: &[DefId], body: &Term) -> String {
        self.places.push(Place {
            own: defs.iter().copied().collect(),
            ..Place::default()
        });
        let body = self.term(body);
        let place = self.places.pop().unwrap();
        if place.out.is_empty() {
            return body;
        }
        format!("(LET {} IN {body})", place.out.replace('\n', " "))
    }

    /// Weak or strong fairness where `ENABLED` has free values, as TLA+ defines it.
    fn fair(&mut self, strong: bool, sub: &Term, action: &Term, defs: &Rc<[DefId]>) -> String {
        let before = std::mem::replace(&mut self.mode, Mode::Free(defs.clone()));
        let can = self.action(true, action, sub);
        self.mode = Mode::Plain;
        let does = self.action(true, action, sub);
        self.mode = before;
        let often = if strong { "[]<>" } else { "<>[]" };
        format!("(({often}(ENABLED ({can}))) => ([]<>({does})))")
    }

    fn term(&mut self, term: &Term) -> String {
        match &*term.kind {
            TermKind::Number(text) => text.to_string(),
            TermKind::String(text) => string(text),
            TermKind::Word(word) => word.to_string(),
            TermKind::Symbol(id, args) => {
                let name = self.symbol(*id);
                let next =
                    matches!(self.mode, Mode::Next(_)) && self.spec.symbols[id.at()].variable;
                match &args[..] {
                    [] if next => name + "'",
                    [] => name,
                    _ => format!("{name}({})", self.list(args)),
                }
            }
            TermKind::Local(id, args) => match &args[..] {
                [] => match self.args.0.get(id).cloned() {
                    None => self.local(*id),
                    Some((term, args)) => {
                        let before = std::mem::replace(&mut self.args, args);
                        let text = self.term(&term);
                        self.args = before;
                        text
                    }
                },
                _ => format!("{}({})", self.local(*id), self.list(args)),
            },
            TermKind::Use { path, def, args } => {
                assert!(path.is_empty(), "the flat model has no instances");
                let spec = self.spec;
                let flat = &spec.defs[def.at()];
                let is_free = matches!(&self.mode, Mode::Next(defs) if defs.contains(def));
                if args.len() == flat.params.len() && !is_free && self.is_inline(flat) {
                    return self.inline(flat, args);
                }
                let args = self.terms(args);
                self.used(*def, &args)
            }
            TermKind::Op(op, operands) => self.op(op.name, op.fix, operands),
            TermKind::Lambda(params, body) => {
                format!("LAMBDA {} : {}", self.names(params), self.term(body))
            }
            TermKind::Product(sets) => {
                let sets: Vec<_> = self.terms(sets).iter().map(|s| format!("({s})")).collect();
                format!("({})", sets.join(" \\X "))
            }
            TermKind::List { and, items } => {
                let items: Vec<_> = self.terms(items).iter().map(|s| format!("({s})")).collect();
                format!("({})", items.join(if *and { " /\\ " } else { " \\/ " }))
            }
            TermKind::If([test, then, other]) => format!(
                "(IF {} THEN {} ELSE {})",
                self.term(test),
                self.term(then),
                self.term(other)
            ),
            TermKind::Case { arms, other } => {
                let arm = |(test, value): &(Term, Term)| {
                    format!("({}) -> ({})", self.term(test), self.term(value))
                };
                let mut arms: Vec<_> = arms.iter().map(arm).collect();
                if let Some(other) = other {
                    arms.push(format!("OTHER -> ({})", self.term(other)));
                }
                format!("(CASE {})", arms.join(" [] "))
            }
            TermKind::Let { defs, body, .. } => self.open_let(defs, body),
            TermKind::Quantified { all, bounds, body } => {
                let sign = if *all { "\\A" } else { "\\E" };
                format!("({sign} {} : {})", self.bounds(bounds), self.term(body))
            }
            TermKind::Unbounded {
                all,
                temporal,
                names,
                body,
            } => {
                let sign = match (all, temporal) {
                    (true, false) => "\\A",
                    (false, false) => "\\E",
                    (true, true) => "\\AA",
                    (false, true) => "\\EE",
                };
                format!("({sign} {} : {})", self.names(names), self.term(body))
            }
            TermKind::Choose { names, set, body } => {
                let bound = match (set, names) {
                    (Some(set), _) => self.bound(names, set),
                    (None, Names::Each(names)) => self.names(names),
                    (None, Names::Tuple(names)) => format!("<<{}>>", self.names(names)),
                };
                format!("(CHOOSE {bound} : {})", self.term(body))
            }
            TermKind::Set(items) => format!("{{{}}}", self.list(items)),
            TermKind::Filter { names, set, test } => {
                format!("{{{} : {}}}", self.bound(names, set), self.term(test))
            }
            TermKind::Each { value, bounds } => {
                format!("{{{} : {}}}", self.term(value), self.bounds(bounds))
            }
            TermKind::Tuple(items) => format!("<<{}>>", self.list(items)),
            TermKind::Function {
                itself,
                bounds,
                value,
            } => {
                let (bounds, value) = (self.bounds(bounds), self.term(value));
                match itself {
                    Some(id) => {
                        let name = self.local(*id);
                        format!("(LET {name}[{bounds}] == {value} IN {name})")
                    }
                    None => format!("[{bounds} |-> {value}]"),
                }
            }
            TermKind::Functions(from, to) => format!("[{} -> {}]", self.term(from), self.term(to)),
            TermKind::Record(fields) => self.fields(fields, "|->"),
            TermKind::Records(fields) => self.fields(fields, ":"),
            TermKind::Except { base, changes } => {
                let base = self.term(base);
                let mut all = Vec::new();
                for change in changes {
                    let mut text = "!".to_string();
                    for step in &change.path {
                        match step {
                            Step::Index(args) => text += &format!("[{}]", self.list(args)),
                            Step::Field(name) => text += &format!(".{name}"),
                        }
                    }
                    all.push(format!("{text} = {}", self.term(&change.value)));
                }
                format!("[{base} EXCEPT {}]", all.join(", "))
            }
            TermKind::Index(base, args) => format!("({})[{}]", self.term(base), self.list(args)),
            TermKind::Field(base, name) => format!("({}).{name}", self.term(base)),
            TermKind::Action {
                changes,
                action,
                sub,
            } => self.action(*changes, action, sub),
            TermKind::Fair {
                strong,
                sub,
                action,
            } => {
                let word = if *strong { "SF" } else { "WF" };
                format!("{word}_({})({})", self.term(sub), self.term(action))
            }
            TermKind::Free { defs, body } => match &*body.kind {
                TermKind::Fair {
                    strong,
                    sub,
                    action,
                } => self.fair(*strong, sub, action, defs),
                TermKind::Op(_, operands) => {
                    let text = self.with(Mode::Free(defs.clone()), &operands[0]);
                    format!("(ENABLED ({text}))")
                }
                _ => panic!("only `ENABLED` and fairness have free values"),
            },
        }
    }
}
