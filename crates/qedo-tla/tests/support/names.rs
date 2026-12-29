//! Prints what every name means, in the form that `tests/sany/Names.java` prints for SANY.

use qedo_core::span::LineIndex;
use qedo_tla::names::*;
use std::collections::BTreeSet;

pub fn print(modules: &Modules) -> String {
    let index = |file: &File| LineIndex::new(&file.text);
    let mut names = Printer {
        modules,
        lines: modules.files.iter().map(index).collect(),
        file: FileId(0),
        out: BTreeSet::new(),
    };
    names.all();
    names.out.into_iter().collect()
}

/// The standard module for a module that Qedo has in another form.
fn own(module: &str) -> Option<&str> {
    match module {
        "Bags" => Some(module),
        _ => module.strip_prefix("Qedo_"),
    }
}

struct Printer<'a> {
    modules: &'a Modules,
    lines: Vec<LineIndex>,
    file: FileId,
    out: BTreeSet<String>,
}

impl Printer<'_> {
    fn all(&mut self) {
        for def in &self.modules.defs {
            // `Inv!2` is a part of a definition that is here anyway.
            if let (Some(place), Body::Term(_, term), false) =
                (def.place, &def.body, def.name.contains('!'))
            {
                self.file = place.file;
                self.term(term);
            }
        }
        for instance in &self.modules.instances {
            self.file = instance.place.file;
            let line = self.line_col(instance.place.span.start).0;
            for (symbol, value) in &instance.with {
                let to = match &*value.kind {
                    TermKind::Symbol(id, _) => self.symbol(*id),
                    TermKind::Local(id, _) => self.local(*id),
                    TermKind::Use { path, def, .. } => self.def(path, *def),
                    // An operator of an instance with parameters.
                    TermKind::Lambda(params, body) if self.is_unnamed(params) => {
                        match &*body.kind {
                            TermKind::Use { path, def, .. } => self.def(path, *def),
                            _ => "null".to_string(),
                        }
                    }
                    _ => "null".to_string(),
                };
                let name = &self.modules.symbols[symbol.at()].name;
                self.write(&format!("{line} with {name} <- {to}"));
                // Without `WITH` it has no place of its own.
                let module = &self.modules.modules[instance.module.at()].name;
                let text = &self.modules.files[self.file.at()].text;
                if text[value.span.range()] != **module {
                    self.term(value);
                }
            }
        }
    }

    fn is_unnamed(&self, params: &[LocalId]) -> bool {
        let unnamed = |id: &LocalId| self.modules.locals[id.at()].name.is_empty();
        params.iter().any(unnamed)
    }

    fn line_col(&self, at: u32) -> (usize, usize) {
        let text = &self.modules.files[self.file.at()].text;
        self.lines[self.file.at()].line_col(text, at)
    }

    fn write(&mut self, text: &str) {
        let module = &self.modules.files[self.file.at()].name;
        // `Names.java` leaves out the modules with theorems.
        if !module.ends_with("Theorems") && own(module).is_none() {
            self.out.insert(format!("{module} {text}\n"));
        }
    }

    fn place(&self, name: &str, place: Place) -> String {
        let file = &self.modules.files[place.file.at()];
        if let Some(standard) = own(&file.name) {
            return format!("{name} -> {standard}");
        }
        let (line, _) = self.lines[place.file.at()].line_col(&file.text, place.span.start);
        format!("{name} -> {} {line}", file.name)
    }

    fn symbol(&self, id: SymbolId) -> String {
        let symbol = &self.modules.symbols[id.at()];
        self.place(&symbol.name, symbol.place)
    }

    fn local(&self, id: LocalId) -> String {
        let local = &self.modules.locals[id.at()];
        self.place(&local.name, local.place)
    }

    fn def(&self, path: &[(InstanceId, Vec<Term>)], id: DefId) -> String {
        let def = &self.modules.defs[id.at()];
        let copy = if path.is_empty() { "" } else { " copy" };
        // With the instances that have a name: `I!J!F`.
        let instances = path
            .iter()
            .map(|(id, _)| &self.modules.instances[id.at()].name);
        let mut name: String = instances.flatten().map(|name| format!("{name}!")).collect();
        name += &def.name;
        let to = match def.place {
            Some(place) => self.place(&name, place),
            None => {
                let module = &self.modules.modules[def.module.at()].name;
                format!("{name} -> {module}")
            }
        };
        to + copy
    }

    fn used(&mut self, term: &Term, to: &str) {
        let (line, column) = self.line_col(term.span.start);
        self.write(&format!("{line}:{column} {to}"));
    }

    fn terms(&mut self, terms: &[Term]) {
        for term in terms {
            self.term(term);
        }
    }

    fn bounds(&mut self, bounds: &[Bound]) {
        for bound in bounds {
            self.term(&bound.set);
        }
    }

    fn term(&mut self, term: &Term) {
        match &*term.kind {
            TermKind::Number(_) | TermKind::String(_) | TermKind::Word(_) => {}
            TermKind::Symbol(id, args) => {
                self.used(term, &self.symbol(*id));
                self.terms(args);
            }
            TermKind::Local(id, args) => {
                let local = &self.modules.locals[id.at()];
                if &*local.name == "@" {
                    let (line, column) = self.line_col(local.place.span.start);
                    // SANY has no place for a value that is only `@`.
                    if local.place.span != term.span {
                        self.write(&format!("@ of {line}:{column}"));
                    }
                } else if !local.name.is_empty() {
                    self.used(term, &self.local(*id));
                }
                self.terms(args);
            }
            TermKind::Use { path, def, args } => {
                // SANY puts a part of a definition in the place of `Inv!2`.
                if !self.modules.defs[def.at()].name.contains('!') {
                    self.used(term, &self.def(path, *def));
                }
                for (_, args) in path {
                    self.terms(args);
                }
                self.terms(args);
            }
            TermKind::Op(_, items)
            | TermKind::Product(items)
            | TermKind::List { items, .. }
            | TermKind::Set(items)
            | TermKind::Tuple(items) => self.terms(items),
            TermKind::If(parts) => self.terms(&parts[..]),
            TermKind::Case { arms, other } => {
                for (test, value) in arms {
                    self.term(test);
                    self.term(value);
                }
                if let Some(other) = other {
                    self.term(other);
                }
            }
            TermKind::Lambda(_, body)
            | TermKind::Let { body, .. }
            | TermKind::Free { body, .. }
            | TermKind::Unbounded { body, .. } => self.term(body),
            TermKind::Quantified { bounds, body, .. }
            | TermKind::Each {
                value: body,
                bounds,
            }
            | TermKind::Function {
                value: body,
                bounds,
                ..
            } => {
                self.bounds(bounds);
                self.term(body);
            }
            TermKind::Choose { set, body, .. } => {
                if let Some(set) = set {
                    self.term(set);
                }
                self.term(body);
            }
            TermKind::Filter {
                set: a, test: b, ..
            }
            | TermKind::Functions(a, b)
            | TermKind::Action {
                action: a, sub: b, ..
            }
            | TermKind::Fair {
                action: a, sub: b, ..
            } => {
                self.term(a);
                self.term(b);
            }
            TermKind::Record(fields) | TermKind::Records(fields) => {
                for (_, value) in fields {
                    self.term(value);
                }
            }
            TermKind::Except { base, changes } => {
                self.term(base);
                for change in changes {
                    for step in &change.path {
                        if let Step::Index(args) = step {
                            self.terms(args);
                        }
                    }
                    self.term(&change.value);
                }
            }
            TermKind::Index(base, args) => {
                self.term(base);
                self.terms(args);
            }
            TermKind::Field(base, _) => self.term(base),
        }
    }
}
