//! Reads the modules and the units inside them.

use super::*;
use crate::ast::{self, Decl, Name, Unit, UnitKind};
use std::collections::hash_map::Entry as Slot;
use std::collections::HashSet;
use std::mem;

pub(super) type Result<T> = std::result::Result<T, Diagnostic>;

/// Modules that extend each other in a row, so that nobody runs out of stack.
const MAX_MODULES: usize = 200;

/// Reads the module `root` and all that it uses. `files` gives the text of a module by its name.
pub fn resolve(
    root: &str,
    files: &dyn Fn(&str) -> Option<String>,
) -> std::result::Result<(ModuleId, Modules), Problem> {
    let mut resolver = Resolver {
        files,
        out: Modules::default(),
        loaded: HashMap::new(),
        parts: HashMap::new(),
        used: HashSet::new(),
        failed: None,
        scope: Scope::default(),
    };
    match resolver.load(root) {
        Ok(Some(root)) => Ok((root, resolver.out)),
        Ok(None) => Err(Problem {
            file: root.to_string(),
            text: "".into(),
            diagnostic: Diagnostic::error(Span::at(0), format!("there is no file `{root}.tla`")),
        }),
        Err(diagnostic) => {
            let file = resolver.failed.unwrap_or(resolver.scope.file);
            Err(resolver.problem(file, diagnostic))
        }
    }
}

pub(super) struct Resolver<'a> {
    files: &'a dyn Fn(&str) -> Option<String>,
    pub out: Modules,
    /// The modules read so far, `None` while one is being read.
    loaded: HashMap<String, Option<ModuleId>>,
    /// Parts of definitions, such as `Inv!2`, by the definition and what follows it.
    pub parts: HashMap<(DefId, Vec<u32>), DefId>,
    /// The names that something uses.
    pub used: HashSet<LocalId>,
    /// The file of the first mistake.
    failed: Option<FileId>,
    pub scope: Scope,
}

/// What is visible at one place.
pub(super) struct Scope {
    pub file: FileId,
    pub module: ModuleId,
    pub names: HashMap<String, Entry>,
    /// The modules inside this one that stand before this place, those inside the ones that it
    /// extends, and those around it.
    modules: HashMap<String, ModuleId>,
    /// The names that came from the module around this one. They are not part of this module.
    outside: HashSet<String>,
    /// The names that end with the innermost expressions, in the order they came.
    inner: Vec<String>,
    /// What `RECURSIVE` declared here and nothing defined yet.
    missing: HashMap<String, (DefId, Span)>,
    /// What this module defines later. Only for messages.
    later: HashSet<String>,
    /// What `@` is, innermost last. `None` where it has no meaning.
    pub old: Vec<Option<LocalId>>,
}

impl Default for Scope {
    fn default() -> Scope {
        Scope {
            file: FileId(0),
            module: ModuleId(0),
            names: HashMap::new(),
            modules: HashMap::new(),
            outside: HashSet::new(),
            inner: Vec::new(),
            missing: HashMap::new(),
            later: HashSet::new(),
            old: Vec::new(),
        }
    }
}

/// Adds to one of the lists of [`Modules`].
macro_rules! add {
    ($self:ident.$list:ident, $id:ident, $item:expr) => {{
        let item = $item;
        let id = $id($self.out.$list.len() as u32);
        $self.out.$list.push(item);
        id
    }};
}
pub(super) use add;

pub(super) fn error<T>(span: Span, message: impl Into<String>) -> Result<T> {
    Err(Diagnostic::error(span, message))
}

impl Resolver<'_> {
    fn problem(&self, file: FileId, diagnostic: Diagnostic) -> Problem {
        // A module that has no text yet is the root, which has no file.
        let file = &self.out.files[file.at()];
        Problem {
            file: file.name.clone(),
            text: file.text.clone(),
            diagnostic,
        }
    }

    // --- modules ---

    /// The module in the file `name.tla`, or the standard one. `None` if there is none.
    fn load(&mut self, name: &str) -> Result<Option<ModuleId>> {
        if let Some(Some(known)) = self.loaded.get(name) {
            return Ok(Some(*known));
        }
        if let Some(standard) = standard::find(name) {
            return self.load_standard(standard).map(Some);
        }
        let Some(text) = (self.files)(name) else {
            return Ok(None);
        };
        self.loaded.insert(name.to_string(), None);
        let text: Rc<str> = text.into();
        let file = File {
            name: name.to_string(),
            text: text.clone(),
        };
        let file = add!(self.files, FileId, file);
        let scope = Scope {
            file,
            ..Scope::default()
        };
        let around = mem::replace(&mut self.scope, scope);
        let module = crate::parse(&text).and_then(|module| {
            if module.name.text == name {
                self.module(&module, None)
            } else {
                let found = &module.name.text;
                let message = format!(
                    "the file `{name}.tla` has to hold the module `{name}`, but this is `{found}`"
                );
                error(module.name.span, message)
            }
        });
        // The first mistake decides which file the message is about.
        let module = module.inspect_err(|_| {
            self.failed.get_or_insert(file);
        })?;
        self.scope = around;
        self.loaded.insert(name.to_string(), Some(module));
        Ok(Some(module))
    }

    fn load_standard(&mut self, standard: &'static standard::Standard) -> Result<ModuleId> {
        if (self.files)(standard.name).is_some() {
            let message = format!(
                "`{0}` is a standard module, so the file `{0}.tla` is not read",
                standard.name
            );
            self.out.notes.push(Problem {
                file: standard.name.to_string(),
                text: "".into(),
                diagnostic: Diagnostic::warning(Span::at(0), message),
            });
        }
        let mut names = HashMap::new();
        for extended in standard.extends {
            if let Some(module) = self.load(extended)? {
                names.extend(self.out.modules[module.at()].names.clone());
            }
        }
        let module = Module {
            name: standard.name.to_string(),
            file: None,
            names,
            inner: HashMap::new(),
            around: None,
            symbols: Vec::new(),
            same: HashMap::new(),
            assumes: Vec::new(),
        };
        let module = add!(self.modules, ModuleId, module);
        for (name, args) in standard.operators {
            let def = Def {
                name: name.to_string(),
                body: Body::Standard(args),
                module,
                recursive: false,
                place: None,
            };
            let def = add!(self.defs, DefId, def);
            let entry = Entry {
                meaning: Meaning::Def(Vec::new(), def),
                local: false,
            };
            let names = &mut self.out.modules[module.at()].names;
            names.insert(name.to_string(), entry);
        }
        self.loaded.insert(standard.name.to_string(), Some(module));
        Ok(module)
    }

    /// The module `name` that `EXTENDS` or `INSTANCE` names.
    fn used_module(&mut self, name: &Name) -> Result<ModuleId> {
        if let Some(inside) = self.scope.modules.get(&name.text) {
            return Ok(*inside);
        }
        let open = self.loaded.values().filter(|module| module.is_none());
        if open.count() == MAX_MODULES {
            return error(name.span, "too many modules use each other in a row");
        }
        if let Some(None) = self.loaded.get(&name.text) {
            let message = format!("the module `{}` uses itself through this", name.text);
            return error(name.span, message);
        }
        match self.load(&name.text)? {
            Some(module) => Ok(module),
            None => {
                let message = format!("there is no module `{}`", name.text);
                let help = format!("put the file `{}.tla` next to this one", name.text);
                Err(Diagnostic::error(name.span, message).with_help(help))
            }
        }
    }

    /// Reads `module`, which may stand inside another one, with the scope as it is around it.
    fn module(&mut self, module: &ast::Module, around: Option<ModuleId>) -> Result<ModuleId> {
        let new = Module {
            name: module.name.text.clone(),
            file: Some(self.scope.file),
            names: HashMap::new(),
            inner: HashMap::new(),
            around,
            symbols: Vec::new(),
            same: HashMap::new(),
            assumes: Vec::new(),
        };
        let id = add!(self.modules, ModuleId, new);
        self.scope.module = id;
        self.scope.outside = self.scope.names.keys().cloned().collect();
        let known: HashSet<String> = self.scope.modules.keys().cloned().collect();
        self.scope.later = module.units.iter().flat_map(defined).cloned().collect();
        for name in &module.extends {
            self.extend(name)?;
        }
        for unit in &module.units {
            self.unit(unit)?;
        }
        self.all_defined()?;
        let mut names = mem::take(&mut self.scope.names);
        names.retain(|name, _| !self.scope.outside.contains(name));
        let mut inner = mem::take(&mut self.scope.modules);
        inner.retain(|name, _| !known.contains(name));
        let module = &mut self.out.modules[id.at()];
        module.names = names;
        module.inner = inner;
        Ok(id)
    }

    /// `EXTENDS name`
    fn extend(&mut self, name: &Name) -> Result<()> {
        let id = self.used_module(name)?;
        let module = &self.out.modules[id.at()];
        for (name, inner) in &module.inner {
            // Where two have the same name, the first one counts, as for SANY.
            self.scope.modules.entry(name.clone()).or_insert(*inner);
        }
        let mut same = module.same.clone();
        let (symbols, assumes) = (module.symbols.clone(), module.assumes.clone());
        let names: Vec<(String, Entry)> = sorted(&module.names);
        for (text, entry) in names {
            if entry.local {
                continue;
            }
            // What this module extends hides the names around it.
            let outside = self.scope.outside.remove(&text);
            match self.scope.names.get(&text).filter(|_| !outside) {
                None => {
                    self.scope.names.insert(text, entry);
                }
                Some(old) if old.meaning == entry.meaning => {}
                Some(old) => match (&old.meaning, &entry.meaning) {
                    // SANY warns here. The first definition counts for this module.
                    (
                        Meaning::Def(..) | Meaning::Instance(..),
                        Meaning::Def(..) | Meaning::Instance(..),
                    ) => {}
                    (Meaning::Symbol(first), Meaning::Symbol(second))
                        if self.is_same_symbol(*first, *second) =>
                    {
                        same.insert(*second, *first);
                    }
                    _ => return self.other_meaning(&text, name),
                },
            }
        }
        let here = &mut self.out.modules[self.scope.module.at()];
        for symbol in symbols {
            if !same.contains_key(&symbol) && !here.symbols.contains(&symbol) {
                here.symbols.push(symbol);
            }
        }
        for assume in assumes {
            if !here.assumes.contains(&assume) {
                here.assumes.push(assume);
            }
        }
        here.same.extend(same);
        Ok(())
    }

    /// The error where the module `name` brings a second meaning of `text`.
    fn other_meaning<T>(&self, text: &str, name: &Name) -> Result<T> {
        let message = format!("`{text}` has another meaning in `{}`", name.text);
        let help = "this module knows that name already, from its own text or another module";
        Err(Diagnostic::error(name.span, message).with_help(help))
    }

    fn is_same_symbol(&self, a: SymbolId, b: SymbolId) -> bool {
        let [a, b] = [a, b].map(|id| &self.out.symbols[id.at()]);
        a.args == b.args && a.variable == b.variable
    }

    // --- names ---

    pub fn place(&self, span: Span) -> Place {
        Place {
            file: self.scope.file,
            span,
        }
    }

    /// Gives `name` a meaning up to the end of the module or of the expression around it.
    fn declare(&mut self, name: &Name, meaning: Meaning, local: bool) -> Result<()> {
        match self.scope.names.entry(name.text.clone()) {
            Slot::Vacant(slot) => {
                slot.insert(Entry { meaning, local });
                Ok(())
            }
            Slot::Occupied(_) => self.taken(name),
        }
    }

    fn taken<T>(&self, name: &Name) -> Result<T> {
        let text = &name.text;
        let entry = &self.scope.names[text];
        let place = match &entry.meaning {
            Meaning::Symbol(id) => Some(self.out.symbols[id.at()].place),
            Meaning::Local(id) => Some(self.out.locals[id.at()].place),
            Meaning::Def(_, id) => self.out.defs[id.at()].place,
            Meaning::Instance(_, id) => Some(self.out.instances[id.at()].place),
        };
        let place = match place {
            None => match standard::home(text) {
                Some(home) => format!("in the standard module `{home}`"),
                None => "in a standard module".to_string(),
            },
            Some(place) => {
                let file = &self.out.files[place.file.at()];
                let line = file.text[..place.span.range().start].matches('\n').count() + 1;
                if place.file == self.scope.file {
                    format!("on line {line}")
                } else {
                    format!("in `{}.tla`, line {line}", file.name)
                }
            }
        };
        let message = format!("the name `{text}` has a meaning already, {place}");
        let help = "in TLA+, no name can hide another one";
        Err(Diagnostic::error(name.span, message).with_help(help))
    }

    /// A parameter or bound name, which ends where [`Resolver::end`] says.
    pub fn local(&mut self, name: &Name, args: usize) -> Result<LocalId> {
        let local = Local {
            name: name.text.clone(),
            args,
            place: self.place(name.span),
        };
        let local = add!(self.locals, LocalId, local);
        self.not_reserved(name)?;
        self.declare(name, Meaning::Local(local), false)?;
        self.scope.inner.push(name.text.clone());
        Ok(local)
    }

    fn not_reserved(&self, name: &Name) -> Result<()> {
        if term::word(&name.text).is_some() {
            let message = format!("`{}` belongs to TLA+ itself", name.text);
            return error(name.span, message);
        }
        Ok(())
    }

    /// How many inner names there are now, for [`Resolver::end`].
    pub fn begin(&self) -> usize {
        self.scope.inner.len()
    }

    /// Ends all inner names since `begin`.
    pub fn end(&mut self, begin: usize) {
        for name in self.scope.inner.drain(begin..) {
            self.scope.names.remove(&name);
        }
    }

    /// Whether every name of a `RECURSIVE` got its definition.
    fn all_defined(&self) -> Result<()> {
        let missing = self.scope.missing.iter();
        match missing.min_by_key(|(_, (def, _))| *def) {
            None => Ok(()),
            Some((name, (_, span))) => {
                let message = format!("`{name}` is declared here, but nothing defines it");
                error(*span, message)
            }
        }
    }

    /// What `name` means. `span` is where it stands.
    pub fn lookup(&self, name: &str, span: Span) -> Result<Meaning> {
        if let Some(entry) = self.scope.names.get(name) {
            return Ok(entry.meaning.clone());
        }
        if self.scope.later.contains(name) {
            let message = format!("`{name}` is used before its definition");
            let help = format!("move the definition up, or write `RECURSIVE {name}` with a `(_)` for its arguments before this one");
            return Err(Diagnostic::error(span, message).with_help(help));
        }
        let error = Diagnostic::error(span, format!("unknown name `{name}`"));
        Err(match standard::home(name) {
            Some(home) => error.with_help(format!("the module needs `EXTENDS {home}`")),
            None => error,
        })
    }

    // --- units ---

    /// A unit of a module.
    fn unit(&mut self, unit: &Unit) -> Result<()> {
        match &unit.kind {
            UnitKind::Constants(decls) => self.symbols(decls.iter().map(|d| (d, false))),
            UnitKind::Variables(names) => {
                let decls: Vec<Decl> = names
                    .iter()
                    .cloned()
                    .map(|name| Decl { name, args: 0 })
                    .collect();
                self.symbols(decls.iter().map(|d| (d, true)))
            }
            UnitKind::Assume { name, body } => {
                let name = name
                    .as_ref()
                    .filter(|name| !self.scope.names.contains_key(&name.text));
                let body = Body::Term(Vec::new(), self.term(body)?);
                let def = self.formula(name, body, unit.span)?;
                self.out.modules[self.scope.module.at()].assumes.push(def);
                Ok(())
            }
            UnitKind::Theorem { name, body } => {
                // SANY only warns about a name that is there already.
                let name = name
                    .as_ref()
                    .filter(|name| !self.scope.names.contains_key(&name.text));
                let body = match body {
                    Some(body) => Body::Term(Vec::new(), self.term(body)?),
                    None => Body::Proof,
                };
                self.formula(name, body, unit.span)?;
                Ok(())
            }
            UnitKind::Instance(instance) => self.nameless(instance, unit),
            UnitKind::Module(module) => {
                let scope = Scope {
                    file: self.scope.file,
                    names: self.scope.names.clone(),
                    modules: self.scope.modules.clone(),
                    ..Scope::default()
                };
                let around = mem::replace(&mut self.scope, scope);
                let id = self.module(module, Some(around.module))?;
                self.scope = around;
                if self
                    .scope
                    .modules
                    .insert(module.name.text.clone(), id)
                    .is_some()
                {
                    let message = format!("there are two modules `{}`", module.name.text);
                    return error(module.name.span, message);
                }
                Ok(())
            }
            _ => self.definition(unit).map(|_| ()),
        }
    }

    fn symbols<'d>(&mut self, decls: impl Iterator<Item = (&'d Decl, bool)>) -> Result<()> {
        for (Decl { name, args }, variable) in decls {
            self.not_reserved(name)?;
            let symbol = Symbol {
                name: name.text.clone(),
                args: *args,
                variable,
                place: self.place(name.span),
            };
            if let Some(Meaning::Symbol(old)) = self.scope.names.get(&name.text).map(|e| &e.meaning)
            {
                let old = &self.out.symbols[old.at()];
                if old.args == *args && old.variable == variable {
                    // A module that this one extends declares it too.
                    continue;
                }
            }
            let id = add!(self.symbols, SymbolId, symbol);
            self.declare(name, Meaning::Symbol(id), false)?;
            self.out.modules[self.scope.module.at()].symbols.push(id);
        }
        Ok(())
    }

    /// An assumption or a theorem.
    fn formula(&mut self, name: Option<&Name>, body: Body, span: Span) -> Result<DefId> {
        let def = Def {
            name: name.map_or(String::new(), |name| name.text.clone()),
            body,
            module: self.scope.module,
            recursive: false,
            place: Some(self.place(name.map_or(span, |name| name.span))),
        };
        let def = add!(self.defs, DefId, def);
        if let Some(name) = name {
            self.declare(name, Meaning::Def(Vec::new(), def), false)?;
        }
        Ok(def)
    }

    /// Whether there is something in `module` or around it that an `INSTANCE` could replace.
    fn has_symbols(&self, module: ModuleId) -> bool {
        // SANY looks at `module` alone. Then TLC fails for a definition that uses a constant of
        // the module around it.
        let module = &self.out.modules[module.at()];
        !module.symbols.is_empty() || module.around.is_some_and(|around| self.has_symbols(around))
    }

    /// `INSTANCE M WITH …`: the names of `M` become names here.
    fn nameless(&mut self, instance: &ast::Instance, unit: &Unit) -> Result<()> {
        let id = self.instance(None, &[], instance, unit.span)?;
        let module = self.out.instances[id.at()].module;
        for (name, entry) in sorted(&self.out.modules[module.at()].names) {
            if entry.local {
                continue;
            }
            if let Some(old) = self.scope.names.get(&name) {
                let same = match (&old.meaning, &entry.meaning) {
                    (Meaning::Def(_, a), Meaning::Def(_, b)) => {
                        let count = |id| self.params(id).map(|params| params.len());
                        count(*a) == count(*b)
                    }
                    (_, new) => !matches!(new, Meaning::Def(..)),
                };
                if same {
                    // SANY warns here, and the old meaning counts.
                    continue;
                }
                return self.other_meaning(&name, &instance.module);
            }
            let through = |path: Vec<InstanceId>| [vec![id], path].concat();
            let meaning = match entry.meaning {
                Meaning::Def(path, def) => {
                    let home = self.out.defs[def.at()].module;
                    if !unit.local && path.is_empty() && !self.has_symbols(home) {
                        Meaning::Def(path, def)
                    } else {
                        Meaning::Def(through(path), def)
                    }
                }
                Meaning::Instance(path, inner) => Meaning::Instance(through(path), inner),
                Meaning::Symbol(_) | Meaning::Local(_) => continue,
            };
            let local = unit.local;
            self.scope.names.insert(name, Entry { meaning, local });
        }
        Ok(())
    }

    /// A unit that may also stand in a `LET`.
    pub fn definition(&mut self, unit: &Unit) -> Result<Defined> {
        match &unit.kind {
            UnitKind::Recursive(decls) => {
                for Decl { name, args } in decls {
                    self.not_reserved(name)?;
                    let def = Def {
                        name: name.text.clone(),
                        body: Body::Missing(vec![0; *args]),
                        module: self.scope.module,
                        recursive: true,
                        place: Some(self.place(name.span)),
                    };
                    let def = add!(self.defs, DefId, def);
                    self.declare(name, Meaning::Def(Vec::new(), def), unit.local)?;
                    self.scope
                        .missing
                        .insert(name.text.clone(), (def, name.span));
                }
                Ok(Defined::Nothing)
            }
            UnitKind::Operator { name, params, body } => {
                self.declared_params(name, params)?;
                let begin = self.begin();
                let mut locals = Vec::new();
                for Decl { name, args } in params {
                    locals.push(self.local(name, *args)?);
                }
                let body = Body::Term(locals, self.term(body)?);
                self.end(begin);
                self.define(name, body, unit.local).map(Defined::Def)
            }
            UnitKind::Function { name, bounds, body } => {
                let begin = self.begin();
                // The set of `f[x \in S]` cannot use `f`, but the value can.
                let sets = self.sets(bounds)?;
                let itself = self.function(name)?;
                let bounds = self.bind(bounds, sets)?;
                let value = Box::new(self.term(body)?);
                self.end(begin);
                let itself = self.used.contains(&itself).then_some(itself);
                let kind = TermKind::Function {
                    itself,
                    bounds,
                    value,
                };
                let term = Term {
                    kind,
                    span: unit.span,
                };
                let body = Body::Term(Vec::new(), term);
                self.define(name, body, unit.local).map(Defined::Def)
            }
            UnitKind::NamedInstance {
                name,
                params,
                instance,
            } => {
                self.not_reserved(name)?;
                let id = self.instance(Some(name), params, instance, name.span)?;
                self.declare(name, Meaning::Instance(Vec::new(), id), unit.local)?;
                Ok(Defined::Instance(id))
            }
            _ => error(unit.span, "this cannot stand here"),
        }
    }

    /// `RECURSIVE F(_)` does not say that the argument is an operator. The definition does, and
    /// its body needs it.
    fn declared_params(&mut self, name: &Name, params: &[Decl]) -> Result<()> {
        let Some((def, _)) = self.scope.missing.get(&name.text) else {
            return Ok(());
        };
        let Body::Missing(declared) = &mut self.out.defs[def.at()].body else {
            return Ok(());
        };
        if declared.len() != params.len() {
            let before = term::arguments(declared.len());
            let message = format!("`{}` was declared with {before}", name.text);
            return error(name.span, message);
        }
        *declared = params.iter().map(|param| param.args).collect();
        Ok(())
    }

    /// The name of a function inside its own definition.
    fn function(&mut self, name: &Name) -> Result<LocalId> {
        if self.scope.missing.contains_key(&name.text) {
            let message = format!(
                "the function `{}` can use itself without `RECURSIVE`",
                name.text
            );
            return error(name.span, message);
        }
        self.local(name, 0)
    }

    /// Gives `name` its body, also if `RECURSIVE` declared it.
    fn define(&mut self, name: &Name, body: Body, local: bool) -> Result<DefId> {
        self.not_reserved(name)?;
        if let Some((id, _)) = self.scope.missing.remove(&name.text) {
            let place = self.place(name.span);
            let def = &mut self.out.defs[id.at()];
            def.body = body;
            def.place = Some(place);
            return Ok(id);
        }
        let def = Def {
            name: name.text.clone(),
            body,
            module: self.scope.module,
            recursive: false,
            place: Some(self.place(name.span)),
        };
        let def = add!(self.defs, DefId, def);
        self.declare(name, Meaning::Def(Vec::new(), def), local)?;
        Ok(def)
    }

    fn instance(
        &mut self,
        name: Option<&Name>,
        params: &[Decl],
        instance: &ast::Instance,
        span: Span,
    ) -> Result<InstanceId> {
        let module = self.used_module(&instance.module)?;
        let begin = self.begin();
        let mut locals = Vec::new();
        for Decl { name, args } in params {
            locals.push(self.local(name, *args)?);
        }
        let symbols = self.out.modules[module.at()].symbols.clone();
        let mut given = HashMap::new();
        for (target, value) in &instance.with {
            let is_target = |id: &&SymbolId| self.out.symbols[id.at()].name == target.text;
            let Some(symbol) = symbols.iter().find(is_target).copied() else {
                let message = format!(
                    "the module `{}` has no constant or variable `{}`",
                    instance.module.text, target.text
                );
                return error(target.span, message);
            };
            let args = self.out.symbols[symbol.at()].args;
            let value = self.argument(value, args)?;
            if given.insert(symbol, value).is_some() {
                return error(target.span, format!("`{}` stands here twice", target.text));
            }
        }
        let mut with = Vec::new();
        for symbol in symbols {
            let value = match given.remove(&symbol) {
                Some(value) => value,
                None => self.implicit(symbol, instance)?,
            };
            with.push((symbol, value));
        }
        self.end(begin);
        let instance = Instance {
            name: name.map(|name| name.text.clone()),
            params: locals,
            module,
            with,
            place: self.place(span),
        };
        Ok(add!(self.instances, InstanceId, instance))
    }

    /// What stands for `symbol` where `WITH` does not say it: what has the same name here.
    fn implicit(&mut self, symbol: SymbolId, instance: &ast::Instance) -> Result<Term> {
        let Symbol { name, args, .. } = &self.out.symbols[symbol.at()];
        let (name, args) = (name.clone(), *args);
        let span = instance.module.span;
        let module = &instance.module.text;
        let message = if self.scope.names.contains_key(&name) {
            match self.reference(&name, args, span) {
                Ok(value) => return Ok(value),
                Err(_) => {
                    format!("`{name}` here cannot stand for `{name}` of the module `{module}`")
                }
            }
        } else {
            format!("nothing stands for `{name}` of the module `{module}`")
        };
        let help = format!("write `WITH {name} <- …`");
        Err(Diagnostic::error(span, message).with_help(help))
    }

    /// The definitions of a `LET`, and what stands after `IN`.
    pub fn in_let<T>(
        &mut self,
        units: &[Unit],
        body: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<(Vec<DefId>, Vec<InstanceId>, T)> {
        let begin = self.begin();
        // `RECURSIVE` belongs to its own `LET`.
        let outside = mem::take(&mut self.scope.missing);
        let (mut defs, mut instances) = (Vec::new(), Vec::new());
        for unit in units {
            for name in defined(unit) {
                self.scope.inner.push(name.clone());
            }
            match self.definition(unit)? {
                Defined::Nothing => {}
                Defined::Def(def) => defs.push(def),
                Defined::Instance(instance) => instances.push(instance),
            }
        }
        self.all_defined()?;
        self.scope.missing = outside;
        let body = body(self)?;
        self.end(begin);
        Ok((defs, instances, body))
    }
}

pub(super) enum Defined {
    Nothing,
    Def(DefId),
    Instance(InstanceId),
}

/// The names in a fixed order, so that messages and results do not change from run to run.
fn sorted(names: &HashMap<String, Entry>) -> Vec<(String, Entry)> {
    let mut names: Vec<_> = names
        .iter()
        .map(|(name, entry)| (name.clone(), entry.clone()))
        .collect();
    names.sort_by(|a, b| a.0.cmp(&b.0));
    names
}

/// The names that a unit defines.
fn defined(unit: &Unit) -> Vec<&String> {
    match &unit.kind {
        UnitKind::Operator { name, .. }
        | UnitKind::Function { name, .. }
        | UnitKind::NamedInstance { name, .. } => vec![&name.text],
        // What `RECURSIVE` declares has its definition too.
        _ => Vec::new(),
    }
}
