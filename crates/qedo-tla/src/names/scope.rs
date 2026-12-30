//! Reads the modules and the units inside them.

use super::*;
use crate::ast::{self, Decl, Name, Unit, UnitKind};
use crate::ops;
use std::collections::HashSet;
use std::mem;

pub(super) type Result<T> = std::result::Result<T, Diagnostic>;

/// Modules that use each other in a row, so that nobody runs out of stack.
const MAX_MODULES: usize = 100;

/// What is copied: every `EXTENDS` and `INSTANCE` may bring all names of another module, and every
/// use of a name has all instances on its way, so a short text could fill the memory.
const MAX_COPIES: usize = 300_000;

/// Reads the module `root` and all that it uses. `files` gives the text of a module by its name.
/// Copies of modules of the community get the definitions that Qedo has for them.
pub fn resolve(
    root: &str,
    files: &dyn Fn(&str) -> Option<String>,
) -> std::result::Result<(ModuleId, Modules), Problem> {
    read(root, files, false)
}

/// The same with every text as it is.
pub fn resolve_as_written(
    root: &str,
    files: &dyn Fn(&str) -> Option<String>,
) -> std::result::Result<(ModuleId, Modules), Problem> {
    read(root, files, true)
}

fn read(
    root: &str,
    files: &dyn Fn(&str) -> Option<String>,
    as_written: bool,
) -> std::result::Result<(ModuleId, Modules), Problem> {
    let mut resolver = Resolver {
        files,
        as_written,
        out: Modules::default(),
        loaded: HashMap::new(),
        parts: HashMap::new(),
        used: HashSet::new(),
        copies_left: MAX_COPIES,
        open: 0,
        failed: None,
        scope: Scope::default(),
    };
    match resolver.load(root) {
        Ok(Some(root)) => Ok((root, resolver.out)),
        Ok(None) => Err(Problem {
            file: format!("{root}.tla"),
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
    as_written: bool,
    pub out: Modules,
    /// The modules read so far, `None` while one is being read.
    loaded: HashMap<String, Option<ModuleId>>,
    /// Parts of definitions, such as `Inv!2`, by the definition and what follows it.
    pub parts: HashMap<(DefId, Vec<u32>), DefId>,
    /// The names that something uses.
    pub used: HashSet<LocalId>,
    /// How much may still be copied.
    copies_left: usize,
    /// How many modules are being read, each for the one before.
    open: usize,
    /// The file of the first mistake.
    failed: Option<FileId>,
    pub scope: Scope,
}

/// What is visible at one place.
#[derive(Default)]
pub(super) struct Scope {
    pub file: FileId,
    pub module: ModuleId,
    pub names: HashMap<String, Entry>,
    /// The names that this module and the expressions here gave a meaning, and the meaning from
    /// the module around it that this hides.
    own: HashMap<String, Option<Entry>>,
    /// The modules inside this one that stand before this place, those inside the ones that it
    /// extends, and those around it.
    modules: HashMap<String, ModuleId>,
    /// Those that are not around it.
    own_modules: Vec<String>,
    /// The names that end with the innermost expressions, in the order they came.
    inner: Vec<String>,
    /// What `RECURSIVE` declared here and nothing defined yet.
    missing: HashMap<String, (DefId, Span)>,
    /// What this module defines, and with how many arguments, `None` for an instance, a constant
    /// or a variable. Only for messages.
    later: HashMap<String, Option<usize>>,
    /// The modules directly inside this one, also those further down. Only for messages.
    later_modules: HashSet<String>,
    /// What `@` is, innermost last.
    pub old: Vec<LocalId>,
}

/// A module that something uses.
enum Open {
    Known(Option<ModuleId>),
    Read(Box<OpenModule>),
}

/// A module whose text is read, but not its names.
struct OpenModule {
    module: ast::Module,
    file: FileId,
    /// The names of the module that uses it.
    around: Scope,
    is_shipped: bool,
}

/// Where the text of a module is from.
enum Text {
    Standard(&'static standard::Standard),
    Model(File),
    Shipped(File),
    Missing,
}

/// What the modules after one `EXTENDS` brought so far.
#[derive(Default)]
struct Known {
    symbols: HashSet<SymbolId>,
    assumes: HashSet<DefId>,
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
            file: format!("{}.tla", file.name),
            text: file.text.clone(),
            diagnostic,
        }
    }

    // --- modules ---

    /// The module in the file `name.tla`, or the standard one. `None` if there is none. It calls
    /// itself for the modules that this one uses, so it keeps little on the stack.
    fn load(&mut self, name: &str) -> Result<Option<ModuleId>> {
        let open = match self.open_module(name)? {
            Open::Known(known) => return Ok(known),
            Open::Read(open) => open,
        };
        let module = self.module(&open.module, None);
        self.close_module(*open, module)
    }

    /// Reads the text of the module `name`, if it is not known yet.
    fn open_module(&mut self, name: &str) -> Result<Open> {
        if let Some(Some(known)) = self.loaded.get(name) {
            return Ok(Open::Known(Some(*known)));
        }
        let known = |module| Open::Known(Some(module));
        if let Some(standard) = standard::find(name) {
            return self.load_standard(standard).map(known);
        }
        let (file, is_shipped) = match self.text_of(name) {
            Text::Standard(standard) => return self.load_standard(standard).map(known),
            Text::Model(file) => (file, false),
            Text::Shipped(file) => (file, true),
            Text::Missing => return Ok(Open::Known(None)),
        };
        self.loaded.insert(name.to_string(), None);
        let text = file.text.clone();
        let file = add!(self.files, FileId, file);
        let scope = Scope {
            file,
            ..Scope::default()
        };
        let around = mem::replace(&mut self.scope, scope);
        let module = crate::parse(&text).and_then(|module| {
            let found = &module.name.text;
            if found == name {
                return Ok(module);
            }
            let message = format!(
                "the file `{name}.tla` has to hold the module `{name}`, but this is `{found}`"
            );
            error(module.name.span, message)
        });
        // The first mistake decides which file the message is about.
        let module = module.inspect_err(|_| {
            self.failed.get_or_insert(file);
        })?;
        Ok(Open::Read(Box::new(OpenModule {
            module,
            file,
            around,
            is_shipped,
        })))
    }

    /// Goes back to the module that uses this one.
    fn close_module(
        &mut self,
        open: OpenModule,
        module: Result<ModuleId>,
    ) -> Result<Option<ModuleId>> {
        let module = module.inspect_err(|_| {
            self.failed.get_or_insert(open.file);
        })?;
        self.scope = open.around;
        self.loaded.insert(open.module.name.text, Some(module));
        if open.is_shipped {
            self.mark_passed(module);
        }
        Ok(Some(module))
    }

    /// What to read for the module `name`, which is none of the standard ones.
    fn text_of(&mut self, name: &str) -> Text {
        let mut own = (self.files)(name);
        if name == "Bags" && own.take().is_some() {
            self.not_read(name);
        }
        if let Some(standard) = standard::community(name) {
            let is_copy =
                |text: &String| !self.as_written && library::is_copy(text, standard.operators);
            if own.as_ref().is_none_or(is_copy) {
                return Text::Standard(standard);
            }
        }
        match (own, library::find(name)) {
            (Some(own), _) => Text::Model(self.changed(name, &own)),
            (None, Some(text)) => Text::Shipped(self.changed(name, text)),
            (None, None) => Text::Missing,
        }
    }

    /// The file with the definitions that Qedo has for this module.
    fn changed(&self, name: &str, text: &str) -> File {
        let new = match self.as_written {
            true => text.to_string(),
            false => library::changed(name, text),
        };
        File {
            name: name.to_string(),
            as_written: (new != text).then(|| text.into()),
            text: new.into(),
        }
    }

    /// Marks the names that this module has from others.
    fn mark_passed(&mut self, module: ModuleId) {
        let names = &mut self.out.modules[module.at()].names;
        for entry in names.values_mut() {
            entry.passed = match entry.meaning {
                Meaning::Def(_, def) => self.out.defs[def.at()].module != module,
                _ => false,
            };
        }
    }

    /// A note about a file of the model whose module TLC and Qedo know themselves.
    fn not_read(&mut self, name: &str) {
        let message =
            format!("`{name}` is a standard module, so the file `{name}.tla` is not read");
        self.out.notes.push(Problem {
            file: format!("{name}.tla"),
            text: "".into(),
            diagnostic: Diagnostic::warning(Span::at(0), message),
        });
    }

    fn load_standard(&mut self, standard: &'static standard::Standard) -> Result<ModuleId> {
        if standard::community(standard.name).is_none() && (self.files)(standard.name).is_some() {
            self.not_read(standard.name);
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
                fact: false,
                place: None,
            };
            let def = add!(self.defs, DefId, def);
            let entry = Entry {
                meaning: Meaning::Def(Vec::new(), def),
                local: false,
                passed: false,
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
        if let Some(None) = self.loaded.get(&name.text) {
            let message = format!("the module `{}` uses itself through this", name.text);
            return error(name.span, message);
        }
        if self.open >= MAX_MODULES && !self.loaded.contains_key(&name.text) {
            return error(name.span, "too many modules use each other in a row");
        }
        match self.load(&name.text)? {
            Some(module) => Ok(module),
            None if self.scope.later_modules.contains(&name.text) => {
                let message = format!("the module `{}` is used before its text", name.text);
                Err(Diagnostic::error(name.span, message)
                    .with_help("move that module up, or into a file of its own"))
            }
            None => {
                let message = format!("there is no module `{}`", name.text);
                let help = format!("put the file `{}.tla` next to this one", name.text);
                Err(Diagnostic::error(name.span, message).with_help(help))
            }
        }
    }

    /// Reads `module`, which may stand inside another one, with the scope as it is around it.
    fn module(&mut self, module: &ast::Module, around: Option<ModuleId>) -> Result<ModuleId> {
        self.open += 1;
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
        self.scope.later = module.units.iter().filter_map(defined).collect();
        for unit in &module.units {
            let later = |name: &Name| (name.text.clone(), None);
            match &unit.kind {
                UnitKind::Constants(decls) => {
                    let names = decls.iter().map(|decl| later(&decl.name));
                    self.scope.later.extend(names);
                }
                UnitKind::Variables(names) => self.scope.later.extend(names.iter().map(later)),
                UnitKind::Module(inner) => {
                    self.scope.later_modules.insert(inner.name.text.clone());
                }
                _ => {}
            }
        }
        let mut known = Known::default();
        for name in &module.extends {
            self.extend(name, &mut known)?;
        }
        for unit in &module.units {
            self.unit(unit)?;
        }
        self.all_defined()?;
        let mut names = HashMap::new();
        for (name, hidden) in mem::take(&mut self.scope.own) {
            let entry = match hidden {
                Some(hidden) => self.scope.names.insert(name.clone(), hidden),
                None => self.scope.names.remove(&name),
            };
            names.extend(entry.map(|entry| (name, entry)));
        }
        let mut inner = HashMap::new();
        for name in mem::take(&mut self.scope.own_modules) {
            inner.extend(self.scope.modules.remove(&name).map(|id| (name, id)));
        }
        let module = &mut self.out.modules[id.at()];
        module.names = names;
        module.inner = inner;
        self.open -= 1;
        Ok(id)
    }

    /// Gives `name` a meaning, in place of one from the module around this one.
    fn insert(&mut self, name: String, entry: Entry) {
        let hidden = self.scope.names.insert(name.clone(), entry);
        self.scope.own.insert(name, hidden);
    }

    /// Takes `name` away if it only came along with a module of Qedo.
    fn give_way(&mut self, name: &str) {
        let entry = self.scope.names.get(name);
        if !entry.is_some_and(|entry| entry.passed) {
            return;
        }
        match self.scope.own.remove(name) {
            Some(Some(hidden)) => self.scope.names.insert(name.to_string(), hidden),
            Some(None) => self.scope.names.remove(name),
            None => None,
        };
    }

    fn add_module(&mut self, name: String, id: ModuleId) {
        self.scope.modules.insert(name.clone(), id);
        self.scope.own_modules.push(name);
    }

    /// Counts what is copied for the text at `span`.
    pub fn copy(&mut self, count: usize, span: Span) -> Result<()> {
        let Some(left) = self.copies_left.checked_sub(count) else {
            return error(
                span,
                "this model is too large: too many names and parameters",
            );
        };
        self.copies_left = left;
        Ok(())
    }

    fn copy_names(&mut self, names: &[(String, Entry)], span: Span) -> Result<()> {
        let size = |entry: &Entry| match &entry.meaning {
            Meaning::Def(path, _) | Meaning::Instance(path, _) => 1 + path.len(),
            Meaning::Symbol(_) | Meaning::Local(_) => 1,
        };
        self.copy(names.iter().map(|(_, entry)| size(entry)).sum(), span)
    }

    /// `EXTENDS name`
    fn extend(&mut self, name: &Name, known: &mut Known) -> Result<()> {
        let id = self.used_module(name)?;
        let module = &self.out.modules[id.at()];
        let (symbols, assumes) = (module.symbols.clone(), module.assumes.clone());
        let stand_ins: Vec<SymbolId> = module.same.keys().copied().collect();
        let names = sorted(&module.names);
        let mut inner: Vec<_> = module
            .inner
            .iter()
            .map(|(n, id)| (n.clone(), *id))
            .collect();
        inner.sort();
        self.copy_names(&names, name.span)?;
        // Several stand-ins, and assumptions without a name, are not among the names.
        let more = [stand_ins.len(), assumes.len(), inner.len()];
        self.copy(more.iter().sum(), name.span)?;
        for (inner, id) in inner {
            // Where two have the same name, the first one counts, as for SANY.
            if !self.scope.modules.contains_key(&inner) {
                self.add_module(inner, id);
            }
        }
        for (text, entry) in names {
            if entry.local {
                continue;
            }
            if !entry.passed {
                self.give_way(&text);
            }
            // What this module extends hides the names around it.
            let old = self.scope.names.get(&text);
            match old.filter(|_| self.scope.own.contains_key(&text)) {
                None => self.insert(text, entry),
                Some(_) if entry.passed => {}
                Some(old) => match (&old.meaning, &entry.meaning) {
                    // SANY warns here. The first definition counts for this module.
                    (
                        Meaning::Def(..) | Meaning::Instance(..),
                        Meaning::Def(..) | Meaning::Instance(..),
                    ) => {}
                    (Meaning::Symbol(first), Meaning::Symbol(second))
                        if self.is_same_symbol(*first, *second) => {}
                    _ => return self.other_meaning(&text, name),
                },
            }
        }
        let here = &mut self.out.modules[self.scope.module.at()];
        for symbol in symbols.into_iter().chain(stand_ins) {
            // The first one with this name counts, and all others stand for it.
            let name = &self.out.symbols[symbol.at()].name;
            match self.scope.names[name].meaning {
                Meaning::Symbol(counts) if counts != symbol => {
                    here.same.insert(symbol, counts);
                }
                _ if known.symbols.insert(symbol) => here.symbols.push(symbol),
                _ => {}
            }
        }
        let new = assumes.into_iter().filter(|def| known.assumes.insert(*def));
        here.assumes.extend(new);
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
        self.give_way(&name.text);
        let old = self.scope.names.get(&name.text);
        if old.is_some_and(|old| !old.passed) {
            return self.taken(name);
        }
        let entry = Entry {
            meaning,
            local,
            passed: false,
        };
        self.insert(name.text.clone(), entry);
        Ok(())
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
                let line = file.line(place.span);
                if library::is_own(&file.name, &file.text) {
                    let name = library::shown(&file.name);
                    format!("in the module `{name}`, which comes with Qedo")
                } else if place.file == self.scope.file {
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
            name: name.text.as_str().into(),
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
        let is_operator = ops::find(&name.text).is_some_and(ops::of_language);
        if is_operator || term::word(&name.text).is_some() {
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
            self.scope.own.remove(&name);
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
        if let Some(args) = self.scope.later.get(name) {
            let message = format!("`{name}` is used before its definition");
            let help = match args {
                None => "move its definition up".to_string(),
                Some(args) => {
                    let args = match args {
                        0 => String::new(),
                        _ => format!("({})", vec!["_"; *args].join(", ")),
                    };
                    format!(
                        "move its definition up, or write `RECURSIVE {name}{args}` before this one"
                    )
                }
            };
            return Err(Diagnostic::error(span, message).with_help(help));
        }
        let error = Diagnostic::error(span, format!("unknown name `{name}`"));
        Err(match standard::home(name) {
            // Then the file of the model does not have the name.
            Some(home) if standard::find(home).is_none() && (self.files)(home).is_some() => {
                let help = format!(
                    "the community module `{home}` defines it, but the model has its own \
                     `{home}.tla`, which is read instead"
                );
                error.with_help(help)
            }
            Some(home) => error.with_help(format!("the module needs `EXTENDS {home}`")),
            None => error,
        })
    }

    // --- units ---

    /// A unit of a module.
    fn unit(&mut self, unit: &Unit) -> Result<()> {
        // Before the expressions are read, so that their depths do not add up over the modules.
        for name in &unit.uses {
            self.used_module(name)?;
        }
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
                let body = Body::Term(Vec::new(), self.term(body)?);
                let def = self.fact(name.as_ref(), body, unit.span)?;
                self.out.modules[self.scope.module.at()].assumes.push(def);
                Ok(())
            }
            UnitKind::Theorem { name, body } => {
                let body = match body {
                    Some(body) => Body::Term(Vec::new(), self.term(body)?),
                    None => Body::Proof,
                };
                self.fact(name.as_ref(), body, unit.span)?;
                Ok(())
            }
            UnitKind::Instance(instance) => self.nameless(instance, unit),
            UnitKind::Module(module) => {
                let scope = Scope {
                    file: self.scope.file,
                    names: mem::take(&mut self.scope.names),
                    modules: mem::take(&mut self.scope.modules),
                    ..Scope::default()
                };
                let around = mem::replace(&mut self.scope, scope);
                let id = self.module(module, Some(around.module))?;
                let inside = mem::replace(&mut self.scope, around);
                self.scope.names = inside.names;
                self.scope.modules = inside.modules;
                let name = &module.name;
                if self.scope.modules.contains_key(&name.text) {
                    let message = format!("there are two modules `{}`", name.text);
                    return error(name.span, message);
                }
                self.add_module(name.text.clone(), id);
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
    fn fact(&mut self, name: Option<&Name>, body: Body, span: Span) -> Result<DefId> {
        let def = Def {
            name: name.map_or(String::new(), |name| name.text.clone()),
            body,
            module: self.scope.module,
            recursive: false,
            fact: true,
            place: Some(self.place(name.map_or(span, |name| name.span))),
        };
        let def = add!(self.defs, DefId, def);
        let Some(name) = name else {
            return Ok(def);
        };
        // Of two facts with the same name, the first one counts. SANY only warns.
        let old = self.scope.names.get(&name.text).map(|old| &old.meaning);
        if !matches!(old, Some(Meaning::Def(_, old)) if self.out.defs[old.at()].fact) {
            self.declare(name, Meaning::Def(Vec::new(), def), false)?;
        }
        Ok(def)
    }

    /// `INSTANCE M WITH …`: the names of `M` become names here.
    fn nameless(&mut self, instance: &ast::Instance, unit: &Unit) -> Result<()> {
        let id = self.instance(None, &[], instance, unit.span)?;
        let module = self.out.instances[id.at()].module;
        let names = sorted(&self.out.modules[module.at()].names);
        self.copy_names(&names, instance.module.span)?;
        for (name, entry) in names {
            if entry.local {
                continue;
            }
            if !entry.passed {
                self.give_way(&name);
            } else if self.scope.names.contains_key(&name) {
                continue;
            }
            if let Some(old) = self.scope.names.get(&name) {
                let same = match (&old.meaning, &entry.meaning) {
                    (Meaning::Def(_, a), Meaning::Def(_, b)) => {
                        let count = |id| self.params(id).map(|params| params.len());
                        let fact = |id: DefId| self.out.defs[id.at()].fact;
                        count(*a) == count(*b) && fact(*a) == fact(*b)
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
                    if !unit.local && !self.out.has_symbols(home) {
                        Meaning::Def(path, def)
                    } else {
                        Meaning::Def(through(path), def)
                    }
                }
                Meaning::Instance(path, inner) => Meaning::Instance(through(path), inner),
                Meaning::Symbol(_) | Meaning::Local(_) => continue,
            };
            let local = unit.local;
            let passed = entry.passed;
            let entry = Entry {
                meaning,
                local,
                passed,
            };
            self.insert(name, entry);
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
                        fact: false,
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
                self.declared_params(name, &[])?;
                let begin = self.begin();
                // The set of `f[x \in S]` cannot use `f`, but the value can. After `RECURSIVE f`
                // both can, and mean the definition.
                let sets = self.sets(bounds)?;
                let itself = match self.scope.missing.contains_key(&name.text) {
                    true => None,
                    false => Some(self.local(name, 0)?),
                };
                let bounds = self.bind(bounds, sets)?;
                let value = self.term(body)?;
                self.end(begin);
                let itself = itself.filter(|itself| self.used.contains(itself));
                let kind = TermKind::Function {
                    itself,
                    bounds,
                    value,
                };
                let body = Body::Term(Vec::new(), Term::new(kind, unit.span));
                self.define(name, body, unit.local).map(Defined::Def)
            }
            UnitKind::NamedInstance {
                name,
                params,
                instance,
            } => {
                self.not_reserved(name)?;
                let id = self.instance(Some(name), params, instance, name.span)?;
                if self.is_repeated(&name.text, id, unit.local) {
                    let message = format!(
                        "there is an instance `{}` already, so this one does not count",
                        name.text
                    );
                    let note =
                        self.problem(self.scope.file, Diagnostic::warning(name.span, message));
                    self.out.notes.push(note);
                    return Ok(Defined::Nothing);
                }
                self.declare(name, Meaning::Instance(Vec::new(), id), unit.local)?;
                Ok(Defined::Instance(id))
            }
            _ => error(unit.span, "this cannot stand here"),
        }
    }

    /// Whether there is an instance `name` of the same module already. Then that one counts, and
    /// SANY only warns.
    fn is_repeated(&self, name: &str, id: InstanceId, local: bool) -> bool {
        let old = self.scope.names.get(name);
        let old = old.filter(|old| old.local == local);
        let Some(Meaning::Instance(_, old)) = old.map(|old| &old.meaning) else {
            return false;
        };
        let [old, new] = [*old, id].map(|id| &self.out.instances[id.at()]);
        old.module == new.module && self.takes(&old.params) == self.takes(&new.params)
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
            fact: false,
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
        self.copy(symbols.len(), instance.module.span)?;
        let by_name: HashMap<String, SymbolId> = symbols
            .iter()
            .map(|id| (self.out.symbols[id.at()].name.clone(), *id))
            .collect();
        let mut given = HashMap::new();
        for (target, value) in &instance.with {
            let Some(&symbol) = by_name.get(&target.text) else {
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
            home: self.scope.module,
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
            match self.definition(unit)? {
                Defined::Nothing => continue,
                Defined::Def(def) => defs.push(def),
                Defined::Instance(instance) => instances.push(instance),
            }
            self.scope.inner.extend(defined(unit).map(|(name, _)| name));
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

/// The name that a unit defines, and how many arguments it takes, `None` for an instance.
fn defined(unit: &Unit) -> Option<(String, Option<usize>)> {
    match &unit.kind {
        UnitKind::Operator { name, params, .. } => Some((name.text.clone(), Some(params.len()))),
        UnitKind::Function { name, .. } => Some((name.text.clone(), Some(0))),
        UnitKind::NamedInstance { name, .. } => Some((name.text.clone(), None)),
        // What `RECURSIVE` declares has its definition too.
        _ => None,
    }
}
