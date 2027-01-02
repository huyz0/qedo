//! Copies the definitions that the `.cfg` file asks for, and all that they need, out of the
//! modules.
//!
//! A definition of a module may be needed several times, once for each way through the instances.
//! Such a way is a [`Context`]: it says what the constants and variables of a module stand for.

use super::given::{find, params, parts, AllGiven, Found, Instead, Node};
use super::*;
use crate::ast::Name;
use crate::cfg::To;
use crate::ops::Op;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

/// Terms and other things in the flat model, so that a chain of instances cannot fill the memory.
const MAX_TERMS: usize = 1_000_000;

/// Instances inside each other. More than the modules that may use each other, because a
/// replacement can lead back to the instance that it is in.
const MAX_INSTANCES: usize = 200;

/// Terms inside each other, over all definitions with a `LET` that are open, so that no model
/// makes the program run out of stack.
const MAX_DEPTH: usize = 150;

const TOO_MANY: &str = "Qedo cannot make so many copies inside each other";

/// One way through the instances to a module.
struct Context {
    /// No two contexts have the same.
    id: usize,
    /// The way without its last instance. `None` for the root module.
    parent: Option<(Rc<Context>, InstanceId)>,
    module: ModuleId,
    /// The parameters of the instances on the way. Definitions get them first. Those of instances
    /// around a `LET` are not here if the way goes through an instance of the `LET`: there they are
    /// visible anyway.
    params: Vec<LocalId>,
    /// The names that `WITH` may use.
    names: Rc<Scope>,
    /// The place of its copies in [`Copier::frames`].
    frame: usize,
    /// How many instances are on the way.
    depth: usize,
    /// `I!J!`
    name: Rc<str>,
}

/// The new name for each parameter and bound name. A definition can be copied into itself, so
/// each copy has its own.
#[derive(Default)]
struct Scope {
    own: RefCell<HashMap<LocalId, LocalId>>,
    around: Option<Rc<Scope>>,
}

impl Scope {
    fn inside(around: Option<Rc<Scope>>) -> Rc<Scope> {
        Rc::new(Scope {
            own: RefCell::default(),
            around,
        })
    }

    /// The new name, and how many scopes are between.
    fn find(&self, name: LocalId) -> (LocalId, usize) {
        let mut scope = self;
        let mut steps = 0;
        loop {
            if let Some(new) = scope.own.borrow().get(&name) {
                return (*new, steps);
            }
            steps += 1;
            scope = scope.around.as_ref().expect("the name is bound");
        }
    }
}

/// The copies that live in one place: in the model, or in a `LET`.
#[derive(Default)]
struct Frame {
    /// The names around this `LET`.
    names: Rc<Scope>,
    contexts: HashMap<(usize, InstanceId), Rc<Context>>,
    copies: HashMap<(usize, DefId), CopyId>,
    stands: HashMap<(usize, SymbolId), Stand>,
    /// For each context, how many of its variables stand for each variable around it.
    shared: HashMap<usize, Rc<HashMap<Variable, usize>>>,
    free: HashMap<usize, Rc<[DefId]>>,
    like_root: HashMap<usize, bool>,
    renamed: HashMap<usize, Option<Renamed>>,
    waiting: Vec<(DefId, Job)>,
    defs: Vec<DefId>,
}

/// A place in [`Copier::copies`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct CopyId(usize);

/// An instance and a variable of it that is not the one with the same name of the root module.
type Renamed = (Rc<Context>, SymbolId);

/// A variable of the root module, or the definition that stands for one of an instance.
#[derive(PartialEq, Eq, Hash)]
enum Variable {
    Root(SymbolId),
    Copy(CopyId),
}

/// A copy of a definition. Only one that something uses gets into the model, so a name can be
/// looked up without a change to the model.
enum Copy {
    Unused(Box<Unused>),
    Used(DefId),
}

enum Unused {
    /// The same in all contexts.
    Ready(Flat),
    /// This has a term, which is copied when all is done that uses it. The number is the frame.
    Later(usize, Job),
}

/// A definition whose body still has to be copied.
struct Job {
    flat: Flat,
    place: Place,
    body: Term,
    context: Rc<Context>,
    names: Rc<Scope>,
}

/// What takes the place of a name.
#[derive(Clone)]
enum Stand {
    Symbol(SymbolId),
    Local(LocalId),
    /// A number, a text or a word such as `TRUE`.
    Literal(Term),
    /// An operator of the language.
    Op(&'static Op),
    Def {
        def: CopyId,
        /// These come before the arguments.
        first: Rc<[LocalId]>,
        /// So many arguments are left out: those of an instance of a standard module.
        skip: usize,
    },
}

impl Stand {
    fn copy(&self) -> Option<CopyId> {
        match self {
            Stand::Def { def, .. } => Some(*def),
            _ => None,
        }
    }

    /// Whether both are the same name of the root module.
    fn is_same(&self, other: &Stand) -> bool {
        match (self, other) {
            (Stand::Symbol(a), Stand::Symbol(b)) => a == b,
            (Stand::Def { def: a, .. }, Stand::Def { def: b, .. }) => a == b,
            _ => false,
        }
    }
}

struct Copier<'a> {
    root: Rc<Context>,
    modules: &'a Modules,
    config: &'a File,
    given: AllGiven,
    copies: Vec<Copy>,
    /// `None` until the copy is done.
    defs: Vec<Option<Flat>>,
    locals: Vec<Local>,
    /// The model, and each `LET` that is open.
    frames: Vec<Frame>,
    /// The frames of each definition and instance of a `LET`. A `LET` can be open several times.
    let_defs: HashMap<DefId, Vec<usize>>,
    let_instances: HashMap<InstanceId, Vec<usize>>,
    /// The operators of standard modules, and what the `.cfg` file gives.
    standard: HashMap<DefId, CopyId>,
    values: HashMap<*const Given, CopyId>,
    with: HashMap<InstanceId, Rc<HashMap<SymbolId, &'a Term>>>,
    contexts: usize,
    /// What stands in the place of something else because of a `K <- D`.
    replacements: HashSet<CopyId>,
    /// The definitions that stand for variables of instances.
    variables: HashSet<CopyId>,
    /// The first `ENABLED` or fairness in an instance that renames variables, and the instance.
    renamed_steps: Option<(Place, Rc<Context>, Renamed)>,
    left: usize,
    depth: usize,
    notes: Vec<Problem>,
    effects: std::collections::BTreeSet<&'static str>,
    // Of the definition that is being copied:
    context: Rc<Context>,
    names: Rc<Scope>,
    place: Place,
}

/// Makes the [`Spec`], but for what it takes over from `modules`, what [`cycles`] and [`levels`]
/// find. Also gives what stands for the constants without parameters that the `.cfg` file replaces.
pub fn spec(
    root: ModuleId,
    modules: &Modules,
    mut given: AllGiven,
    config: &Config,
    file: &File,
) -> Result<(Spec, Vec<Rule>)> {
    let context = Rc::new(Context {
        id: 0,
        parent: None,
        module: root,
        params: Vec::new(),
        names: Rc::default(),
        frame: 0,
        depth: 0,
        name: "".into(),
    });
    let notes = std::mem::take(&mut given.notes);
    let root = &modules.modules[root.at()];
    let mut copier = Copier {
        root: context.clone(),
        modules,
        config: file,
        given,
        copies: Vec::new(),
        defs: Vec::new(),
        locals: Vec::new(),
        frames: vec![Frame::default()],
        let_defs: HashMap::new(),
        let_instances: HashMap::new(),
        standard: HashMap::new(),
        values: HashMap::new(),
        with: HashMap::new(),
        contexts: 1,
        replacements: HashSet::new(),
        variables: HashSet::new(),
        renamed_steps: None,
        left: MAX_TERMS,
        depth: 0,
        notes,
        effects: Default::default(),
        context,
        names: Rc::default(),
        place: Place {
            file: root.file.unwrap_or_default(),
            span: Span::at(0),
        },
    };
    let mut spec = Spec::default();
    copier.rules(config, &mut spec)?;
    for def in &root.assumes {
        match copier.plain(&[], *def, &copier.root.clone(), 0)? {
            Stand::Def { def, .. } => spec.assumes.push(copier.used(def)),
            _ => unreachable!("an assumption is a definition"),
        }
    }
    copier.work()?;
    copier.unclear_steps()?;
    for id in &root.symbols {
        if modules.symbols[id.at()].variable {
            spec.variables.push(*id);
        } else if let Some(Instead::Given(given)) = copier.given.symbols.get(id) {
            spec.constants.push((*id, given.clone()));
        }
    }
    let replacements = copier.constants(config)?;
    let defs = copier.defs.into_iter();
    spec.defs = defs.map(|def| def.expect("all copies are done")).collect();
    spec.locals = copier.locals;
    spec.notes = copier.notes;
    spec.effects = copier.effects;
    Ok((spec, replacements))
}

impl<'a> Copier<'a> {
    // --- what the `.cfg` file asks for ---

    fn rules(&mut self, config: &Config, spec: &mut Spec) -> Result<()> {
        spec.check_deadlock = config.check_deadlock.unwrap_or(true);
        spec.behavior = self.behavior(config)?;
        for name in &config.properties {
            spec.properties.extend(self.property(name, &spec.behavior)?);
        }
        for (names, rules) in [
            (&config.invariants, &mut spec.invariants),
            (&config.constraints, &mut spec.constraints),
            (&config.action_constraints, &mut spec.action_constraints),
        ] {
            for name in names {
                rules.extend(self.checked(name)?);
            }
        }
        for name in &config.postconditions {
            spec.postconditions.push(self.rule(name)?);
        }
        for (name, rule) in [
            (&config.view, &mut spec.view),
            (&config.symmetry, &mut spec.symmetry),
            (&config.alias, &mut spec.alias),
        ] {
            if let Some(name) = name {
                *rule = Some(self.rule(name)?);
            }
        }
        Ok(())
    }

    /// The definitions that stand for constants without parameters of the root module, where the
    /// model uses them.
    fn constants(&mut self, config: &Config) -> Result<Vec<Rule>> {
        let root = self.root.clone();
        let mut rules = Vec::new();
        for line in &config.constants {
            let To::Definition(to) = &line.to else {
                continue;
            };
            let Found::Symbol(id) = find(self.modules, root.module, &line.name.text) else {
                continue;
            };
            let is_plain = self.modules.symbols[id.at()].args == 0;
            if let (true, Some(Instead::Node(_))) = (is_plain, self.given.symbols.get(&id)) {
                let copy = self.stand(id, &root)?.copy();
                if let Some(Copy::Used(def)) = copy.map(|copy| &self.copies[copy.0]) {
                    rules.push(Rule {
                        name: to.text.clone(),
                        span: to.span,
                        def: *def,
                    });
                }
            }
        }
        Ok(rules)
    }

    fn behavior(&mut self, config: &Config) -> Result<Behavior> {
        let file = self.config;
        let end = Span::at(file.text.len());
        match (&config.specification, &config.init, &config.next) {
            (Some(spec), None, None) => Ok(Behavior::Specification(self.rule(spec)?)),
            (Some(_), Some(other), _) | (Some(_), None, Some(other)) => {
                let help = "keep either `SPECIFICATION`, or `INIT` and `NEXT`";
                let message = "`SPECIFICATION` says already how the model starts and goes on";
                wrong_config(file, other.span, message, help)
            }
            (None, Some(init), Some(next)) => {
                Ok(Behavior::InitNext(self.rule(init)?, self.rule(next)?))
            }
            (None, Some(name), None) => {
                let help = "write `NEXT` with the name of the steps";
                wrong_config(file, name.span, "`INIT` needs a `NEXT`", help)
            }
            (None, None, Some(name)) => {
                let help = "write `INIT` with the name of the first states";
                wrong_config(file, name.span, "`NEXT` needs an `INIT`", help)
            }
            (None, None, None) => {
                let root = &self.modules.modules[self.root.module.at()];
                let is_variable = |id: &SymbolId| self.modules.symbols[id.at()].variable;
                let help =
                    "write `SPECIFICATION` with the name of the formula, or `INIT` and `NEXT`";
                if root.symbols.iter().any(is_variable) {
                    let message = format!("this file does not say how `{}` behaves", root.name);
                    return wrong_config(file, end, message, help);
                }
                if let Some(name) = config.properties.first() {
                    let message = "there is no behaviour to check this for";
                    return wrong_config(file, name.span, message, help);
                }
                Ok(Behavior::None)
            }
        }
    }

    /// The definition for `name` in the `.cfg` file.
    fn rule(&mut self, name: &Name) -> Result<Rule> {
        match self.named(name)? {
            Ok(rule) => Ok(rule),
            Err(_) => self.has_value(name),
        }
    }

    /// As [`Copier::rule`] for something to check in every state or step. `None` if the file itself
    /// gives it the value `TRUE`.
    fn checked(&mut self, name: &Name) -> Result<Option<Rule>> {
        match self.named(name)? {
            Ok(rule) => Ok(Some(rule)),
            Err(value) if matches!(*value, Given::Value(Value::Bool(true))) => {
                let message = format!("`{}` is `TRUE` here", name.text);
                let diagnostic = Diagnostic::warning(name.span, message);
                self.notes.push(Problem {
                    file: self.config.name.clone(),
                    text: self.config.text.clone(),
                    diagnostic: diagnostic.with_help("so there is nothing to check"),
                });
                Ok(None)
            }
            Err(_) => self.has_value(name),
        }
    }

    fn has_value<T>(&self, name: &Name) -> Result<T> {
        let message = format!("`{}` has a value from this file", name.text);
        let help = "a formula of the model has to stand here";
        wrong_config(self.config, name.span, message, help)
    }

    /// The definition for `name`, or the value that the `.cfg` file gives it.
    fn named(&mut self, name: &Name) -> Result<std::result::Result<Rule, Rc<Given>>> {
        let root = self.root.clone();
        let (stand, takes) = match find(self.modules, root.module, &name.text) {
            Found::Symbol(id) if !self.modules.symbols[id.at()].variable => {
                (self.stand(id, &root)?, self.modules.symbols[id.at()].args)
            }
            Found::Node(node) => {
                let takes = params(self.modules, &node).len();
                (self.target(&node.0, node.1, &root, 0)?, takes)
            }
            found => {
                let Module {
                    name: module, file, ..
                } = &self.modules.modules[root.module.at()];
                let file = file.expect("the model has a file");
                let message = match found {
                    Found::Symbol(_) => format!("`{}` is a variable", name.text),
                    Found::Fact(_) => format!("`{}` is an assumption or a theorem", name.text),
                    Found::Instance => format!("`{}` is an instance of a module", name.text),
                    _ => format!("the module `{module}` has no `{}`", name.text),
                };
                let text = &self.modules.files[file.at()].text;
                let help = match text.contains("--algorithm") || text.contains("--fair algorithm") {
                    true if !text.contains("BEGIN TRANSLATION") => {
                        "run the translator of PlusCal first, which adds it to the file".to_string()
                    }
                    _ => format!("name a definition of `{module}` here"),
                };
                return wrong_config(self.config, name.span, message, help);
            }
        };
        if takes > 0 {
            let message = format!("`{}` has parameters", name.text);
            let help = "only a definition without parameters can stand here";
            return wrong_config(self.config, name.span, message, help);
        }
        let def = match stand {
            Stand::Def { def, .. } => def,
            Stand::Symbol(id) => match self.given.symbols.get(&id) {
                Some(Instead::Given(given)) => return Ok(Err(given.clone())),
                _ => unreachable!("every constant has a value"),
            },
            _ => unreachable!("nothing else stands in the root module"),
        };
        if let Some(given) = self.given_value(def) {
            return Ok(Err(given));
        }
        Ok(Ok(Rule {
            name: name.text.clone(),
            span: name.span,
            def: self.used(def),
        }))
    }

    /// The value of a definition that has one from the `.cfg` file.
    fn given_value(&self, id: CopyId) -> Option<Rc<Given>> {
        let flat = match &self.copies[id.0] {
            Copy::Used(def) => self.defs[def.at()].as_ref()?,
            Copy::Unused(copy) => match &**copy {
                Unused::Ready(flat) => flat,
                Unused::Later(..) => return None,
            },
        };
        match &flat.body {
            FlatBody::Given(given) => Some(given.clone()),
            _ => None,
        }
    }

    /// A property may also be a theorem `Spec => P`, which means `P`.
    fn property(&mut self, name: &Name, behavior: &Behavior) -> Result<Option<Rule>> {
        let root = self.root.clone();
        let (path, fact) = match find(self.modules, root.module, &name.text) {
            Found::Fact(node) => node,
            _ => return self.checked(name),
        };
        let mut context = root.clone();
        for id in path {
            context = self.context(&context, id, 0)?;
        }
        let modules = self.modules;
        let fact = &modules.defs[fact.at()];
        if let (Body::Term(_, term), Behavior::Specification(spec)) = (&fact.body, behavior) {
            if let TermKind::Op(op, parts) = &*term.kind {
                if op.name == "=>" && self.is_spec(&parts[0], spec, &context)? {
                    let place = fact.place.expect("a theorem has a place");
                    let def = self.later(
                        0,
                        name.text.clone(),
                        Vec::new(),
                        place,
                        &parts[1],
                        &context,
                        Scope::inside(None),
                    )?;
                    return Ok(Some(Rule {
                        name: name.text.clone(),
                        span: name.span,
                        def: self.used(def),
                    }));
                }
            }
        }
        let message = format!("`{}` cannot be checked as a property", name.text);
        let help = match behavior {
            Behavior::Specification(spec) => {
                format!("a theorem has to have the form `{} => …`", spec.name)
            }
            _ => "this needs a `SPECIFICATION` and a theorem that starts with it".to_string(),
        };
        wrong_config(self.config, name.span, message, help)
    }

    /// Whether `term` is the formula after `SPECIFICATION`.
    fn is_spec(&mut self, term: &Term, spec: &Rule, context: &Rc<Context>) -> Result<bool> {
        let TermKind::Use { path, def, .. } = &*term.kind else {
            return Ok(false);
        };
        let stand = self.target(&ids(path), *def, context, 0)?;
        let Stand::Def { def, .. } = stand else {
            return Ok(false);
        };
        Ok(matches!(self.copies[def.0], Copy::Used(def) if def == spec.def))
    }

    // --- limits ---

    /// `span` is in the file of [`Copier::place`].
    fn problem<T>(&self, span: Span, message: impl Into<String>, help: &str) -> Result<T> {
        self.problem_in(self.place.file, span, message, help)
    }

    fn problem_in<T>(
        &self,
        file: FileId,
        span: Span,
        message: impl Into<String>,
        help: &str,
    ) -> Result<T> {
        let file = &self.modules.files[file.at()];
        Err(Box::new(Problem {
            file: format!("{}.tla", file.name),
            text: file.text.clone(),
            diagnostic: Diagnostic::error(span, message.into()).with_help(help),
        }))
    }

    /// Takes `count` things from what the model may have. This is for everything whose size or
    /// time is not that of the text, which may be copied many times.
    fn spend(&mut self, count: usize) -> Result<()> {
        match self.left.checked_sub(count) {
            Some(left) => self.left = left,
            None => {
                let help = "copies of modules through `INSTANCE` make a model large";
                return self.problem(self.place.span, "this model is too large for Qedo", help);
            }
        }
        Ok(())
    }

    // --- what a name stands for ---

    fn add_local(&mut self, local: Local) -> Result<LocalId> {
        self.spend(1)?;
        self.locals.push(local);
        Ok(LocalId(self.locals.len() as u32 - 1))
    }

    fn new_local(&mut self, name: LocalId, scope: &Scope) -> Result<LocalId> {
        let new = self.add_local(self.modules.locals[name.at()].clone())?;
        scope.own.borrow_mut().insert(name, new);
        Ok(new)
    }

    fn new_locals(&mut self, names: &[LocalId], scope: &Scope) -> Result<Vec<LocalId>> {
        names.iter().map(|id| self.new_local(*id, scope)).collect()
    }

    /// The way through `id` after `parent`. Of the open `LET`s, only those up to `limit` are
    /// visible.
    fn context(
        &mut self,
        parent: &Rc<Context>,
        id: InstanceId,
        limit: usize,
    ) -> Result<Rc<Context>> {
        let of_let = visible(&self.let_instances, id, limit);
        let frame = of_let.unwrap_or(parent.frame);
        if let Some(context) = self.frames[frame].contexts.get(&(parent.id, id)) {
            return Ok(context.clone());
        }
        let instance = &self.modules.instances[id.at()];
        if parent.depth == MAX_INSTANCES {
            self.place = instance.place;
            let help = "a replacement in the `.cfg` file may lead back to this instance";
            return self.problem(self.place.span, TOO_MANY, help);
        }
        let around = of_let.map(|frame| self.frames[frame].names.clone());
        let mut params = match of_let {
            Some(_) => Vec::new(),
            None => parent.params.clone(),
        };
        let mut name = parent.name.to_string();
        if let Some(own) = &instance.name {
            name = format!("{name}{own}!");
        }
        self.spend(cost(&params, &name))?;
        let names = Scope::inside(around);
        params.extend(self.new_locals(&instance.params, &names)?);
        let context = Rc::new(Context {
            id: self.new_context(),
            parent: Some((parent.clone(), id)),
            module: instance.module,
            params,
            names,
            frame,
            depth: parent.depth + 1,
            name: name.into(),
        });
        let contexts = &mut self.frames[frame].contexts;
        contexts.insert((parent.id, id), context.clone());
        Ok(context)
    }

    /// What the definition `def` at the end of `path` stands for. `context` is the one of the text
    /// that uses it, and `limit` as in [`Copier::context`].
    fn target(
        &mut self,
        path: &[InstanceId],
        def: DefId,
        context: &Rc<Context>,
        limit: usize,
    ) -> Result<Stand> {
        self.spend(path.len())?;
        let node = (path.to_vec(), def);
        let instead = self.given.instead(self.modules, &node);
        match instead.map(|(instead, _)| instead).cloned() {
            None => self.plain(path, def, context, limit),
            Some(Instead::Given(given)) => Ok(self.value(def, given)),
            // As in TLC, this has the meaning that it has where the name stands: for constants and
            // variables that both modules know, that of the instance.
            Some(Instead::Node((path, def))) => {
                let stand = match self.is_like_root(context)? {
                    true => self.plain(&path, def, &self.root.clone(), 0)?,
                    false => self.plain(&path, def, context, limit)?,
                };
                self.replacements.extend(stand.copy());
                Ok(stand)
            }
        }
    }

    fn new_context(&mut self) -> usize {
        self.contexts += 1;
        self.contexts
    }

    /// The first variable of the instances around a text that is not the variable of the root
    /// module with the same name.
    fn renamed(&mut self, context: &Rc<Context>) -> Result<Option<Renamed>> {
        let Some((parent, _)) = &context.parent else {
            return Ok(None);
        };
        if let Some(known) = self.frames[context.frame].renamed.get(&context.id) {
            return Ok(known.clone());
        }
        let mut renamed = self.renamed(parent)?;
        let symbols = &self.modules.symbols;
        let ids = self.modules.modules[context.module.at()].declared();
        self.spend(ids.len())?;
        for id in ids {
            if renamed.is_none() && symbols[id.at()].variable {
                let name = &symbols[id.at()].name;
                let stand = self.stand(id, context)?;
                if !matches!(stand, Stand::Symbol(root) if symbols[root.at()].name == *name) {
                    renamed = Some((context.clone(), id));
                }
            }
        }
        let known = &mut self.frames[context.frame].renamed;
        known.insert(context.id, renamed.clone());
        Ok(renamed)
    }

    /// Refuses `ENABLED` or fairness in an instance that renames variables if the model also has a
    /// replacement with variables or steps. The replacement can name the variables of the main module
    /// next to those of the instance, on many ways: written there, as a constant, in a `WITH`. Then
    /// it is not clear which of them share a new value.
    fn unclear_steps(&self) -> Result<()> {
        let Some((place, instance, (owner, variable))) = &self.renamed_steps else {
            return Ok(());
        };
        let used = |copy: &CopyId| match self.copies[copy.0] {
            Copy::Used(def) => Some(def),
            Copy::Unused(_) => None,
        };
        let variables: HashSet<_> = self.variables.iter().filter_map(used).collect();
        let mut replacements: Vec<_> = self.replacements.iter().filter_map(used).collect();
        replacements.sort();
        let mut seen = HashSet::new();
        for replacement in replacements {
            let mut waiting = vec![replacement];
            while let Some(def) = waiting.pop() {
                if !seen.insert(def) {
                    continue;
                }
                let flat = self.def(def);
                let mut terms = Vec::new();
                if let FlatBody::Term(term) = &flat.body {
                    terms.push(term);
                }
                let mut is_constant = !variables.contains(&def);
                while let Some(term) = terms.pop() {
                    match &*term.kind {
                        TermKind::Use { def, .. } => waiting.push(*def),
                        TermKind::Symbol(id, _) if self.modules.symbols[id.at()].variable => {
                            is_constant = false;
                        }
                        // Of its arguments.
                        TermKind::Op(
                            Op {
                                name: "'" | "UNCHANGED" | "ENABLED",
                                ..
                            },
                            _,
                        )
                        | TermKind::Action { .. }
                        | TermKind::Fair { .. } => is_constant = false,
                        _ => {}
                    }
                    terms.extend(term.kind.inside());
                }
                if !is_constant {
                    let name = &self.def(replacement).name;
                    let name = parts(name).pop().unwrap_or_default();
                    let variable = self.symbol(*variable);
                    let message = format!(
                        "Qedo cannot tell what `ENABLED` or fairness means in {}",
                        self.instance(instance)
                    );
                    let help = format!(
                        "the `.cfg` file has a line with `<- {name}`, which uses variables or steps, and \
                         `{variable}` of {} is not a variable `{variable}` of the main module",
                        self.instance(owner)
                    );
                    return self.problem_in(place.file, place.span, message, &help);
                }
            }
        }
        Ok(())
    }

    fn def(&self, id: DefId) -> &Flat {
        self.defs[id.at()].as_ref().expect("all copies are done")
    }

    /// The words for the instance that `context` is for.
    fn instance(&self, context: &Context) -> String {
        let around = context.parent.as_ref().map(|(parent, _)| &parent.name);
        match around == Some(&context.name) {
            true => {
                let module = &self.modules.modules[context.module.at()].name;
                format!("the instance of `{module}`")
            }
            false => format!("the instance `{}`", context.name.trim_end_matches('!')),
        }
    }

    fn symbol(&self, id: SymbolId) -> &str {
        &self.modules.symbols[id.at()].name
    }

    /// Whether a line with `[M]` in the `.cfg` file says what stands for `node`.
    fn is_of_body(&self, node: &Node) -> bool {
        let instead = self.given.instead(self.modules, node);
        instead.is_some_and(|(_, is_of_body)| is_of_body)
    }

    /// Whether a definition of the root module means the same in `context` as in the root module.
    /// Then one copy is enough, also if it leads back to `context`.
    fn is_like_root(&mut self, context: &Rc<Context>) -> Result<bool> {
        if let Some(known) = self.frames[context.frame].like_root.get(&context.id) {
            return Ok(*known);
        }
        let modules = self.modules;
        let ids = modules.modules[self.root.module.at()].declared();
        self.spend(ids.len())?;
        let mut is_like = true;
        for id in ids {
            let here = self.stand(id, context)?;
            if !here.is_same(&self.stand(id, &self.root.clone())?) {
                is_like = false;
                break;
            }
        }
        let known = &mut self.frames[context.frame].like_root;
        known.insert(context.id, is_like);
        Ok(is_like)
    }

    fn value(&mut self, def: DefId, given: Rc<Given>) -> Stand {
        let key = Rc::as_ptr(&given);
        let new = match self.values.get(&key) {
            Some(new) => *new,
            None => {
                let new = self.shared(def, FlatBody::Given(given));
                self.values.insert(key, new);
                new
            }
        };
        Stand::Def {
            def: new,
            first: Rc::from([]),
            skip: 0,
        }
    }

    /// A definition that is the same in all contexts.
    fn shared(&mut self, def: DefId, body: FlatBody) -> CopyId {
        let def = &self.modules.defs[def.at()];
        self.add_copy(Unused::Ready(Flat {
            name: def.name.clone(),
            params: Vec::new(),
            body,
            recursive: false,
            level: Level::default(),
            place: def.place,
            source: Source::Model,
        }))
    }

    fn add_copy(&mut self, copy: Unused) -> CopyId {
        self.copies.push(Copy::Unused(Box::new(copy)));
        CopyId(self.copies.len() - 1)
    }

    /// The place of a copy in the model, which something needs now.
    fn used(&mut self, id: CopyId) -> DefId {
        let def = DefId(self.defs.len() as u32);
        match std::mem::replace(&mut self.copies[id.0], Copy::Used(def)) {
            Copy::Used(known) => {
                self.copies[id.0] = Copy::Used(known);
                return known;
            }
            Copy::Unused(copy) => match *copy {
                Unused::Ready(flat) => self.defs.push(Some(flat)),
                Unused::Later(frame, job) => {
                    self.defs.push(None);
                    self.frames[frame].defs.push(def);
                    self.frames[frame].waiting.push((def, job));
                }
            },
        }
        def
    }

    /// As [`Copier::target`], without what the `.cfg` file says about it.
    fn plain(
        &mut self,
        path: &[InstanceId],
        def: DefId,
        context: &Rc<Context>,
        limit: usize,
    ) -> Result<Stand> {
        self.spend(path.len())?;
        let modules = self.modules;
        let source = &modules.defs[def.at()];
        let own = path
            .iter()
            .map(|id| modules.instances[id.at()].params.len());
        let own: usize = own.sum();
        let (params, body) = match &source.body {
            Body::Term(params, body) => (params, body),
            Body::Standard(params) => {
                let new = match self.standard.get(&def) {
                    Some(new) => *new,
                    None => self.shared(def, FlatBody::Standard(params)),
                };
                self.standard.insert(def, new);
                return Ok(Stand::Def {
                    def: new,
                    first: Rc::from([]),
                    skip: own,
                });
            }
            Body::Proof | Body::Missing(_) => unreachable!("no name means this"),
        };
        let mut context = context.clone();
        for id in path {
            context = self.context(&context, *id, limit)?;
        }
        let of_let = match path {
            [] => visible(&self.let_defs, def, limit),
            _ => None,
        };
        let first = match of_let {
            // The parameters are visible there.
            Some(_) => &[],
            None => &context.params[..],
        };
        let stand = |def| Stand::Def {
            def,
            first: first[..first.len() - own].into(),
            skip: 0,
        };
        let frame = of_let.unwrap_or(context.frame);
        if let Some(def) = self.frames[frame].copies.get(&(context.id, def)) {
            return Ok(stand(*def));
        }
        let place = source.place.expect("only standard modules have no text");
        let names = Scope::inside(of_let.map(|frame| self.frames[frame].names.clone()));
        let mut all = first.to_vec();
        all.extend(self.new_locals(params, &names)?);
        let name = match of_let {
            Some(_) => source.name.clone(),
            None => format!("{}{}", context.name, source.name),
        };
        let new = self.later(frame, name, all, place, body, &context, names)?;
        self.frames[frame].copies.insert((context.id, def), new);
        Ok(stand(new))
    }

    /// A copy with a body that is copied when all is done that uses it.
    #[allow(clippy::too_many_arguments)]
    fn later(
        &mut self,
        frame: usize,
        name: String,
        params: Vec<LocalId>,
        place: Place,
        body: &Term,
        context: &Rc<Context>,
        names: Rc<Scope>,
    ) -> Result<CopyId> {
        self.spend(cost(&params, &name))?;
        let flat = Flat {
            name,
            params,
            body: FlatBody::Standard(&[]),
            recursive: false,
            level: Level::default(),
            place: Some(place),
            source: Source::Model,
        };
        let job = Job {
            flat,
            place,
            body: body.clone(),
            context: context.clone(),
            names,
        };
        Ok(self.add_copy(Unused::Later(frame, job)))
    }

    /// What the constant or variable `id` stands for in `context`.
    fn stand(&mut self, id: SymbolId, context: &Rc<Context>) -> Result<Stand> {
        let mut context = context;
        let mut asked = Vec::new();
        let stand = loop {
            let module = &self.modules.modules[context.module.at()];
            let id = module.same.get(&id).copied().unwrap_or(id);
            let key = (context.id, id);
            if let Some(stand) = self.frames[context.frame].stands.get(&key) {
                break stand.clone();
            }
            self.spend(1)?;
            asked.push((context.frame, key));
            let Some((parent, instance)) = &context.parent else {
                break self.at_root(id)?;
            };
            if let Some(value) = self.with(*instance).get(&id).copied() {
                break self.new_stand(id, value, context, *instance)?;
            }
            // A name of the module around this one.
            context = parent;
        };
        for (frame, key) in asked {
            self.frames[frame].stands.insert(key, stand.clone());
        }
        Ok(stand)
    }

    fn with(&mut self, id: InstanceId) -> Rc<HashMap<SymbolId, &'a Term>> {
        let instance = &self.modules.instances[id.at()];
        let with = || instance.with.iter().map(|(id, term)| (*id, term));
        let entry = self.with.entry(id);
        entry.or_insert_with(|| Rc::new(with().collect())).clone()
    }

    fn at_root(&mut self, id: SymbolId) -> Result<Stand> {
        match self.given.symbols.get(&id).cloned() {
            Some(Instead::Node((path, def))) => {
                let stand = self.plain(&path, def, &self.root.clone(), 0)?;
                self.replacements.extend(stand.copy());
                Ok(stand)
            }
            Some(Instead::Given(_)) | None => Ok(Stand::Symbol(id)),
        }
    }

    /// What `value` is in the place of `id`: a name if it is one, else a definition of its own.
    fn new_stand(
        &mut self,
        id: SymbolId,
        value: &Term,
        context: &Rc<Context>,
        instance: InstanceId,
    ) -> Result<Stand> {
        let (parent, _) = context.parent.as_ref().expect("an instance has a parent");
        let symbol = &self.modules.symbols[id.at()];
        if symbol.variable {
            if let Some((variable, stand)) = self.variable(value, parent)? {
                // `ENABLED` in a module chooses new values for its variables. Those with the same
                // variable in their place, maybe one that the module sees itself, get one each.
                let inner = self.modules.modules[context.module.at()].around.is_some();
                if !inner && self.shared_variables(context)?[&variable] == 1 {
                    return Ok(stand);
                }
            }
        } else {
            match &*value.kind {
                TermKind::Number(_) | TermKind::String(_) | TermKind::Word(_) => {
                    return Ok(Stand::Literal(value.clone()));
                }
                TermKind::Symbol(id, args) if args.is_empty() => return self.stand(*id, parent),
                TermKind::Local(id, args) if args.is_empty() => {
                    return Ok(Stand::Local(context.names.find(*id).0));
                }
                TermKind::Op(op, args) if args.is_empty() => return Ok(Stand::Op(op)),
                TermKind::Use { path, def, args }
                    if args.is_empty() && path.iter().all(|(_, args)| args.is_empty()) =>
                {
                    return self.target(&ids(path), *def, parent, context.frame);
                }
                _ => {}
            }
        }
        let mut params = context.params.clone();
        let names = Scope::inside(Some(context.names.clone()));
        let mut body = value;
        if let TermKind::Lambda(own, inner) = &*value.kind {
            params.extend(self.new_locals(own, &names)?);
            body = inner;
        }
        let place = Place {
            file: self.modules.instances[instance.at()].place.file,
            span: value.span,
        };
        let name = format!("{}{}", context.name, symbol.name);
        let def = self.later(context.frame, name, params, place, body, parent, names)?;
        if symbol.variable {
            self.variables.insert(def);
        }
        Ok(Stand::Def {
            def,
            first: context.params[..].into(),
            skip: 0,
        })
    }

    /// The variable that `value` is in `parent`, if it is no more than that.
    fn variable(
        &mut self,
        value: &Term,
        parent: &Rc<Context>,
    ) -> Result<Option<(Variable, Stand)>> {
        let id = match &*value.kind {
            TermKind::Symbol(id, _) if self.modules.symbols[id.at()].variable => *id,
            _ => return Ok(None),
        };
        let stand = self.stand(id, parent)?;
        Ok(match stand {
            Stand::Symbol(root) => Some((Variable::Root(root), stand)),
            Stand::Def { def, .. } => Some((Variable::Copy(def), stand)),
            _ => None,
        })
    }

    fn shared_variables(&mut self, context: &Rc<Context>) -> Result<Rc<HashMap<Variable, usize>>> {
        if let Some(counts) = self.frames[context.frame].shared.get(&context.id) {
            return Ok(counts.clone());
        }
        let (parent, instance) = context.parent.as_ref().expect("an instance has a parent");
        let instance = &self.modules.instances[instance.at()];
        self.spend(instance.with.len())?;
        let mut counts = HashMap::new();
        for (id, value) in &instance.with {
            if self.modules.symbols[id.at()].variable {
                if let Some((variable, _)) = self.variable(value, parent)? {
                    *counts.entry(variable).or_default() += 1;
                }
            }
        }
        let counts = Rc::new(counts);
        let shared = &mut self.frames[context.frame].shared;
        shared.insert(context.id, counts.clone());
        Ok(counts)
    }

    /// The definitions that stand for variables which the text in `context` can name, or can get in
    /// an argument from the instances around it.
    fn free(&mut self, context: &Rc<Context>) -> Result<Rc<[DefId]>> {
        if let Some(free) = self.frames[context.frame].free.get(&context.id) {
            return Ok(free.clone());
        }
        let modules = self.modules;
        let mut free = Vec::new();
        let mut known = HashSet::new();
        let mut at = context;
        while let Some((parent, _)) = &at.parent {
            let ids = &modules.modules[at.module.at()].symbols;
            self.spend(ids.len())?;
            for id in ids {
                if modules.symbols[id.at()].variable {
                    if let Stand::Def { def, .. } = self.stand(*id, at)? {
                        // `x` and `y` are the same where `x <- y`.
                        if known.insert(def) {
                            free.push(self.used(def));
                        }
                    }
                }
            }
            at = parent;
        }
        let free: Rc<[DefId]> = free.into();
        let known = &mut self.frames[context.frame].free;
        known.insert(context.id, free.clone());
        Ok(free)
    }

    // --- copies of terms ---

    /// Copies all that waits in the frame that was opened last.
    fn work(&mut self) -> Result<()> {
        while let Some((def, job)) = self.last_frame().waiting.pop() {
            let context = std::mem::replace(&mut self.context, job.context);
            let names = std::mem::replace(&mut self.names, job.names);
            let place = std::mem::replace(&mut self.place, job.place);
            let body = FlatBody::Term(self.copied(&job.body)?);
            self.defs[def.at()] = Some(Flat { body, ..job.flat });
            (self.context, self.names, self.place) = (context, names, place);
        }
        Ok(())
    }

    fn last_frame(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("the model is a frame")
    }

    fn standard_args<'b>(&self, term: &'b Term, name: &str) -> Option<&'b [Term]> {
        let TermKind::Use { def, args, .. } = &*term.kind else {
            return None;
        };
        let flat = self.defs[def.at()].as_ref()?;
        (matches!(flat.body, FlatBody::Standard(_)) && flat.name == name).then_some(args)
    }

    fn note(&mut self, span: Span, message: &str) {
        let file = &self.modules.files[self.place.file.at()];
        self.notes.push(Problem {
            file: format!("{}.tla", file.name),
            text: file.text.clone(),
            diagnostic: Diagnostic::warning(span, message),
        });
    }

    fn copied(&mut self, term: &Term) -> Result<Term> {
        if self.depth == MAX_DEPTH {
            // The definitions of a `LET` are copied inside of the ones around it. Only a replacement
            // can lead back to a `LET` that is open.
            let mut open = self.let_defs.values().chain(self.let_instances.values());
            if open.any(|frames| frames.len() > 1) {
                let help =
                    "a replacement in the `.cfg` file may lead back to the `LET` around this";
                return self.problem(term.span, TOO_MANY, help);
            }
            let help = "give a part of it a name of its own";
            return self.problem(term.span, "this is too deep inside other terms", help);
        }
        self.depth += 1;
        let mut done = Vec::new();
        for part in term.row().into_iter().rev() {
            self.spend(1)?;
            let new = match &*part.kind {
                TermKind::Op(op, operands) => {
                    let operands = done.split_off(done.len() - operands.len());
                    self.op(op, operands, part.span)?
                }
                TermKind::Index(_, args) => {
                    let base = done.pop().expect("a row has the base first");
                    let args = self.all(args)?;
                    Term::new(TermKind::Index(base, args), part.span)
                }
                TermKind::Field(_, name) => {
                    let base = done.pop().expect("a row has the base first");
                    if matches!(self.standard_args(&base,"TLCGet"),Some([arg]) if matches!(&*arg.kind,TermKind::String(s) if &**s=="config"))
                        && matches!(&**name, "worker" | "mode")
                    {
                        self.effects.insert("single_worker");
                        self.note(part.span, "Qedo imports this model for a single BFS worker");
                        let value = if &**name == "worker" {
                            TermKind::Number("1".into())
                        } else {
                            TermKind::String("bfs".into())
                        };
                        Term::new(value, part.span)
                    } else {
                        Term::new(TermKind::Field(base, name.clone()), part.span)
                    }
                }
                _ => self.other(part)?,
            };
            done.push(new);
        }
        self.depth -= 1;
        Ok(done.pop().expect("a row has a term"))
    }

    fn all(&mut self, terms: &[Term]) -> Result<Vec<Term>> {
        terms.iter().map(|term| self.copied(term)).collect()
    }

    fn op(&mut self, op: &'static Op, operands: Vec<Term>, span: Span) -> Result<Term> {
        if op.name == "\\in"
            && operands.len() == 2
            && matches!(&*operands[0].kind, TermKind::String(_))
        {
            if let TermKind::Op(domain, args) = &*operands[1].kind {
                if domain.name == "DOMAIN"
                    && args.len() == 1
                    && self.standard_args(&args[0], "IOEnv").is_some()
                {
                    self.effects.insert("empty_environment");
                    self.note(span, "Qedo uses an empty environment for IOEnv");
                    return Ok(Term::new(TermKind::Word("FALSE"), span));
                }
            }
        }
        if op.name == "ENABLED" && operands.is_empty() {
            let help = "write `LAMBDA A : ENABLED A`, or a definition with it";
            return self.problem(span, "Qedo cannot take `ENABLED` as an argument", help);
        }
        let term = Term::new(TermKind::Op(op, operands), span);
        match op.name {
            "ENABLED" => self.with_free(term),
            _ => Ok(term),
        }
    }

    /// `term` has an `ENABLED` in it, which chooses new values for the variables of its module.
    fn with_free(&mut self, body: Term) -> Result<Term> {
        let context = self.context.clone();
        if self.renamed_steps.is_none() {
            if let Some(variable) = self.renamed(&context)? {
                let span = body.span;
                let place = Place { span, ..self.place };
                self.renamed_steps = Some((place, context.clone(), variable));
            }
        }
        let defs = self.free(&context)?;
        if defs.is_empty() {
            return Ok(body);
        }
        let span = body.span;
        Ok(Term::new(TermKind::Free { defs, body }, span))
    }

    /// Copies a term that is no row.
    fn other(&mut self, term: &Term) -> Result<Term> {
        let context = self.context.clone();
        // All that are open.
        let limit = self.frames.len();
        match &*term.kind {
            TermKind::Symbol(id, args) => {
                let args = self.all(args)?;
                let stand = self.stand(*id, &context)?;
                let count = self.modules.symbols[id.at()].args;
                let takes = || vec![0; count];
                self.apply(stand, args, takes, term.span)
            }
            TermKind::Local(id, args) => {
                let (id, steps) = self.names.find(*id);
                self.spend(steps)?;
                Ok(Term::new(TermKind::Local(id, self.all(args)?), term.span))
            }
            TermKind::Use { path, def, args } => {
                self.spend(path.len())?;
                let mut all = Vec::new();
                for (_, args) in path {
                    all.extend(self.all(args)?);
                }
                let of_instances = all.len();
                all.extend(self.all(args)?);
                let mut node: Node = (ids(path), *def);
                let stand = self.target(&node.0, node.1, &context, limit)?;
                if self.is_of_body(&node) {
                    // `K <- [M] D` knows nothing of `n` in `I(n)!K`.
                    all.drain(..of_instances);
                    node.0.clear();
                }
                let modules = self.modules;
                let takes = || params(modules, &node);
                self.apply(stand, all, takes, term.span)
            }
            TermKind::If([test, yes, no]) => {
                let condition = self.copied(test)?;
                if matches!(&*condition.kind, TermKind::Word("FALSE"))
                    && !matches!(&*test.kind, TermKind::Word("FALSE"))
                {
                    return self.copied(no);
                }
                Ok(Term::new(
                    TermKind::If([condition, self.copied(yes)?, self.copied(no)?]),
                    term.span,
                ))
            }
            TermKind::Except { changes, .. } => {
                let steps = changes.iter().map(|change| change.path.len());
                self.spend(steps.sum())?;
                Ok(Term::new(term.kind.map(self)?, term.span))
            }
            TermKind::Let {
                defs,
                instances,
                body,
            } => self.open_let(defs, instances, body, term.span),
            TermKind::Fair { .. } => {
                let kind = term.kind.map(self)?;
                self.with_free(Term::new(kind, term.span))
            }
            kind => Ok(Term::new(kind.map(self)?, term.span)),
        }
    }

    fn open_let(
        &mut self,
        defs: &[DefId],
        instances: &[InstanceId],
        body: &Term,
        span: Span,
    ) -> Result<Term> {
        let frame = self.frames.len();
        self.frames.push(Frame {
            names: self.names.clone(),
            ..Frame::default()
        });
        for id in defs {
            self.spend(1)?;
            self.let_defs.entry(*id).or_default().push(frame);
        }
        for id in instances {
            self.spend(1)?;
            self.let_instances.entry(*id).or_default().push(frame);
        }
        let body = self.copied(body)?;
        self.work()?;
        for id in defs {
            self.let_defs.entry(*id).or_default().pop();
        }
        for id in instances {
            self.let_instances.entry(*id).or_default().pop();
        }
        let frame = self.frames.pop().expect("it was opened above");
        if frame.defs.is_empty() {
            return Ok(body);
        }
        let kind = TermKind::Let {
            defs: frame.defs.into(),
            instances: Rc::from([]),
            body,
        };
        Ok(Term::new(kind, span))
    }

    /// `stand` with arguments. Where it is an argument itself, there are none, although it takes
    /// some: `takes` says for each how many arguments that takes.
    fn apply(
        &mut self,
        stand: Stand,
        mut args: Vec<Term>,
        takes: impl FnOnce() -> Vec<usize>,
        span: Span,
    ) -> Result<Term> {
        let (def, first, skip) = match stand {
            Stand::Symbol(id) => return Ok(Term::new(TermKind::Symbol(id, args), span)),
            Stand::Local(id) => return Ok(Term::new(TermKind::Local(id, args), span)),
            Stand::Literal(term) => return Ok(Term { span, ..term }),
            Stand::Op(op) => return self.op(op, args, span),
            Stand::Def { def, first, skip } => (def, first, skip),
        };
        let mut locals = Vec::new();
        // A value from the `.cfg` file is no operator.
        let is_plain = first.is_empty() && skip == 0 && self.given_value(def).is_none();
        if args.is_empty() && !is_plain {
            for takes in takes() {
                let local = self.add_local(Local {
                    name: "".into(),
                    args: takes,
                    place: Place {
                        file: self.place.file,
                        span,
                    },
                })?;
                locals.push(local);
                args.push(Term::new(TermKind::Local(local, Vec::new()), span));
            }
        }
        self.spend(first.len())?;
        let local = |id: &LocalId| Term::new(TermKind::Local(*id, Vec::new()), span);
        let first = first.iter().map(local);
        let kind = TermKind::Use {
            path: Vec::new(),
            def: self.used(def),
            args: first.chain(args.into_iter().skip(skip)).collect(),
        };
        let term = Term::new(kind, span);
        if matches!(self.standard_args(&term,"TLCGet"),Some([arg]) if matches!(&*arg.kind,TermKind::String(s) if &**s=="-Dtlc2.tool.impl.Tool.cdot"))
        {
            self.effects.insert("composition_enabled");
            return Ok(Term::new(TermKind::String("true".into()), span));
        }
        if self.standard_args(&term, "RandomElement").is_some() {
            self.note(
                span,
                "RandomElement uses a reproducible sample. A check covers only the sampled values.",
            );
        }
        if locals.is_empty() {
            return Ok(term);
        }
        Ok(Term::new(TermKind::Lambda(locals, term), span))
    }
}

impl Change for Copier<'_> {
    type Error = Box<Problem>;

    fn term(&mut self, term: &Term) -> Result<Term> {
        self.copied(term)
    }

    fn bind(&mut self, name: LocalId) -> Result<LocalId> {
        let names = self.names.clone();
        self.new_local(name, &names)
    }
}

/// What a copy with these parameters and this name takes from the limit.
fn cost(params: &[LocalId], name: &str) -> usize {
    1 + params.len() + name.len() / 8
}

fn ids(path: &[(InstanceId, Vec<Term>)]) -> Vec<InstanceId> {
    path.iter().map(|(id, _)| *id).collect()
}

/// The last open `LET` up to `limit` that has `id`.
fn visible<T: std::hash::Hash + Eq>(
    open: &HashMap<T, Vec<usize>>,
    id: T,
    limit: usize,
) -> Option<usize> {
    let frames = open.get(&id)?;
    frames.iter().copied().rfind(|frame| *frame <= limit)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scopes_on_the_way_to_a_name() {
        let outer = Scope::inside(None);
        outer.own.borrow_mut().insert(LocalId(1), LocalId(7));
        assert_eq!(outer.find(LocalId(1)), (LocalId(7), 0));
        let inner = Scope::inside(Some(Scope::inside(Some(outer))));
        assert_eq!(inner.find(LocalId(1)), (LocalId(7), 2));
    }

    /// Eight letters of a name take as much from the limit as a parameter.
    #[test]
    fn cost_of_a_copy() {
        assert_eq!(cost(&[], ""), 1);
        assert_eq!(cost(&[LocalId(0), LocalId(1)], &"n".repeat(80)), 13);
    }
}
