//! Finds what each line under `CONSTANTS` is about, with the mistakes that TLC finds there.

use super::*;
use crate::ast::Name;
use crate::cfg::{Assign, To};
use std::collections::{BTreeMap, HashMap, HashSet};

/// The way to a definition: the instances, and the definition. TLC tells `K` and `I!K` apart by
/// this.
pub type Node = (Vec<InstanceId>, DefId);

/// What takes the place of a constant or a definition.
#[derive(Clone, Debug)]
pub enum Instead {
    Given(Rc<Given>),
    /// `K <- D`
    Node(Node),
}

#[derive(Default)]
pub struct AllGiven {
    pub symbols: HashMap<SymbolId, Instead>,
    pub nodes: HashMap<Node, Instead>,
    /// `K <- [M] D`: this holds for the definition in `M` on whatever way it is used.
    /// But `M` may get it from a module that has constants or variables, by an `INSTANCE` without a
    /// name. Then it is only for uses through that instance: the key has these instances.
    pub bodies: HashMap<DefId, HashMap<Vec<InstanceId>, Instead>>,
    pub notes: Vec<Problem>,
}

/// What a line of the file is about.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Target {
    Symbol(SymbolId),
    Node(Node),
    /// The path has only the instances that count for [`AllGiven::bodies`].
    Body(Node),
}

impl AllGiven {
    /// What the `.cfg` file says about `node`, and whether a line with `[M]` does.
    pub fn instead(&self, modules: &Modules, node: &Node) -> Option<(&Instead, bool)> {
        if let Some(instead) = self.nodes.get(node) {
            return Some((instead, false));
        }
        let lines = self.bodies.get(&node.1)?;
        Some((longest(lines, &counting(modules, node))?, true))
    }
}

/// What `lines` has for the longest end of `path`.
fn longest<'a, T>(lines: &'a HashMap<Vec<InstanceId>, T>, path: &[InstanceId]) -> Option<&'a T> {
    (0..=path.len()).find_map(|start| lines.get(&path[start..]))
}

/// The instances of a path that make another definition for TLC. An `INSTANCE` without a name does
/// if both its module and the one with the definition have constants or variables. One with a name
/// does if its module has some, or if it is itself inside an instance that counts.
fn counting(modules: &Modules, (path, def): &Node) -> Vec<InstanceId> {
    let has_symbols = |module: ModuleId| !modules.modules[module.at()].symbols.is_empty();
    let mut home = modules.defs[def.at()].module;
    let mut key = Vec::new();
    // How many of `key` are left without the outer ones that do not count.
    let mut length = 0;
    for id in path.iter().rev() {
        let instance = &modules.instances[id.at()];
        let is_named = instance.name.is_some();
        let counts = has_symbols(instance.module) && (is_named || has_symbols(home));
        if counts || is_named {
            key.push(*id);
        }
        if counts {
            length = key.len();
        }
        if is_named {
            home = instance.home;
        }
    }
    key.truncate(length);
    key.reverse();
    key
}

/// The parts of a name such as `I!K`. The operator `!!` is one name.
pub fn parts(name: &str) -> Vec<&str> {
    match name.strip_suffix("!!") {
        Some("") => vec!["!!"],
        Some(instances) => {
            let mut parts: Vec<_> = instances.trim_end_matches('!').split('!').collect();
            parts.push("!!");
            parts
        }
        None => name.split('!').collect(),
    }
}

/// What a name in the `.cfg` file means.
pub enum Found {
    Symbol(SymbolId),
    Node(Node),
    /// An assumption or a theorem.
    Fact(Node),
    Instance,
    Nothing,
}

/// Finds `name`, which may be `I!K`, in `module`.
pub fn find(modules: &Modules, module: ModuleId, name: &str) -> Found {
    let mut module = &modules.modules[module.at()];
    let mut path = Vec::new();
    let mut parts = parts(name).into_iter().peekable();
    while let Some(part) = parts.next() {
        let is_last = parts.peek().is_none();
        // What is `LOCAL` can be named in its own module only.
        let entry = module.names.get(part);
        let entry = entry.filter(|entry| path.is_empty() || !entry.local);
        match entry.map(|entry| &entry.meaning) {
            Some(Meaning::Symbol(id)) if path.is_empty() && is_last => return Found::Symbol(*id),
            Some(Meaning::Def(through, def)) if is_last => {
                path.extend(through);
                let node = (path, *def);
                return match modules.defs[def.at()].fact {
                    true => Found::Fact(node),
                    false => Found::Node(node),
                };
            }
            Some(Meaning::Instance(through, id)) => {
                path.extend(through);
                path.push(*id);
                module = &modules.modules[modules.instances[id.at()].module.at()];
            }
            _ => return Found::Nothing,
        }
    }
    Found::Instance
}

/// For each argument, with those of the instances first, how many arguments that takes.
pub fn params(modules: &Modules, (path, def): &Node) -> Vec<usize> {
    let mut locals: Vec<&LocalId> = Vec::new();
    for id in path {
        locals.extend(&modules.instances[id.at()].params);
    }
    let mut more = Vec::new();
    match &modules.defs[def.at()].body {
        Body::Term(params, _) => locals.extend(params),
        Body::Standard(params) => more.extend(*params),
        Body::Proof | Body::Missing(_) => {}
    }
    let args = locals.iter().map(|id| modules.locals[id.at()].args);
    args.chain(more).collect()
}

struct Reader<'a> {
    root: ModuleId,
    modules: &'a Modules,
    file: &'a File,
    out: AllGiven,
    /// What is on the left of a `<-`, but for names in `[M]`.
    replaced: HashSet<Target>,
    replaced_bodies: HashMap<DefId, HashMap<Vec<InstanceId>, ()>>,
}

pub fn read(root: ModuleId, modules: &Modules, config: &Config, file: &File) -> Result<AllGiven> {
    let mut reader = Reader {
        root,
        modules,
        file,
        out: AllGiven::default(),
        replaced: HashSet::new(),
        replaced_bodies: HashMap::new(),
    };
    // TLC reads all `=` first, and `<-` wins over them.
    let mut values: Vec<(Target, Vec<&Assign>)> = Vec::new();
    let mut places: HashMap<Target, usize> = HashMap::new();
    for line in &config.constants {
        if let To::Value(_) = line.to {
            if let Some(target) = reader.target(line)? {
                let place = *places.entry(target.clone()).or_insert(values.len());
                if place == values.len() {
                    values.push((target, Vec::new()));
                }
                values[place].1.push(line);
            }
        }
    }
    for (target, lines) in values {
        let given = reader.given(&target, &lines)?;
        reader.put(target, Instead::Given(Rc::new(given)));
    }
    let mut known = HashMap::new();
    for line in &config.constants {
        if let To::Definition(to) = &line.to {
            if let Some(target) = reader.target(line)? {
                if *known.entry(target.clone()).or_insert(&to.text) != &to.text {
                    return reader.twice(line);
                }
                if let Target::Body((path, def)) = target {
                    let lines = reader.replaced_bodies.entry(def).or_default();
                    lines.insert(path, ());
                } else {
                    reader.replaced.insert(target);
                }
            }
        }
    }
    for line in &config.constants {
        if let To::Definition(name) = &line.to {
            reader.replace(line, name)?;
        }
    }
    reader.all_constants()?;
    Ok(reader.out)
}

impl Reader<'_> {
    fn put(&mut self, target: Target, instead: Instead) {
        match target {
            Target::Symbol(id) => self.out.symbols.insert(id, instead),
            Target::Node(node) => self.out.nodes.insert(node, instead),
            Target::Body((path, def)) => {
                let lines = self.out.bodies.entry(def).or_default();
                lines.insert(path, instead)
            }
        };
    }

    fn name_of(&self, id: ModuleId) -> &str {
        &self.modules.modules[id.at()].name
    }

    /// What `line` is about. TLC ignores a `=` for a name that is not there.
    fn target(&mut self, line: &Assign) -> Result<Option<Target>> {
        let name = &line.name;
        let module = match &line.module {
            None => self.root,
            Some(module) => {
                let modules = &self.modules.modules;
                let has_name = |of: &Module| of.name == module.text;
                let is_it = |of: &Module| has_name(of) && of.around.is_none();
                match modules.iter().position(is_it) {
                    Some(at) => ModuleId(at as u32),
                    None => {
                        let message = match modules.iter().any(has_name) {
                            true => format!("the module `{}` is inside another one", module.text),
                            false => format!("the model uses no module `{}`", module.text),
                        };
                        let help = "name a module that has its own file";
                        return self.no_target(line, module.span, message, help);
                    }
                }
            }
        };
        let of = self.name_of(module);
        let message = match (find(self.modules, module, &name.text), &line.module) {
            (Found::Symbol(id), None) if !self.modules.symbols[id.at()].variable => {
                return Ok(Some(Target::Symbol(id)));
            }
            (Found::Node(node), None) => return Ok(Some(Target::Node(node))),
            (Found::Node((path, def)), Some(_)) => {
                let node = (path, def);
                let node = (counting(self.modules, &node), def);
                return Ok(Some(Target::Body(node)));
            }
            (Found::Symbol(id), _) if self.modules.symbols[id.at()].variable => {
                format!("`{}` is a variable", name.text)
            }
            (Found::Symbol(_), _) => {
                format!(
                    "`{}` is a constant of `{of}`, so `[{of}]` cannot stand here",
                    name.text
                )
            }
            (Found::Fact(_), _) => format!("`{}` is an assumption or a theorem", name.text),
            (Found::Instance, _) => format!("`{}` is an instance of a module", name.text),
            (Found::Nothing, _) => format!("the module `{of}` has no `{}`", name.text),
        };
        let help = "only a constant or a definition can be replaced";
        self.no_target(line, name.span, message, help)
    }

    fn no_target(
        &mut self,
        line: &Assign,
        span: Span,
        message: String,
        help: &str,
    ) -> Result<Option<Target>> {
        if let To::Definition(_) = line.to {
            return wrong_config(self.file, span, message, help);
        }
        let diagnostic = Diagnostic::warning(span, message);
        self.out.notes.push(Problem {
            file: self.file.name.clone(),
            text: self.file.text.clone(),
            diagnostic: diagnostic.with_help("this line has no effect"),
        });
        Ok(None)
    }

    /// How many arguments each argument of `target` takes.
    fn params(&self, target: &Target) -> Vec<usize> {
        match target {
            Target::Symbol(id) => vec![0; self.modules.symbols[id.at()].args],
            Target::Node(node) => params(self.modules, node),
            Target::Body((_, def)) => params(self.modules, &(Vec::new(), *def)),
        }
    }

    /// The value from all lines with `=` for `target`.
    fn given(&self, target: &Target, lines: &[&Assign]) -> Result<Given> {
        let count = self.params(target).len();
        let mut table = Vec::new();
        // Without arguments for all of them.
        let mut whole = None;
        let mut known = BTreeMap::new();
        for line in lines {
            let To::Value(value) = &line.to else {
                continue;
            };
            let is_whole = line.args.is_empty();
            let args: Vec<_> = line.args.iter().map(Value::sorted).collect();
            let sorted = value.sorted();
            let is_other = *known.entry(args).or_insert_with(|| sorted.clone()) != sorted;
            if is_other || is_whole && !table.is_empty() || !is_whole && whole.is_some() {
                return self.twice(line);
            }
            if is_whole {
                whole = whole.or(Some(value));
                continue;
            }
            if line.args.len() != count {
                let message = format!(
                    "`{}` takes {}, not {}",
                    line.name.text,
                    arguments(count),
                    line.args.len()
                );
                let help = "all lines for it need the same number of arguments";
                return wrong_config(self.file, line.span, message, help);
            }
            table.push((line.args.clone(), value.clone()));
        }
        if let Some(value) = whole {
            return Ok(Given::Value(value.clone()));
        }
        Ok(Given::Table(table))
    }

    /// The same line twice is a mistake that [`crate::cfg`] finds. These have another module in `[M]`.
    fn twice<T>(&self, line: &Assign) -> Result<T> {
        let message = format!("this file says already what `{}` is", line.name.text);
        let help = "another module in `[…]` has the same definition";
        wrong_config(self.file, line.span, message, help)
    }

    fn is_not_replaced(&self, name: &Name, target: &Target) -> Result<()> {
        let mut is_replaced = self.replaced.contains(target);
        if let Target::Node(node) = target {
            if let Some(lines) = self.replaced_bodies.get(&node.1) {
                is_replaced |= longest(lines, &counting(self.modules, node)).is_some();
            }
        }
        if !is_replaced {
            return Ok(());
        }
        let message = format!("`{}` is replaced itself", name.text);
        let help = "a replacement cannot use a name that another line replaces";
        wrong_config(self.file, name.span, message, help)
    }

    /// `K <- D`
    fn replace(&mut self, line: &Assign, to: &Name) -> Result<()> {
        let Some(target) = self.target(line)? else {
            return Ok(());
        };
        let (instead, takes) = match find(self.modules, self.root, &to.text) {
            Found::Symbol(id) if !self.modules.symbols[id.at()].variable => {
                self.is_not_replaced(to, &Target::Symbol(id))?;
                let takes = vec![0; self.modules.symbols[id.at()].args];
                let Some(Instead::Given(given)) = self.out.symbols.get(&id) else {
                    return Err(self.no_value(id));
                };
                (Instead::Given(given.clone()), takes)
            }
            Found::Node(node) => {
                let takes = params(self.modules, &node);
                self.is_not_replaced(to, &Target::Node(node.clone()))?;
                let given = match self.out.instead(self.modules, &node) {
                    Some((Instead::Given(given), _)) => Instead::Given(given.clone()),
                    _ => Instead::Node(node),
                };
                (given, takes)
            }
            found => {
                let root = self.name_of(self.root);
                let message = match found {
                    Found::Symbol(_) => format!("`{}` is a variable", to.text),
                    Found::Fact(_) => format!("`{}` is an assumption or a theorem", to.text),
                    Found::Instance => format!("`{}` is an instance of a module", to.text),
                    _ => format!("the module `{root}` has no `{}`", to.text),
                };
                let help = format!("name a definition of `{root}`; for a value, write `=`");
                return wrong_config(self.file, to.span, message, help);
            }
        };
        let expected = self.params(&target);
        if takes != expected {
            let message = if takes.len() == expected.len() {
                let (left, right) = (&line.name.text, &to.text);
                format!("the arguments of `{left}` and `{right}` are not of the same kind")
            } else {
                format!(
                    "`{}` takes {}, but `{}` takes {}",
                    line.name.text,
                    arguments(expected.len()),
                    to.text,
                    arguments(takes.len())
                )
            };
            let help = "both need the same arguments";
            return wrong_config(self.file, line.span, message, help);
        }
        self.put(target, instead);
        Ok(())
    }

    /// Whether every constant has a value.
    fn all_constants(&self) -> Result<()> {
        for id in &self.modules.modules[self.root.at()].symbols {
            if !self.modules.symbols[id.at()].variable && !self.out.symbols.contains_key(id) {
                return Err(self.no_value(*id));
            }
        }
        Ok(())
    }

    fn no_value(&self, id: SymbolId) -> Box<Problem> {
        let symbol = &self.modules.symbols[id.at()];
        let file = &self.modules.files[symbol.place.file.at()];
        let config = &self.file.name;
        let help = format!("write `CONSTANT {} = …` in `{config}`", symbol.name);
        let message = format!("the constant `{}` has no value", symbol.name);
        Box::new(Problem {
            file: format!("{}.tla", file.name),
            text: file.text.clone(),
            diagnostic: Diagnostic::error(symbol.place.span, message).with_help(help),
        })
    }
}

fn arguments(count: usize) -> String {
    match count {
        0 => "no arguments".to_string(),
        1 => "1 argument".to_string(),
        _ => format!("{count} arguments"),
    }
}
