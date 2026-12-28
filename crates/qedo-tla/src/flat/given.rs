//! Finds what each line under `CONSTANTS` is about, with the mistakes that TLC finds there.

use super::*;
use crate::ast::Name;
use crate::cfg::{Assign, To};
use std::collections::{HashMap, HashSet};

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
    pub bodies: HashMap<DefId, Instead>,
    pub notes: Vec<Problem>,
}

/// What a line of the file is about.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Target {
    Symbol(SymbolId),
    Node(Node),
    Body(DefId),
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
    let mut parts = name.split('!').peekable();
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
    /// What is on the left of a `<-`.
    replaced: HashSet<Target>,
}

pub fn read(root: ModuleId, modules: &Modules, config: &Config, file: &File) -> Result<AllGiven> {
    let mut reader = Reader {
        root,
        modules,
        file,
        out: AllGiven::default(),
        replaced: HashSet::new(),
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
    for line in &config.constants {
        if let To::Definition(_) = line.to {
            if let Some(target) = reader.target(line)? {
                reader.replaced.insert(target);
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
            Target::Body(def) => self.out.bodies.insert(def, instead),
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
            (Found::Node((_, def)), Some(_)) => return Ok(Some(Target::Body(def))),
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
            Target::Body(def) => params(self.modules, &(Vec::new(), *def)),
        }
    }

    /// The value from all lines with `=` for `target`.
    fn given(&self, target: &Target, lines: &[&Assign]) -> Result<Given> {
        let count = self.params(target).len();
        let mut table = Vec::new();
        for line in lines {
            let To::Value(value) = &line.to else {
                continue;
            };
            if line.args.is_empty() && lines.len() == 1 {
                return Ok(Given::Value(value.clone()));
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
        Ok(Given::Table(table))
    }

    fn is_not_replaced(&self, name: &Name, target: &Target) -> Result<()> {
        if !self.replaced.contains(target) {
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
                self.is_not_replaced(to, &Target::Body(node.1))?;
                let given = self.out.nodes.get(&node);
                let given = match given.or_else(|| self.out.bodies.get(&node.1)) {
                    Some(Instead::Given(given)) => Instead::Given(given.clone()),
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
