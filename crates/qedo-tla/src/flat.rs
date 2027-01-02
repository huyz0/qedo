//! Makes one flat model of a TLA+ module, all that it uses, and its `.cfg` file.
//!
//! In [`Spec`] there are no modules and no instances: a definition that an `INSTANCE` brings is a
//! copy in which the constants and variables of its module are replaced. What the `.cfg` file says
//! about constants and definitions is applied. As in TLC, a replacement such as `K <- D` goes
//! first, and then `D` takes the place of `K` inside every copy.

mod compose;
mod copy;
pub(crate) mod cycles;
mod given;
mod levels;

pub(crate) use levels::row;
pub use levels::Levels;

use crate::cfg::{Config, Value};
use crate::names::*;
use qedo_core::diagnostic::Diagnostic;
use qedo_core::span::Span;
use std::rc::Rc;

/// A model in which every name means a constant, a variable, a definition of [`Spec::defs`], a
/// parameter or a bound name. In its terms, [`TermKind::Use`] has no instances and [`DefId`] is a
/// place in [`Spec::defs`]. A `LET` has the copies that it needs, in no fixed order. No two places
/// bind the same [`LocalId`], but for the parameters of an instance: they come first in all
/// definitions that are copied out of it.
#[derive(Debug, Default)]
pub struct Spec {
    pub files: Vec<File>,
    pub symbols: Vec<Symbol>,
    pub locals: Vec<Local>,
    /// The definitions that the model needs.
    pub defs: Vec<Flat>,
    /// The constants that have a value, and which. One that `K <- D` replaces is here only if `D` has a
    /// value from the `.cfg` file itself.
    pub constants: Vec<(SymbolId, Rc<Given>)>,
    pub variables: Vec<SymbolId>,
    pub assumes: Vec<DefId>,
    pub behavior: Behavior,
    pub invariants: Vec<Rule>,
    pub properties: Vec<Rule>,
    pub constraints: Vec<Rule>,
    pub action_constraints: Vec<Rule>,
    pub postconditions: Vec<Rule>,
    pub view: Option<Rule>,
    pub symmetry: Option<Rule>,
    pub alias: Option<Rule>,
    /// Whether a state without a next one is a mistake.
    pub check_deadlock: bool,
    /// Things to know that are no mistakes.
    pub notes: Vec<Problem>,
    /// Assumptions made when replacing TLC calls.
    pub effects: std::collections::BTreeSet<&'static str>,
}

/// Which behaviours the model has.
#[derive(Debug, Default)]
pub enum Behavior {
    /// The `.cfg` file names none, and the model has no variables. Then TLC checks only the
    /// assumptions, and the invariants as if they were some.
    #[default]
    None,
    /// `SPECIFICATION`
    Specification(Rule),
    /// `INIT` and `NEXT`
    InitNext(Rule, Rule),
}

/// A name in the `.cfg` file and what it means.
#[derive(Clone, Debug)]
pub struct Rule {
    pub name: String,
    /// Where it stands in the `.cfg` file.
    pub span: Span,
    pub def: DefId,
}

/// A definition of the flat model.
#[derive(Debug)]
pub struct Flat {
    /// The name with its instances, such as `I!J!F`. Several copies may have the same one.
    pub name: String,
    /// Those of the instances come first.
    pub params: Vec<LocalId>,
    pub body: FlatBody,
    /// Whether it uses itself, maybe through others.
    pub recursive: bool,
    /// What it speaks of when its parameters, and those of the definitions around it, are constant.
    pub level: Level,
    pub place: Option<Place>,
    pub source: Source,
}

/// Where a definition is from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    /// [`flatten`] made it.
    Model,
    /// A copy of this one, which is from the model, made to write out what is around it.
    Copy(DefId),
    /// An argument of a definition that was written out. It has the name of the parameter.
    Argument,
}

/// What a term speaks of. A higher one includes the lower ones.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Level {
    #[default]
    Constant,
    /// It depends on the variables, as `v = 1`.
    State,
    /// It depends on the variables before and after a step, as `v' = v + 1`.
    Step,
    /// It is about a whole behaviour, as `[]Inv`.
    Behavior,
}

impl Level {
    fn words(self) -> &'static str {
        match self {
            Level::Constant => "a constant",
            Level::State => "something that depends on variables",
            Level::Step => "something about a step",
            Level::Behavior => "a formula about behaviours",
        }
    }

    /// How to see that a term has this level.
    fn signs(self) -> &'static str {
        match self {
            Level::Constant => "it uses no variables",
            Level::State => "it uses variables, maybe through a definition",
            Level::Step => "it has a `'`, `UNCHANGED` or `[…]_v`, maybe through a definition",
            Level::Behavior => {
                "it has `[]`, `<>`, fairness or the like, maybe through a definition"
            }
        }
    }
}

#[derive(Debug)]
pub enum FlatBody {
    Term(Term),
    /// An operator of a standard module, by its name in [`Flat::name`]. For each argument, how many
    /// arguments that takes. It has no `params`.
    Standard(&'static [usize]),
    /// What the `.cfg` file gives a definition. It has no `params`.
    Given(Rc<Given>),
}

/// What the `.cfg` file gives a constant or a definition.
#[derive(Clone, Debug)]
pub enum Given {
    /// `N = 3`. An operator has this value for all arguments.
    Value(Value),
    /// `F(1, 2) = 3`, for each line. Other arguments are a mistake where they are used.
    Table(Vec<(Vec<Value>, Value)>),
}

/// The mistake is in a box, so that the functions that copy a term need little stack.
type Result<T> = std::result::Result<T, Box<Problem>>;

/// Makes the flat model of the module `root`. `file` is the `.cfg` file that `config` comes from.
pub fn flatten(
    root: ModuleId,
    modules: Modules,
    config: &Config,
    file: &File,
) -> std::result::Result<Spec, Problem> {
    let given = given::read(root, &modules, config, file).map_err(|problem| *problem)?;
    let spec = copy::spec(root, &modules, given, config, file);
    let (mut spec, replacements) = spec.map_err(|problem| *problem)?;
    let mut notes = modules.notes;
    notes.append(&mut spec.notes);
    let mut spec = Spec {
        files: modules.files,
        symbols: modules.symbols,
        notes,
        ..spec
    };
    cycles::mark(&mut spec.defs);
    levels::find(&mut spec).map_err(|problem| *problem)?;
    compose::expand(&mut spec)?;
    levels::check(&spec, &replacements, file).map_err(|problem| *problem)?;
    Ok(spec)
}

/// A mistake in the `.cfg` file.
fn wrong_config<T>(
    file: &File,
    span: Span,
    message: impl Into<String>,
    help: impl Into<String>,
) -> Result<T> {
    Err(Box::new(Problem {
        file: file.name.clone(),
        text: file.text.clone(),
        diagnostic: Diagnostic::error(span, message).with_help(help),
    }))
}
