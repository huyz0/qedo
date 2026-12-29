//! Finds what every name in a module means, over all the modules that it uses.
//!
//! [`resolve`] reads the root module and the ones it extends or makes instances of. In the result
//! every use of a name points at its declaration or definition. Nothing is copied for `INSTANCE`,
//! and the `.cfg` file plays no part yet: it can still change what a name means.

pub mod library;
mod scope;
pub mod standard;
mod term;

use crate::ops::Op;
use qedo_core::diagnostic::Diagnostic;
use qedo_core::span::Span;
use std::collections::HashMap;
use std::rc::Rc;

pub use scope::{resolve, resolve_as_written};

macro_rules! ids {
    ($($(#[$doc:meta])* $name:ident,)*) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);

        impl $name {
            pub fn at(self) -> usize {
                self.0 as usize
            }
        }
    )*};
}

ids! {
    /// A text in [`Modules::files`].
    FileId,
    /// A module in [`Modules::modules`].
    ModuleId,
    /// A definition in [`Modules::defs`].
    DefId,
    /// A constant or variable in [`Modules::symbols`].
    SymbolId,
    /// A parameter or bound name in [`Modules::locals`].
    LocalId,
    /// An `INSTANCE` in [`Modules::instances`].
    InstanceId,
}

/// A mistake and the file it is in.
#[derive(Clone, Debug)]
pub struct Problem {
    /// The name of the file, with its ending.
    pub file: String,
    pub text: Rc<str>,
    pub diagnostic: Diagnostic,
}

impl Problem {
    pub fn render(&self) -> String {
        format!("{}: {}", self.file, self.diagnostic.render(&self.text))
    }
}

/// All modules that the root module uses, with every name resolved.
#[derive(Debug, Default)]
pub struct Modules {
    pub files: Vec<File>,
    pub modules: Vec<Module>,
    pub defs: Vec<Def>,
    pub symbols: Vec<Symbol>,
    pub locals: Vec<Local>,
    pub instances: Vec<Instance>,
    /// Things to know that are no mistakes.
    pub notes: Vec<Problem>,
}

impl Modules {
    /// Whether there is something in `module` or around it that an `INSTANCE` could replace.
    pub fn has_symbols(&self, module: ModuleId) -> bool {
        // SANY looks at `module` alone. Then TLC fails for a definition that uses a constant of
        // the module around it.
        let module = &self.modules[module.at()];
        !module.symbols.is_empty() || module.around.is_some_and(|around| self.has_symbols(around))
    }
}

#[derive(Debug, Default)]
pub struct File {
    pub name: String,
    pub text: Rc<str>,
    /// What the model has, where Qedo reads other definitions.
    pub as_written: Option<Rc<str>>,
}

impl File {
    /// The number of the line in the file of the model.
    pub fn line(&self, span: Span) -> usize {
        let (text, span) = match &self.as_written {
            Some(text) => (text, library::place_before(&self.name, text, span)),
            None => (&self.text, span),
        };
        text[..span.range().start].matches('\n').count() + 1
    }
}

#[derive(Debug)]
pub struct Module {
    pub name: String,
    /// `None` for a standard module, which Qedo knows itself.
    pub file: Option<FileId>,
    /// What the names of this module mean, also those from modules that it extends.
    pub names: HashMap<String, Entry>,
    /// The modules inside this one, also those inside the ones that it extends.
    pub inner: HashMap<String, ModuleId>,
    /// The module around this one.
    pub around: Option<ModuleId>,
    /// The constants and variables, in the order of their declarations.
    pub symbols: Vec<SymbolId>,
    /// Extended modules may declare the same constant or variable. For each one that is not in
    /// `symbols`, the one that it stands for, which is.
    pub same: HashMap<SymbolId, SymbolId>,
    /// The assumptions of this module and of all that it extends.
    pub assumes: Vec<DefId>,
}

impl Module {
    /// The constants and variables with all their declarations, in a fixed order. A text of an
    /// extended module names the declaration that it sees.
    pub fn declared(&self) -> Vec<SymbolId> {
        let mut same: Vec<_> = self.same.keys().copied().collect();
        same.sort();
        [self.symbols.clone(), same].concat()
    }
}

/// What a name means, where it is visible.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub meaning: Meaning,
    /// Declared with `LOCAL`, so that other modules do not see it.
    pub local: bool,
    /// A module that comes with Qedo only passes it on from another one. Not all versions of these
    /// modules do that, so any other meaning of the name goes first.
    pub passed: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Meaning {
    Symbol(SymbolId),
    Local(LocalId),
    /// A definition, and the instances without a name through which it came here. Two uses mean
    /// the same to a `.cfg` file only if both parts are equal.
    Def(Vec<InstanceId>, DefId),
    /// `I` in `I == INSTANCE M`.
    Instance(Vec<InstanceId>, InstanceId),
}

/// A constant or a variable.
#[derive(Clone, Debug)]
pub struct Symbol {
    pub name: String,
    /// How many arguments a constant takes: 1 for `CONSTANT F(_)`.
    pub args: usize,
    pub variable: bool,
    pub place: Place,
}

/// A parameter or a bound name.
#[derive(Clone, Debug)]
pub struct Local {
    /// Empty for the arguments of `I!F` where that stands for an operator and `I` has parameters.
    /// Then `I!F` is written as a `LAMBDA`.
    pub name: Rc<str>,
    pub args: usize,
    pub place: Place,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Place {
    pub file: FileId,
    pub span: Span,
}

#[derive(Debug)]
pub struct Def {
    pub name: String,
    pub body: Body,
    /// The module that has the definition in its text.
    pub module: ModuleId,
    /// Declared with `RECURSIVE`.
    pub recursive: bool,
    /// An assumption or a theorem.
    pub fact: bool,
    /// `None` for a definition of a standard module.
    pub place: Option<Place>,
}

#[derive(Debug)]
pub enum Body {
    /// `F(x, G(_)) == term`. Also a named assumption or theorem.
    Term(Vec<LocalId>, Term),
    /// An operator of a standard module. For each argument, how many arguments that takes: 0 for a
    /// value.
    Standard(&'static [usize]),
    /// `THEOREM name == ASSUME … PROVE …`, which is no formula.
    Proof,
    /// After `RECURSIVE`, until the definition is read. As in [`Body::Standard`].
    Missing(Vec<usize>),
}

/// `I(p) == INSTANCE M WITH c <- t`, or without a name.
#[derive(Debug)]
pub struct Instance {
    pub name: Option<String>,
    pub params: Vec<LocalId>,
    pub module: ModuleId,
    /// The module with this instance.
    pub home: ModuleId,
    /// What stands for each constant and variable of the module, also where the text does not say
    /// it because the names are the same.
    pub with: Vec<(SymbolId, Term)>,
    pub place: Place,
}

/// An expression. Brackets and labels are gone. All spans are in the file of the definition. A copy
/// shares its content.
#[derive(Clone, Debug)]
pub struct Term {
    pub kind: Rc<TermKind>,
    pub span: Span,
}

impl Term {
    pub fn new(kind: TermKind, span: Span) -> Term {
        let kind = Rc::new(kind);
        Term { kind, span }
    }

    /// The operators of a row such as `a + -b' + c[1].d`, each before its operands, and those from
    /// right to left. So the reverse order has operands first. A row may be longer than the stack
    /// is deep, so walk over this list and not over the operands themselves.
    pub fn row(&self) -> Vec<&Term> {
        self.row_with(&|_| true)
    }

    /// The same, but the operands of an operator only if `goes_on` says so for its name.
    pub fn row_with(&self, goes_on: &dyn Fn(&str) -> bool) -> Vec<&Term> {
        let mut row = Vec::new();
        let mut waiting = vec![self];
        while let Some(term) = waiting.pop() {
            row.push(term);
            match &*term.kind {
                TermKind::Op(op, operands) if goes_on(op.name) => waiting.extend(operands),
                TermKind::Index(base, _) | TermKind::Field(base, _) => waiting.push(base),
                _ => {}
            }
        }
        row
    }
}

/// What [`TermKind::map`] does with the parts of a term.
pub trait Change {
    type Error;

    fn term(&mut self, term: &Term) -> std::result::Result<Term, Self::Error>;

    /// The name in the place of one that the term binds. This comes before all terms that may use
    /// it.
    fn bind(&mut self, name: LocalId) -> std::result::Result<LocalId, Self::Error>;
}

impl TermKind {
    /// The same with `to` applied to each name that it binds and to each term directly inside.
    pub fn map<C: Change>(&self, to: &mut C) -> std::result::Result<TermKind, C::Error> {
        use TermKind::*;
        Ok(match self {
            Number(text) => Number(text.clone()),
            String(text) => String(text.clone()),
            Word(word) => Word(word),
            Symbol(id, args) => Symbol(*id, all(args, to)?),
            Local(id, args) => Local(*id, all(args, to)?),
            Use { path, def, args } => {
                let instance = |(id, args): &(InstanceId, Vec<Term>)| Ok((*id, all(args, to)?));
                Use {
                    path: path
                        .iter()
                        .map(instance)
                        .collect::<std::result::Result<_, _>>()?,
                    def: *def,
                    args: all(args, to)?,
                }
            }
            Op(op, args) => Op(op, all(args, to)?),
            Lambda(params, body) => Lambda(bind(params, to)?, to.term(body)?),
            Product(sets) => Product(all(sets, to)?),
            List { and, items } => List {
                and: *and,
                items: all(items, to)?,
            },
            If([test, then, other]) => If([to.term(test)?, to.term(then)?, to.term(other)?]),
            Case { arms, other } => {
                let mut read = Vec::new();
                for (test, value) in arms {
                    read.push((to.term(test)?, to.term(value)?));
                }
                Case {
                    arms: read,
                    other: other.as_ref().map(|other| to.term(other)).transpose()?,
                }
            }
            Let {
                defs,
                instances,
                body,
            } => Let {
                defs: defs.clone(),
                instances: instances.clone(),
                body: to.term(body)?,
            },
            Quantified { all, bounds, body } => Quantified {
                all: *all,
                bounds: sets(bounds, to)?,
                body: to.term(body)?,
            },
            Unbounded {
                all,
                temporal,
                names,
                body,
            } => Unbounded {
                all: *all,
                temporal: *temporal,
                names: bind(names, to)?,
                body: to.term(body)?,
            },
            Choose { names, set, body } => Choose {
                names: names.map(to)?,
                set: set.as_ref().map(|set| to.term(set)).transpose()?,
                body: to.term(body)?,
            },
            Set(items) => Set(all(items, to)?),
            Filter { names, set, test } => Filter {
                names: names.map(to)?,
                set: to.term(set)?,
                test: to.term(test)?,
            },
            Each { value, bounds } => {
                let bounds = sets(bounds, to)?;
                Each {
                    value: to.term(value)?,
                    bounds,
                }
            }
            Tuple(items) => Tuple(all(items, to)?),
            Function {
                itself,
                bounds,
                value,
            } => Function {
                itself: itself.map(|name| to.bind(name)).transpose()?,
                bounds: sets(bounds, to)?,
                value: to.term(value)?,
            },
            Functions(from, into) => Functions(to.term(from)?, to.term(into)?),
            Record(of) => Record(fields(of, to)?),
            Records(of) => Records(fields(of, to)?),
            Except { base, changes } => {
                let base = to.term(base)?;
                let mut read = Vec::new();
                for change in changes {
                    let mut path = Vec::new();
                    for step in &change.path {
                        path.push(match step {
                            Step::Index(args) => Step::Index(all(args, to)?),
                            Step::Field(name) => Step::Field(name.clone()),
                        });
                    }
                    read.push(Changed {
                        path,
                        old: to.bind(change.old)?,
                        value: to.term(&change.value)?,
                    });
                }
                Except {
                    base,
                    changes: read,
                }
            }
            Index(base, args) => Index(to.term(base)?, all(args, to)?),
            Field(base, name) => Field(to.term(base)?, name.clone()),
            Action {
                changes,
                action,
                sub,
            } => Action {
                changes: *changes,
                action: to.term(action)?,
                sub: to.term(sub)?,
            },
            Fair {
                strong,
                sub,
                action,
            } => Fair {
                strong: *strong,
                sub: to.term(sub)?,
                action: to.term(action)?,
            },
            Free { defs, body } => Free {
                defs: defs.clone(),
                body: to.term(body)?,
            },
        })
    }

    /// The terms directly inside.
    pub fn inside(&self) -> Vec<&Term> {
        use TermKind::*;
        fn sets(bounds: &[Bound]) -> Vec<&Term> {
            bounds.iter().map(|bound| &bound.set).collect()
        }
        match self {
            Number(_) | String(_) | Word(_) => Vec::new(),
            Symbol(_, args) | Local(_, args) | Op(_, args) => args.iter().collect(),
            Product(items) | List { items, .. } | Set(items) | Tuple(items) => {
                items.iter().collect()
            }
            Use { path, args, .. } => {
                let path = path.iter().flat_map(|(_, args)| args);
                path.chain(args).collect()
            }
            Lambda(_, body) | Let { body, .. } | Unbounded { body, .. } | Free { body, .. } => {
                vec![body]
            }
            If(parts) => parts.iter().collect(),
            Case { arms, other } => {
                let arms = arms.iter().flat_map(|(test, value)| [test, value]);
                arms.chain(other).collect()
            }
            Quantified { bounds, body, .. }
            | Each {
                value: body,
                bounds,
            }
            | Function {
                value: body,
                bounds,
                ..
            } => [sets(bounds), vec![body]].concat(),
            Choose { set, body, .. } => set.iter().chain([body]).collect(),
            Filter { set, test, .. } => vec![set, test],
            Functions(from, to) => vec![from, to],
            Record(fields) | Records(fields) => fields.iter().map(|(_, value)| value).collect(),
            Except { base, changes } => {
                let mut terms = vec![base];
                for change in changes {
                    for step in &change.path {
                        if let Step::Index(args) = step {
                            terms.extend(args);
                        }
                    }
                    terms.push(&change.value);
                }
                terms
            }
            Index(base, args) => [base].into_iter().chain(args).collect(),
            Field(base, _) => vec![base],
            Action { action, sub, .. } | Fair { action, sub, .. } => vec![action, sub],
        }
    }
}

fn all<C: Change>(terms: &[Term], to: &mut C) -> std::result::Result<Vec<Term>, C::Error> {
    terms.iter().map(|term| to.term(term)).collect()
}

fn bind<C: Change>(names: &[LocalId], to: &mut C) -> std::result::Result<Vec<LocalId>, C::Error> {
    names.iter().map(|name| to.bind(*name)).collect()
}

fn sets<C: Change>(bounds: &[Bound], to: &mut C) -> std::result::Result<Vec<Bound>, C::Error> {
    let read = |bound: &Bound| {
        Ok(Bound {
            names: bound.names.map(to)?,
            set: to.term(&bound.set)?,
        })
    };
    bounds.iter().map(read).collect()
}

fn fields<C: Change>(
    fields: &[(Rc<str>, Term)],
    to: &mut C,
) -> std::result::Result<Vec<(Rc<str>, Term)>, C::Error> {
    let read = |(name, value): &(Rc<str>, Term)| Ok((name.clone(), to.term(value)?));
    fields.iter().map(read).collect()
}

/// Where an operator is an argument, such as `F` in `G(F)`, it has no arguments itself.
#[derive(Debug)]
pub enum TermKind {
    /// A number as it is written.
    Number(Rc<str>),
    String(Rc<str>),
    /// `TRUE`, `FALSE`, `BOOLEAN` or `STRING`.
    Word(&'static str),
    Symbol(SymbolId, Vec<Term>),
    Local(LocalId, Vec<Term>),
    /// `F(1)`, and `I(2)!F(1)` with the instance and its arguments. An instance without a name is
    /// there too.
    Use {
        path: Vec<(InstanceId, Vec<Term>)>,
        def: DefId,
        args: Vec<Term>,
    },
    /// An operator of the language, such as `/\`, `'` or `\in`.
    Op(&'static Op, Vec<Term>),
    /// `LAMBDA x : body`, only as an argument.
    Lambda(Vec<LocalId>, Term),
    Product(Vec<Term>),
    /// A list whose items stand under each other.
    List {
        and: bool,
        items: Vec<Term>,
    },
    If([Term; 3]),
    Case {
        arms: Vec<(Term, Term)>,
        other: Option<Term>,
    },
    Let {
        defs: Rc<[DefId]>,
        instances: Rc<[InstanceId]>,
        body: Term,
    },
    Quantified {
        all: bool,
        bounds: Vec<Bound>,
        body: Term,
    },
    /// `\A x : body`, and `\AA x : body` over behaviours.
    Unbounded {
        all: bool,
        temporal: bool,
        names: Vec<LocalId>,
        body: Term,
    },
    Choose {
        names: Names,
        set: Option<Term>,
        body: Term,
    },
    Set(Vec<Term>),
    Filter {
        names: Names,
        set: Term,
        test: Term,
    },
    Each {
        value: Term,
        bounds: Vec<Bound>,
    },
    Tuple(Vec<Term>),
    /// `[x \in S |-> value]`, and `f[x \in S] == value` where the value uses `f` itself, by this
    /// name.
    Function {
        itself: Option<LocalId>,
        bounds: Vec<Bound>,
        value: Term,
    },
    Functions(Term, Term),
    Record(Vec<(Rc<str>, Term)>),
    Records(Vec<(Rc<str>, Term)>),
    Except {
        base: Term,
        changes: Vec<Changed>,
    },
    Index(Term, Vec<Term>),
    Field(Term, Rc<str>),
    Action {
        changes: bool,
        action: Term,
        sub: Term,
    },
    Fair {
        strong: bool,
        sub: Term,
        action: Term,
    },
    /// Only in [`crate::flat`]: `ENABLED` or fairness in an instance. These definitions stand for
    /// variables of the instances around it, and for each there is a new value that `ENABLED` may
    /// choose. Its arguments, if any, are the parameters of the instance, which have the same names
    /// here. With these arguments, its primed value is the new one in all that `body` means: also
    /// in the definitions that `body` uses, and in what a parameter stands for. So `E(Stay)` with
    /// `E(A) == ENABLED (A /\ …)` is the same as `ENABLED (Stay /\ …)`.
    ///
    /// Where `x <- y` is the only one with `y`, there is no definition for `x`: it is `y`, and
    /// `x'` is `y'`, also in an action that comes from outside of the instance.
    Free {
        defs: Rc<[DefId]>,
        body: Term,
    },
}

#[derive(Debug)]
pub struct Bound {
    pub names: Names,
    pub set: Term,
}

#[derive(Clone, Debug)]
pub enum Names {
    Each(Vec<LocalId>),
    Tuple(Vec<LocalId>),
}

impl Names {
    fn map<C: Change>(&self, to: &mut C) -> std::result::Result<Names, C::Error> {
        Ok(match self {
            Names::Each(names) => Names::Each(bind(names, to)?),
            Names::Tuple(names) => Names::Tuple(bind(names, to)?),
        })
    }
}

/// `![1].a = value`
#[derive(Debug)]
pub struct Changed {
    pub path: Vec<Step>,
    /// The name that `@` is in `value`.
    pub old: LocalId,
    pub value: Term,
}

#[derive(Debug)]
pub enum Step {
    Index(Vec<Term>),
    Field(Rc<str>),
}
