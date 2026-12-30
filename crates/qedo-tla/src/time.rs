//! Takes the formulas of a flat model apart: how it starts, its steps, what is promised to happen,
//! and what each property asks for.
//!
//! [`read`] writes out the definitions with `[]`, `<>`, `~>`, `WF` or `SF` where they are used. What
//! is left are terms about one state or one step, so only [`Formula`] speaks of time.

mod formulas;
mod sort;

use crate::asked;
use crate::flat::Spec;
use crate::names::*;
use crate::write_out::{place_of, problem, problem_at, Result};
pub use crate::write_out::{Bounds, Part};
use qedo_core::diagnostic::Severity;
use qedo_core::span::Span;

/// The behaviours of a model and its properties.
#[derive(Debug, Default)]
pub struct Time {
    /// Conditions on the first state. All must hold.
    pub init: Vec<Part>,
    /// `None` if the `.cfg` file names no behaviour.
    pub next: Option<Next>,
    pub promises: Vec<Promise>,
    /// Other formulas in the specification. Like the promises, they say only what happens some day.
    pub assumed: Vec<Formula>,
    pub properties: Vec<Property>,
    /// Things to know that are no mistakes.
    pub notes: Vec<Problem>,
}

#[derive(Debug)]
pub struct Next {
    pub action: Part,
    /// `v` in `[][A]_v`. `None` for a `NEXT` of the `.cfg` file. A variable that is not in it may
    /// change only as `action` says too, as in TLC.
    pub sub: Option<Part>,
}

/// `WF_v(A)` or `SF_v(A)` in the specification.
#[derive(Debug)]
pub struct Promise {
    /// From the outside in.
    pub scope: Vec<Scope>,
    pub fair: Fair,
}

#[derive(Clone, Debug)]
pub enum Scope {
    /// One for each value of the names. The sets are constant.
    Each(Bounds),
    /// Only if this constant condition is true.
    When(Part),
}

/// `[A]_v` or `<<A>>_v`
#[derive(Clone, Debug)]
pub struct Act {
    pub action: Part,
    pub sub: Part,
}

#[derive(Clone, Debug)]
pub struct Fair {
    pub strong: bool,
    pub act: Act,
    /// `ENABLED <<A>>_v`
    pub enabled: Part,
    /// The definitions with a new value of their own, as in [`TermKind::Free`]. They have no
    /// parameters.
    pub free: Vec<DefId>,
    pub place: Place,
}

/// One part of a property. A property such as `A /\ B` has several.
#[derive(Debug)]
pub struct Property {
    /// No two parts have the same one.
    pub name: String,
    /// The place in [`Spec::properties`].
    pub rule: usize,
    /// It must hold for each value of these names.
    pub scope: Vec<Bounds>,
    pub kind: Kind,
    pub place: Place,
}

#[derive(Debug)]
pub enum Kind {
    /// True in each first state.
    Start(Part),
    /// `[]P`: true in each state.
    Always(Part),
    /// `[][A]_v`: true for each step.
    Steps(Act),
    Time(Formula),
}

#[derive(Clone, Debug)]
pub struct Formula {
    pub kind: FormulaKind,
    pub place: Place,
    /// The definition without parameters that it was, if any.
    pub name: Option<String>,
}

/// The four about steps do not depend on where a behaviour begins. `[]` and `<>` before one of them
/// change nothing, and are not there.
#[derive(Clone, Debug)]
pub enum FormulaKind {
    /// True now.
    State(Part),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    Implies(Box<[Formula; 2]>),
    If(Box<[Formula; 3]>),
    /// `\A` or `\E` with constant sets.
    Each {
        all: bool,
        bounds: Bounds,
        body: Box<Formula>,
    },
    Always(Box<Formula>),
    Eventually(Box<Formula>),
    LeadsTo(Box<[Formula; 2]>),
    /// `[]<><<A>>_v`: again and again there is such a step.
    Often(Act),
    /// `<>[][A]_v`: from some day on there are only such steps, and steps that leave `v` alone.
    AtLast(Act),
    Fair(Fair),
    /// `[][A]_v`. In the result it is only a [`Kind::Steps`] or the [`Next`].
    Steps(Act),
    /// `<><<A>>_v`. It is refused, so it is never in the result.
    Once(Act),
}

/// Takes the behaviour and the properties of `spec` apart. This adds definitions and names to
/// `spec`: for arguments of definitions that are written out, and copies of the `LET`s in them. So
/// [`crate::flat::Levels`] that were made before do not know all of it.
pub fn read(spec: &mut Spec) -> std::result::Result<Time, Problem> {
    asked::write_out(spec).map_err(|problem| *problem)?;
    let new = spec.defs.len();
    let written = formulas::rules(spec).map_err(|problem| *problem)?;
    let (time, levels) = sort::sort(spec, &written, new).map_err(|problem| *problem)?;
    for (def, level) in spec.defs[new..].iter_mut().zip(levels) {
        def.level = level;
    }
    Ok(time)
}
