//! Works out which values the variables of a flat model may have.
//!
//! TLA+ has no types, but Qedo wants one for each variable, and has several forms for what is one
//! function in TLA+: lists, tuples, records and maps. A type here holds every value that TLC can
//! find, and maybe more.

pub(crate) mod find;
mod kind;
mod operators;
mod scope;

pub use kind::*;

use crate::cfg::Value;
use crate::flat::Spec;
use crate::names::{Names as Binder, *};
use find::Find;
use qedo_core::diagnostic::Diagnostic;
use std::collections::HashMap;
use std::rc::Rc;

/// A term of a flat model.
#[derive(Clone, Debug)]
pub struct Part {
    pub file: FileId,
    pub term: Term,
}

/// The types in a flat model.
#[derive(Debug)]
pub struct Types {
    pub kinds: Kinds,
    pub variables: HashMap<SymbolId, TypeId>,
}

/// `starts` and `steps` are formulas that say which values the variables get.
pub fn find(spec: &Spec, starts: &[Part], steps: &[Part]) -> std::result::Result<Types, Problem> {
    let mut find = Find::new(spec);
    find.run(starts, steps).map_err(|problem| *problem)?;
    Ok(Types {
        kinds: find.kinds,
        variables: find.variables,
    })
}

/// What a value in a `.cfg` file is.
pub(crate) fn constant(value: &Value) -> Constant {
    find::constant(value)
}

pub(crate) fn number(text: &str) -> Option<i64> {
    find::number(text)
}
