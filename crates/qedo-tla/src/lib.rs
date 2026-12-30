//! Reads TLA+ modules, so that Qedo can import them.
//!
//! [`parse`] gives the same tree as SANY, the reader that TLC uses, for the files that both
//! accept. `tests/sany` compares the two. [`cfg::parse`] reads the `.cfg` file, which says what TLC
//! has to check, and is compared with TLC's own reader. [`names::resolve`] finds what every name
//! means over all modules, and [`flat::flatten`] makes one model of them and the `.cfg` file.
//! [`time::read`] takes its behaviour and its properties apart, [`branches::split`] a step, and
//! [`steps::plain`] gives each variable its new value in one place. This crate needs no Java, so it
//! also works in a browser.

mod asked;
pub mod ast;
pub mod branches;
pub mod cfg;
pub mod enabled;
mod expr;
pub mod flat;
pub mod import;
mod lexer;
pub mod names;
pub mod ops;
mod parser;
mod proof;
pub mod steps;
pub mod time;
pub mod to_qedo;
pub mod types;
mod write_out;

pub use parser::parse;
