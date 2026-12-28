//! Reads TLA+ modules, so that Qedo can import them.
//!
//! [`parse`] gives the same tree as SANY, the reader that TLC uses, for the files that both
//! accept. `tests/sany` compares the two. [`cfg::parse`] reads the `.cfg` file, which says what TLC
//! has to check, and is compared with TLC's own reader. This crate needs no Java, so it also works in a browser.

pub mod ast;
pub mod cfg;
mod expr;
mod lexer;
pub mod names;
pub mod ops;
mod parser;
mod proof;

pub use parser::parse;
