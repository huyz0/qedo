//! Reads TLA+ modules, so that Qedo can import them.
//!
//! [`parse`] gives the same tree as SANY, the reader that TLC uses, for the files that both
//! accept. `tests/sany` compares the two. This crate needs no Java, so it also works in a browser.

pub mod ast;
mod expr;
mod lexer;
pub mod ops;
mod parser;
mod proof;

pub use parser::parse;
