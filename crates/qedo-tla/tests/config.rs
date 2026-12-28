//! What the reader of `.cfg` files finds, and its error messages.
//!
//! `tests/configs` holds files and what they say. `tests/sany/compare.py` checks that TLC reads
//! the same in them (version 1.7.4 cannot read `later.cfg`). `UPDATE_GOLDEN=1` writes the expected files.

#[path = "support/config.rs"]
mod config;
#[path = "support/golden.rs"]
mod golden;

use golden::{folder, golden};
use qedo_tla::cfg::{self, To, Value};
use std::fs;

fn result(src: &str) -> String {
    match cfg::parse(src) {
        Ok(config) => config::print(&config),
        Err(error) => error.render(src) + "\n",
    }
}

#[test]
fn configs() {
    let mut count = 0;
    for file in fs::read_dir(folder("configs")).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_some_and(|end| end == "cfg") {
            let src = fs::read_to_string(&path).unwrap();
            assert!(cfg::parse(&src).is_ok(), "{}", result(&src));
            golden(&path.with_extension("out"), &result(&src));
            count += 1;
        }
    }
    assert!(count > 3);
}

/// The blocks of `tests/config_errors.txt`, each followed by its message in
/// `tests/config_errors.out`.
#[test]
fn errors() {
    let blocks = fs::read_to_string(folder("config_errors.txt")).unwrap();
    let mut out = String::new();
    for src in blocks.split("=====\n") {
        let error = cfg::parse(src).expect_err(src);
        out += &format!("{}\n\n", error.render(src));
    }
    golden(&folder("config_errors.out"), &out);
}

#[test]
fn spans() {
    let src = "CONSTANTS\n  I!K = [M] {1, 2}\n  F(1) = 2 N <- + \\leq <- [M] D\nINVARIANT Inv";
    let config = cfg::parse(src).unwrap();
    let text = |span: qedo_core::span::Span| &src[span.range()];
    let mut found = Vec::new();
    for assign in &config.constants {
        found.push(text(assign.span));
        found.push(text(assign.name.span));
        found.extend(assign.module.iter().map(|module| text(module.span)));
        if let To::Definition(to) = &assign.to {
            found.push(text(to.span));
        }
    }
    let first = ["I!K = [M] {1, 2}", "I!K", "M", "F(1) = 2", "F"];
    let second = ["N <- +", "N", "+", "\\leq <- [M] D", "\\leq", "M", "D"];
    assert_eq!(found, [&first[..], &second].concat());
    assert_eq!(text(config.invariants[0].span), "Inv");
    // The name of the operator, not how it is written.
    assert_eq!(config.constants[3].name.text, "<=");

    let src = r#"CONSTANT N = "a\n""#;
    assert_eq!(&src[cfg::parse(src).unwrap_err().span.range()], "\\");
}

#[test]
fn sorted_values() {
    let set = |members: &[Value]| Value::Set(members.to_vec());
    let [one, two] = [1, 2].map(Value::Int);
    let twice = set(&[two.clone(), one.clone(), two.clone()]);
    let once = set(&[one, two]);
    assert_eq!(twice.sorted(), once);
    assert_eq!(set(&[twice, once.clone()]).sorted(), set(&[once]));
}

/// Sets inside sets have a limit, so that no text makes the program run out of stack.
#[test]
fn depth() {
    let nested = |depth: usize| {
        let (open, close) = ("{".repeat(depth), "}".repeat(depth));
        cfg::parse(&format!("CONSTANT N = {open}1{close}"))
    };
    assert!(nested(60).is_ok());
    let error = nested(61).unwrap_err();
    assert_eq!(error.message, "too many sets inside each other");
    assert!(nested(100_000).is_err());
}

/// Text that is cut off or lacks a line is an error or a smaller file, never a panic.
#[test]
fn broken_text() {
    let errors = fs::read_to_string(folder("config_errors.txt")).unwrap();
    let all = fs::read_to_string(folder("configs/all.cfg")).unwrap();
    for src in errors.split("=====\n").chain([&*all]) {
        for (at, c) in src.char_indices() {
            result(&src[..at]);
            let rest = &src[at + c.len_utf8()..];
            result(&format!("{}{rest}", &src[..at]));
            let line = rest.find('\n').map_or("", |end| &rest[end..]);
            result(&format!("{}{line}", &src[..at]));
        }
    }
}

/// The time grows with the length of the text, not with its square.
#[test]
fn time() {
    let start = std::time::Instant::now();
    let many = |line: fn(usize) -> String| -> String { (0..20_000).map(line).collect() };
    let values = many(|i| format!("{i}, "));
    for part in [
        many(|i| format!("N{i} = {i} ")),
        many(|i| format!("F({i}) = {i} ")),
        many(|i| format!("F({{{i}}}, 1) = G{i} ")),
        many(|i| format!("I!N{i} <- [M] D{i} ")),
        many(|i| format!("N{i} ")),
        format!("N = {{{values}1}}"),
        format!("F({values}1) = 1"),
        "N!".repeat(20_000),
        "1_".repeat(20_000),
        "WF_".repeat(20_000),
        "{".repeat(20_000),
        "INVARIANT I".to_string() + &"!N".repeat(20_000),
        "A".repeat(100_000) + " = 1",
    ] {
        result(&format!("CONSTANTS {part}"));
        result(&format!("INVARIANTS {part}"));
    }
    let seconds = start.elapsed().as_secs();
    assert!(seconds < 30, "{seconds} s");
}
