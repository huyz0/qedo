//! Trees and error messages of the TLA+ parser.
//!
//! `tests/trees` holds modules and their trees. `tests/sany/compare.py` checks that SANY, the
//! reader that TLC uses, makes the same trees. `UPDATE_GOLDEN=1` writes the expected files.

#[path = "support/tree.rs"]
mod tree;

use qedo_tla::ast::{ExprKind, PartKind, UnitKind};
use std::fs;
use std::path::{Path, PathBuf};

fn folder(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(name)
}

fn result(src: &str) -> String {
    match qedo_tla::parse(src) {
        Ok(module) => tree::print(src, &module),
        Err(error) => error.render(src) + "\n",
    }
}

/// Compares with the file `path`, or writes it.
fn golden(path: &Path, actual: &str) {
    if std::env::var_os("UPDATE_GOLDEN").is_some() {
        fs::write(path, actual).unwrap();
        return;
    }
    let expected = fs::read_to_string(path).unwrap_or_default();
    assert!(
        actual == expected,
        "{} differs, run with UPDATE_GOLDEN=1 and look at the change:\n{actual}",
        path.display()
    );
}

#[test]
fn trees() {
    let mut count = 0;
    for file in fs::read_dir(folder("trees")).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_some_and(|end| end == "tla") {
            let src = fs::read_to_string(&path).unwrap();
            assert!(qedo_tla::parse(&src).is_ok(), "{}", result(&src));
            golden(&path.with_extension("out"), &result(&src));
            count += 1;
        }
    }
    assert!(count > 5);
}

/// The blocks of `tests/errors.txt`, each followed by its message in `tests/errors.out`.
#[test]
fn errors() {
    let blocks = fs::read_to_string(folder("errors.txt")).unwrap();
    let mut out = String::new();
    for block in blocks.split("=====\n") {
        let src = if block.contains("MODULE") {
            block.to_string()
        } else {
            format!("---- MODULE M ----\n{block}====\n")
        };
        let error = qedo_tla::parse(&src).expect_err(block);
        out += &format!("{}\n\n", error.render(&src));
    }
    golden(&folder("errors.out"), &out);
}

/// The tree of `x == {expr}` or its error, without places.
fn shape(expr: &str) -> String {
    let src = format!("---- MODULE M ----\nx == {expr}\n====\n");
    let drop_place = |line: &str| match line.rsplit_once(' ') {
        Some((rest, place)) if place.contains(':') => rest.to_string(),
        _ => line.to_string(),
    };
    let lines: Vec<String> = result(&src).lines().map(drop_place).collect();
    lines.join("\n")
}

/// Every two operators in a row, against the tree with brackets, by the rules of the book
/// "Specifying Systems": the ranges decide, and overlapping ranges are an error.
#[test]
fn any_two_operators() {
    use qedo_tla::ops::{before_2024, Fix, OPS};
    let infix: Vec<_> = OPS.iter().filter(|op| op.fix == Fix::Infix).collect();
    let prefix: Vec<_> = OPS.iter().filter(|op| op.fix == Fix::Prefix).collect();
    let unbracket = |tree: String| tree.replace("paren", "");
    let words = |tree: String| {
        let words: Vec<String> = tree.split_whitespace().map(String::from).collect();
        words.join(" ")
    };
    for a in &infix {
        for b in &infix {
            let plain = shape(&format!("p {} q {} r", a.name, b.name));
            let left = format!("(p {} q) {} r", a.name, b.name);
            let right = format!("p {} (q {} r)", a.name, b.name);
            if a.name == "\\X" && b.name == "\\X" {
                assert!(plain.contains("product"), "{plain}");
            } else if a.low > b.high || a == b && a.groups_left {
                assert_eq!(words(plain), words(unbracket(shape(&left))));
            } else if a.high < b.low {
                assert_eq!(words(plain), words(unbracket(shape(&right))));
            } else {
                assert!(plain.contains("goes first here"), "{left}: {plain}");
            }
        }
    }
    for a in &prefix {
        // `-.` is written `-` in front of an operand.
        let sign = a.name.trim_end_matches('.');
        for b in &infix {
            let plain = shape(&format!("{sign} p {} q", b.name));
            let old = before_2024(a).unwrap_or(**a);
            let outside = a.high < b.low;
            let inside = a.low > b.high || old.low > b.high;
            if inside && outside {
                assert!(plain.contains("versions of TLC disagree"), "{plain}");
            } else if inside {
                let brackets = shape(&format!("({sign} p) {} q", b.name));
                assert_eq!(words(plain), words(unbracket(brackets)));
            } else if outside {
                let brackets = shape(&format!("{sign} (p {} q)", b.name));
                assert_eq!(words(plain), words(unbracket(brackets)));
            } else {
                assert!(
                    plain.contains("goes first here"),
                    "{sign} {}: {plain}",
                    b.name
                );
            }
        }
    }
}

/// Every spelling of an operator gives the same tree.
#[test]
fn spellings() {
    use qedo_tla::ops::{find, Fix, ALIASES};
    for (spelling, name) in ALIASES {
        let write = |op: &str| match find(name).unwrap().fix {
            Fix::Prefix => shape(&format!("{op} p")),
            Fix::Infix => shape(&format!("p {op} q")),
            Fix::Postfix => shape(&format!("p {op}")),
        };
        assert_eq!(write(spelling), write(name), "{spelling}");
    }
}

/// Lines may end in any of three ways, and none of them moves a column.
#[test]
fn line_ends() {
    let src = "---- MODULE M ----\nx ==\n  /\\ a \\* one\n  /\\ b\ny == 1\n====\n";
    for end in ["\r\n", "\r"] {
        assert_eq!(result(&src.replace('\n', end)), result(src));
    }
}

/// Deep nesting and long rows are an error, not a crash.
#[test]
fn depth() {
    let deep = |text: String| {
        let src = format!("---- MODULE M ----\nx == {text}\n====\n");
        match qedo_tla::parse(&src) {
            Ok(_) => false,
            Err(error) => {
                assert!(error.message.contains("too deeply nested"), "{error:?}");
                true
            }
        }
    };
    let parens = |n| format!("{}a{}", "(".repeat(n), ")".repeat(n));
    assert!(!deep(parens(60)));
    assert!(deep(parens(61)));
    let row = |n| format!("a{}", " + a".repeat(n));
    assert!(!deep(row(968)));
    assert!(deep(row(969)));
    for part in [
        "~ ",
        "- ",
        "l :: ",
        "IF a THEN b ELSE ",
        "\\A x : ",
        "[f EXCEPT ![1] = ",
        "[a]_",
        "<<a>>_",
        "WF_x(",
        "{<<",
    ] {
        assert!(deep(part.repeat(1000) + "a"), "{part}");
    }
    for part in ["'", "[1]", ".a", "!a", " \\X a"] {
        assert!(deep(String::from("a") + &part.repeat(1000)), "{part}");
    }
    // A long list is not deep.
    assert!(!deep(format!("{{a{}}}", ", a".repeat(5000))));
    assert!(!deep(format!("\n/\\ a{}", "\n/\\ a".repeat(5000))));
    let modules = "---- MODULE M ----\n".repeat(300);
    assert!(result(&modules).contains("too deeply nested"));
    let proof = |n: u32| (1..=n).map(|i| format!("<{i}>1. a\n")).collect::<String>();
    let theorem = format!("---- MODULE M ----\nTHEOREM a\n{}====\n", proof(300));
    assert!(result(&theorem).contains("too deeply nested"));
}

/// Spans cover the whole text of what they name.
#[test]
fn spans() {
    let src = "---- MODULE M ----\nx == F(a)' + [b EXCEPT !.c = 1].d\n====\n";
    let module = qedo_tla::parse(src).unwrap();
    let text = |span: qedo_core::span::Span| &src[span.range()];
    assert_eq!(text(module.span), src.trim_end());
    let UnitKind::Operator { name, body, .. } = &module.units[0].kind else {
        panic!("not a definition")
    };
    assert_eq!(text(name.span), "x");
    assert_eq!(
        text(module.units[0].span),
        "x == F(a)' + [b EXCEPT !.c = 1].d"
    );
    let ExprKind::Infix(plus, left, right) = &body.kind else {
        panic!("not a sum")
    };
    assert_eq!(text(plus.span), "+");
    assert_eq!(format!("{:?}", plus.op), "+");
    assert_eq!(text(left.span), "F(a)'");
    assert_eq!(text(right.span), "[b EXCEPT !.c = 1].d");
}

/// Each part of a name has its own place, and the items of a set that begins like a filter too.
#[test]
fn spans_of_parts() {
    let src = "---- MODULE M ----\nx == {<<a, b>> (**) \\in A! (**) B(1)!(2)!@, [f EXCEPT ![1] = @]}\n====\n";
    let module = qedo_tla::parse(src).unwrap();
    let text = |span: qedo_core::span::Span| &src[span.range()];
    let UnitKind::Operator { body, .. } = &module.units[0].kind else {
        panic!("not a definition")
    };
    let ExprKind::Set(items) = &body.kind else {
        panic!("not a set")
    };
    let ExprKind::Infix(_, left, right) = &items[0].kind else {
        panic!("no `\\in`")
    };
    assert_eq!(text(left.span), "<<a, b>>");
    let ExprKind::Ref(parts) = &right.kind else {
        panic!("not a name")
    };
    let places: Vec<_> = parts.iter().map(|part| text(part.span)).collect();
    assert_eq!(places, ["A", "B", "(2)", "@"]);
    assert_eq!(parts[3].kind, PartKind::At);
    let ExprKind::Except { changes, .. } = &items[1].kind else {
        panic!("no EXCEPT")
    };
    let ExprKind::Ref(parts) = &changes[0].value.kind else {
        panic!("not a name")
    };
    assert_eq!(parts[0].kind, PartKind::OldValue);
}

/// A message about a sign points at that sign.
#[test]
fn wrong_signs() {
    for (value, sign, message) in [
        ("1 ? 2", "?", "TLA+ has no sign `?`"),
        ("1\n===", "===", "`===` is no sign of TLA+"),
        ("1 \u{1} 2", "\u{1}", "TLA+ has no sign `U+0001`"),
        ("1 \u{a0} 2", "\u{a0}", "TLA+ has no sign `U+00A0`"),
        ("\"a\n  b\"", "\"", "this string does not end on its line"),
        ("\"a\\q\"", "\\", "after `\\`, a string allows only"),
    ] {
        let src = format!("---- MODULE M ----\nx == {value}\n====\n");
        let error = qedo_tla::parse(&src).unwrap_err();
        assert_eq!(&src[error.span.range()], sign);
        assert!(error.message.starts_with(message), "{}", error.message);
    }
}

/// Text that is cut off or lacks a line is an error or a smaller module, never a panic.
#[test]
fn broken_text() {
    for file in fs::read_dir(folder("trees")).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_none_or(|end| end != "tla") {
            continue;
        }
        let src = fs::read_to_string(path).unwrap();
        for (at, c) in src.char_indices().step_by(5) {
            result(&src[..at]);
            // Without this character, and without the text up to the end of its line.
            let rest = &src[at + c.len_utf8()..];
            result(&format!("{}{rest}", &src[..at]));
            let line = rest.find('\n').map_or("", |end| &rest[end..]);
            result(&format!("{}{line}", &src[..at]));
        }
    }
}

/// The time grows with the length of the text, not with its square. Several of these took minutes
/// when every line looked at all the text before or after it.
#[test]
fn time() {
    let start = std::time::Instant::now();
    let module = |body: &str| format!("---- MODULE M ----\n{body}\n====\n");
    let long = |part: &str| part.repeat(100_000 / part.len());
    result(&(long("-") + "\n" + &module("x == 1")));
    for part in ["--- ", "---- ", " ", "1", "(* "] {
        result(&(long(part) + "\n" + &module("x == 1")));
    }
    for part in [
        "\nx == {<<a>>_v}",
        "\nx == {<<a!<<>>}",
        "{<<a!<<>>}, ",
        "f[<<a!<<>>], ",
        "\na) == 1",
        ") ==",
        "x[",
        "\n(a) == 1",
        "\n----",
        "\\E a, ",
        "{a, ",
        "<<",
        "a, ",
        "WF_",
        "1_",
        "_",
        "<1",
        "<1>",
        "\\b1",
        "- ",
        "! ",
        " ",
        "(* ",
        "\"",
    ] {
        result(&module(&long(part)));
        result(&module(&format!("x == {}", long(part))));
    }
    result(&(module("x == 1") + &long(") ==")));
    let seconds = start.elapsed().as_secs();
    assert!(seconds < 100, "{seconds} s");
}
