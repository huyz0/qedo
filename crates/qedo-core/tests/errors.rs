//! Error messages and recovery: every problem is reported once, in source
//! order, and the rest of the file still parses.

use qedo_core::ast::ItemKind;
use qedo_core::parse;

const BROKEN: &str = include_str!("models/broken.qed");

/// Each diagnostic's message, followed by its help text if it has one.
fn messages(src: &str) -> Vec<String> {
    parse(src)
        .diagnostics
        .into_iter()
        .map(|d| match d.help {
            Some(help) => format!("{} (help: {help})", d.message),
            None => d.message,
        })
        .collect()
}

#[track_caller]
fn has_error(src: &str, part: &str) {
    let msgs = messages(src);
    assert!(
        msgs.iter().any(|m| m.contains(part)),
        "expected an error containing {part:?} in {msgs:#?}"
    );
}

#[test]
fn broken_model_reports_every_problem_in_order() {
    let result = parse(BROKEN);
    let lines: Vec<usize> = result
        .diagnostics
        .iter()
        .map(|d| BROKEN[..d.span.start as usize].matches('\n').count() + 1)
        .collect();
    let mut sorted = lines.clone();
    sorted.sort();
    assert_eq!(lines, sorted, "diagnostics are not in source order");
    assert_eq!(
        lines,
        [4, 5, 7, 12, 14, 17, 19, 24, 26, 28, 29, 31, 31],
        "{:#?}",
        result.diagnostics
    );
}

#[test]
fn broken_model_still_produces_the_good_parts() {
    let result = parse(BROKEN);
    let summary: Vec<String> = result
        .model
        .items
        .iter()
        .map(|i| match &i.kind {
            ItemKind::Model(_) => "model".to_string(),
            ItemKind::Var(v) => format!("var {}", v.name.name),
            ItemKind::Action(a) => format!("action {}", a.name.name),
            ItemKind::Actor(a) => format!("actor {}", a.name.name),
            ItemKind::Expect { name, .. } => format!("expect {}", name.value),
            _ => "other".to_string(),
        })
        .collect();
    assert_eq!(
        summary,
        [
            "model",
            "var x",
            "action Fine",
            "actor A",
            "expect b",
            "expect ok"
        ]
    );
}

#[test]
fn helpful_messages() {
    has_error("var y 0..3\n", "expected ':' and a type after `y`");
    has_error("x = 2\n", "expected a declaration");
    has_error(
        "action Go\n    x = 1\n",
        "expected ':' after the action's name",
    );
    has_error(
        "action Go:\nvar x: bool = true\n",
        "expected an indented block",
    );
    has_error(
        "action Go:\n    x == 1\n",
        "a comparison on its own does nothing",
    );
    has_error("expect \"a\": always x = 3\n", "found '='");
    has_error("expect a: always x\n", "naming the property");
    has_error(
        "var x: 0..3 = 0\n  var y: bool = true\n",
        "not inside a block",
    );
    has_error(
        "action A:\n    x = 1\n        y = 2\n",
        "indented more than the line before",
    );
    has_error(
        "action A:\n    elif x:\n        y = 1\n",
        "without a matching 'if'",
    );
    has_error("actor A:\n    when x\n", "inside an actor");
    has_error(
        "var action: bool = true\n",
        "keywords cannot be used as names",
    );
    has_error("channel net: Msg 3\n", "'max'");
    has_error("expect \"x\": x % 2 == 0\n", "a mod b");
    has_error("var s: set 1..3 = {}\n", "'of'");
}

#[test]
fn help_text_is_rendered() {
    let src = "action Go:\n    when a < b < c\n";
    let d = &parse(src).diagnostics[0];
    let rendered = d.render(src);
    assert!(rendered.contains("--> 2:16"), "{rendered}");
    assert!(
        rendered.contains("help: write `a < b and b < c`"),
        "{rendered}"
    );
}

#[test]
fn no_cascades_after_a_bad_character() {
    assert_eq!(messages("action Go:\n    z = !z\n").len(), 1);
}

#[test]
fn garbage_does_not_hang() {
    for src in [
        ")))\n(((\n",
        ":\n    :\n        :\n",
        "action\n",
        "expect \"x\":\n",
        "actor A count:\n",
        "view:\n    as\n",
        "check:\n    42\n",
        "type T = \n",
        "\"unterminated\n",
        "for each\n",
        "    \n\t\n",
        "action A:\n    if x:\n    else:\n",
    ] {
        let _ = parse(src);
    }
}

/// Cutting a valid model off at any point must never panic or hang.
#[test]
fn every_prefix_of_a_valid_model_is_handled() {
    let src = include_str!("models/everything.qed");
    for end in (0..=src.len()).filter(|&i| src.is_char_boundary(i)) {
        let _ = parse(&src[..end]);
    }
}

/// Deleting any single line from a valid model must never panic or hang.
#[test]
fn every_line_deletion_is_handled() {
    let src = include_str!("models/everything.qed");
    let lines: Vec<&str> = src.lines().collect();
    for skip in 0..lines.len() {
        let text: String = lines
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != skip)
            .map(|(_, l)| format!("{l}\n"))
            .collect();
        let _ = parse(&text);
    }
}

#[test]
fn fair_lines() {
    let good = "action Go:\n    x = 1\n";
    for line in [
        "fair: Go",
        "strongly fair: Go or Go",
        "fair for each p in P: p.Go",
        "strongly fair for each p in P: p.Go",
        "fair for each p in P:\n    p.Go or Go",
        "fair: Go(1, x + 1, _) or p.Go({}) or Go()",
        "fair: Go when x == 1 and y",
        "fair: Go when (x == 1 or y)",
        "fair: Go when x == 1 implies y",
        "fair: Go when all p in P: p == 1 or p == 2",
        "fair: ((Go or Go(1)) when x) or (Go when y)",
        "fair:\n    (Go or Go(1)) when x",
        "fair for each p in P where p != 1: for each q in P: (p.Go(q) when x) or q.Go",
        "fair for each p in P: (for each q in P: Go(q)) when p",
        "fair: some p in P where p != 1: p.Go or Go(p) or some q in P: q.Go",
        "fair: Go or some p, q in P: (p.Go(q) when all r in P: r == p or r == q) or q.Go",
        "fair for each p in P: ((some q in P: p.Go(q) when x) or (some q in P: q.Go)) when p",
        "fair: ((some p in P: Go) when x) or Go",
        "fair:\n    some p in P:\n        some q in P: p.Go(q)",
    ] {
        assert_eq!(
            messages(&format!("{good}{line}\n{good}")),
            [""; 0],
            "{line}"
        );
    }
    let what = "expected ':' and the actions, like `fair: Take or Give`, or `for each`";
    has_error("fair\n", &format!("{what}, found end of line"));
    has_error("fair Go\n", &format!("{what}, found 'Go'"));
    has_error("strongly fair Go\n", &format!("{what}, found 'Go'"));
    has_error("fair:\n", "expected an expression, found end of line");
    has_error("fair: Go Go\n", "expected the end of the line, found 'Go'");
    has_error("strongly: Go\n", "expected a declaration");
    let about = "it is not clear which actions this `when` is about";
    has_error("fair: Go or Go when x\n", about);
    has_error("fair: (Go or Go when x)\n", about);
    has_error("fair for each p in P: p.Go or Go when x\n", about);
    let condition = "it is not clear whether this `or` belongs to the condition";
    has_error("fair: Go when x or Go\n", condition);
    has_error("fair: (Go when x or y) or Go\n", condition);
    has_error("fair: Go when x implies y or Go\n", condition);
    has_error("fair: Go when x implies y implies z or Go\n", condition);
    has_error("fair: Go when x if y else z or Go\n", condition);
    has_error("fair: some p in P: p.Go or Go when x\n", about);
    has_error("fair: some p in P: p.Go when x or Go\n", condition);
    has_error(
        "fair: some p in P\n",
        "expected ':' before the body, like `all x in S: P`, found end of line",
    );
    has_error(
        "fair: some p: p.Go\n",
        "expected 'in' after the bound name, like `all x in S: …`, found ':'",
    );
    has_error(
        "fair: some p in P: p.Go and Go(\n",
        "expected an expression, found end of line",
    );
    has_error(
        "fair: Go when\n",
        "expected an expression, found end of line",
    );
    has_error(
        "fair: when x\n",
        "expected an expression, found the keyword 'when'",
    );
    has_error(
        "fair: Go when x when y\n",
        "there can only be one `when` here",
    );
    // Without `each` it is no `for each`.
    has_error(
        "fair: for p in P: p.Go\n",
        "expected an expression, found the keyword 'for'",
    );
    // The condition is read twice, but its length counts once.
    let long = |n: usize| format!("{good}fair: Go when {}\n", vec!["x == 1"; n].join(" and "));
    assert_eq!(messages(&long(900)), [""; 0]);
    assert!(messages(&long(1100))[0].contains("this expression is too long"));
    has_error("fair: (Go)(1)\n", "expected the end of the line, found '('");
    has_error("fair: (Go when x\n", "expected ')' to close the bracket");
    // A mistake in a condition is reported once.
    let twice = messages(&format!("{good}fair: Go when (1 + all p in P: p)\n"));
    assert_eq!(twice.len(), 1, "{twice:?}");
    // Only at the start of a line at the top.
    let names = "var fair: 0..1 = 0\nvar strongly: 0..1 = 0\naction Go:\n    fair = strongly\n";
    assert_eq!(messages(names), [""; 0]);
}

/// `or` puts types side by side, and `none` comes last.
#[test]
fn types_of_several_kinds() {
    let several = "type C = red | blue
var a: 0..1 or C = 0
var b: set of 0..1 or C or none = {}
var c: (set of 0..1) or C or none or (0..1, C or bool) = {}
type D = {f: C or bool}
type E = F(g: map C or bool to C or 0..1) | G
action Go(x: C or 0..1):
    a = x
";
    assert_eq!(messages(several), Vec::<String>::new());
    let first = "expected a type (help: `none` comes after a type, like `0..3 or none`)";
    assert_eq!(messages("var a: none or bool = 0\n"), [first]);
    has_error("var a: set of none = {}\n", "expected a type");
    let nothing = "expected a type such as `bool`, `0..10` or `set of T`, found '='";
    has_error("var a: bool or = 0\n", nothing);
}

#[test]
fn only_a_map_can_be_partial() {
    for ty in ["set of 0..1", "list of 0..1"] {
        has_error(
            &format!("var x: partial {ty} = {{}}\n"),
            "only a `map` can be `partial`",
        );
    }
    let nested = "var x: set of partial map 0..1 to partial map bool to 0..1 = {}\n";
    assert!(messages(nested).is_empty());
    assert!(messages(
        "type partial = a | b\nvar x: partial = a\nvar y: map partial to 0..1 = {a: 0, b: 1}\n"
    )
    .is_empty());
}
