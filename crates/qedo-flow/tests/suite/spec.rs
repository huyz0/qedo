//! How models are read: each construct is compared with code that computes
//! the same value.
use crate::support::prove;
use qedo_flow::spec::Spec;

const NAMES: [(&str, &str); 3] = [("n", "n"), ("out", "out"), ("lit", "lit")];

fn model(items: &str, body: &str) -> String {
    format!(
        "model \"M\"
const LOW = 2
const SIZE = LOW * 5
var n: 0..SIZE = 4
var out: -100..100 = 0
var lit: bool = false
def twice(x: 0..9) = x * 2
def more(x: 0..9) = twice(x) + n
def ready = n > LOW
{items}
action go:
    {body}
check:
    deadlock off
"
    )
}

/// Compare the action's effect on `out` with an operation on `a`, which is `n`.
fn sets(items: &str, body: &str, code: &str) -> String {
    prove(
        &model(items, body),
        &NAMES,
        &format!(
            "go(self:ref) other
             -
             a = get i32 self n
             {code}
             put i32 self out r
             return"
        ),
    )
}

#[test]
fn expressions_have_the_meaning_the_checker_gives_them() {
    for (value, code) in [
        ("n + 1", "r = add i32 a 1"),
        ("n - 1", "r = sub i32 a 1"),
        ("n * 3", "r = mul i32 a 3"),
        ("-n", "r = sub i32 0 a"),
        ("twice(n)", "r = add i32 a a"),
        ("more(3)", "r = add i32 a 6"),
        ("SIZE", "r = let 10"),
        (
            "min(n, 5)",
            "c = le a 5\n branch c 1 2\n -\n r = let a\n jump 3\n -\n r = let 5\n jump 3\n -",
        ),
        (
            "max(5, n)",
            "c = le a 5\n branch c 1 2\n -\n r = let 5\n jump 3\n -\n r = let a\n jump 3\n -",
        ),
        ("1 if ready else 0", "r = gt a 2"),
        ("1 if n < 5 else 0", "r = lt a 5"),
        ("1 if n <= 5 else 0", "r = le a 5"),
        ("1 if n >= 5 else 0", "r = ge a 5"),
        ("1 if n == 5 else 0", "r = eq a 5"),
        ("1 if n != 5 else 0", "r = ne a 5"),
        ("1 if not lit else 0", "l = get bool self lit\n r = not l"),
        (
            "1 if n in 3..5 else 0",
            "c = ge a 3\n d = le a 5\n r = and c d",
        ),
        (
            "1 if n not in 3..5 else 0",
            "c = lt a 3\n d = gt a 5\n r = or c d",
        ),
        ("1 if n in {} else 0", "r = let 0"),
        ("1 if n not in {} else 0", "r = let 1"),
        (
            "1 if n in {LOW, 5, LOW} else 0",
            "c = eq a 2\n d = eq a 5\n r = or c d",
        ),
        ("1 if n not in {n + 1, 5} else 0", "r = ne a 5"),
        (
            "1 if lit in {false} else 0",
            "l = get bool self lit\n r = not l",
        ),
        (
            "1 if (n in {3, 5}) in {true} else 0",
            "c = eq a 3\n d = eq a 5\n r = or c d",
        ),
        ("1 if n > 3 and n < 5 else 0", "r = eq a 4"),
        (
            "1 if n < 3 or n > 5 else 0",
            "c = lt a 3\n d = gt a 5\n r = or c d",
        ),
        (
            "1 if n > 3 implies n > 5 else 0",
            "c = le a 3\n d = gt a 5\n r = or c d",
        ),
        (
            "1 if lit == ready else 0",
            "l = get bool self lit\n c = gt a 2\n r = eq l c",
        ),
    ] {
        let body = format!("out = {value}");
        assert_eq!(sets("", &body, code), "proved", "{value}");
    }
}

#[test]
fn statements_run_in_order() {
    for (body, code) in [
        ("out = n\n    out += 3\n    out -= n", "r = let 3"),
        ("let x = n + 1\n    let y = x * 2\n    out = y - x", "r = add i32 a 1"),
        ("let x = 1\n    let x = 2\n    out = x", "r = let 2"),
        ("if n > 5:\n        out = 1\n    elif n > 3:\n        out = 2\n    else:\n        out = 3",
         "c = gt a 5\n branch c 1 2\n -\n r = let 1\n jump 5\n -\n c = gt a 3\n branch c 3 4\n -\n r = let 2\n jump 5\n -\n r = let 3\n jump 5\n -"),
        ("out = 7\n    if n > 5:\n        let z = 1\n        out += z\n    out += 1",
         "c = gt a 5\n branch c 1 2\n -\n r = let 9\n jump 3\n -\n r = let 8\n jump 3\n -"),
        ("if n > 5:\n        if n > 7:\n            out = 1\n        else:\n            out = 2\n    else:\n        out = 3",
         "c = gt a 7\n branch c 1 2\n -\n r = let 1\n jump 5\n -\n c = gt a 5\n branch c 3 4\n -\n r = let 2\n jump 5\n -\n r = let 3\n jump 5\n -"),
    ] {
        assert_eq!(sets("", body, code), "proved", "{body}");
    }
}

/// Prove a method that refuses when `n` is `refuse` to its end.
fn guarded(body: &str, refuse: &str) -> String {
    prove(
        &model("", body),
        &NAMES,
        &format!(
            "go(self:ref) bool
             -
             a = get i32 self n
             {refuse}
             branch c 1 2
             -
             return false
             -
             return true"
        ),
    )
}

#[test]
fn guards_anywhere_in_the_action_decide_whether_it_runs() {
    assert_eq!(
        guarded(
            "when n > 3\n    when n < 7",
            "c = le a 3\n d = ge a 7\n c = or c d"
        ),
        "proved"
    );
    assert_eq!(
        guarded(
            "if n > 3:\n        when n > 5",
            "c = gt a 3\n d = le a 5\n c = and c d"
        ),
        "proved"
    );
    assert_eq!(
        guarded("if n > 6:\n        out = out\n    elif n > 3:\n        when n == 5\n    else:\n        when n == 1",
        "c = gt a 6\n d = eq a 5\n c = or c d\n d = eq a 1\n c = or c d\n c = not c"),
        "proved"
    );
    assert_eq!(guarded("when n > 3", "c = lt a 3"), "wrong guard-2 at 9");
    assert_eq!(guarded("when n > SIZE", "c = let true"), "never enabled");
}

#[test]
fn the_action_must_keep_ranges_and_invariants() {
    let same = "r = get i32 self out";
    assert_eq!(sets("", "out = 101", same), "wrong invariant at 0");
    assert_eq!(sets("", "out = -101", same), "wrong invariant at 0");
    assert_eq!(sets("", "out = 100", "r = let 100"), "proved");
    // The value leaves its range between two statements.
    assert_eq!(
        sets("", "out = 101\n    out = 0", "r = let 0"),
        "wrong invariant at 0"
    );
    assert_eq!(
        sets(
            "",
            "if n > 3:\n        out = 101\n        out = 0\n    out = 0",
            "r = let 0"
        ),
        "wrong invariant at 0"
    );
    assert_eq!(
        sets(
            "",
            "if n > SIZE:\n        out = 101\n        out = 0\n    out = 0",
            "r = let 0"
        ),
        "proved"
    );

    let small = "expect \"small\": always out <= 5";
    assert_eq!(sets(small, "out = n", "r = let a"), "wrong invariant at 0");
    assert_eq!(
        sets(
            small,
            "out = min(n, 5)",
            "c = lt a 5\n branch c 1 2\n -\n r = let a\n jump 3\n -\n r = let 5\n jump 3\n -"
        ),
        "proved"
    );
    // Code may rely on an invariant of the state before the call.
    let paired = "expect \"paired\": always out == n";
    let code =
        "go(self:ref) bool\n -\n a = get i32 self n\n b = get i32 self out\n r = eq a b\n return r";
    assert_eq!(
        prove(&model("", "out = out"), &NAMES, code),
        "wrong guard-1 at 6"
    );
    assert_eq!(
        prove(&model(paired, "out = out"), &NAMES, code),
        "wrong initial-domain at 0"
    );
    let from = model(paired, "out = out").replace("= 4", "= 0");
    assert_eq!(prove(&from, &NAMES, code), "proved");
}

#[test]
fn constants_of_the_check_block_are_arbitrary_but_integer_bounds_are_not() {
    let swept = |assume: &str| {
        let text = model(assume, "out = SIZE")
            .replace(
                "    deadlock off",
                "    SIZE in 4..6\n    int in 0..9\n    deadlock off",
            )
            .replace("LOW * 5", "10");
        prove(
            &text,
            &NAMES,
            "go(self:ref) other\n -\n put i32 self out 10\n return",
        )
    };
    assert_eq!(swept(""), "wrong initial-domain at 0");
    assert_eq!(
        swept("assume SIZE > 9\nassume SIZE < 101"),
        "wrong update-1 at 3"
    );
    assert_eq!(swept("assume SIZE > 9\nassume SIZE < 11"), "proved");
    assert_eq!(swept("assume SIZE > 9\nassume SIZE < 10"), "never enabled");
    let spec = Spec::read(
        &model("", "out = 1").replace("deadlock off", "int in 0..9\n    LOW in 1..2"),
        "go",
    )
    .unwrap();
    assert_eq!(spec.swept, ["LOW"]);
}

#[test]
fn actions_of_actors_are_named_after_the_actor() {
    let text = model("", "out = 1").replace(
        "action go:\n    out = 1",
        "actor User count 2:\n    action go:\n        out = 1\naction stay:\n    out = 2",
    );
    let read = |action: &str| Spec::read(&text, action).map(|s| s.vars.len());
    assert_eq!(read("User.go"), Ok(3));
    assert_eq!(read("stay"), Ok(3));
    assert_eq!(read("go"), Err("the model has no action go".into()));
    assert_eq!(
        read("User.stay"),
        Err("the model has no action User.stay".into())
    );
}

#[test]
fn unsupported_models_say_what_is_missing() {
    let code = "go(self:ref) other\n -\n return";
    for (items, body, why) in [
        (
            "",
            "out = (",
            "invalid model: expected an expression, found the keyword 'check'",
        ),
        ("var m: set of 0..3 = {}", "out = 1", "unmapped state m.s0"),
        (
            "actor A count 2:\n    var x: 0..3 = 0\n    action b:\n        out = 1",
            "out = 1",
            "A.x belongs to one actor copy",
        ),
        (
            "type Color = Red | Blue\nvar m: Color = Red",
            "out = 1",
            "m must be a whole number or a truth value",
        ),
        (
            "",
            "let (a, b) = (1, 2)\n    out = a",
            "the action uses a statement proofs do not support",
        ),
        ("", "out = lit", "out gets a value of another type"),
        (
            "",
            "out = n if lit else lit",
            "both sides of a condition need one type",
        ),
        ("", "when (all i in {1, lit}: true)", "compares two types"),
        (
            "",
            "when (some i in n: true)",
            "proofs need literal sets or ranges",
        ),
        ("", "when n in {1, lit}", "compares two types"),
        ("", "when later in {}", "proofs do not support later"),
        ("", "when n in n", "proofs need literal sets or ranges"),
        ("", "when n == lit", "compares two types"),
        ("", "when n", "expected a truth value"),
        ("", "out = lit + 1", "expected a whole number"),
        ("", "out = later", "proofs do not support later"),
        ("", "out = twice(n, n)", "proofs do not support twice"),
        (
            "def loops(x: 0..9) = loops(x)",
            "out = loops(1)",
            "loops is recursive",
        ),
        (
            "",
            "out = [1, 2]",
            "proofs support whole numbers and truth values only",
        ),
        ("", "nope = 1", "nope is not a variable"),
        ("", "out[1] = 1", "the action assigns to part of a variable"),
        (
            "",
            "pick x from 0..1 weighted {0: 2}\n    out = x",
            "the action uses a statement proofs do not support",
        ),
        ("", "when {n} subset of {lit}", "compares two types"),
    ] {
        assert_eq!(
            prove(&model(items, body), &NAMES, code),
            format!("error: {why}"),
            "{items} {body}"
        );
    }
    let open = model("", "out = 1").replace("var n: 0..SIZE = 4", "var n: 0..SIZE");
    assert_eq!(
        prove(&open, &NAMES, code),
        "error: n needs one initial value"
    );
}

#[test]
fn a_variable_may_have_no_range() {
    let text = model("var k: int = 0", "k = n * 1000");
    let names = [("n", "n"), ("out", "out"), ("lit", "lit"), ("k", "k")];
    let code = "go(self:ref) other
                -
                a = get i32 self n
                b = mul i32 a 1000
                put i32 self k b
                return";
    assert_eq!(prove(&text, &names, code), "proved");
}

#[test]
fn definitions_may_nest_up_to_a_limit() {
    let chain = |depth: usize| {
        let mut items = format!("def d{depth}(x: 0..9) = x");
        for i in 0..depth {
            items.push_str(&format!("\ndef d{i}(x: 0..9) = d{}(x)", i + 1));
        }
        sets(&items, "out = d0(n)", "r = let a")
    };
    assert_eq!(chain(32), "proved");
    assert_eq!(chain(33), "error: d33 is recursive");
}

#[test]
fn properties_that_cannot_be_used_are_listed() {
    let items = "expect \"kept\": always n >= 0
expect \"reach\": possible out == 1
expect \"eventual\": n == 4 leads to out == 1
expect \"foreign\": always {n} subset of {lit}";
    let spec = Spec::read(&model(items, "out = 1"), "go").unwrap();
    assert_eq!(spec.skipped, ["eventual", "foreign"]);
}

#[test]
fn rules_from_other_files_are_not_forgotten() {
    let refines = model("refines \"bank.qed\"", "out = 1");
    let spec = Spec::read(&refines, "go").unwrap();
    assert_eq!(spec.skipped, ["refines bank.qed"]);
    let uses = model("use \"floor.qed\" as Floor", "out = 1");
    let error = Spec::read(&uses, "go").err().unwrap();
    assert_eq!(error, "cannot prove a model that uses floor.qed yet");
}

/// The first value of `total` depends on that of `n`, and has to fit its type.
#[test]
fn first_values_that_depend_on_others() {
    let code = "go(self:ref) other
                -
                put i32 self out 1
                return";
    let names = [
        ("n", "n"),
        ("out", "out"),
        ("lit", "lit"),
        ("total", "total"),
    ];
    let first = |init: &str| {
        let items = format!("var total: 0..9 = {init}");
        prove(&model(&items, "out = 1"), &names, code)
    };
    assert_eq!(first("n + 5"), "proved");
    let wrong = first("n + 6");
    assert!(wrong.contains("initial-domain"), "{wrong}");
}

#[test]
fn conservation_compares_the_two_ends_of_an_enabled_step() {
    let total = r#"def total = n + out
expect "balance": conserved total"#;
    let transfer = model(total, "when n > 0 and out < 100\n    n -= 1\n    out += 1");
    let code = "go(self:ref) bool
        -
        a = get i32 self n
        b = get i32 self out
        empty = eq a 0
        full = eq b 100
        blocked = or empty full
        branch blocked 1 2
        -
        return false
        -
        x = sub i32 a 1
        y = add i32 b 1
        put i32 self n x
        put i32 self out y
        return true";
    assert_eq!(prove(&transfer, &NAMES, code), "proved");
    assert_eq!(sets(total, "out = 0", "r = let 0"), "wrong invariant at 0");
    let flag = r#"expect "flag": conserved (out == 0)"#;
    assert_eq!(sets(flag, "out = 0", "r = let 0"), "wrong invariant at 0");
    assert_eq!(
        sets(flag, "out = -out", "b = get i32 self out\n r = sub i32 0 b"),
        "proved"
    );
    let skipped = Spec::read(&model(r#"expect "set": conserved {out}"#, "out = 1"), "go").unwrap();
    assert_eq!(skipped.skipped, ["set"]);
}

#[test]
fn never_restricts_initial_states_and_both_sides_of_a_step() {
    let rule = r#"expect "limit": never out > 5"#;
    assert_eq!(sets(rule, "out = 6", "r = let 6"), "wrong invariant at 0");
    assert_eq!(
        sets(rule, "out = min(out, 5)", "r = get i32 self out"),
        "proved"
    );
    assert_eq!(
        sets(r#"expect "bad": never out == 0"#, "out = 1", "r = let 1"),
        "wrong initial-domain at 0"
    );
    let skipped = Spec::read(
        &model(r#"expect "set": never {out} subset of {lit}"#, "out = 1"),
        "go",
    )
    .unwrap();
    assert_eq!(skipped.skipped, ["set"]);
}

#[test]
fn membership_is_checked_in_guards_and_invariants() {
    assert_eq!(
        guarded(
            "when n in {3, 5}",
            "a3 = ne a 3\n a5 = ne a 5\n c = and a3 a5"
        ),
        "proved"
    );
    let rule = r#"expect "allowed": always out in {0, 2}"#;
    assert_eq!(sets(rule, "out = 1", "r = let 1"), "wrong invariant at 0");
    assert_eq!(sets(rule, "out = 2", "r = let 2"), "proved");
}

#[test]
fn bounded_quantifiers_respect_domains_and_scope() {
    for (test, code) in [
        ("some i, j in {0, n}: i < j", "r = gt a 0"),
        ("all i, j in 0..n where i != j: i + j > 1", "r = eq a 0"),
        ("all i in 1..n: i <= 4", "r = le a 4"),
        ("some i in 2..n: i == 4", "r = ge a 4"),
        ("some i in n..2: i < 2", "r = lt a 2"),
        (
            "all i in {2, n, 2} where i != 2: i > 4",
            "c = eq a 2\n d = gt a 4\n r = or c d",
        ),
        (
            "some b in {true, false} where b: b == lit",
            "r = get bool self lit",
        ),
        ("all i in {}: false", "r = let 1"),
        ("some i in {}: true", "r = let 0"),
        ("all i in 0..n: some j in {0, n}: j == i", "r = le a 1"),
        ("some i in {n}: twice(i) == 6", "r = eq a 3"),
    ] {
        assert_eq!(
            sets("", &format!("out = 1 if ({test}) else 0"), code),
            "proved",
            "{test}"
        );
    }
}

#[test]
fn quantified_rules_can_fail() {
    let rule = r#"expect "small": always (all i in 0..out: i <= 3)"#;
    assert_eq!(sets(rule, "out = 4", "r = let 4"), "wrong invariant at 0");
    assert_eq!(sets(rule, "out = 3", "r = let 3"), "proved");
}

#[test]
fn set_operations_compare_values_in_each_state() {
    for (expr, code) in [
        ("len({})", "r = let 0"),
        ("len({n, n, n})", "r = let 1"),
        ("len({n, 2} | {2, n})", "d = ne a 2\n r = add i32 d 1"),
        ("len({n, 2} & {n, 3})", "r = let 1"),
        ("len({len({1, 2}), n} & {2})", "r = let 1"),
        ("len(1..n)", "r = let a"),
        ("len(3..1)", "r = let 0"),
        (
            "1 if {n, 2} subset of 2..5 else 0",
            "c = ge a 2\n d = le a 5\n r = and c d",
        ),
        (
            "1 if {lit} subset of {true} else 0",
            "r = get bool self lit",
        ),
        ("1 if {} subset of {} else 0", "r = let 1"),
        ("1 if n in ({1, 3} | {4}) & {3, 5} else 0", "r = eq a 3"),
        ("1 if (some i in {n} & (1..3): i > 2) else 0", "r = eq a 3"),
    ] {
        assert_eq!(sets("", &format!("out = {expr}"), code), "proved", "{expr}");
    }
}

#[test]
fn limits_on_counting_are_explicit() {
    let count = |n| {
        sets(
            "",
            &format!("out = len({{{}}})", vec!["n"; n].join(",")),
            "r = let 1",
        )
    };
    assert_eq!(count(64), "proved");
    assert_eq!(count(65), "error: len supports at most 64 literal elements");
    assert_eq!(
        sets("", "out = len((1..3) | {2})", "r = let 3"),
        "error: len needs literal sets when combining sets"
    );
}

#[test]
fn subset_binds_the_element_type_even_when_the_left_set_is_empty() {
    for (set, sort) in [("{lit}", "Bool"), ("{n}", "Int")] {
        let spec = Spec::read(&model("", &format!("when {{}} subset of {set}")), "go").unwrap();
        let step = spec.step(&spec.state("pre_")).unwrap();
        assert!(!step.guard.contains("(or false)"));
        assert!(
            step.guard.contains(&format!("(forall ((member {sort}))")),
            "{}",
            step.guard
        );
    }
}

#[test]
fn a_pick_allows_any_one_consistent_result() {
    let action = "pick x from 1..3\n    when x != 2\n    out = x";
    for code in ["r = let 1", "r = let 3"] {
        assert_eq!(sets("", action, code), "proved");
    }
    assert!(sets("", action, "r = let 2").starts_with("wrong update"));
    assert!(sets("", action, "r = let 4").starts_with("wrong update"));
    assert_eq!(
        sets(r#"expect "small": always out < 3"#, action, "r = let 1"),
        "wrong invariant at 0"
    );
    assert_eq!(
        sets("", "pick x from {}\n    out = x", "r = let 0"),
        "never enabled"
    );
    assert_eq!(
        sets(
            "",
            "pick b from {true, false}\n    out = 1 if b else 0",
            "r = let 0"
        ),
        "proved"
    );
    assert_eq!(
        sets(
            "",
            "pick x from {1,2}\n    pick y from {x + 1}\n    out = x + y",
            "r = let 5"
        ),
        "proved"
    );
    assert_eq!(
        sets(
            "",
            "if n > SIZE:\n        pick x from {}\n        out = x\n    else:\n        out = 2",
            "r = let 2"
        ),
        "proved"
    );
    assert_eq!(
        guarded("pick x from 3..n\n    when x > 4", "c = lt a 5"),
        "proved"
    );
}

#[test]
fn a_pick_cannot_choose_again_for_another_field() {
    let text = model("", "pick x from {0,1}\n    n = x\n    out = x");
    let code = "go(self:ref) other\n -\n put i32 self n 0\n put i32 self out 1\n return";
    assert!(prove(&text, &NAMES, code).starts_with("wrong update"));
}

#[test]
fn step_properties_compare_endpoints_without_restricting_the_domain() {
    let rule = r#"expect "increases": always out >= was out"#;
    assert_eq!(sets(rule, "out = 0", "r = let 0"), "wrong invariant at 0");
    assert_eq!(sets(rule, "out = 100", "r = let 100"), "proved");
    // Starting at one must still be considered. Assuming the rule with
    // previous = current would incorrectly restrict all starts to zero.
    let change = r#"expect "move": always (out == 0 or out != was out)"#;
    assert_eq!(sets(change, "out = 1", "r = let 1"), "wrong invariant at 0");
    let impossible = r#"expect "strict": always out > was out"#;
    assert_eq!(
        sets(impossible, "out = 0", "r = let 0"),
        "wrong initial-domain at 0"
    );
    let via_def = r#"def lost = was (out + n) > out + n
expect "loss": never lost"#;
    assert_eq!(
        sets(via_def, "out = 0", "r = let 0"),
        "wrong invariant at 0"
    );
    let choices = "pick x from {0, 100}\n    out = x";
    assert_eq!(sets(rule, choices, "r = let 100"), "wrong invariant at 0");
    let skipped = Spec::read(
        &model(r#"expect "bad": conserved was out"#, "out = 0"),
        "go",
    )
    .unwrap();
    assert_eq!(skipped.skipped, ["bad"]);
}

#[test]
fn was_reads_the_state_before_any_assignments() {
    let action="out = 1\n    if lit:\n        out = 2\n        out = was out\n    else:\n        out = was out";
    assert_eq!(sets("", action, "r = get i32 self out"), "proved");
    let restore = "let saved = out\n    out = n\n    out = was (saved + n) - n";
    assert_eq!(sets("", restore, "r = get i32 self out"), "proved");
}

#[test]
fn model_loops_follow_checker_order_and_keep_local_scope() {
    for (domain, body, value) in [
        ("{2,1,2}", "out = out * 10 + i", 12),
        ("-1..1", "out = out * 10 + i", -99),
        ("{true,false,true}", "out = out * 10 + (1 if i else 2)", 21),
        ("{}", "out = 2", 0),
        ("2..1", "out = 2", 0),
        ("1..32", "out += 1", 32),
        ("1..3", "let k = out + i\n        out = k", 6),
        ("1..2", "for j in 1..2:\n            out += i * j", 9),
    ] {
        let body = format!("out = 0\n    for i in {domain}:\n        {body}");
        assert_eq!(
            sets("", &body, &format!("r = let {value}")),
            "proved",
            "{domain}"
        );
    }
    assert_eq!(
        guarded("for i in 1..3:\n        when n >= i", "c = lt a 3"),
        "proved"
    );
    assert_eq!(
        sets(
            "",
            "for i in 1..2:\n        out = i\n    out = was out",
            "r = get i32 self out"
        ),
        "proved"
    );
    assert_eq!(
        sets(
            "",
            "out = 0\n    for i in 1..2:\n        out += 51\n    out = 0",
            "r = let 0"
        ),
        "wrong invariant at 0"
    );
}

#[test]
fn model_loops_never_silently_truncate() {
    for (domain, why) in [
        ("1..33", "32 model loop iterations"),
        ("1..1000000000", "32 model loop iterations"),
        ("1..n", "literal integers"),
        ("{true,lit}", "literal truth values"),
        ("{1,n}", "literal integers"),
        ("n", "literal set or range"),
    ] {
        let result = sets(
            "",
            &format!("for i in {domain}:\n        out = 0"),
            "r = let 0",
        );
        assert!(result.contains(why), "{result}");
    }
    let nested = "for i in 1..6:\n        for j in 1..5:\n            out = 0";
    assert!(sets("", nested, "r = let 0").contains("32 model loop iterations"));
    assert!(
        sets("", "for i in 1..14:\n        out = out + out", "r = let 0").contains("too large")
    );
}

#[test]
fn maps_keep_values_and_partial_maps_keep_only_present_keys() {
    for (body, code) in [
        ("let m = {1: n, 2: 7}\n    out = m[1]", "r = let a"),
        (
            "let m = {1: out}\n    out = 0\n    out = m[1]",
            "r = get i32 self out",
        ),
        (
            "let m = map i in 1..3: n + i\n    out = m[2]",
            "r = add i32 a 2",
        ),
        (
            "let m = {true: n, false: 4}\n    out = m[true]",
            "r = let a",
        ),
        ("let m = {1: n, 1: 4}\n    out = m[1]", "r = let 4"),
        (
            "let m = {1: n, 3: 0}\n    let p = without(m, 3)\n    out = len(p)",
            "r = let 1",
        ),
        (
            "let m = without({1: n}, 1)\n    out = len(keys(m))",
            "r = let 0",
        ),
        ("let m = without({1: n}, 2)\n    out = m[1]", "r = let a"),
        (
            "let m = {1: 1, 3: 3}\n    out = m[n] if n in m else 0",
            "x = eq a 1\n y = eq a 3\n z = or x y\n r = mul i32 a z",
        ),
        ("let m = {}\n    out = m[n] if n in m else 5", "r = let 5"),
        (
            "let m = {3: true}\n    out = 1 if n in keys(m) else 0",
            "r = eq a 3",
        ),
        ("out = 1 if n not in {3: 0} else 0", "r = ne a 3"),
        (
            "let m = {2: 1}\n    out = m[n] if n in keys(m) else 0",
            "r = eq a 2",
        ),
        ("out = len(map i in 1..32: i)", "r = let 32"),
    ] {
        assert_eq!(sets("", body, code), "proved", "{body}");
    }
}

#[test]
fn missing_map_keys_do_not_acquire_default_values() {
    for (body, why) in [
        ("out = m[n]", "known key"),
        ("out = m[2]", "known key"),
        ("out = m[n] if n in other else 1", "known key"),
        ("out = m[n] if 1 in m else 1", "known key"),
        ("out = m[n] if n in {1} else 1", "known key"),
        ("out = m[n] if lit else 1", "known key"),
        ("out = m[n] if n in keys(m,m) else 0", "keys needs"),
        (
            "out = m[n] if n in values(m) else 0",
            "proofs need literal sets",
        ),
        ("out = m[1] if 1 in m else true", "fallback"),
        ("out = m[n] if n in m else true", "fallback"),
        ("out = m[lit]", "different types"),
        ("out = len({1: 2, true: 0})", "different types"),
        ("out = len({n: 0})", "literal map keys"),
        ("out = len(without(m,n))", "literal map keys"),
        ("out = len(map i in 1..33: i)", "32 keys"),
        ("out = m", "map needs a key"),
        ("out = n[0]", "finite map"),
        ("out = 1 if lit in m else 0", "wrong type"),
        ("out = len(keys(n))", "finite map"),
        ("out = len(keys(m,m))", "keys needs"),
        ("out = len(without(m))", "without needs"),
        ("out = len(map i,j in 1..2: i)", "one map key"),
    ] {
        let action = format!("let m = {{1: 3}}\n    let other = {{2: 4}}\n    {body}");
        let verdict = sets("", &action, "r = let 0");
        assert!(verdict.contains(why), "{body}: {verdict}");
    }
}

#[test]
fn persistent_map_entries_are_independent_fields() {
    let text = model("var m: map 1..2 to 0..9 = map i in 1..2: i", "out = m[2]");
    let check = |field: &str, extra: &str| {
        prove(
            &text,
            &[NAMES[0], NAMES[1], NAMES[2], ("m", "data")],
            &format!(
                "go(self:ref) other
-
r = get i32 self data.{field}
put i32 self out r
{extra}
return"
            ),
        )
    };
    assert_eq!(check("k2", ""), "proved");
    assert!(check("k1", "").starts_with("wrong update"));
    assert!(check("k2", "put i32 self data.k1 r").starts_with("wrong update"));
    assert_eq!(
        Spec::read(&text, "go").unwrap().initial().unwrap()["m.k2"],
        "2"
    );
}

#[test]
fn state_map_domains_are_bounded() {
    let read = |domain: &str| {
        Spec::read(
            &model(
                &format!("var m: map {domain} to bool = map i in {domain}: true"),
                "out = 0",
            ),
            "go",
        )
    };
    for size in [1, 32] {
        let spec = read(&format!("1..{size}")).unwrap();
        assert_eq!(spec.vars.len(), size + 3);
        assert_eq!(spec.initial().unwrap()["m.k1"], "true");
    }
    for (domain, msg) in [
        ("1..33", "1 to 32"),
        ("1..SIZE", "literal endpoints"),
        ("bool", "literal integer range"),
    ] {
        assert!(read(domain).err().unwrap().contains(msg), "{domain}");
    }
}

#[test]
fn map_entries_keep_their_own_type() {
    let text = model(
        "var flags: map 0..1 to bool = {0: true, 1: false}",
        "lit = flags[0]",
    );
    assert_eq!(
        prove(
            &text,
            &[NAMES[0], NAMES[1], NAMES[2], ("flags", "bits")],
            "go(self:ref) other
 -
 r = get bool self bits.k0
 put bool self lit r
 return"
        ),
        "proved"
    );
}

#[test]
fn map_writes_preserve_other_entries() {
    let check = |decl: &str, body: &str, ops: &str| {
        prove(
            &model(&format!("var m: {decl}"), body),
            &[NAMES[0], NAMES[1], NAMES[2], ("m", "data")],
            &format!("go(self:ref) other\n -\n {ops}\n return"),
        )
    };
    let total = "map 1..2 to 0..9 = {1: 0, 2: 1}";
    assert_eq!(check(total, "m[1] = 4", "put i32 self data.k1 4"), "proved");
    assert!(check(total, "m[1] = 4", "put i32 self data.k2 4").starts_with("wrong update"));
    assert!(check(total, "m[n] = 4", "").contains("wrong invariant"));
    let partial = "partial map 1..2 to int = {}";
    let put = "put i32 self data.k1 4\n put bool self data.p1 true";
    assert_eq!(check(partial, "m[1] = 4", put), "proved");
    assert!(check(partial, "m[1] = 4", "put i32 self data.k1 4").starts_with("wrong update"));
    assert_eq!(
        check(partial, "m = without(m, 1)", "put bool self data.p1 false"),
        "proved"
    );
    assert_eq!(
        check(
            partial,
            "m = without(m, 1)\n    out = m[1] if 1 in m else 3",
            "put bool self data.p1 false\n put i32 self out 3"
        ),
        "proved"
    );
    assert_eq!(
        check(
            partial,
            "lit = 1 in m",
            "r = get bool self data.p1\n put bool self lit r"
        ),
        "proved"
    );
    assert!(check(partial, "out = m[1]", "").contains("membership guard"));
    assert!(check(partial, "m[1] += 1", "").contains("direct assignment"));
    assert!(check(partial, "m = {}", "").contains("only removal"));

    assert!(check(partial, "m = without(other, 1)", "").contains("only removal"));
    assert!(check(partial, "m = bogus(m, 1)", "").contains("only removal"));
    assert!(check("partial map 1..2 to bool = {}", "out = 0", "").contains("need int"));
    assert!(check("partial map 1..2 to int = {1: 2}", "out = 0", "").contains("start empty"));
    assert_eq!(
        check(
            partial,
            "m[1] = 4\n    m = without(m, 2)\n    out = len(m)",
            &format!("{put}\n put bool self data.p2 false\n put i32 self out 1")
        ),
        "proved"
    );
    let spec = Spec::read(&model(&format!("var m: {partial}"), "out = 0"), "go").unwrap();
    assert_eq!(spec.initial().unwrap()["m.p1"], "false");
    assert_eq!(spec.initial().unwrap()["m.k1"], "0");
}

#[test]
fn state_sets_preserve_independent_membership() {
    let check = |body: &str, ops: &str| {
        prove(
            &model("var seen: set of 1..2 = {1}", body),
            &[NAMES[0], NAMES[1], NAMES[2], ("seen", "flags")],
            &format!("go(self:ref) other\n -\n {ops}\n return"),
        )
    };
    assert_eq!(
        check(
            "lit = 2 in seen",
            "r = get bool self flags.s2\n put bool self lit r"
        ),
        "proved"
    );
    assert_eq!(
        check("seen = with(seen, 1)", "put bool self flags.s1 true"),
        "proved"
    );
    assert!(
        check("seen = with(seen, 1)", "put bool self flags.s2 true").starts_with("wrong update")
    );
    assert_eq!(
        check(
            "seen = without(seen, 1)\n    seen = with(seen, 2)\n    out = len(seen)",
            "put bool self flags.s1 false\n put bool self flags.s2 true\n put i32 self out 1"
        ),
        "proved"
    );
    for body in [
        "seen = without(other, 1)",
        "seen = bad(seen, 2)",
        "seen = {}",
    ] {
        assert!(check(body, "").starts_with("error:"), "{body}");
    }
    let text = model("var seen: set of 1..2 = {1}", "out = 0");
    let state = Spec::read(&text, "go").unwrap().initial().unwrap();
    assert_eq!(state["seen.s1"], "(or false (= 1 1))");
    assert_eq!(state["seen.s2"], "(or false (= 2 1))");
}

#[test]
fn state_set_initial_values_stay_in_range() {
    let read = |init: &str| {
        Spec::read(
            &model(&format!("var seen: set of 1..2 = {init}"), "out = 1"),
            "go",
        )
    };
    assert!(read("{3}").err().unwrap().contains("outside domain"));
    assert!(read("any").is_err());
    assert_eq!(read("{}").unwrap().initial().unwrap()["seen.s1"], "false");
}

#[test]
fn loop_membership_is_a_snapshot() {
    let check = |decl: &str, body: &str, ops: &str| {
        prove(
            &model(&format!("var m: {decl}"), body),
            &[NAMES[0], NAMES[1], NAMES[2], ("m", "data")],
            &format!("go(self:ref) other\n -\n {ops}\n return"),
        )
    };
    let set = "set of 1..2 = {}";
    let body = "for i in m:\n        m = without(m, 2)\n        out = i";
    let text = model("var m: set of 1..2 = {}", body);
    let spec = Spec::read(&text, "go").unwrap();
    let step = spec.step(&spec.state("pre_")).unwrap();
    assert_eq!(
        step.post["out"],
        "(ite pre_m.s2 2 (ite pre_m.s1 1 pre_out))"
    );
    assert_eq!(check(set,"lit = false\n    for i in m:\n        lit = true","a = get bool self data.s1\n b = get bool self data.s2\n r = or a b\n put bool self lit r"),"proved");
    let partial = "partial map 1..1 to int = {}";
    assert_eq!(
        check(
            partial,
            "lit = false\n    for i in keys(m):\n        lit = true",
            "a = get bool self data.p1\n put bool self lit a"
        ),
        "proved"
    );
    assert_eq!(
        check(
            "map 1..2 to int = {1: 1, 2: 2}",
            "for i in keys(m):\n        out = i",
            "put i32 self out 2"
        ),
        "proved"
    );
}

#[test]
fn absent_iterations_do_not_impose_guards() {
    let text = model("var m: set of 1..1 = {}", "for i in m:\n        when n > i");
    let spec = Spec::read(&text, "go").unwrap();
    let step = spec.step(&spec.state("pre_")).unwrap();
    assert!(
        step.guard.contains("(=> (and true pre_m.s1)"),
        "{}",
        step.guard
    );
    assert_eq!(step.post["n"], "pre_n");
}

#[test]
fn a_function_of_a_map_is_not_its_key_set() {
    let text = model(
        "var m: partial map 1..2 to int = {}",
        "for i in other(m):\n        out = i",
    );
    let spec = Spec::read(&text, "go").unwrap();
    assert!(spec
        .step(&spec.state("pre_"))
        .unwrap_err()
        .contains("literal set or range"));
}

#[test]
fn constructors_establish_initial_values_from_arbitrary_storage() {
    use crate::support::{fields, program, verdict};
    let check = |n: i32, ops: &str| {
        let text=format!("model \"Counter\"\nvar n: 0..10 = {n}\nexpect \"initial\": always n == 3\nexpect \"same\": conserved n\ncheck:\n    deadlock off\n");
        let code = program(&format!("init(self:ref) other\n -\n {ops}\n return"));
        verdict(&qedo_flow::plan(&text, "@init", &fields(&[("n", "n")]), &code).unwrap())
    };
    assert_eq!(check(3, "put i32 self n 3"), "proved");
    assert!(check(3, "put i32 self n 2").starts_with("wrong update"));
    assert!(check(3, "").starts_with("wrong update"));
    assert!(check(4, "put i32 self n 4").starts_with("wrong initial-domain"));
}

#[test]
fn symbolic_keys_select_one_slot_and_require_a_valid_index() {
    let check = |decl: &str, body: &str, one: &str, two: &str| {
        let text = model(&format!("var m: {decl}"), body).replace("0..SIZE = 4", "1..2 = 1");
        prove(
            &text,
            &[NAMES[0], NAMES[1], NAMES[2], ("m", "data")],
            &format!(
                "go(self:ref) other
 -
 a = get i32 self n
 c = eq a 1
 branch c 1 2
 -
 {one}
 return
 -
 {two}
 return"
            ),
        )
    };
    let map = "map 1..2 to 0..9 = {1: 0, 2: 0}";
    let first = "r = get i32 self data.k1\n put i32 self out r";
    let second = "s = get i32 self data.k2\n put i32 self out s";
    assert_eq!(
        check(map, "let x = n\n    out = m[x]", first, second),
        "proved"
    );
    assert!(check(map, "out = m[n]", first, first).starts_with("wrong update"));
    assert!(check(map, "out = m[n+1]", first, second).starts_with("wrong invariant"));
    assert_eq!(
        check(
            map,
            "m[n] = 4",
            "put i32 self data.k1 4",
            "put i32 self data.k2 4"
        ),
        "proved"
    );
    let partial = "partial map 1..2 to int = {}";
    assert_eq!(
        check(
            partial,
            "m[n] = 4",
            "put i32 self data.k1 4\n put bool self data.p1 true",
            "put i32 self data.k2 4\n put bool self data.p2 true"
        ),
        "proved"
    );
    assert_eq!(
        check(
            partial,
            "m = without(m,n)",
            "put bool self data.p1 false",
            "put bool self data.p2 false"
        ),
        "proved"
    );
    assert_eq!(
        check(
            "set of 1..2 = {}",
            "m = with(m,n)",
            "put bool self data.s1 true",
            "put bool self data.s2 true"
        ),
        "proved"
    );
    assert!(check("set of 1..2 = {}", "m = without(m,n+2)", "", "").starts_with("wrong invariant"));
    assert_eq!(
        check(map, "if n > 2:\n        m[n+1] = 8", "", ""),
        "proved"
    );
}

#[test]
fn result_contract_is_tied_to_the_observed_post_state() {
    let run = |term: &str, body: &str, ret: &str| {
        prove(
            &model(&format!("def result_go = {term}"), body),
            &NAMES,
            &format!("go(self:ref) int\n -\n put i32 self out 1\n return {ret}"),
        )
    };
    assert_eq!(run("out + 1", "out = 1", "2"), "proved");
    assert!(run("out", "out = 1", "2").starts_with("wrong result"));
    assert!(run("out", "when n > 2\n    out = 1", "1").starts_with("wrong guard"));
    let pick = "pick x from {0,1}\n    out = x";
    assert_eq!(run("out", pick, "1"), "proved");
    assert!(run("out", pick, "0").starts_with("wrong result"));
    assert!(run("lit", pick, "1").contains("must be a whole number"));
    assert!(run("out", pick, "true").contains("requires an integer"));
}
