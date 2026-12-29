//! Types like `A or B`. One with few values must behave like a constant set
//! with the same values.

use super::compile_errors::first_error;
use qedo_checker::compile::compile;
use qedo_checker::conform::testgen;
use qedo_checker::explore::Options;
use qedo_checker::ir::I;
use qedo_checker::{check_with, render};

const HEAD: &str = "\
type Colour = red | blue
type Msg = Ping(n: 0..1, who: P) | Stop
type Dot = {a: 0..1, b: 0..1}
type Low = {a: 0..0, b: Colour}
actor P count 2:
    var v: 0..2 = 0
    action Act:
        x = me
";

/// What a check says of `body`, where `T` is this type.
fn said(kind: &str, mixed: &str, body: &str, opts: &Options) -> String {
    let src = format!("{HEAD}{kind} T = {mixed}\n{body}");
    match check_with(&src, opts) {
        Ok(reports) => {
            let text: String = reports.iter().map(render).collect();
            // The type itself is written in another way.
            let lines = text.lines().map(|l| match l.split_once("its type is ") {
                Some((start, _)) => start,
                None => l,
            });
            lines.collect::<Vec<_>>().join("\n")
        }
        Err(d) => panic!("{}\n{src}", d[0].render(&src)),
    }
}

/// Checks `body` with the type and with a constant set of all its `values`,
/// and returns what both say.
#[track_caller]
fn same(ty: &str, values: &str, body: &str) -> String {
    let mut first = None;
    for (symmetry, skip) in [(true, false), (false, false), (true, true), (false, true)] {
        let opts = Options {
            symmetry: Some(symmetry),
            skip_orders: Some(skip),
            ..Options::default()
        };
        let one = said("type", ty, body, &opts);
        let other = said("const", values, body, &opts);
        assert_eq!(
            one, other,
            "{ty}, symmetry {symmetry}, skip {skip}:\n{body}"
        );
        first.get_or_insert(one);
    }
    first.unwrap()
}

#[test]
fn like_a_constant_set_with_its_values() {
    let numbers = "0..2 or Colour or P or none";
    let values = "{0, 1, 2, red, blue, P[1], P[2], none}";
    let body = "var x: T = 0
action Up:
    when x in 0..2
    x += 1
action Pick:
    pick v from T
    x = v
action Match:
    match x:
        case none:
            x = red
        case red:
            x = blue
        case blue:
            x = none
        case _:
            when false
expect \"a copy\": possible x == P[2]
expect \"no colour\": always x not in Colour
expect \"back\": always eventually x == none
";
    let text = same(numbers, values, body);
    assert!(text.contains("`x` would become 3; "), "{text}");
    assert!(text.contains("✓ \"a copy\" holds"), "{text}");
    assert!(text.contains("✗ \"no colour\" fails"), "{text}");
    assert!(text.contains("\n8 reachable states"), "{text}");

    // Messages, sets, lists and maps of them.
    let messages = "Msg or (set of 0..1) or P";
    let values = "{Stop, Ping(n: 0, who: P[1]), Ping(n: 1, who: P[1]), Ping(n: 0, who: P[2]), \
                  Ping(n: 1, who: P[2]), {}, {0}, {1}, {0, 1}, P[1], P[2]}";
    let body = "var x: T = {}
var kept: set of T = {}
var by: map 0..1 to T = {0: Stop, 1: {}}
channel net: T max 1
actor Q:
    on Ping(n: i, who: p) from net:
        by[i] = p
    on m from net:
        x = m
        by[0] = m
action Send(n: 0..1):
    send Ping(n: n, who: P[1]) on net
action SendSet:
    when x == {}
    x = with(x, 1)
    send x on net
action Keep:
    when len(kept) < 1
    kept = with(kept, x)
expect \"sets\": possible by[0] == {1} and x == P[2]
expect \"numbers\": always x != Ping(n: 1, who: P[1])
";
    let text = same(messages, values, body);
    assert!(text.contains("✓ \"sets\" holds"), "{text}");
    assert!(text.contains("✗ \"numbers\" fails"), "{text}");
}

/// Whether a part may change depends on the others: `a` can only become 1 in
/// a `Dot`, whose `b` is a number.
#[test]
fn parts_of_a_record_or_another() {
    let body = "var x: T = Low {a: 0, b: red}
action A:
    x.a = 1
action Number:
    x.b = 0
action Colours:
    x.b = blue
expect \"r\": possible x == Dot {a: 1, b: 0}
";
    let values = "{Low {a: 0, b: red}, Low {a: 0, b: blue}, Dot {a: 0, b: 0}, Dot {a: 0, b: 1}, \
                  Dot {a: 1, b: 0}, Dot {a: 1, b: 1}, P[1], P[2]}";
    let text = same("Low or Dot or P", values, body);
    assert!(text.contains("✓ \"r\" holds"), "{text}");
    assert!(text.contains("{ a: 1, b: red }"), "{text}");
}

/// With `skip orders`, a write to a part of `x` depends on the other parts.
#[test]
fn a_wrong_part_after_a_step_of_its_own() {
    let src = "var x: (0..0, 0..1) or (1..1, 1..1) = (0, 0)
actor A:
    process:
        x[1] = 1
actor B:
    var l: 0..1 = 0
    process:
        l = 1
        then second
        x[0] = 1
";
    let opts = Options {
        skip_orders: Some(true),
        ..Options::default()
    };
    let text = render(&check_with(src, &opts).unwrap()[0]);
    assert!(text.contains("would become (1, 0)"), "{text}");
}

/// The variable of a copy, reached through a value of several types.
#[test]
fn a_variable_of_a_copy_inside() {
    let body = "var x: T = P[1]
action Up:
    when x in P
    x.v = 2
action Field:
    when x == Dot {a: 0, b: 0}
    x.a = 1
action Turn:
    x = Dot {a: 0, b: 0}
expect \"up\": possible P[2].v == 2
expect \"dot\": possible x == Dot {a: 1, b: 0}
";
    let values = "{Dot {a: 0, b: 0}, Dot {a: 0, b: 1}, Dot {a: 1, b: 0}, Dot {a: 1, b: 1}, \
                  P[1], P[2]}";
    let text = same("Dot or P", values, body);
    assert!(text.contains("✓ \"up\" holds"), "{text}");
    assert!(text.contains("✓ \"dot\" holds"), "{text}");
}

/// Only the running step shows whether `x.v` is a variable of a copy.
#[test]
fn a_field_that_may_be_a_variable() {
    let open = |ty: &str, field: &str| {
        let src = format!("{HEAD}type T = {ty}\nvar x: T = P[1]\naction Up:\n    x.{field} = 1\n");
        let m = compile(&src, &qedo_core::parse(&src).model)
            .unwrap()
            .remove(0);
        let mut code = m.programs.iter().flat_map(|p| &p.code);
        code.any(|ins| matches!(&ins.i, I::Assign { target, .. } if target.open))
    };
    assert!(open("Dot or P", "v"));
    assert!(!open("Dot or P", "a"));
}

const NO_KEYS: &str = "const K = {k for k in 1..1 if k > 1}\n";

/// How many states there are, if every rule holds. Checked with and without
/// symmetry.
#[track_caller]
fn all_hold(src: &str) -> usize {
    let count = |symmetry: bool| {
        let opts = Options {
            symmetry: Some(symmetry),
            ..Options::default()
        };
        let text =
            render(&check_with(src, &opts).unwrap_or_else(|d| panic!("{}", d[0].render(src)))[0]);
        assert!(!text.contains('✗'), "{src}\n{text}");
        let (rest, _) = text.split_once(" reachable state").unwrap();
        rest.split(' ')
            .next_back()
            .unwrap()
            .parse::<usize>()
            .unwrap()
    };
    let n = count(true);
    assert_eq!(n, count(false), "{src}");
    n
}

/// Every operation takes `{}` as the empty map and as the empty set, in both
/// ways to make it and to store it.
#[test]
fn operations_on_an_empty_map() {
    for made in ["{}", "map k in K: 0"] {
        for ty in [
            "map K to 0..1",
            "set of 0..1",
            "(map K to 0..1) or (set of 0..1)",
            "(set of 0..1) or (map K to 0..1)",
            "O",
            "O or bool",
            "(map K to 0..1) or none",
        ] {
            let src = format!(
                "{NO_KEYS}const O = {{(map k in K: 0), 5}}\ntype V = {ty}\ndef few = {{0, 1}}\nvar x: V = {made}\n\
                 var y: 0..1 = 0\naction A:\n    when x in powerset(few) and x in maps(K, few)\n    \
                 x = {made}\n    y = 1 - y\n\
                 expect \"parts\": always {{}} in powerset(few) and {{}} in maps(K, few)\n\
                 expect \"others\": always {{}} not in maps({{1}}, few) and {{1}} not in maps(K, few)\n\
                 expect \"built\": always x in {{s for s in powerset(few)}} and x in {{s for s in maps(K, few)}}\n\
                 expect \"equal\": always x == {{}} and x == (map k in K: 1) and [x] == [{{}}] and x in {{{{}}}}\n\
                 expect \"empty\": always all k in x: k == 7\n\
                 expect \"runs\": possible y == 1\n"
            );
            assert_eq!(all_hold(&src), 2, "{ty} {made}");
        }
        for ty in [
            "(map K to 0..1) or (set of 0..1)",
            "map K to 0..1",
            "set of 0..1",
        ] {
            let src = format!(
                "{NO_KEYS}var x: {ty} = {made}\nvar y: 0..1 = 0\naction A:\n    y = len(x - x)\n    x = x - {{}}\n\
                 expect \"len\": always len(x) == 0 and x - x == {{}} and x | {{}} == {{}}\n"
            );
            assert_eq!(all_hold(&src), 1, "{ty} {made}");
        }
    }
    let src = format!(
        "{NO_KEYS}var x: map K to 0..1 = {{}}\nexpect \"at\": always x[1] == 0\naction A:\n    x[1] = 1\n"
    );
    let text = render(&check_with(&src, &Options::default()).unwrap()[0]);
    assert_eq!(
        text.matches("1 is not a key of this map").count(),
        2,
        "{text}"
    );
}

/// A set with members is no map without keys.
#[test]
fn a_set_cannot_be_indexed() {
    let src = "var x: (map 0..1 to 0..1) or (set of 0..1) = {1}\naction A:\n    x = {0}\n\
               expect \"at\": always x[0] == 0\n";
    let text = render(&check_with(src, &Options::default()).unwrap()[0]);
    assert!(text.contains("{1} cannot be indexed"), "{text}");
    assert!(!text.contains("is not a key"), "{text}");
    let src = src.replace("x = {0}", "x[0] = 1");
    let text = render(&check_with(&src, &Options::default()).unwrap()[0]);
    assert!(text.contains("{1} cannot be updated this way"), "{text}");
}

/// `{}` may be a map or a set, so it can stand next to both.
#[test]
fn an_empty_map_next_to_others() {
    let src = "const E = {{}}\nconst M = {{0: 1}}\nvar x: E = {}\nvar y: M = {0: 1}\n\
               action A:\n    x = {}\n\
               expect \"r\": always x != {0: 1} and y != {} and {0: 1} not in {x} and {} not in {y}\n";
    assert_eq!(all_hold(src), 1);
    let error =
        first_error("const M = {{0: 1}}\nvar y: M = {0: 1}\nexpect \"r\": always y != {1}\n");
    assert!(error.contains("these can never be equal"), "{error}");
}

/// Without weights, each value has the same.
#[test]
fn an_empty_map_of_weights() {
    for weights in ["{}", "map k in K: 5"] {
        let src = format!(
            "{NO_KEYS}var x: 0..3 = 0\naction A:\n    pick v from 1..3 weighted {weights}\n    x = v\n\
             expect \"all\": possible x == 3\n"
        );
        assert_eq!(all_hold(&src), 4);
    }
}

/// A record of another type with `{}` in it, and a copy beside it.
#[test]
fn an_empty_map_goes_from_type_to_type() {
    let src = format!(
        "{NO_KEYS}type R = {{m: map K to bool, n: 0..1}}\ntype S = {{m: set of 0..1, n: 0..1}}\n\
         var x: R = R {{m: map k in K: true, n: 0}}\nvar y: S = S {{m: {{}}, n: 0}}\n\
         action A:\n    x = y\naction B:\n    y.n = 1\nexpect \"r\": always x == y or y.n == 1\n"
    );
    assert_eq!(all_hold(&src), 3);
    let m = compile(&src, &qedo_core::parse(&src).model)
        .unwrap()
        .remove(0);
    let tests = testgen::generate(&m, testgen::Cover::Transitions, 100).unwrap();
    let text = tests.doc.text();
    assert!(text.contains("\"x\":{\"m\":{},\"n\":1}"), "{text}");
    assert!(text.contains("\"y\":{\"m\":[],\"n\":1}"), "{text}");
    let src = format!(
        "{NO_KEYS}actor P count 2:\n    var v: 0..1 = 0\n\
         const S = {{(P[1], {{}}), (P[2], map k in K: true)}}\nvar x: S or 7..7 = 7\n\
         action A(p: P):\n    x = (p, {{}})\nexpect \"r\": always x == 7 or x in S\n"
    );
    let text = render(&check_with(&src, &Options::default()).unwrap()[0]);
    assert!(text.contains("all 2 reachable states"), "{text}");
}

/// `{}` is one value, whichever type it is for and wherever it is.
#[test]
fn an_empty_map_inside_a_value() {
    let states = |src: &str| {
        let texts: Vec<_> = check_with(src, &Options::default())
            .unwrap_or_else(|d| panic!("{}", d[0].render(src)))
            .iter()
            .map(render)
            .collect();
        let count = |text: &String| {
            assert!(!text.contains('✗'), "{src}\n{text}");
            let (_, rest) = text
                .split_once("hold in all ")
                .or(text.split_once("holds in all "))
                .unwrap();
            rest.split(' ').next().unwrap().to_string()
        };
        texts.iter().map(count).collect::<Vec<_>>().join(" ")
    };
    for ty in [
        "((set of 0..1) or (map K to bool), 0..1) or bool",
        "((map K to bool), 0..1) or ((set of 0..1), 0..1) or bool",
        "S or bool",
        "S or (set of 0..1, 0..1) or bool",
    ] {
        let src = format!(
            "const K = {{}}\nconst S = {{(map k in K: true, 0), 5}}\ntype T = {ty}\n\
             var x: T = true\naction A:\n    x = ({{}}, 0)\n\
             action B:\n    x = (map k in K: true, 0)\n\
             expect \"r\": always x == true or x == ({{}}, 0)\n\
             expect \"s\": always x == true or x in S and x in {{({{}}, 0)}}\n"
        );
        assert_eq!(states(&src), "2", "{ty}");
    }
    // Also without a type of several, and for a size that leaves no keys.
    let src = "const N = 1\nconst K = {k for k in 1..1 if k <= N}\n\
               const Start = {(map k in K: 0, true), (map k in K: 1, false)}\n\
               var x: list of map K to 0..1 max 1 = []\nvar y: Start or 7..7 = 7\n\
               var m: map (Start or bool) to 0..1 = map k in (Start | {true, false}): 0\n\
               action Go(s: Start):\n    x = [s[0]]\n    y = s\n\
               expect \"one\": always N > 0 or [{}] == [map k in K: 0]\n\
               expect \"in\": always N > 0 or x == [] or x in {[{}]}\n\
               check:\n    deadlock off\n    N in 0..1\n";
    assert_eq!(states(src), "3 3");
}

#[test]
fn numbers_of_int_and_a_range() {
    let src = |start: &str| {
        format!(
            "type C = red | blue\nvar x: int or 0..100 or C = {start}\naction Up:\n    \
             when x not in C\n    x += 1\nexpect \"r\": always x != 60\ncheck:\n    int in -8..8\n"
        )
    };
    let opts = Options::default();
    let holds = |start: &str| {
        let reports = check_with(&src(start), &opts).unwrap();
        render(&reports[0])
    };
    // A range says itself how far it goes.
    assert!(holds("50").contains("✗ \"r\" fails after 10 steps"));
    let text = holds("-9");
    assert!(text.contains("beyond the `int` range"), "{text}");
}

#[test]
fn timers_count_to_zero() {
    let timer = |ty: &str| {
        let head = "type C = red | blue\nconst Few = {0, 1, 2, red}\nconst Two = {-1, 0, 2}\n";
        first_error(&format!(
            "{head}actor K:\n    timer t: {ty}\n    action Go:\n        when t == none\n        \
             start t for 1\n"
        ))
    };
    for ty in [
        "0..3 or C",
        "C or 0..3 or none",
        "Few or 3..5",
        "4..5 or Few or 0..3",
        "int or C",
        "C or int",
        "0..1 or bool or 1..2",
        "Two or 1..1",
    ] {
        assert_eq!(timer(ty), "(the model compiled)", "{ty}");
    }
    let why = "a timer counts down to 0, so it needs a range with a 0, like `0..3`";
    for ty in [
        "1..3 or C",
        "C or bool",
        "Few or 4..5",
        "Two or C",
        "-3..-1 or C",
    ] {
        assert_eq!(timer(ty), why, "{ty}");
    }
}

#[test]
fn comparisons_that_can_never_be_true() {
    let head =
        "type C = red | blue\ntype M = Hi(n: 0..1) | Bye\nconst Five = {5, 7}\nconst K = 2\n\
                var x: 0..2 or Five = 0\nvar y: C or (0..1, bool) or none = none\n\
                actor A count 2:\n    var o: A or C = red\n";
    let with = |line: &str| first_error(&format!("{head}expect \"r\": always {line}\n"));
    let fine = "(the model compiled)";
    for line in [
        "x == 5",
        "x != 9",
        "y == red",
        "y == (1, true)",
        "y == none",
        "x != A[1].id",
        "A[1].o == A[2]",
        "A[1].o == red",
        "A[1].o != y",
        "x < 3",
    ] {
        assert_eq!(with(line), fine, "{line}");
    }
    let never = "these can never be equal: the left side is";
    for (line, sides) in [
        ("x == red", "0..2 or {5, 7}, the right side is red"),
        (
            "y == 1",
            "{red, blue} or (0..1, bool) or none, the right side is 1",
        ),
        (
            "x == y",
            "0..2 or {5, 7}, the right side is {red, blue} or (0..1, bool) or none",
        ),
        ("A[1].o == 1", "A or {red, blue}, the right side is 1"),
        (
            "A[1].o == x",
            "A or {red, blue}, the right side is 0..2 or {5, 7}",
        ),
    ] {
        assert_eq!(with(line), format!("{never} {sides}"), "{line}");
    }
    // Every number of `x` is one by mistake for a copy.
    let go = |ty: &str| {
        let act = "    action Go:\n        for p in A:\n            assert p != z\n";
        first_error(&format!("{head}{act}var z: {ty} = 0\n"))
    };
    let text = go("0..2 or 5..7");
    assert!(text.starts_with(never), "{text}");
    // Those of a constant may be others for another size.
    assert_eq!(go("0..2 or Five"), fine);
    assert_eq!(go("0..2 or C"), fine);
}

#[test]
fn a_field_of_one_of_several_records() {
    let head = "type C = red | blue\ntype R = {a: 0..1, b: C}\ntype S = {a: bool}\n\
                type U = Hi(a: C) | Bye\nconst N = 1\nconst Known = {S {a: true}}\n\
                const Later = {} if N == 1 else Known\n\
                const Few = {1, 2} if N == 1 else Known\n";
    let rule = |ty: &str, line: &str| {
        first_error(&format!(
            "{head}actor A count 2:\n    var a: (0..1, 0..1) = (0, 1)\nvar x: {ty} = R {{a: 0, b: red}}\n\
             expect \"r\": always x in S or {line}\n"
        ))
    };
    let fine = "(the model compiled)";
    // Those of each that has the field, and nothing where one may hide it.
    for (ty, line, field) in [
        (
            "R or S or A or 0..1",
            "x.a == red",
            Some("0..1 or bool or (0..1, 0..1)"),
        ),
        ("R or S or bool", "x.b == 1", Some("{red, blue}")),
        ("R or A", "x.b == 1", None),
        ("R or A", "x.id == red", None),
        ("U or R or A", "x.a == red", None),
        ("U or R or A", "x.a == 2", None),
        ("R or A", "x.a == 1", None),
        ("R or Known", "x.a == true", None),
        // A constant set may have other values in another check.
        ("R or Later", "x.a == true", None),
        ("R or Few", "x.a == true", None),
    ] {
        let got = rule(ty, line);
        match field {
            None => assert_eq!(got, fine, "{ty}: {line}"),
            Some(field) => {
                let want = format!("these can never be equal: the left side is {field}, ");
                assert!(got.starts_with(&want), "{ty}: {line}\n{got}");
            }
        }
    }
}

#[test]
fn cases_for_each_type() {
    let head = "type C = red | blue\ntype M = Hi(n: 0..1) | Bye\nconst Some = {red, 4}\n";
    let go = |ty: &str, start: &str, cases: &[&str]| {
        let cases: String = cases
            .iter()
            .map(|c| format!("        case {c}:\n            x = {start}\n"))
            .collect();
        first_error(&format!(
            "{head}var x: {ty} = {start}\naction Go:\n    match x:\n{cases}"
        ))
    };
    let fine = "(the model compiled)";
    let all = ["red", "blue", "Hi(n: k)", "Bye"];
    assert_eq!(go("C or M", "red", &all), fine);
    assert_eq!(
        go("C or M or none", "red", &["none", "Hi(n: 1)", "blue"]),
        fine
    );
    let more = [&all[..], &["other"]].concat();
    assert_eq!(go("C or M or 0..1", "red", &more), fine);
    let never = "this case can never match: the value is always one of";
    let got = go("C or 0..1", "red", &["Bye", "other"]);
    assert_eq!(got, format!("{never} {{red, blue}} or 0..1"));
    assert_eq!(go("Some or bool", "red", &["red", "other"]), fine);
}
