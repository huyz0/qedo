//! `partial map K to V`: a map that may lack keys. One with few values must
//! behave like a constant set of maps, where a step writes the whole new map.

use super::compile_errors::first_error;
use qedo_checker::compile::compile;
use qedo_checker::conform::testgen;
use qedo_checker::explore::Options;
use qedo_checker::ir::Model;
use qedo_checker::{check_with, render};

fn said_with(src: &str, opts: &Options) -> String {
    match check_with(src, opts) {
        Ok(reports) => reports.iter().map(render).collect(),
        Err(d) => panic!("{}\n{src}", d[0].render(src)),
    }
}

#[track_caller]
fn said(src: &str) -> String {
    said_with(src, &Options::default())
}

#[track_caller]
fn has(src: &str, wanted: &[&str]) {
    let said = said(src);
    for text in wanted {
        assert!(said.contains(text), "no {text:?} in\n{said}");
    }
}

fn model(src: &str) -> Model {
    let parsed = qedo_core::parse(src);
    assert!(!parsed.has_errors(), "{:?}", parsed.diagnostics);
    let mut all = compile(src, &parsed.model).unwrap_or_else(|d| panic!("{}", d[0].render(src)));
    all.remove(0)
}

#[test]
fn like_a_constant_set_of_maps() {
    let body = "var x: T = {}
var l: list of T max 1 = [{}]
actor P count 2:
    action Mark:
        SET[me.id] = me.id == 1
action Clear(k: 1..2):
    TAKE
action Keep:
    l[0] = x
action Back:
    when l[0] != {}
    x = l[0]
expect \"both\": possible len(x) == 2
expect \"one\": always 1 in x implies x[1]
expect \"kept\": always len(l[0]) < 2
";
    for (symmetry, skip) in [(true, false), (false, false), (true, true), (false, true)] {
        let opts = Options {
            symmetry: Some(symmetry),
            skip_orders: Some(skip),
            ..Options::default()
        };
        let own = body
            .replace("SET", "x")
            .replace("TAKE", "x = without(x, k)");
        let own = said_with(&format!("type T = partial map 1..2 to bool\n{own}"), &opts);
        let values = "{{}, {1: true}, {1: false}, {2: true}, {2: false}, \
             {1: true, 2: true}, {1: true, 2: false}, {1: false, 2: true}, {1: false, 2: false}}";
        let whole = body
            .replace(
                "SET[me.id] = me.id == 1",
                "x = {k: (me.id == 1 if k == me.id else x[k]) for k in keys(x) | {me.id}}",
            )
            .replace("TAKE", "x = {j: x[j] for j in x if j != k}");
        let whole = said_with(&format!("const T = {values}\n{whole}"), &opts);
        assert_eq!(own, whole, "symmetry {symmetry}, skip {skip}");
        assert!(own.contains("✗ \"kept\""), "{own}");
    }
}

/// A key is added wherever the map is.
#[test]
fn adds_a_key() {
    for (ty, first, target) in [
        ("partial map 0..1 to T", "{}", "x[1]"),
        ("partial map 0..1 to T", "{0: 1}", "x[1]"),
        ("(partial map 0..1 to T) or none", "{0: 1}", "x[1]"),
        (
            "map 0..1 to partial map 0..1 to T",
            "{0: {}, 1: {}}",
            "x[0][1]",
        ),
        (
            "partial map 0..1 to partial map 0..1 to T",
            "{0: {}}",
            "x[0][1]",
        ),
        ("list of (partial map 0..1 to T) max 2", "[{}]", "x[0][1]"),
        ("(partial map 0..1 to T, bool)", "({}, true)", "x[0][1]"),
        ("R", "R {m: {}}", "x.m[1]"),
        // The type does not say which part it is.
        ("(partial map 0..1 to T) or bool", "{}", "x[1]"),
        ("(partial map 0..1 to T) or bool", "{0: 2}", "x[1]"),
        ("(set of 0..1) or partial map 0..1 to T", "{}", "x[1]"),
        ("(R or bool) or none", "R {m: {}}", "x.m[1]"),
        ("bool or list of (partial map 0..1 to T)", "[{}]", "x[0][1]"),
        (
            "bool or (set of 0..1) or map 0..0 to partial map 0..1 to T",
            "{0: {}}",
            "x[0][1]",
        ),
        (
            "(partial map 0..1 to T, bool) or bool",
            "({}, true)",
            "x[0][1]",
        ),
        ("U or partial map 0..1 to T", "{}", "x[1]"),
    ] {
        let of = target.strip_suffix("[1]").unwrap();
        let src = format!(
            "type T = 0..2\ntype R = {{ m: partial map 0..1 to T }}\n\
             type U = One(m: partial map 0..1 to T) | Two\nvar x: {ty} = {first}\n\
             action Add:\n    when 1 not in {of}\n    {target} = 2\n\
             expect \"there\": eventually 1 in {of} and {target} == 2\n\
             done when 1 in {of}\nfair: Add\n"
        );
        let said = said(&src);
        assert!(said.contains("All 3 properties hold"), "{ty}:\n{said}");
    }
}

#[test]
fn keys_that_cannot_be_added() {
    let head = "type N = ana | ben\nconst Ones = {{}, {1: true}, {1: true, 2: true}}\n\
        var x: partial map N to 0..2 = {}\nvar full: map N to 0..2 = {ana: 0, ben: 0}\n\
        var mix: (partial map 0..1 to bool) or N = {}\nvar ones: Ones = {}\n\
        var none_yet: (partial map N to 0..2) or none = none\n\
        var totals: (map 0..1 to bool) or (map 0..2 to bool) = {0: true, 1: true}\n\
        var sets: (set of 0..1) or bool = {}\n";
    for (step, error) in [
        (
            "x[3] = 1",
            "`x` would get the key 3; its keys are of type {ana, ben}",
        ),
        ("x[ana] = 3", "`x[ana]` would become 3; its type is 0..2"),
        ("x[ana] += 1", "ana is not a key of this map"),
        ("full[3] = 1", "3 is not a key of this map"),
        (
            "mix[5] = true",
            "`mix` would become {5: true}; its type is (partial map 0..1 to bool) or {ana, ben}",
        ),
        ("ones[1] = true", "1 is not a key of this map"),
        ("none_yet[ana] = 1", "none cannot be updated this way"),
        ("totals[2] = true", "2 is not a key of this map"),
        ("sets[1] = true", "1 is not a key of this map"),
    ] {
        has(&format!("{head}action A:\n    {step}\n"), &[error]);
    }
}

/// A copy of an `actor A in S` as a key is stored as its element of `S`.
#[test]
fn a_copy_as_a_key() {
    let head = "const S = {ana, ben}\nactor K in S:\n    action Mark:\n        x[me] = 1\n";
    has(
        &format!(
            "{head}var x: partial map S to 0..1 = {{}}\n\
             expect \"name\": always all k in x: k in S\n\
             expect \"found\": always all k in K: k in x implies x[k] == 1\n\
             expect \"gone\": always all k in K: k not in without(x, k)\n\
             expect \"both\": always x != {{ana: 1, ben: 1}}\n"
        ),
        &[
            "✓ \"name\"",
            "✓ \"found\"",
            "✓ \"gone\"",
            "✗ \"both\"",
            "x = {ana: 1, ben: 1}",
        ],
    );
    // As one key they would have two values.
    has(
        "const S = {ana, ben}\nactor K in S:\n    var v: bool = true\n\
         var x: partial map S to 0..1 = {}\naction A:\n    x = {K[ana]: 0, ana: 1}\n",
        &["its type is partial map {ana, ben} to 0..1"],
    );
}

#[test]
fn keys_without_an_end() {
    let src = "var x: partial map int to bool = {}\naction A:\n    x[len(x)] = true\n\
         expect \"a\": always 3 not in x\ncheck:\n    int in 0..5\n";
    has(
        src,
        &["✗ \"a\"", "x = {0: true, 1: true, 2: true, 3: true}"],
    );
    let src = src.replace("3 not in x", "9 not in x");
    has(&src, &["✓ \"a\"", "Incomplete", "`int` range"]);
    has(
        "var x: partial map list of 0..1 to bool = {}\naction A:\n    when x == {}\n    \
         x[[0, 1, 1]] = true\n",
        &["2 reachable states"],
    );
}

#[test]
fn any_first_value_and_choice() {
    has(
        "type T = partial map 0..1 to bool\nvar x: T = any\naction A:\n    pick v from T\n    \
         x = v\naction B(v: T):\n    x = v\n",
        &["9 reachable states"],
    );
    has(
        "const E = {}\nvar x: partial map E to bool = any\naction A:\n    x = {}\n",
        &["1 reachable state"],
    );
    let error = first_error("var x: partial map int to bool = any\naction A:\n    x = {}\n");
    assert!(error.contains("unbounded"), "{error}");
    let error = first_error("var x: map int to bool = {}\naction A:\n    x = {}\n");
    assert!(error.contains("a map's keys must come from a finite type"));
}

#[test]
fn without_a_key() {
    has(
        "var x: 0..1 = 0\naction A:\n    x = 1 - x\n\
         expect \"some\": always without({1: 5, 2: 6}, 2) == {1: 5}\n\
         expect \"other\": always without({1: 5}, 7) == {1: 5}\n\
         expect \"last\": always without({1: 5}, 1) == {} and len(without({1: 5}, 1)) == 0\n\
         expect \"empty\": always without({}, 1) == {}\n",
        &["All 6 properties hold"],
    );
}

/// A test says which keys there are.
#[test]
fn tests_with_partial_maps() {
    let m = model(
        "type N = ana | ben\nvar x: partial map N to 0..1 = {}\n\
         var y: bool or partial map N to bool = {}\n\
         action A(n: N):\n    when n not in x\n    x[n] = 1\n    y[n] = true\n",
    );
    let set = testgen::generate(&m, testgen::Cover::Transitions, 100).unwrap();
    let text = set.doc.text();
    for part in [
        "\"x\":{\"map\":[\"enum\",\"int\"]}",
        "\"state\":{\"x\":{},\"y\":{}}",
        "\"state\":{\"x\":{\"ana\":1},\"y\":{\"ana\":true}}",
    ] {
        assert!(text.contains(part), "no {part} in {text}");
    }
}

/// A key with a copy inside is kept with the element of `S`, which is not
/// `==` to what was written, so nothing would find it.
#[test]
fn keys_with_a_copy_inside() {
    let head = "const S = {ana, ben}\nactor Q in S:\n    var v: bool = true\n\
        var x: partial map (S, 0..1) to 0..2 = {}\nvar kept: partial map (Q, 0..1) to 0..2 = {}\n\
        var sets: partial map set of S to 0..2 = {}\n\
        var mix: (partial map (S, 0..1) to 0..2) or bool = {}\n";
    for (step, error) in [
        (
            "x[(a, 0)] = 1",
            "`x` would get the key (Q[ana], 0) with a copy inside",
        ),
        (
            "x = {(a.id, 0): 2}\n    x[(a, 0)] = 1",
            "`x` would get the key (Q[",
        ),
        (
            "sets[{a}] = 1",
            "`sets` would get the key {Q[ana]} with a copy inside",
        ),
        (
            "mix[(a, 0)] = 1",
            "`mix` would get the key (Q[ana], 0) with a copy inside",
        ),
        (
            "mix = {(a.id, 0): 1}\n    mix[(a, 0)] = 1",
            "`mix` would get the key (Q[",
        ),
        (
            "mix = {(a.id, 0): 1}\n    mix[(a, 1)] = 5",
            "`mix` would become {(ana, 0): 1, (Q[ana], 1): 5}",
        ),
    ] {
        has(&format!("{head}action A(a: Q):\n    {step}\n"), &[error]);
    }
    has(
        &format!(
            "{head}action A(a: Q):\n    x[(a.id, 0)] = 1\n    kept[(a, 0)] = 1\n    \
             kept[(a, 0)] += 1\n    sets[{{a.id}}] = 1\n    mix[(a.id, 0)] = 1\n    \
             mix[(a.id, 0)] = 2\n\
             expect \"found\": always all q in Q: (q.id, 0) in x implies mix[(q.id, 0)] == 2\n\
             check:\n    deadlock off\n"
        ),
        &["\"found\" holds"],
    );
}

/// A map that gives a copy and its element two values says so.
#[test]
fn a_copy_and_its_element_as_two_keys() {
    has(
        "const S = {ana, ben}\nactor K in S:\n    var v: bool = true\n\
         var x: map S to 0..1 = {ana: 0, ben: 0}\naction A:\n    x = {K[ana]: 1, ana: 0, ben: 0}\n",
        &["`x` would become {ana: 0, ben: 0, K[ana]: 1}"],
    );
}

/// A log that gives a key twice does not say what the map holds.
#[test]
fn a_key_that_is_there_twice() {
    let src = "var x: partial map 0..1 to bool = {}\n";
    let m = &qedo_checker::compile::compile(src, &qedo_core::parse(src).model).unwrap()[0];
    for (json, fits) in [
        ("[[0,true],[1,true]]", true),
        ("[[0,true],[0,true]]", false),
        ("{\"0\":true,\"1\":true}", true),
        ("{\"0\":true,\"0\":false}", false),
        ("{\"0\":true}", true),
    ] {
        let json = qedo_checker::conform::jsonv::parse(json).unwrap();
        let got = qedo_checker::conform::values::decode(m, &m.slots[0].ty, &json);
        assert_eq!(got.is_ok(), fits, "{got:?}");
    }
}
