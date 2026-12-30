//! Runtime errors: each model below hits one error in its first step, and the
//! report must name it.

/// Checks `src` and returns the error message of "no runtime errors".
fn runtime_error(src: &str) -> String {
    let reports = qedo_checker::check(src).unwrap_or_else(|d| {
        panic!(
            "model does not compile:\n{}",
            d.iter()
                .map(|d| d.render(src))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let out = qedo_checker::render(&reports[0]);
    let line = out
        .lines()
        .find(|l| l.contains("hit an error: "))
        .unwrap_or_else(|| panic!("no runtime error reported:\n{out}"));
    line.split("hit an error: ").nth(1).unwrap().to_string()
}

#[track_caller]
fn expect_error(src: &str, want: &str) {
    let got = runtime_error(src);
    assert_eq!(got, want, "model:\n{src}");
}

#[test]
fn arithmetic() {
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = 1 / x\n",
        "division by zero",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = 1 mod x\n",
        "`mod` by zero",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = 4\n",
        "`x` would become 4; its type is 0..3",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x -= 1\n",
        "`x` would become -1; its type is 0..3",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    when x + true == 1\n",
        "expected a number, got true",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    when x and true\n",
        "expected true or false, got 0",
    );
}

#[test]
fn places_in_local_names() {
    let pre = "actor P count 2:\n    var v: 0..1 = 0\naction A:\n    let l = [P[1]]\n    ";
    expect_error(
        &format!("{pre}l[3].v = 1\n"),
        "position 3 is outside a list of length 1",
    );
    // Here only the running step shows what `k` is.
    expect_error(
        &format!("{pre}let k = first([l, l])\n    k[3].v = 1\n"),
        "position 3 is outside a list of length 1",
    );
    expect_error(
        &format!("{pre}let c = P[1]\n    c.w = 1\n"),
        "`P` has no variable `w`",
    );
    let next = pre.replace(" = 0\n", " = 0\n    var n: P or none = none\n");
    expect_error(
        &format!("{next}let z = P[1]\n    z.n.v = 1\n"),
        "none has no field `v`",
    );
}

#[test]
fn places_that_break_off_before_a_copy() {
    let pre = "type M = D(p: P or none) | E\nactor P count 2:\n    var v: 0..1 = 0\n    \
               var l: list of P max 1 = []\nvar u: M = E\nvar q: list of M max 1 = []\n\
               var w: M = D(p: P[1])\nvar t: (P, 0..1) = (P[1], 0)\n\
               const Mixed = {P[1], 0}\nvar k: Mixed = 0\nvar o: P = P[1]\n\
               const Pairs = {(0, 1), 1}\nvar c: Pairs = (0, 1)\n\
               action A:\n    ";
    let empty = "position 0 is outside a list of length 0";
    for (body, want) in [
        ("P[1].l[0].v = 1", empty),
        ("pick c from P\n    c.l[0].v = 1", empty),
        ("q[0].p.v = 1", empty),
        ("u.p.v = 1", "E has no field `p`"),
        ("u.p = P[1]", "E has no field `p`"),
        (
            "w.p = P[1]",
            "`w` has no field that can be changed on its own",
        ),
        ("k.v = 1", "0 has no field `v`"),
        ("o.w = 1", "`P` has no variable `w`"),
        ("c[5] = 1", "position 5 is outside a tuple of length 2"),
        (
            "let i = 5\n    t[i].v = 1",
            "position 5 is outside a tuple of length 2",
        ),
        ("P[1].l[0] = P[1]", empty),
    ] {
        expect_error(&format!("{pre}{body}\n"), want);
    }
}

#[test]
fn rules_read_only_the_variables_of_a_copy() {
    let src = "actor P count 2:\n    var a: 0..1 = 0\n    def mine = a > 0\n\
               var o: P or none = P[1]\n\
               expect \"held\": always (o == none or not o.mine)\n\
               expect \"each\": always (all p in P: not p.mine)\n\
               check:\n    deadlock off\n";
    let report = qedo_checker::check(src).unwrap().remove(0);
    let out = qedo_checker::render(&report);
    assert_eq!(
        out.matches("`P` has no variable `mine`").count(),
        2,
        "{out}"
    );
}

#[test]
fn a_monitor_changes_no_copy_that_it_holds() {
    let pre = "actor P count 2:\n    var v: 0..1 = 0\n    var y: P or none = none\n\
               action A:\n    P[1].v = 1\nmonitor \"m\":\n    var k: P = P[1]\n    \
               var l: list of P max 1 = [P[1]]\n    on A:\n        ";
    let want = "a monitor may read the model's variables but not change them";
    for body in ["k.v = 1", "l[0].v = 1", "let c = k\n        c.v = 1"] {
        expect_error(&format!("{pre}{body}\n"), want);
    }
    expect_error(&format!("{pre}k.w = 1\n"), "`P` has no variable `w`");
    expect_error(
        &format!("type R = {{ n: 0..1 }}\n{pre}let r = R {{ n: 0 }}\n        r.n = 1\n"),
        "only variables can be assigned",
    );
    no_runtime_error(&format!("{pre}k = P[2]\n        l[0] = P[2]\n"));
}

#[test]
fn copies_that_depend_on_a_constant() {
    // `j.y` is never read or changed while `j` is a copy of `P`.
    for (copies, sweep) in [
        ("{P[1]}", ""),
        ("P", ""),
        ("{P[1]}", "    N in 1..2\n"),
        ("P", "    N in 1..2\n"),
    ] {
        let src = format!(
            "const N = 1\nconst Q = {copies} if N == 1 else {{One}}\n\
             actor P count 2:\n    var v: 0..1 = 0\nactor One:\n    var y: 0..1 = 0\n\
             var j: Q = any\naction A:\n    when N == 2 and j.y == 0\n    j.y = 1\n\
             check:\n    deadlock off\n{sweep}"
        );
        let reports =
            qedo_checker::check(&src).unwrap_or_else(|d| panic!("{}\n{src}", d[0].render(&src)));
        let out: String = reports.iter().map(qedo_checker::render).collect();
        assert!(!out.contains("✗"), "{out}");
    }
}

#[test]
fn a_monitor_that_may_hold_a_copy_or_a_record() {
    let src = "const N = 1\ntype R = { x: 0..1 }\n\
               const Q = {P[1]} if N == 1 else {R { x: 0 }, R { x: 1 }, 0, 1}\n\
               var z: 0..1 = 0\nactor P count 2:\n    var x: 0..1 = 0\n\
               action A:\n    z = 1 - z\nmonitor \"m\":\n    var k: Q = any\n    on A:\n        \
               if N == 2 and k in {R { x: 0 }}:\n            k.x = 1\n\
               check:\n    deadlock off\n    N in 1..2\n";
    let reports = qedo_checker::check(src).unwrap_or_else(|d| panic!("{}", d[0].render(src)));
    let out: String = reports.iter().map(qedo_checker::render).collect();
    assert!(!out.contains("✗"), "{out}");
}

#[test]
fn a_field_of_a_type_that_is_optional_twice() {
    let src = "type S = { n: 0..1 or none }\ntype O = S or none\nvar j: O or none = S { n: 0 }\n\
               var l: list of (O or none) max 1 = [S { n: 0 }]\n\
               action A:\n    j.n = none\n    l[0].n = 1\n\
               expect \"g\": possible j == S { n: none } and l == [S { n: 1 }]\n\
               check:\n    deadlock off\n";
    let report = qedo_checker::check(src).unwrap().remove(0);
    let out = qedo_checker::render(&report);
    assert!(out.contains("✓ \"g\" holds"), "{out}");
    assert!(out.contains("✓ no runtime errors"), "{out}");
}

#[test]
fn a_field_of_a_constant_set_of_records_and_numbers() {
    let src = "type R = { n: 0..1 }\nconst Q = {R { n: 0 }, R { n: 1 }, 0, 1}\n\
               var q: Q = R { n: 0 }\naction A:\n    when q == R { n: 0 }\n    q.n = 1\n\
               expect \"g\": possible q == R { n: 1 }\ncheck:\n    deadlock off\n";
    let report = qedo_checker::check(src).unwrap().remove(0);
    let out = qedo_checker::render(&report);
    assert!(out.contains("✓ \"g\" holds"), "{out}");
}

#[test]
fn collections() {
    expect_error(
        "var l: list of 0..3 max 1 = []\naction A:\n    l = append(append(l, 1), 2)\n",
        "`l` would become [1, 2]; its type is list of 0..3 max 1",
    );
    expect_error(
        "var l: list of 0..3 max 2 = []\naction A:\n    l[0] = 1\n",
        "position 0 is outside a list of length 0",
    );
    expect_error(
        "var l: list of 0..3 max 2 = [1]\nvar x: 0..3 = 0\naction A:\n    x = l[3]\n",
        "position 3 is outside a list of length 1",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = last([])\n",
        "`last` of an empty list",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = first({})\n",
        "`first` of an empty set",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = min({})\n",
        "`min` of an empty collection",
    );
    expect_error(
        "var s: set of 0..3 = {}\naction A:\n    s = {1} | 2\n",
        "expected a set, got 2",
    );
    expect_error(
        "var l: list of 0..1 max 2 = [0, 1]\naction A:\n    l[0] = 1\n    l[1] = 0\n    l[2] = 1\n",
        "position 2 is outside a list of length 2",
    );
    expect_error(
        "var l: list of 0..1 max 2 = [0, 1]\naction A:\n    l[-1] = 1\n",
        "position -1 is outside a list of length 2",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    for a, b in [(1, 2, 3)]:\n        x = a\n",
        "expected a tuple of 2 values, got (1, 2, 3)",
    );
    expect_error(
        "const Names = {ana, ben}\nactor P in Names:\n    var v: 0..1 = 0\nconst One = {ana}\nvar h: map One to 0..1 = {ana: 0}\naction A:\n    h[P[ben]] = 1\n",
        "P[ben] is not a key of this map",
    );
    expect_error(
        "var b: bool = false\naction A:\n    b = (1, 3) in closure({(1, 2, 3)})\n",
        "a relation is a set of pairs (a, b)",
    );
    expect_error(
        "var b: bool = false\naction A:\n    b = len(range(0, 1000001)) > 1\n",
        "this range is too large",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = len(keys({1}))\n",
        "`keys` needs a map, got {1}",
    );
    expect_error(
        "var b: bool = false\naction A:\n    b = (1, 2) < (1, 2, 3)\n",
        "cannot compare (1, 2) with (1, 2, 3) by size",
    );
    expect_error(
        "type Pt = { x: 0..1 }\nvar p: Pt = Pt { x: 0 }\naction A:\n    p = Pt { x: 2 }\n",
        "field `x` would be 2; its type is 0..1",
    );
    expect_error(
        "var s: set of 0..3 = {}\nvar m: map 0..1 to 0..1 = {0: 1, 1: 0}\naction A:\n    s = s | m\n",
        "expected a set, got {0: 1, 1: 0}",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = len(keys(3))\n",
        "`keys` needs a map, got 3",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = len(values(3))\n",
        "`values` needs a map, got 3",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = len(values({3}))\n",
        "`values` needs a map, got {3}",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = len(append(3, 1))\n",
        "`append` needs a list, got 3",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = first(3)\n",
        "expected a list, got 3",
    );
    expect_error(
        "var m: map 0..1 to 0..3 = {0: 0, 1: 0}\nvar x: 0..3 = 0\naction A:\n    x = m[2]\n",
        "2 is not a key of this map",
    );
    expect_error(
        "var m: map 0..1 to 0..3 = {0: 0, 1: 0}\naction A:\n    m[2] = 1\n",
        "2 is not a key of this map",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = 3[0]\n",
        "3 cannot be indexed",
    );
    expect_error(
        "var x: bool = false\naction A:\n    x = reachable({1, 2}, 1, 2)\n",
        "a relation is a set of pairs (a, b)",
    );
    expect_error(
        "var x: 0..3 = 0\naction A:\n    x = len(powerset({i for i in range(0, 20)}))\n",
        "`powerset` of more than 16 elements is too large",
    );
    // At most a million maps, and an error before any is made.
    for maps in [
        "maps(1..20, 1..2)",
        "maps(1..1000001, {1, 2})",
        "maps({1}, 1..1000001)",
    ] {
        expect_error(
            &format!("var x: 0..3 = 0\naction A:\n    x = len({maps})\n"),
            "`maps` gives more than 1,000,000 maps here, which is too many. Only `in` can use so many, with `maps` right there or in a `def`",
        );
    }
    for (maps, shown) in [("maps([1], {2})", "[1]"), ("maps({1}, 2)", "2")] {
        for of in [format!("len({maps}) == 1"), format!("{{1: 2}} in {maps}")] {
            expect_error(
                &format!("var b: bool = false\naction A:\n    b = {of}\n"),
                &format!("expected a set, got {shown}"),
            );
        }
    }
}

#[test]
fn records_and_messages() {
    expect_error(
        "type P = { a: 0..1 }\nvar p: P = P { a: 0 }\naction A:\n    p.a = 2\n",
        "`p.a` would become 2; its type is 0..1",
    );
    expect_error(
        "type M = D(n: 0..1)\nchannel c: M max 1\naction A:\n    send D(n: 2) on c\n",
        "field `n` of `D` would be 2; its type is 0..1",
    );
    expect_error(
        "type M = D(n: 0..1)\nchannel c: M max 1\naction A:\n    send 5 on c\n",
        "5 is not a message of `c`, whose type is D(n: 0..1)",
    );
    expect_error(
        "actor W pool 1:\n    var j: 0..1 = 0\n    process:\n        j = 0\naction A:\n    spawn W(j: 5)\n",
        "`j` of a new `W` would be 5; its type is 0..1",
    );
    expect_error(
        "def f(n: 0..3) = f(n)\nvar x: 0..3 = 0\naction A:\n    x = f(1)\n",
        "`f` calls itself too deeply",
    );
}

#[test]
fn type_names_in_messages() {
    let cases = [
        ("set of 0..1 = {}", "{5}", "set of 0..1"),
        ("list of bool max 2 = []", "[1]", "list of bool max 2"),
        (
            "map 0..1 to bool = {0: true, 1: true}",
            "{0: 1, 1: true}",
            "map 0..1 to bool",
        ),
        ("(bool, 0..1) = (true, 0)", "(true, 2)", "(bool, 0..1)"),
        ("0..1 or none = none", "2", "0..1 or none"),
        ("Shape = Empty", "3", "Dot(n: 0..1) | Empty"),
        ("Point = Point { x: 0 }", "3", "{ x: 0..1 }"),
        ("W = W[1]", "1", "W"),
        ("Colour = red", "1", "{red, green}"),
        ("Names = ana", "red", "{ana, ben}"),
    ];
    for (decl, value, ty) in cases {
        let src = format!(
            "type Shape = Dot(n: 0..1) | Empty\ntype Point = {{ x: 0..1 }}\ntype Colour = red | green\n\
             const Names = {{ana, ben}}\nactor W count 1:\n    var z: bool = false\n\
             var v: {decl}\naction A:\n    v = {value}\n"
        );
        let got = runtime_error(&src);
        assert!(
            got.ends_with(&format!("its type is {ty}")),
            "{decl}: got {got}"
        );
    }
}

#[test]
fn values_of_the_wrong_kind() {
    let pre = "type Msg = Data(n: 0..1) | Ping\ntype Point = { x: 0..1 }\nconst Names = {ana, ben}\n\
               actor Node count 2:\n    var v: 0..1 = 0\nactor Named in Names:\n    var w: 0..1 = 0\n\
               actor Idle:\n    var u: 0..1 = 0\n\
               var x: int = 0\nvar p: Point = Point { x: 0 }\nvar b: bool = false\n";
    let cases = [
        ("x = len(3)", "`len` needs a collection, got 3"),
        ("b = 1 in 3", "`in` needs a set, list or map, got 3"),
        ("x = p.y", "{ x: 0 } has no field `y`"),
        (
            "let d = Data(n: 1)\n    x = d.z",
            "Data(n: 1) has no field `z`",
        ),
        ("x = Ping.n", "Ping has no field `n`"),
        ("x = Node[3].v", "`Node` has copies 1 to 2, not 3"),
        ("x = Named[3].w", "`Named` has no copy 3"),
        ("x = Node[Idle].v", "`Node` has copies 1 to 2, not Idle"),
        ("b = 1 < true", "cannot compare 1 with true by size"),
        (
            "b = (1, true) < (2, false)",
            "tuples are compared by their numbers; (1, true) and (2, false) hold other values",
        ),
        ("x = len(range(0, 2000000))", "this range is too large"),
        ("x = len(0..2000000)", "this range is too large"),
        ("x = 4611686018427387904 * 4", "the number is too large"),
        ("x = 9223372036854775807 + 1", "the number is too large"),
        (
            "x = -(x - 9223372036854775807 - 1)",
            "the number is too large",
        ),
        ("b = Idle is at start", "`Idle` has no process"),
        ("b = 3 is at start", "expected an actor copy, got 3"),
        (
            "x = abs(-9223372036854775807 - 1)",
            "the number is too large",
        ),
        ("x = p.x.y", "0 has no field `y`"),
    ];
    let mut wrong = Vec::new();
    for (body, want) in cases {
        let src = format!("{pre}action A:\n    {body}\n");
        let got = std::panic::catch_unwind(|| runtime_error(&src))
            .unwrap_or_else(|_| "(panicked)".into());
        if got != want {
            wrong.push(format!("{body}\n  want: {want}\n  got:  {got}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn statements() {
    let pre = "type Point = { x: 0..1 }\nconst Names = {ana, ben}\n\
               actor Node count 2:\n    var v: 0..1 = 0\nactor Named in Names:\n    var w: 0..1 = 0\n\
               var x: 0..3 = 0\nvar l: list of 0..1 max 2 = [0]\nvar t: (0..1, bool) = (0, true)\n\
               var o: Point or none = Point { x: 0 }\nvar m: map Names to 0..1 = {ana: 0, ben: 0}\n";
    let cases = [
        ("let (a, b) = 3", "expected a tuple of 2 values, got 3"),
        (
            "let (a, b) = (1, 2, 3)",
            "expected a tuple of 2 values, got (1, 2, 3)",
        ),
        ("t[2] = 1", "position 2 is outside a tuple of length 2"),
        ("t[-1] = 1", "position -1 is outside a tuple of length 2"),
        ("l[-1] = 1", "position -1 is outside a list of length 1"),
        (
            "for a, b in {1}:\n        x = a",
            "expected a tuple of 2 values, got 1",
        ),
        ("let n = 3\n    n.v = 1", "3 has no field `v`"),
        ("let n = Node[1]\n    n.w = 1", "`Node` has no variable `w`"),
        ("l[true] = 1", "a list position must be a number, not true"),
        ("l[0] = 2", "`l[0]` would become 2; its type is 0..1"),
        ("t[1] = 3", "`t[1]` would become 3; its type is bool"),
        ("o.x = 2", "`o.x` would become 2; its type is 0..1"),
        ("o.y = 1", "`o` has no field `y`"),
        ("x.y = 1", "0 has no field `y`"),
        (
            "m[Named[ana]] = 1\n    m[Node[1]] = 1",
            "Node[1] is not a key of this map",
        ),
        (
            "Node[1].v = 2",
            "`Node[1].v` would become 2; its type is 0..1",
        ),
    ];
    let mut wrong = Vec::new();
    for (body, want) in cases {
        let src = format!("{pre}action A:\n    {body}\n");
        let got = std::panic::catch_unwind(|| runtime_error(&src))
            .unwrap_or_else(|_| "(panicked)".into());
        if got != want {
            wrong.push(format!("{body}\n  want: {want}\n  got:  {got}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn fail_and_loops_over_pairs() {
    assert_eq!(
        runtime_error("var x: 0..3 = 0\naction A:\n    fail \"boom\"\n"),
        "boom"
    );
    let src = "var x: 0..3 = 0\naction A:\n    for a, b in {(1, true), (2, false)}:\n        if b:\n            x = a\n    x = x + 3\n";
    assert_eq!(runtime_error(src), "`x` would become 4; its type is 0..3");
    let src = "var x: 0..3 = any of {1, 2}\naction A:\n    x = x * 2\n";
    assert_eq!(runtime_error(src), "`x` would become 4; its type is 0..3");
}

/// Checks `src` and asserts that it hits no runtime error.
fn no_runtime_error(src: &str) {
    let reports =
        qedo_checker::check(src).unwrap_or_else(|_| panic!("model does not compile:\n{src}"));
    let out = qedo_checker::render(&reports[0]);
    assert!(out.contains("✓ no runtime errors"), "{out}");
}

#[test]
fn limits_are_inclusive() {
    let def = "def f(n: 0..300) = 0 if n == 0 else f(n - 1)\nvar x: 0..300 = 0\n";
    no_runtime_error(&format!(
        "{def}action A:\n    when x == 0\n    x = 1 + f(200)\n"
    ));
    assert_eq!(
        runtime_error(&format!("{def}action A:\n    x = f(201)\n")),
        "`f` calls itself too deeply"
    );
    no_runtime_error(
        "var b: bool = false\naction A:\n    when not b\n    b = len(0..1000000) > 5\n",
    );
    no_runtime_error(
        "type In = { v: 0..1 }\ntype Out = { i: In }\nvar o: Out = Out { i: In { v: 0 } }\naction A:\n    when o.i.v == 0\n    o.i.v = 1\n",
    );
    no_runtime_error(
        "var b: bool = false\naction A:\n    when not b\n    b = len(range(0, 1000000)) > 5 and len(powerset(0..15)) > 5\n",
    );
    no_runtime_error(
        "var b: bool = false\naction A:\n    when not b\n    b = len(powerset({1, 2, 3})) == 8 and {1, 3} in powerset({1, 2, 3}) and {} in powerset({1})\n    assert b, \"powerset\"\n",
    );
    no_runtime_error(
        "var b: bool = false\naction A:\n    when not b\n    b = len(maps(1..6, 0..9)) == 1000000\n    assert b, \"maps\"\n",
    );
}

/// Each action asks about the next one. The last can happen.
fn chain(steps: usize) -> String {
    let ask = |i: usize| match i + 1 < steps {
        true => format!("enabled S{}", i + 1),
        false => "x == 0".into(),
    };
    let step = |i: usize| format!("action S{i}:\n    when {}\n    x = 1\n", ask(i));
    let all: Vec<String> = (0..steps).map(step).collect();
    let rule = "expect \"it can\": always (x == 1 or enabled S0)\ncheck:\n    deadlock off\n";
    format!("var x: 0..1 = 0\n{}{rule}", all.concat())
}

#[test]
fn questions_inside_each_other() {
    let reports = qedo_checker::check(&chain(201)).unwrap();
    let out = qedo_checker::render(&reports[0]);
    assert!(out.contains("\u{2713} \"it can\" holds"), "{out}");
    // Too many are an error of the one that asks, not an answer. The rule is
    // one more than the first action.
    let error = "too many questions about `enabled` are inside each other";
    no_runtime_error(&chain(202));
    expect_error(&chain(203), error);
    let reports = qedo_checker::check(&chain(202)).unwrap();
    let out = qedo_checker::render(&reports[0]);
    assert!(out.contains("\u{2717} \"it can\" fails"), "{out}");
}

/// Threads have room for questions that are deep inside each other.
#[test]
fn questions_on_other_threads() {
    let nested = |i: usize| {
        let ask = format!("enabled S{i}");
        (0..4).fold(ask, |e, n| format!("(x == 1 or (some q{n} in 0..0: {e}))"))
    };
    let src = (1..190).fold(chain(190), |src, i| {
        src.replace(
            &format!("when enabled S{i}\n"),
            &format!("when {}\n", nested(i)),
        )
    });
    let src = format!("{src}    engine simulate\n    runs 8\n");
    // This is not about the thread of the test.
    let own = std::thread::Builder::new().stack_size(64 << 20);
    let check = own.spawn(move || {
        let options = qedo_checker::explore::Options {
            workers: 2,
            ..Default::default()
        };
        qedo_checker::check_with(&src, &options).unwrap()
    });
    let report = check.unwrap().join().unwrap();
    assert!(!qedo_checker::render(&report[0]).contains('\u{2717}'));
}

/// `enabled me.Rest` is about the own actor only, so this is no circle.
#[test]
fn a_question_about_the_own_actor() {
    no_runtime_error(
        "var x: 0..1 = 0\nactor A count 2:\n    action Go:\n        when enabled me.Rest\n        x = 1\n    action Rest:\n        when x == 0\n        x = 1\n\
         actor B:\n    action Rest:\n        when enabled A[1].Go\n        x = 1\ncheck:\n    deadlock off\n",
    );
}

/// A step whose condition never ends is no answer. It counts only if no other
/// choice is possible, whatever comes first.
#[test]
fn a_question_about_a_step_that_never_ends() {
    let src = |when: &str| {
        format!(
            "var x: 0..1 = 0\ndef f(n: 0..1) = f(1 - n)\naction B(i: 0..1):\n    when {when}\n    \
             x = 0\nexpect \"can\": always enabled B\nexpect \"cannot\": always not enabled B\n"
        )
    };
    for (when, can, cannot) in [
        ("i == 0 or f(0)", '\u{2713}', '\u{2717}'),
        ("i == 1 or f(0)", '\u{2713}', '\u{2717}'),
        ("f(0)", '\u{2717}', '\u{2717}'),
    ] {
        let reports = qedo_checker::check(&src(when)).unwrap();
        let out = qedo_checker::render(&reports[0]);
        assert!(out.contains(&format!("{can} \"can\"")), "{when}: {out}");
        assert!(
            out.contains(&format!("{cannot} \"cannot\"")),
            "{when}: {out}"
        );
    }
}

/// A copy that does not exist is an error of the question, also if no copy can
/// take the step.
#[test]
fn a_question_about_no_copy() {
    let src = "actor F count 2:\n    var up: bool = false\n    action Take:\n        \
               when up\n        up = false\nvar l: list of F max 1 = []\nvar x: 0..1 = 0\n\
               action Go:\n    when enabled l[0].Take\n    x = 1\n";
    expect_error(src, "position 0 is outside a list of length 0");
}

/// The number of states, the rules that fail and whether a limit was met.
fn limited(src: &str) -> (usize, Vec<String>, bool) {
    let report = qedo_checker::check(src).unwrap().remove(0);
    let fails =
        |r: &&qedo_checker::PropResult| matches!(r.verdict, qedo_checker::Verdict::Fails(_));
    let failed = report.results.iter().filter(fails);
    let failed = failed.map(|r| r.name.clone()).collect();
    (report.states, failed, report.limits.constraint)
}

const UP: &str = "var x: 0..3 = 0\naction Up:\n    when x < 3\n    x += 1\n";

/// A limit on steps is about each step; what it leads to counts, but not what
/// comes after it.
#[test]
fn limits_on_steps() {
    let up = |rules: &str, limits: &str| format!("{UP}{rules}check:\n{limits}");
    // The step to 2 is the last one.
    let limit = "    explore only where not (was x == 1 and x == 2)\n";
    let rules = "expect \"a\": always x < 2\nexpect \"b\": always x < 3\n";
    assert_eq!(limited(&up(rules, limit)), (3, vec!["a".into()], true));
    // It is no deadlock where that is the only step.
    assert_eq!(limited(&up("", limit)), (3, vec![], true));
    // No step leads to the start.
    let start = "    explore only where was x != x\n";
    assert_eq!(
        limited(&up("", start)),
        (4, vec!["no deadlock".into()], false)
    );
    // Several lines count together, and so do the parts of one.
    for both in [
        "    explore only where x < 2\n    explore only where not (was x == 0 and x == 1)\n",
        "    explore only where not (was x == 0 and x == 1)\n    explore only where x < 2\n",
        "    explore only where x < 2 and not (was x == 0 and x == 1)\n",
    ] {
        assert_eq!(limited(&up("", both)).0, 2, "{both}");
    }
    // A definition with values, which says something about both.
    let named = "def slow(n: 0..3) = was x + 1 == x and x < n\n";
    let limit = "    explore only where slow(2)\n";
    assert_eq!(limited(&up(named, limit)), (3, vec![], true));
    let states = "    explore only where x < 2\n    explore only where x < 1\n";
    assert_eq!(limited(&up("", states)).0, 2);
}

/// Why the check says that a step went wrong, and after how many others.
fn step_error(src: &str) -> Option<(usize, String)> {
    let report = qedo_checker::check(src).unwrap().remove(0);
    assert_eq!(report.error, None, "{src}");
    let of = |r: &&qedo_checker::PropResult| r.name == "no runtime errors";
    match &report.results.iter().find(of).unwrap().verdict {
        qedo_checker::Verdict::Fails(t) => {
            Some((t.steps.len() - 1, t.failure.clone().expect("a reason")))
        }
        _ => None,
    }
}

/// A step after which a limit has no value is an error, however the model is
/// checked. It used to count as a step past the limit, so what comes after it
/// was left out without a word.
#[test]
fn an_error_in_a_limit() {
    let cases = [
        // On the state. The step to 2 is the error.
        ("1 / (x - 2) < 9", Some(1)),
        ("x < 9 and 1 / (x - 2) < 9", Some(1)),
        // On the step.
        ("1 / (1 - was x) < 9", Some(1)),
        ("x != was x and 1 / (1 - was x) < 9", Some(1)),
        ("lim(2)", Some(1)),
        // On both: the state counts first, in any order.
        ("was x < 9 and 1 / (x - 2) < 9", Some(1)),
        ("1 / (1 - was x) < 9 and 1 / (x - 1) < 9", Some(0)),
        ("1 / (1 - was x) < 9 and x < 2", None),
        // Each is looked at only where those before it are true.
        ("x != 2 and 1 / (x - 2) < 9", None),
        ("x == 2 or 1 / (x - 2) < 9", None),
        ("x != 2\n    explore only where 1 / (x - 2) < 9", None),
        ("1 / (x - 2) < 9\n    explore only where x != 2", Some(1)),
        ("was x != 1 and 1 / (1 - was x) < 9", None),
        (
            "was x != 1\n    explore only where 1 / (1 - was x) < 9",
            None,
        ),
        (
            "1 / (1 - was x) < 9\n    explore only where was x != 1",
            Some(1),
        ),
        // Nothing is tried from a state that is not followed.
        ("x < 1 and 1 / (x - 2) < 9", None),
        ("was x < 0 and 1 / (1 - was x) < 9", None),
    ];
    for (limit, steps) in cases {
        for engine in ["", "    engine simulate\n    runs 50\n"] {
            let src = format!(
                "{UP}def lim(n: 0..3) = was x + 1 == x and 1 / (n - x) < 9\n\
                 expect \"r\": always x < 3 or x == 3\n\
                 check:\n    deadlock off\n    explore only where {limit}\n{engine}"
            );
            let found = step_error(&src);
            assert_eq!(found.as_ref().map(|f| f.0), steps, "{src}");
            let why = "Up tried a step and hit an error: division by zero, in `explore only where`";
            assert!(found.is_none_or(|f| f.1 == why), "{src}");
        }
    }
}

/// A first state needs a value too, but no step leads to it.
#[test]
fn an_error_in_a_limit_at_the_start() {
    let error = |limit: &str| {
        let src = format!("{UP}check:\n    deadlock off\n    explore only where {limit}\n");
        let mut reports = qedo_checker::check(&src).unwrap();
        reports.remove(0).error
    };
    let why = "division by zero, in `explore only where`";
    assert_eq!(error("1 / x < 9").as_deref(), Some(why));
    assert_eq!(error("x > 0 and 1 / x < 9"), None);
    assert_eq!(error("x > 0 or 1 / (was x + 1) < 9"), None);
    // The step from it is the error.
    assert_eq!(error("1 / was x < 9"), None);
    let src = format!("{UP}check:\n    explore only where 1 / was x < 9\n");
    assert_eq!(step_error(&src).unwrap().0, 0);
}

/// A step that changes nothing is within every limit, so it is no error either.
#[test]
fn an_error_in_a_limit_where_nothing_changes() {
    let src = |step: &str, setting: &str| {
        format!(
            "var x: 0..3 = 0\nvar n: 0..3 = 0\naction A:\n    when n < 3\n    {step}\n\
             check:\n    deadlock off\n{setting}    explore only where 1 / was x < 9\n"
        )
    };
    assert_eq!(step_error(&src("x = x", "")), None);
    assert!(step_error(&src("n += 1", "")).is_some());
    assert_eq!(step_error(&src("n += 1", "    ignore n\n")), None);
    assert_eq!(step_error(&src("n += 1", "    ignore all but x\n")), None);
    // `ignore all but` needs a value first.
    let both = "    ignore all but 1 / (x - 1)\n";
    let why = step_error(&src("x = 1", both)).unwrap().1;
    assert!(why.ends_with("by zero, in `ignore all but`"), "{why}");
}

/// The error that is shown is one of the copies in the run that is shown.
#[test]
fn an_error_in_a_limit_with_copies() {
    let src = |limit: &str, symmetry: &str| {
        format!(
            "actor W count 3:\n    var n: 0..3 = 0\n    action Up:\n        when n < 3\n        \
             n += 1\ncheck:\n    symmetry {symmetry}\n    explore only where {limit}\n"
        )
    };
    for limit in [
        "6 / ((sum w in W: w.n) - 3) < 9",
        "6 / ((sum w in W: was w.n) - 2) < 9",
    ] {
        for symmetry in ["auto", "off"] {
            let (steps, why) = step_error(&src(limit, symmetry)).unwrap();
            assert_eq!(steps, 2);
            assert!(why.ends_with("by zero, in `explore only where`"), "{why}");
        }
    }
}

/// A state is the same whether a step within the limits or one past them leads
/// to it, but only the first is followed.
#[test]
fn a_state_on_both_sides_of_a_limit() {
    let src = |first: &str, second: &str| {
        format!(
            "var x: 0..3 = 0\n{first}{second}action End:\n    when x == 2\n    x = 3\n\
             expect \"r\": always x < 3\ncheck:\n    deadlock off\n    \
             explore only where not (last step is Far)\n"
        )
    };
    let near = "action Near:\n    when x == 0\n    x = 2\n";
    let far = "action Far:\n    when x == 0\n    x = 2\n";
    // 0, 2 twice and 3.
    for (a, b) in [(near, far), (far, near)] {
        assert_eq!(limited(&src(a, b)), (4, vec!["r".into()], true));
    }
    assert_eq!(limited(&src(far, "")), (2, vec![], true));
}

/// A run may stay where it is with a step that changes nothing, whatever the
/// limit says. The step is taken, so nothing else is owed.
#[test]
fn a_step_that_changes_nothing_is_within_every_limit() {
    let src = |fair: &str| {
        format!(
            "var x: 0..1 = 0\naction Up ({fair}):\n    x = 1\naction Idle:\n    x = x\n\
             expect \"later\": eventually x == 1\ncheck:\n    \
             explore only where x != was x\n    deadlock off\n"
        )
    };
    assert_eq!(limited(&src("unfair")), (2, vec!["later".into()], false));
    assert_eq!(limited(&src("fair")), (2, vec![], false));
}

/// States that differ only in what is ignored are one, on each side of a limit.
#[test]
fn limits_on_steps_with_ignored_variables() {
    let src = "var x: 0..2 = 0\nvar n: 0..9 = 0\naction Near:\n    when x < 2\n    x += 1\n\
               action Far:\n    when x < 2 and n < 9\n    x += 1\n    n += 1\n\
               check:\n    ignore n\n    deadlock off\n    explore only where n == was n\n";
    // 0, and 1 and 2 on both sides.
    assert_eq!(limited(src), (5, vec![], true));
}

/// The same with `ignore all but`: a step changes something if it changes what
/// that keeps, or anything else that is no variable.
#[test]
fn limits_on_steps_with_what_counts() {
    let src = |keeps: &str, more: &str| {
        let within = if more.is_empty() {
            ""
        } else {
            " or last step is One"
        };
        format!(
            "var x: 0..5 = 0\naction Two:\n    when x < 4\n    x += 2\n{more}\
             check:\n    ignore all but {keeps}\n    deadlock off\n    \
             explore only where x == was x{within}\n"
        )
    };
    let one = "action One:\n    when x < 5\n    x += 1\n";
    assert_eq!(limited(&src("x mod 2", "")), (1, vec![], false));
    assert_eq!(limited(&src("x mod 2", one)), (2, vec![], false));
    // 0 to 5, and 2 to 5 again past the limit.
    assert_eq!(limited(&src("x", one)), (10, vec![], true));
    assert_eq!(limited(&src("x", "")), (2, vec![], true));
}

/// Random runs stop at a limit on steps too.
#[test]
fn a_simulation_stops_at_a_limit_on_steps() {
    let limit = "check:\n    engine simulate\n    runs 20\n    \
                 explore only where not (was x == 1 and x == 2)\n";
    let rules = "expect \"a\": always x < 2\nexpect \"b\": always x < 3\n";
    let found = limited(&format!("{UP}{rules}{limit}"));
    assert_eq!(found, (3, vec!["a".into()], true));
}

/// Copies that behave alike are still one, also after a step past a limit.
#[test]
fn limits_on_steps_of_copies() {
    let src = |symmetry: &str| {
        format!(
            "actor W count 3:\n    var n: 0..3 = 0\n    action Up:\n        when n < 3\n        \
             n += 1\nexpect \"r\": always (sum w in W: w.n) < 4\ncheck:\n    \
             symmetry {symmetry}\n    \
             explore only where (sum w in W: w.n) <= 2 or (sum w in W: was w.n) != 2\n"
        )
    };
    // Sums of 0, 1, 2 and, past the limit, 3.
    let all = 1 + 3 + 6 + 10;
    assert_eq!(limited(&src("off")), (all, vec![], true));
    assert_eq!(limited(&src("auto")), (1 + 1 + 2 + 3, vec![], true));
}

/// A definition that is used twice in a limit counts like one written out.
#[test]
fn limits_with_a_definition_twice() {
    for limit in ["lim", "lim and lim", "one and two"] {
        let src = format!(
            "{UP}def lim = x < 2 and was x < 3\ndef one = lim\ndef two = lim\n\
             check:\n    deadlock off\n    explore only where {limit}\n"
        );
        // Only the state 2 is past the limit, however it is reached.
        assert_eq!(limited(&src).0, 3, "{limit}");
        let src = src.replace("= 0\n", "= any of 0..3\n");
        assert_eq!(limited(&src).0, 4, "{limit}");
    }
}

/// The graph of a small model shows a state once, also if one step to it is
/// within a limit and another one is past it.
#[test]
fn the_graph_with_limits_on_steps() {
    let src = "var x: 0..2 = 0\naction Far:\n    when x < 2\n    x += 1\n\
               action Near:\n    when x < 2\n    x += 1\n\
               check:\n    deadlock off\n    explore only where not (last step is Far)\n";
    // What is ignored does not tell states apart.
    let ignored = src.replace(
        "Far:\n    when x < 2\n",
        "Far:\n    when x < 2\n    n += 1\n",
    );
    for setting in ["ignore n", "ignore all but x"] {
        let ignored = format!("var n: 0..9 = 0\n{ignored}    {setting}\n");
        let report = qedo_checker::check(&ignored).unwrap().remove(0);
        assert_eq!((report.states, report.graph.unwrap().states.len()), (5, 3));
    }
    let report = qedo_checker::check(src).unwrap().remove(0);
    assert_eq!(report.states, 5);
    let graph = report.graph.unwrap();
    assert_eq!(graph.states.len(), 3);
    assert_eq!(graph.init, [0]);
    let mut edges = graph.edges;
    edges.sort_unstable();
    assert_eq!(edges, [(0, 1, 0), (0, 1, 1), (1, 2, 0), (1, 2, 1)]);

    // A run says where the graph has its states, not where the search did.
    let rule = "expect \"r\": possible x == 2\n";
    let report = qedo_checker::check(&format!("{src}{rule}")).unwrap();
    let text = qedo_checker::json::editor_document(src, &report);
    let places = text.split("\"at\":").skip(1);
    let places: Vec<_> = places.map(|t| t.split('}').next().unwrap()).collect();
    assert_eq!(places, ["0", "1", "2"], "{text}");
}

/// The run that is shown with symmetric copies stays within the limit until its
/// last step, also if a step past it leads to the same state.
#[test]
fn shown_runs_of_copies_stay_within_limits() {
    let src = |end: &str, rule: &str| {
        format!(
            "actor W count 2:\n    var n: 0..3 = 0\n    action Far:\n        when n == 0\n        n = 1\n    \
             action Near:\n        when n == 0\n        n = 1\n    action End:\n        when n == 1\n        {end}\n\
             {rule}check:\n    explore only where not (some w in W: last step is w.Far)\n"
        )
    };
    let runs = [
        ("n = 2", "expect \"r\": always all w in W: w.n < 2\n"),
        ("n = 2", "expect \"r\": possible some w in W: w.n == 2\n"),
        ("fail \"r\"", "check:\n    deadlock off\n"),
        ("n = 2", ""),
    ];
    for (end, rule) in runs {
        let src = src(end, rule);
        for src in [&src, &format!("{src}    engine simulate\n    runs 100\n")] {
            let report = qedo_checker::check(src).unwrap().remove(0);
            let out = qedo_checker::render(&report);
            let taken = |name: &str| {
                [1, 2]
                    .iter()
                    .any(|c| out.contains(&format!(". W[{c}].{name}")))
            };
            assert!(taken("Near") && !taken("Far"), "{src}{out}");
        }
    }
    // The last step can be the one past the limit.
    let rule = "expect \"r\": always not (some w in W: last step is w.Far)\n";
    let report = qedo_checker::check(&src("n = 2", rule)).unwrap().remove(0);
    let out = qedo_checker::render(&report);
    assert!(out.contains("1. W[1].Far"), "{out}");
}

/// A step that changes only what is ignored changes nothing, whichever value
/// the search met first.
#[test]
fn limits_with_ignored_variables() {
    let first = "action First:\n    when n == 0\n    n = 1\n";
    let a = "action A:\n    when n == 0\n    x = 3\n    n = 1\n";
    for (one, two) in [(first, a), (a, first)] {
        for start in ["First", "A"] {
            for engine in ["", "    engine simulate\n    runs 200\n"] {
                let src = format!(
                    "var x: 0..9 = 5\nvar n: 0..3 = 0\n{one}{two}action Far:\n    when n == 1\n    x = 5\n\
                     action B:\n    when n == 1\n    n = 2\nexpect \"r\": never {start} then Far then B\n\
                     check:\n    deadlock off\n    ignore x\n    explore only where not (last step is Far)\n{engine}"
                );
                assert_eq!(limited(&src).1, ["r"], "{src}");
            }
        }
    }
}
