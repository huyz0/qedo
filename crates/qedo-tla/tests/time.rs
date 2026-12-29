//! The behaviour and the properties of a model, taken apart, and the error messages.
//!
//! Each folder in `tests/time` has a module `M` with `M.cfg`. The parts are put together again and
//! printed as the module `Flat` with `Flat.cfg`. `tests/sany/flat.py` checks that TLC finds the same
//! with both. `UPDATE_GOLDEN=1` writes the expected files.

#[path = "support/flat.rs"]
mod flat;
#[path = "support/golden.rs"]
mod golden;
#[path = "support/models.rs"]
mod models;
#[path = "support/time.rs"]
mod parts;

use golden::{folder, golden};
use models::{flatten_text, split};
use qedo_tla::flat::*;
use qedo_tla::names::*;
use qedo_tla::time::*;
use std::fs;
use std::time::Instant;

/// The model after a head with two variables. `Next` and `vars` are there.
const HEAD: &str = "EXTENDS Naturals, TLC
CONSTANT c
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\\ y = 0
Next == x' = 1 - x /\\ y' = y
";

fn read(text: &str) -> std::result::Result<(Spec, Time), String> {
    let mut spec = split(text)?;
    let time = qedo_tla::time::read(&mut spec).map_err(|problem| problem.render())?;
    Ok((spec, time))
}

fn good(text: &str) -> (Spec, Time) {
    let read = || read(text).unwrap_or_else(|message| panic!("{message}"));
    let (spec, time) = read();
    // This checks that all names are bound.
    parts::rebuild(spec, &time);
    read()
}

/// The parts of the specification `spec` and the property `prop`.
fn parts(spec: &str, prop: &str) -> (Spec, Time) {
    good(&format!(
        "{HEAD}Spec == {spec}\nProp == {prop}\n\\* cfg\nCONSTANT c = 1\nSPECIFICATION Spec\nPROPERTY Prop"
    ))
}

const SPEC: &str = "Init /\\ [][Next]_vars";

/// The names and kinds of the parts of a property.
fn kinds(prop: &str) -> Vec<(String, &'static str, usize)> {
    let (_, time) = parts(SPEC, prop);
    let kind = |property: &Property| match property.kind {
        Kind::Start(_) => "start",
        Kind::Always(_) => "always",
        Kind::Steps(_) => "steps",
        Kind::Time(_) => "time",
    };
    let one = |property: &Property| (property.name.clone(), kind(property), property.scope.len());
    time.properties.iter().map(one).collect()
}

/// The shape of a formula about time, without its terms.
fn shape(formula: &Formula) -> String {
    use FormulaKind::*;
    let all = |name: &str, parts: &[Formula]| {
        let parts: Vec<_> = parts.iter().map(shape).collect();
        format!("{name}({})", parts.join(", "))
    };
    match &formula.kind {
        State(_) => "state".to_string(),
        Not(body) => format!("not({})", shape(body)),
        And(parts) => all("and", parts),
        Or(parts) => all("or", parts),
        Implies(parts) => all("implies", &parts[..]),
        If(parts) => all("if", &parts[..]),
        Each { all, body, .. } => format!("{}({})", if *all { "all" } else { "some" }, shape(body)),
        Always(body) => format!("always({})", shape(body)),
        Eventually(body) => format!("eventually({})", shape(body)),
        LeadsTo(parts) => all("leads to", &parts[..]),
        Often(_) => "often".to_string(),
        AtLast(_) => "at last".to_string(),
        Fair(fair) => if fair.strong { "strong" } else { "weak" }.to_string(),
        Steps(_) => "STEPS".to_string(),
        Once(_) => "ONCE".to_string(),
    }
}

fn property_shape(prop: &str) -> String {
    let (_, time) = parts(SPEC, prop);
    match &time.properties[0].kind {
        Kind::Time(formula) => shape(formula),
        other => panic!("{prop} is not about time: {other:?}"),
    }
}

#[test]
fn models() {
    let mut count = 0;
    for folder in fs::read_dir(folder("time")).unwrap() {
        let folder = folder.unwrap().path();
        let find = |name: &str| fs::read_to_string(folder.join(format!("{name}.tla"))).ok();
        let config = fs::read_to_string(folder.join("M.cfg")).unwrap();
        let mut spec = flatten_text(&find, &config).unwrap();
        let time = qedo_tla::time::read(&mut spec).unwrap_or_else(|p| panic!("{}", p.render()));
        assert!(time.notes.is_empty());
        let (module, config) = flat::print(&parts::rebuild(spec, &time));
        golden(&folder.join("Flat.tla"), &module);
        golden(&folder.join("Flat.cfg"), &config);
        count += 1;
    }
    assert!(count >= 3);
}

/// The blocks of `tests/time_errors.txt`, each followed by its message or notes in
/// `tests/time_errors.out`. A block has the lines after [`HEAD`].
#[test]
fn errors() {
    let blocks = fs::read_to_string(folder("time_errors.txt")).unwrap();
    let mut out = String::new();
    for block in blocks.split("=====\n") {
        let config = match block.contains("\\* cfg\n") {
            true => "",
            false => "\\* cfg\nSPECIFICATION Spec\n",
        };
        let property = match block.contains("Prop ==") {
            true => "PROPERTY Prop\n",
            false => "",
        };
        let spec = match block.contains("Spec ==") || !config.is_empty() && !property.is_empty() {
            true if !block.contains("Spec ==") => "Spec == Init /\\ [][Next]_vars\n",
            _ => "",
        };
        let text = format!("{HEAD}{spec}{block}{config}{property}CONSTANT c = 1\n");
        let result = match read(&text) {
            Ok((_, time)) => {
                let notes: String = time.notes.iter().map(|note| note.render() + "\n").collect();
                assert!(!notes.is_empty(), "nothing to say about {block}");
                notes
            }
            Err(message) => message + "\n",
        };
        out += &format!("{block}-----\n{result}=====\n");
    }
    golden(&folder("time_errors.out"), &out);
}

#[test]
fn parts_of_properties() {
    let one = |name: &str, kind, scope| (name.to_string(), kind, scope);
    assert_eq!(kinds("x = 0"), [one("Prop", "start", 0)]);
    assert_eq!(kinds("c = 1"), [one("Prop", "start", 0)]);
    assert_eq!(kinds("[](x = 0 /\\ y = 0)"), [one("Prop", "always", 0)]);
    assert_eq!(kinds("[][Next]_x"), [one("Prop", "steps", 0)]);
    // Twice `[]` is once.
    assert_eq!(kinds("[][][Next]_x"), [one("Prop", "steps", 0)]);
    assert_eq!(kinds("<>(x = 0)"), [one("Prop", "time", 0)]);
    // Each part has a name of its own, if it can that of its definition.
    assert_eq!(
        kinds(
            "Init /\\ [](x < 2) /\\ (\\A i \\in 0..1 : [][Next]_x /\\ \\A j \\in {i} : <>(x = j))"
        ),
        [
            one("Init", "start", 0),
            one("Prop", "always", 0),
            one("Prop 2", "steps", 1),
            one("Prop 3", "time", 2),
        ]
    );
    // `Spec => P` is `P`, but only from the start.
    assert_eq!(kinds("Spec => [](x < 2)"), [one("Prop", "always", 0)]);
    assert_eq!(
        kinds("Spec"),
        [one("Init", "start", 0), one("Prop", "steps", 0)]
    );
    // A name with arguments is not one for the part.
    assert_eq!(
        kinds("LET At(k) == x = k IN At(1) /\\ [](x < 2)"),
        [one("Prop", "start", 0), one("Prop 2", "always", 0)]
    );
    // A parameter gives no name.
    let keep = "LET both(P, Q) == P /\\ Q IN both(<>(x = 1), x = 0)";
    assert_eq!(
        kinds(keep),
        [one("Prop", "time", 0), one("Prop 2", "start", 0)]
    );
    assert_eq!(
        kinds("LET both(P, Q) == P /\\ Q IN both(Init, <>(x = 1))")[0].0,
        "Init"
    );
    let inside = "\\A i \\in 0..1 : (Spec => [](x < i))";
    assert_eq!(kinds(inside), [one("Prop", "always", 1)]);
    // With a `CONSTRAINT`, TLC sees a difference between these two.
    assert_eq!(kinds("c = 1 => [](x < 2)"), [one("Prop", "time", 0)]);
}

#[test]
fn shapes() {
    for (prop, expected) in [
        ("<>[](x = 0)", "eventually(always(state))"),
        ("x = 0 ~> y = 0", "leads to(state, state)"),
        ("~(x = 0 ~> y = 0)", "not(leads to(state, state))"),
        (
            "x = 0 /\\ y = 0 => <>(x = 1)",
            "implies(state, eventually(state))",
        ),
        (
            "x = 0 \\/ <>(y = 1) \\/ x = 1",
            "or(state, eventually(state), state)",
        ),
        (
            "[](x = 0 /\\ <>(x = 1))",
            "always(and(state, eventually(state)))",
        ),
        (
            "IF x = 0 THEN <>(x = 1) ELSE FALSE",
            "if(state, eventually(state), state)",
        ),
        ("\\E i \\in 0..1 : <>(x = i)", "some(eventually(state))"),
        (
            "[]\\A i \\in 0..1 : <>(x = i)",
            "always(all(eventually(state)))",
        ),
        // Steps, which `[]` and `<>` do not change.
        ("[]<><<Next>>_x", "often"),
        ("<>[][Next]_x", "at last"),
        ("[]<>[][Next]_x", "at last"),
        ("<>[]<><<Next>>_x", "often"),
        ("[]WF_x(Next) \\/ FALSE", "or(weak, state)"),
        ("x = 0 => <>SF_x(Next)", "implies(state, strong)"),
        ("(x = 0) ~> []<><<Next>>_x", "leads to(state, often)"),
        // Steps behind names.
        ("LET s == <<Next>>_x t == s IN []<>t", "often"),
        ("LET s(A) == [A]_x IN <>[]s(Next)", "at last"),
        ("LET s(A) == A t(A) == []<>A IN t(s(<<Next>>_x))", "often"),
        ("<>[](LET a == Next IN [a]_x)", "at last"),
        ("LET s(A) == LET t == A IN t IN []<>s(<<Next>>_x)", "often"),
        (
            "LET s(A(_)) == A(1) t(i) == <<Next>>_x IN []<>s(t)",
            "often",
        ),
        (
            "LET s(A(_)) == A(1) IN []<>s(LAMBDA i : <<x = i /\\ Next>>_x)",
            "often",
        ),
        (
            "LET s(A(_)) == \\E i \\in 0..1 : []<>A(i) IN s(LAMBDA i : <<x = i>>_x)",
            "some(often)",
        ),
        (
            "LET s(P) == LET a == P IN x = 0 => a IN s(<>(x = 1))",
            "implies(state, eventually(state))",
        ),
        // An operator that is handed on by its name.
        (
            "LET map(p(_), v) == p(v) two(p(_)) == map(p, x < 5) IN <>two(LAMBDA a : a)",
            "eventually(state)",
        ),
        (
            "LET map(p(_), v) == p(v) two(p(_)) == map(p, 1) IN []<>two(LAMBDA a : <<Next>>_x)",
            "often",
        ),
        (
            "LET map(p(_), v) == p(v) two(p(_)) == map(p, <<Next>>_x) IN []<>two(LAMBDA a : a)",
            "often",
        ),
        (
            "LET map(p(_), v) == p(v) t(i) == i IN []<>map(t, <<Next>>_x)",
            "often",
        ),
        // `LET`s in `LET`s of a copy, where only the argument speaks of time.
        (
            "LET s(P) == LET a == P b == a d == b e == d IN e IN s(<>(x = 1))",
            "eventually(state)",
        ),
        (
            "LET s(P) == LET a == P b == LET d == a IN d IN b IN s(<>(x = 1))",
            "eventually(state)",
        ),
        (
            "LET s(o(_)) == LET one(i) == o(i)
                 all == \\E i \\in 0..1 : LET q == one(i) IN q
             IN all IN s(LAMBDA i : []<>(x = i))",
            "some(always(eventually(state)))",
        ),
        // `/\\` and `\\/` inside each other.
        (
            "x = 5 => (<>(x = 0) /\\ (<>(x = 1) \\/ <>(y = 1)))",
            "implies(state, and(eventually(state), or(eventually(state), eventually(state))))",
        ),
        (
            "x = 5 =>\n  \\/ <>(x = 0)\n  \\/ /\\ <>(x = 1)\n     /\\ <>(y = 1)",
            "implies(state, or(eventually(state), and(eventually(state), eventually(state))))",
        ),
    ] {
        assert_eq!(property_shape(prop), expected, "{prop}");
    }
}

#[test]
fn parts_of_a_specification() {
    let (_, time) = parts(
        "
         /\\ Init /\\ x < 5
         /\\ [][Next]_vars
         /\\ \\A i \\in 0..1 : /\\ WF_x(Next /\\ x = i)
                            /\\ i = 0 => \\A j \\in {i} : SF_x(Next /\\ x = j)
                            /\\ <>[][x = i]_y
         /\\ IF c = 1 THEN WF_y(Next) ELSE SF_y(Next)
         /\\ IF c = 2 THEN (/\\ TRUE /\\ LET no == TRUE IN no) /\\ TRUE ELSE WF_vars(Next)
         /\\ (x = 0 ~> x = 1)
         /\\ [](x = 0 => <>(x = 1))",
        "TRUE",
    );
    assert_eq!(time.init.len(), 2);
    assert!(time.next.unwrap().sub.is_some());
    let promise = |promise: &Promise| {
        let word = |scope: &Scope| match scope {
            Scope::Each(_) => "each",
            Scope::When(_) => "when",
        };
        let scope: Vec<_> = promise.scope.iter().map(word).collect();
        (promise.fair.strong, scope.join(" "))
    };
    // `ELSE` is under the opposite of the condition.
    let is_not = |promise: &Promise| match &promise.scope[..] {
        [Scope::When(test)] => matches!(&*test.term.kind, TermKind::Op(op, _) if op.name == "~"),
        _ => false,
    };
    let opposite: Vec<_> = time.promises.iter().map(is_not).collect();
    assert_eq!(opposite, [false, false, false, true, true]);
    let promises: Vec<_> = time.promises.iter().map(promise).collect();
    let expected = [
        (false, "each"),
        (true, "each when each"),
        (false, "when"),
        (true, "when"),
        (false, "when"),
    ];
    assert_eq!(
        promises,
        expected.map(|(strong, scope)| (strong, scope.to_string()))
    );
    let assumed: Vec<_> = time.assumed.iter().map(shape).collect();
    assert_eq!(
        assumed,
        [
            "all(at last)",
            "leads to(state, state)",
            "always(implies(state, eventually(state)))",
        ]
    );
}

/// What a specification may say besides `[][Next]_v`: only what can still come after any number of
/// steps.
#[test]
fn only_what_happens_some_day() {
    let takes = |part: &str| {
        let text = format!(
            "{HEAD}Spec == {SPEC} /\\ ({part})\n\\* cfg\nCONSTANT c = 1\nSPECIFICATION Spec"
        );
        match read(&text) {
            Ok((_, time)) => {
                assert_eq!(time.assumed.len(), 1, "{part}");
                true
            }
            Err(message) => {
                assert!(
                    message.contains("can only promise here what may still happen"),
                    "{message}"
                );
                false
            }
        }
    };
    let (p, q) = ("x = 0", "x = 1");
    for (part, expected) in [
        (format!("<>({p})"), true),
        (format!("~<>({p})"), false),
        (format!("~[]({p})"), true),
        (format!("{p} => []({q})"), false),
        (format!("[]({p}) => {q}"), true),
        (format!("[](IF {p} THEN <>({q}) ELSE TRUE)"), true),
        (format!("({p} /\\ <>({q})) \\/ ({q} /\\ <>({p}))"), false),
        (format!("{p} \\/ (TRUE /\\ <>({q}))"), true),
        (format!("IF {p} THEN <>({q}) ELSE {q}"), false),
        (format!("[]({p}) \\/ <>({q})"), true),
        (format!("[]({p} \\/ <>({q}))"), true),
        (format!("[]({p} /\\ <>({q}))"), false),
        (format!("[](<>({p}) /\\ <>({q}))"), true),
        (format!("~<>({p} /\\ <>({q}))"), false),
        (format!("~<>({p} /\\ []({q}))"), true),
        (format!("~<>({p} \\/ []({q}))"), false),
        (format!("~<>([]({p}) \\/ []({q}))"), true),
        (format!("[](<>({p}) => {q})"), false),
        (format!("[]([]({p}) => {q})"), true),
        (format!("~<>([]({p}) => {q})"), false),
        (format!("~<>([]({p}) => []({q}))"), false),
        (format!("~<>(~[]({p}) => []({q}))"), true),
        (format!("~<>(<>({p}) => []({q}))"), true),
        (format!("[](IF {p} THEN <>({q}) ELSE {q})"), false),
        (format!("[](IF {p} THEN <>({q}) ELSE <>[]({q}))"), true),
        (format!("IF []({p}) THEN <>({q}) ELSE <>({p})"), true),
        (format!("IF {p} THEN []({q}) ELSE <>({p})"), false),
        ("[]\\E i \\in 0..1 : <>(x = i)".to_string(), true),
        ("\\E i \\in 0..1 : [](x = i)".to_string(), false),
        (format!("[]({p} ~> {q})"), true),
        (format!("~({p} ~> {q})"), true),
        (format!("~<>({p} ~> {q})"), true),
        (format!("[][]<>({p})"), true),
        (format!("~<>[]({p})"), true),
        (format!("~<><>({p})"), false),
        (format!("[](WF_x(Next) \\/ {p})"), true),
        ("x = 0 => WF_x(Next)".to_string(), true),
        (format!("[]~~<>({p})"), true),
    ] {
        assert_eq!(takes(&part), expected, "{part}");
    }
}

/// Parts of one definition share the definitions of its `LET`s, so that the step in `WF_v(A)` is
/// the one in `[][A]_v`.
#[test]
fn shared_steps() {
    let name = |part: &Part| match &*part.term.kind {
        TermKind::Let { body, .. } => match &*body.kind {
            TermKind::Use { def, .. } => *def,
            other => panic!("{other:?}"),
        },
        other => panic!("{other:?}"),
    };
    for spec in [
        "LET act == Next \\/ y' = 1 IN Init /\\ [][act]_vars /\\ WF_vars(act)",
        "LET all(A) == Init /\\ [][A]_vars /\\ WF_vars(A) IN all(Next \\/ y' = 1)",
    ] {
        let (spec, time) = parts(spec, "TRUE");
        let next = name(&time.next.unwrap().action);
        assert_eq!(next, name(&time.promises[0].fair.act.action));
        assert_eq!(spec.defs[next.at()].level, Level::Step);
    }
}

/// Only an argument that is longer than a name gets a definition of its own.
#[test]
fn short_arguments() {
    let made = |args: &str| {
        let text = format!(
            "{HEAD}Zero == 0\nPlus(a, b) == a + b\nSpec == {SPEC}
F(p, o(_, _)) == <>(x = p /\\ o(p, p) = p)
Prop == F({args})
\\* cfg\nCONSTANT c = 1\nSPECIFICATION Spec\nPROPERTY Prop"
        );
        let before = split(&text).unwrap().defs.len();
        let (spec, _) = good(&text);
        spec.defs.len() - before
    };
    for args in [
        "1, +",
        "\"a\", +",
        "TRUE, +",
        "TRUE, \\/",
        "x, Plus",
        "c, Plus",
        "Zero, Plus",
    ] {
        assert_eq!(made(args), 0, "{args}");
    }
    assert_eq!(made("x + 1, +"), 1);
    assert_eq!(made("<<x>>, LAMBDA a, b : a"), 2);
}

/// The level of a new definition counts for the terms that use it, also inside of an operator.
#[test]
fn levels_of_new_definitions() {
    let text = |set: &str| {
        format!(
            "{HEAD}Spec == {SPEC}
F(S(_)) == \\A i \\in S(1) : <>(x = i)
G(o(_), p) == o(p)
Prop == F(LAMBDA j : {set})
\\* cfg\nCONSTANT c = 1\nSPECIFICATION Spec\nPROPERTY Prop"
        )
    };
    let (spec, time) = good(&text("0..j"));
    assert_eq!(time.properties[0].scope.len(), 1);
    assert!(spec
        .defs
        .iter()
        .any(|def| def.name == "S" && def.level == Level::Constant));
    for set in ["{x}", "G(LAMBDA k : LET z == k IN {z}, x)"] {
        let message = read(&text(set)).unwrap_err();
        assert!(message.contains("a set that may change"), "{message}");
    }
    assert!(read(&text("G(LAMBDA k : LET z == k IN {z}, j)")).is_ok());
}

/// The variables of `[][Next]_v` are found behind names.
#[test]
fn variables_of_the_steps() {
    for (sub, missing) in [
        ("vars", false),
        ("<<x, <<y>>>>", false),
        ("<<y>>", true),
        ("[a |-> y]", true),
    ] {
        for spec in [
            format!("Init /\\ [][Next]_({sub})"),
            format!("LET v == {sub} IN Init /\\ [][Next]_v"),
            format!("LET S(v) == Init /\\ [][Next]_v IN S({sub})"),
        ] {
            let (_, time) = parts(&spec, "TRUE");
            assert_eq!(!time.notes.is_empty(), missing, "{spec}");
        }
    }
}

/// `INIT` and `NEXT` have no promises.
#[test]
fn init_and_next() {
    let (_, time) = good(&format!(
        "{HEAD}Prop == <>(x = 1)\n\\* cfg\nCONSTANT c = 1\nINIT Init\nNEXT Next\nPROPERTY Prop"
    ));
    assert_eq!(time.init.len(), 1);
    assert!(time.next.unwrap().sub.is_none());
    assert!(time.promises.is_empty() && time.notes.is_empty());
    assert_eq!(time.properties.len(), 1);
}

/// Places are in the file of the text, also for an argument and in an instance.
#[test]
fn places() {
    let text = "VARIABLE v
I == INSTANCE A WITH w <- v
Spec == v = 0 /\\ [][v' = v]_v
Prop == I!F(v = 77)
\\* A
VARIABLE w
F(P) == [](P => <>(w = 88))
\\* cfg
SPECIFICATION Spec
PROPERTY Prop";
    let (spec, time) = good(text);
    let shown = |place: Place| {
        let file = &spec.files[place.file.at()];
        let span = place.span;
        let text = &file.text[span.start as usize..span.end as usize];
        format!("{}: {text}", file.name)
    };
    let property = &time.properties[0];
    assert_eq!(shown(property.place), "A: [](P => <>(w = 88))");
    let Kind::Time(formula) = &property.kind else {
        panic!("it is about time");
    };
    let FormulaKind::Always(body) = &formula.kind else {
        panic!("{formula:?}");
    };
    let FormulaKind::Implies(parts) = &body.kind else {
        panic!("{body:?}");
    };
    assert_eq!(shown(parts[0].place), "A: P");
    let def = spec.defs.iter().find(|def| def.name == "P").unwrap();
    assert_eq!(shown(def.place.unwrap()), "M: v = 77");
}

/// The deepest formulas need little stack, as there is only 1 MB in a browser.
#[test]
fn stack() {
    let run = || {
        let mut text = format!("{HEAD}Spec == {SPEC}\nD0 == <<Next>>_x\n");
        for i in 1..90 {
            text += &format!("D{i} == D{}\n", i - 1);
        }
        text += "F0(P) == <>P /\\ []<>D89\n";
        for i in 1..24 {
            text += &format!("F{i}(P) == LET a == P b == F{}(a) IN ~b\n", i - 1);
        }
        text += "Prop == F23(x = 0)\n\\* cfg\nCONSTANT c = 1\nSPECIFICATION Spec\nPROPERTY Prop";
        assert!(good(&text).0.defs.len() > 90);
    };
    let row = |sign: &str| {
        let row = format!("x{}", sign.repeat(400));
        let text = format!(
            "{HEAD}F(k) == <>({row} = k)\nSpec == {SPEC}\nProp == F(1)
\\* cfg\nCONSTANT c = 1\nSPECIFICATION Spec\nPROPERTY Prop"
        );
        good(&text);
    };
    let run = move || {
        run();
        row(" \\/ k");
        row("[k]");
        row(".k");
    };
    let size = if cfg!(debug_assertions) { 2048 } else { 512 } << 10;
    let thread = std::thread::Builder::new().stack_size(size);
    thread.spawn(run).unwrap().join().unwrap();
}

/// Texts that would become too much, or go too deep, end soon with a message or a result.
#[test]
fn time() {
    let model = |defs: &str, prop: &str| {
        format!(
            "{HEAD}Spec == {SPEC}\n{defs}Prop == {prop}\n\\* cfg\nCONSTANT c = 1
SPECIFICATION Spec\nPROPERTY Prop"
        )
    };
    let chain = |count: usize, first: &str, next: &dyn Fn(usize) -> String| {
        let mut text = format!("D0 == {first}\n");
        for i in 1..count {
            text += &format!("D{i} == {}\n", next(i - 1));
        }
        (text, format!("D{}", count - 1))
    };
    let check = |(defs, prop): (String, String), expected: Option<&str>| {
        let text = model(&defs, &prop);
        let start = Instant::now();
        // The text of a message has whole lines.
        let read = |text: &str| {
            read(text).map_err(|message| message.chars().take(300).collect::<String>())
        };
        match (read(&text), expected) {
            (Ok(_), None) => {}
            (Err(message), Some(part)) => assert!(message.contains(part), "{message}"),
            (Ok(_), Some(part)) => panic!("this was taken, not `{part}`"),
            (Err(message), None) => panic!("{message}"),
        }
        assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
    };
    let (large, deep) = (Some("too large"), Some("too deep"));
    let twice = |i| format!("D{i} /\\ D{i}");
    check(chain(40, "<>(x = 0)", &twice), large);
    check(chain(18, "<>(x = 0)", &twice), large);
    check(chain(12, "<>(x = 0)", &twice), None);
    check(chain(20_000, "<>(x = 0)", &|i| format!("[]D{i}")), deep);
    check(chain(20_000, "<>(x = 0)", &|i| format!("D{i}")), deep);
    // Names for a step.
    let (defs, last) = chain(90, "<<Next>>_x", &|i| format!("D{i}"));
    check((defs, format!("[]<>{last}")), None);
    let (defs, last) = chain(20_000, "<<Next>>_x", &|i| format!("D{i}"));
    check((defs, format!("[]<>{last}")), Some("this is about a step"));
    // Long rows.
    let row = |one: &str, sign: &str, count: usize| format!("\n  {sign} {one}").repeat(count);
    check((String::new(), row("<>(x = 0)", "/\\", 50_000)), None);
    check((String::new(), row("<>(x = 0)", "\\/", 50_000)), None);
    check(
        (
            String::new(),
            format!("<>({}\n)", row("x = 0", "\\/", 50_000)),
        ),
        None,
    );
    check((String::new(), "[]<>".repeat(120) + "(x = 0)"), deep);
    // Arguments inside of arguments.
    let ids = |count: usize| "Id(".repeat(count) + "<>(x = 0)" + &")".repeat(count);
    check(("Id(P) == P\n".to_string(), ids(40)), None);
    let defs = "Id(P) == P\nTwo(P) == P /\\ P\n".to_string();
    let twos = "Two(".repeat(30) + "<>(x = 0)" + &")".repeat(30);
    check((defs, twos), large);
    // A `LET` around many parts, and large bodies that are copied often.
    let lets: String = (0..1000).map(|i| format!("l{i} == x + {i} ")).collect();
    let uses: String = (0..1000).map(|i| format!("\n  /\\ <>(l{i} = 0)")).collect();
    let many = format!("LET {lets} IN {uses}");
    check((String::new(), many), large);
    let wide = format!("LET w(i) == {}\n", row("i = 0", "\\/", 5000));
    let many = format!("{wide} IN {}", row("<>w(x)", "/\\", 1000));
    check((String::new(), many), large);
    let defs = format!("F(P) == <>({}\n)\n", row("P", "\\/", 50_000));
    check((defs, row("F(x = 0)", "/\\", 1000)), large);
    // A long chain of `LET`s where only the first one has the argument.
    let chain: String = (1..20_000)
        .map(|i| format!("l{i} == l{} ", i - 1))
        .collect();
    let defs = format!("No(P) == x = 0\nF(P) == LET l0 == P {chain} IN No(l19999)\n");
    check((defs, "F(<>(x = 0))".to_string()), None);
}
