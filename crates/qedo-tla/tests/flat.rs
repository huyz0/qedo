//! The flat model of modules with their `.cfg` file, and the error messages.
//!
//! Each folder in `tests/flat` has a module `M` with `M.cfg`, and the flat model, printed as the
//! module `Flat` with `Flat.cfg`. `tests/sany/flat.py` checks that TLC finds the same with both.
//! `UPDATE_GOLDEN=1` writes the expected files.

#[path = "support/flat.rs"]
mod flat;
#[path = "support/golden.rs"]
mod golden;

use golden::{folder, golden};
use qedo_tla::cfg;
use qedo_tla::flat::*;
use qedo_tla::names::*;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::time::Instant;

/// The model, or the message.
fn flatten_text(
    find: &dyn Fn(&str) -> Option<String>,
    config: &str,
) -> std::result::Result<Spec, String> {
    let parsed = cfg::parse(config).map_err(|error| error.render(config))?;
    let (root, modules) = resolve("M", find).map_err(|problem| problem.render())?;
    let file = File {
        name: "M.cfg".to_string(),
        text: config.into(),
    };
    flatten(root, modules, &parsed, &file).map_err(|problem| problem.render())
}

/// The model from a text: the body of `M`, after a line `\* A` the body of `A`, and after
/// `\* cfg` the `.cfg` file.
fn split(text: &str) -> std::result::Result<Spec, String> {
    let mut bodies = HashMap::from([("M", String::new())]);
    let mut name = "M";
    for line in text.split_inclusive('\n') {
        match line.trim_end().strip_prefix("\\* ") {
            Some(next) if !next.contains(' ') => name = next,
            _ => *bodies.entry(name).or_default() += line,
        }
    }
    let config = bodies.remove("cfg").unwrap_or_default();
    let find = |name: &str| {
        let body = bodies.get(name)?;
        Some(format!("---- MODULE {name} ----\n{body}====\n"))
    };
    flatten_text(&find, &config)
}

fn good(text: &str) -> Spec {
    split(text).unwrap_or_else(|message| panic!("{message}"))
}

fn message(text: &str) -> String {
    match split(text) {
        Ok(_) => panic!("this was taken: {text}"),
        Err(message) => message,
    }
}

#[test]
fn models() {
    let mut count = 0;
    for folder in fs::read_dir(folder("flat")).unwrap() {
        let folder = folder.unwrap().path();
        let find = |name: &str| fs::read_to_string(folder.join(format!("{name}.tla"))).ok();
        let config = fs::read_to_string(folder.join("M.cfg")).unwrap();
        let spec = flatten_text(&find, &config).unwrap();
        let (module, config) = flat::print(&spec);
        golden(&folder.join("Flat.tla"), &module);
        golden(&folder.join("Flat.cfg"), &config);
        count += 1;
    }
    assert!(count >= 4);
}

/// The blocks of `tests/flat_errors.txt`, each followed by its message or notes in
/// `tests/flat_errors.out`.
#[test]
fn errors() {
    let blocks = fs::read_to_string(folder("flat_errors.txt")).unwrap();
    let mut out = String::new();
    for block in blocks.split("=====\n") {
        let result = match split(block) {
            Ok(spec) => {
                let notes: String = spec.notes.iter().map(|note| note.render() + "\n").collect();
                assert!(!notes.is_empty(), "nothing to say about {block}");
                notes
            }
            Err(message) => message + "\n",
        };
        out += &format!("{block}-----\n{result}=====\n");
    }
    golden(&folder("flat_errors.out"), &out);
}

/// Only what the `.cfg` file needs is in the flat model.
#[test]
fn only_what_is_needed() {
    let spec = good(
        "VARIABLE v
Unused == LET a == 1 IN a
Used == 5
Init == LET a == Used b == Unused c == a IN v = c
\\* cfg
INIT Init
NEXT Init",
    );
    let names: Vec<_> = spec.defs.iter().map(|def| &*def.name).collect();
    assert_eq!(names, ["Init", "c", "a", "Used"]);
}

/// A property may be a theorem about the formula after `SPECIFICATION`, which TLC 1.7.4 cannot do.
#[test]
fn theorem_as_property() {
    let spec = good(
        "VARIABLE v
INSTANCE A WITH x <- v, y <- v
\\* A
VARIABLES x, y
Spec == x = 1
Good == y = 1
THEOREM T == Spec => ENABLED (x' = 1 /\\ y' = 2) /\\ Good
\\* cfg
SPECIFICATION Spec
PROPERTY T",
    );
    assert_eq!(spec.properties[0].name, "T");
    let property = &spec.defs[spec.properties[0].def.at()];
    let FlatBody::Term(term) = &property.body else {
        panic!("a theorem is a term");
    };
    assert!(matches!(&*term.kind, TermKind::Op(op, _) if op.name == "/\\"));
}

/// SANY refuses `F(I(3)!Op)`, but its meaning is clear.
#[test]
fn operator_of_an_instance_with_values() {
    let spec = good(
        "VARIABLE v
I(n) == INSTANCE A WITH c <- n
Apply(F(_)) == F(1)
J == INSTANCE B WITH Op <- I(4)!Pair
Init == v = <<Apply(I(3)!Pair), J!Used>>
\\* A
CONSTANT c
Pair(x) == <<c, x>>
\\* B
CONSTANT Op(_)
Used == Op(2)
\\* cfg
INIT Init
NEXT Init",
    );
    let (module, _) = flat::print(&spec);
    let pair = module.lines().find(|line| line.contains("IPair_0("));
    let name = pair.unwrap().split('(').next().unwrap();
    assert!(
        module.contains(&format!("(LAMBDA l_0 : {name}(3, l_0))")),
        "{module}"
    );
    assert!(module.contains(&format!("== {name}(4, l_4)")), "{module}");
}

/// TLC ends with an exception where an operator of the language stands for a constant.
#[test]
fn operator_of_the_language_for_a_constant() {
    let spec = good(
        "VARIABLE v
I == INSTANCE A WITH F <- \\cup
Init == v = I!Both
\\* A
CONSTANT F(_, _)
Apply(G(_, _)) == G({1}, {2})
Both == F({3}, Apply(F))
\\* cfg
INIT Init
NEXT Init",
    );
    let names: Vec<_> = spec.defs.iter().map(|def| &*def.name).collect();
    assert_eq!(names, ["Init", "I!Both", "I!Apply"]);
    let FlatBody::Term(both) = &spec.defs[1].body else {
        panic!("a definition is a term");
    };
    let TermKind::Op(op, operands) = &*both.kind else {
        panic!("this is an operator");
    };
    assert_eq!((op.name, operands.len()), ("\\cup", 2));
}

/// `x` is `y` in `x <- y`, also where `y` stands for more than a variable of the main module. With
/// the same variable for two, each has a value of its own in `ENABLED`.
#[test]
fn variable_for_a_variable() {
    let free = |with: &str| {
        let spec = good(&format!(
            "EXTENDS Naturals
CONSTANT N
VARIABLES v, w
I == INSTANCE A WITH y <- v + 1, z <- w
Init == v = I!C!E
\\* A
EXTENDS Naturals
CONSTANT N
VARIABLES y, z
C == INSTANCE B WITH {with}
\\* B
VARIABLES x, u
E == ENABLED (x' = 1 /\\ u' = 2)
\\* cfg
INIT Init
NEXT Init
CONSTANT N = 1"
        ));
        let def = spec.defs.iter().find(|def| def.name == "I!C!E").unwrap();
        let FlatBody::Term(term) = &def.body else {
            panic!("a definition is a term");
        };
        let TermKind::Free { defs, .. } = &*term.kind else {
            panic!("this has free values");
        };
        let names = defs.iter().map(|def| &*spec.defs[def.at()].name);
        names.collect::<Vec<_>>().join(" ")
    };
    assert_eq!(free("x <- y, u <- z"), "I!y");
    assert_eq!(free("x <- y, u <- y"), "I!C!x I!C!u I!y");
    assert_eq!(free("x <- z, u <- z"), "I!C!x I!C!u I!y");
    assert_eq!(free("x <- y + 1, u <- z"), "I!C!x I!y");
    assert_eq!(free("x <- N, u <- z"), "I!C!x I!y");
}

/// An action that is an argument means the same new values as the text of the `ENABLED`. TLC takes
/// two, so its answer is `TRUE` here.
#[test]
fn action_as_argument() {
    let spec = good(
        "VARIABLE v
I == INSTANCE A WITH x <- v, y <- v
Init == v = I!Can
\\* A
VARIABLES x, y
Stay == x' = 1
E(A) == ENABLED (A /\\ x' = 2)
Can == E(Stay)
\\* cfg
INIT Init
NEXT Init",
    );
    let (module, _) = flat::print(&spec);
    let can = module.lines().find(|line| line.contains("_ICan_")).unwrap();
    let free: HashSet<_> = can
        .match_indices("free_")
        .map(|(at, _)| &can[at..at + 7])
        .collect();
    assert_eq!(free.len(), 1, "{module}");
    let stay = module
        .lines()
        .find(|line| line.contains("_IStay_"))
        .unwrap();
    assert!(
        stay.contains(free.iter().next().unwrap().trim_end()),
        "{module}"
    );
}

/// What `ENABLED` in a replacement means does not depend on the constants of the instance. (Where
/// the instance renames a variable of the main module, it is refused, see `flat_errors.txt`.)
#[test]
fn enabled_in_a_replacement() {
    for constant in ["c", "5"] {
        let spec = good(&format!(
            "EXTENDS Naturals, V
VARIABLE x
I == INSTANCE A WITH c <- {constant}
D(a) == ENABLED (v' = 0 /\\ a)
Init == v = I!E /\\ x = 1
\\* V
VARIABLE v
CONSTANT c
\\* A
EXTENDS Naturals, V
VARIABLE x
K(a) == a
E == K(x' = 5)
\\* cfg
INIT Init
NEXT Init
CONSTANTS c = 1 K <- [A]D"
        ));
        for def in &spec.defs {
            if let FlatBody::Term(term) = &def.body {
                assert!(!matches!(&*term.kind, TermKind::Free { .. }), "{constant}");
            }
        }
    }
}

/// Where an instance renames variables, a replacement with steps is fine without `ENABLED` or
/// fairness there, and a constant one always.
#[test]
fn replacement_with_other_names_of_variables() {
    for (step, config) in [
        ("[][Next]_x", "Next <- Longer N = 2"),
        ("WF_x(Next)", "One <- Two N = 2"),
    ] {
        good(&format!(
            "EXTENDS Clock
CONSTANT N
VARIABLE h
Longer == x' = x + 2 /\\ h' = x
Two == N
I == INSTANCE Clock WITH x <- h
Init == x = 0 /\\ h = 0
P == I!Steps
\\* Clock
EXTENDS Naturals
VARIABLE x
One == 1
Next == x' = x + One
Steps == {step}
\\* cfg
INIT Init
NEXT Next
PROPERTY P
CONSTANT {config}"
        ));
    }
}

/// A constant after `<-` is its value in the `.cfg` file, also where the instance has another one.
#[test]
fn constant_for_a_definition() {
    let spec = good(
        "EXTENDS A
I == INSTANCE A WITH C <- 5
Init == I!Out = 3
\\* A
CONSTANT C
Max == 10
Out == Max
\\* cfg
INIT Init
NEXT Init
CONSTANTS C = 3 Max <- [A] C",
    );
    let values = spec
        .defs
        .iter()
        .filter(|def| matches!(def.body, FlatBody::Given(_)));
    assert_eq!(values.count(), 1);
    let names: Vec<_> = spec.defs.iter().map(|def| &*def.name).collect();
    assert_eq!(names, ["Init", "I!Out", "Max"]);
}

/// Definitions that use themselves, also those that only a replacement leads back to.
#[test]
fn recursive() {
    let spec = good(
        "VARIABLE v
RECURSIVE Declared(_)
Declared(n) == Declared(n)
K(n) == 1
Uses(n) == K(n)
Again(n) == Uses(n)
f[n \\in {1}] == f[n]
RECURSIVE Bound(_)
Bound(n) == {x : x \\in Bound(n)}
Init == LET RECURSIVE Inner(_)
            Through(n) == Inner(n)
            Inner(n) == Through(n)
        IN  v = <<Declared(1), Uses(1), f, Inner(2), Bound(1)>>
\\* cfg
INIT Init
NEXT Init
CONSTANT K <- Again",
    );
    let mut names: Vec<_> = spec.defs.iter().filter(|def| def.recursive).collect();
    names.sort_by_key(|def| def.name.clone());
    let names: Vec<_> = names.iter().map(|def| &*def.name).collect();
    let expected = ["Again", "Bound", "Declared", "Inner", "Through", "Uses"];
    assert_eq!(names, expected);
}

/// `K <- [A] D` knows nothing of `n` in `I(n)!K`. TLC ends with an exception there.
#[test]
fn replaced_in_an_instance_with_values() {
    let spec = good(
        "EXTENDS Naturals
VARIABLE v
I(n) == INSTANCE A WITH c <- n
D == 50
G(x) == x + 100
Apply(H(_)) == H(1)
Init == v = <<I(3)!K, I(3)!F(1), I(4)!U, I(5)!T(2), Apply(I(6)!F), Apply(I(6)!T)>>
\\* A
EXTENDS Naturals, Sequences
CONSTANT c
K == 7
F(x) == x + c
T(x) == x
U == K + F(2) + Len(<<c>>)
\\* cfg
INIT Init
NEXT Init
CONSTANTS
  K <- [A] D
  F <- [A] G
  T(2) = [A] 33
  T(3) = [A] 34
  Len <- [Sequences] G",
    );
    let (module, _) = flat::print(&spec);
    let init = module.lines().find(|line| line.contains("_Init_")).unwrap();
    golden(&folder("flat_in_instances.out"), &module);
    assert!(!init.contains("(3)"), "{init}");
}

/// A replacement that leads back to an instance with the same constants needs no new copies.
#[test]
fn replacement_that_leads_back() {
    let with = |constants: &str| {
        good(&format!(
            "EXTENDS Naturals, A
VARIABLE v
I == INSTANCE A
One == 1
D == I!F
Init == v = F
\\* A
EXTENDS Naturals
CONSTANTS N, M
K == 7
F == K + N + M
\\* cfg
INIT Init
NEXT Init
CONSTANTS N = 2 K <- D {constants}"
        ))
    };
    let names = |spec: &Spec| {
        let names = spec.defs.iter().map(|def| &*def.name);
        names.collect::<Vec<_>>().join(" ")
    };
    assert_eq!(names(&with("M = 1")), "Init F D + I!F");
    assert_eq!(names(&with("M <- One")), "Init F D + One I!F");
}

/// Each term has the place in the text of its definition, also where a value stands for a name.
#[test]
fn places() {
    let spec = good(
        "VARIABLE v
I == INSTANCE A WITH N <- 1234
Init == v = I!K
\\* A
CONSTANT N
K == N
\\* cfg
INIT Init
NEXT Init",
    );
    let def = spec.defs.iter().find(|def| def.name == "I!K").unwrap();
    let file = &spec.files[def.place.unwrap().file.at()];
    assert_eq!(file.name, "A");
    let FlatBody::Term(term) = &def.body else {
        panic!("a definition is a term");
    };
    assert!(matches!(&*term.kind, TermKind::Number(text) if &**text == "1234"));
    let span = term.span.start as usize..term.span.end as usize;
    assert_eq!(&file.text[span], "N");
}

/// Each level of instances uses what stands for a variable twice. The model must not double.
#[test]
fn many_levels() {
    let mut text = "VARIABLE x\nINSTANCE A1 WITH x <- <<x, x>>\n".to_string();
    for level in 1..40 {
        let next = level + 1;
        text += &format!("\\* A{level}\nVARIABLE x\nINSTANCE A{next} WITH x <- <<x, x>>\n");
    }
    text += "\\* A40\nVARIABLE x\nInit == x = 1\n\\* cfg\nINIT Init\nNEXT Init\n";
    let spec = good(&text);
    assert_eq!(spec.defs.len(), 41);
}

/// A model that instances make too large ends with a message, and soon.
#[test]
fn too_large() {
    let uses = |level: usize| {
        let used = (0..12).map(|i| format!("I{i}!D"));
        let used: Vec<_> = used.collect();
        let lines = (0..12).map(|i| format!("I{i} == INSTANCE A{}\n", level + 1));
        lines.collect::<String>() + &format!("D == <<{}>>\n", used.join(", "))
    };
    // Each copy of `D` at the end takes some of the limit: for its terms, bound names, or steps.
    let names: Vec<_> = (0..1000).map(|i| format!("x{i}")).collect();
    let names = format!("\\E {} \\in {{1}} : TRUE", names.join(", "));
    let steps = format!("[1 EXCEPT !{} = 1]", ".a".repeat(1000));
    let many = |line: &dyn Fn(usize) -> String| (0..1000).map(line).collect::<String>();
    let defs = format!("LET {}IN 1", many(&|i| format!("a{i} == 1 ")));
    let instances = format!(
        "LET {}IN 1",
        many(&|i| format!("I{i} == INSTANCE Naturals "))
    );
    let ends = [(4, &*names), (4, &steps), (4, &defs), (4, &instances)];
    for (levels, end) in [(7, "1")].into_iter().chain(ends) {
        let mut text = uses(0);
        for level in 1..levels {
            text += &format!("\\* A{level}\n{}", uses(level));
        }
        text += &format!("\\* A{levels}\nD == {end}\n\\* cfg\nINIT D\nNEXT D\n");
        let start = Instant::now();
        let message = message(&text);
        assert!(message.contains("too large for Qedo"), "{message}");
        // The definition that needs too much, in its own file.
        assert!(message.contains(" | D == "), "{message}");
        assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
    }
}

/// The place in the message is in the file that it names, although the last copy is one of a
/// definition of another file, which has a longer text.
#[test]
fn too_large_in_another_file() {
    let level = |next: &str| {
        let lines = (0..9).map(|i| format!("I{i} == INSTANCE {next}\n"));
        let used: Vec<_> = (0..9).map(|i| format!("Ap(I{i}!D)")).collect();
        let end = format!("D == <<{}>>\n", used.join(", "));
        "EXTENDS U\n".to_string() + &lines.collect::<String>() + &end
    };
    let params: Vec<_> = (0..2000).map(|i| format!("p{i}")).collect();
    let holes = vec!["_"; 2000].join(", ");
    let text = format!(
        "{}\\* A1\n{}\\* A2\n\\* {}\n{}\\* U\nAp(x) == x\nUp(F({holes})) == 1\n\\* Z\n\\* {}\nD({}) == 1\n\\* cfg\nINIT D\nNEXT D\n",
        level("A1"),
        level("A2"),
        "é ".repeat(2000),
        level("Z").replace("Ap(", "Up("),
        "x ".repeat(3000),
        params.join(", "),
    );
    let message = message(&text);
    assert!(
        message.starts_with("A2.tla: error: this model is too large"),
        "{message}"
    );
    assert!(message.contains(" | D == <<Up("), "{message}");
}

/// A name that nothing uses does not get into the model, also where the question is only whether
/// all names of an instance mean the same as in the main module.
#[test]
fn unused_value_of_an_instance() {
    let spec = good(
        "EXTENDS A
VARIABLE v
J == INSTANCE A WITH c <- 1, d <- (v = 1) \\cdot (v = 2)
D == 10
Init == v = J!F
\\* A
CONSTANTS c, d
K == 7
F == <<c, K>>
\\* cfg
INIT Init
NEXT Init
CONSTANTS c = 1 d = 2 K <- D",
    );
    let names: Vec<_> = spec.defs.iter().map(|def| &*def.name).collect();
    assert_eq!(names, ["Init", "J!F", "J!D"]);
}

/// Terms as deep as the parser allows, in modules whose `LET`s are inside each other: a message,
/// and no end of the stack.
#[test]
fn too_deep() {
    let deep = |inner: &str| "{".repeat(50) + inner + &"}".repeat(50);
    let module = |level: usize| {
        let inner = format!("LET I == INSTANCE A{} IN I!D", level + 1);
        format!("D == {}\n", deep(&inner))
    };
    let mut text = module(0);
    for level in 1..10 {
        text += &format!("\\* A{level}\n{}", module(level));
    }
    text += "\\* A10\nD == 1\n\\* cfg\nINIT D\nNEXT D\n";
    let too_deep = |text: &str| {
        let message = message(text);
        assert!(message.contains("too deep inside other terms"), "{message}");
    };
    too_deep(&text);
    // The replacement has nothing to do with it.
    too_deep(&format!("CONSTANT N\nTwo == 2\n{text}CONSTANT N <- Two\n"));

    // A row is not deep.
    let row = "v".to_string() + &"[1].a".repeat(400);
    good(&format!(
        "EXTENDS Naturals\nVARIABLE v\nInit == {row}\n\\* cfg\nINIT Init\nNEXT Init\n"
    ));

    // Without a `LET` around them, copies are not inside each other.
    let text = text.replace("LET I == INSTANCE A1 IN I!D", "1");
    good(&text);
}

/// The time grows with the size of the text.
#[test]
fn time() {
    let count = 20_000;
    let mut text = "EXTENDS Naturals\nVARIABLE v\nD0 == v\n".to_string();
    for i in 1..count {
        text += &format!("D{i} == D{} + 1\n", i - 1);
    }
    let names: Vec<_> = (0..count).map(|i| format!("x{i}")).collect();
    text += &format!("Many == \\E {} \\in {{1}} : ", names.join(", "));
    text += &format!("<<{}>>", names.join(", "));
    text += &format!("\nInit == v = D{} /\\ Many\n", count - 1);
    text += "\\* cfg\nINIT Init\nNEXT Init\n";
    let start = Instant::now();
    let spec = good(&text);
    assert_eq!(spec.defs.len(), count + 3);
    assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());

    // A name of the main module is looked up through 90 instances, each inside the one before. The
    // second model gives an operator with many parameters to another one, again and again.
    let used = vec!["w"; 9000].join(", ");
    let mut deep = format!("VARIABLES v, w\nI == INSTANCE A1\nD == <<{used}>>\n");
    deep += "Init == v = I!q\n";
    for i in 1..90 {
        deep += &format!("\\* A{i}\nI == INSTANCE A{}\nq == I!q\n", i + 1);
    }
    let last: Vec<_> = (0..90).map(|i| format!("I{i}!q")).collect();
    let lines = (0..90).map(|i| format!("I{i} == INSTANCE B WITH b <- {i}\n"));
    let lines: String = lines.collect();
    deep += &format!("\\* A90\n{lines}q == <<{}>>\n", last.join(", "));
    deep += "\\* B\nCONSTANT b\nk == 1\nq == <<k, b>>\n";
    deep += "\\* cfg\nINIT Init\nNEXT Init\nCONSTANT k <- [B]D\n";
    let params: Vec<_> = (0..10_000).map(|i| format!("p{i}")).collect();
    let holes = vec!["_"; 10_000].join(", ");
    let wide = format!(
        "VARIABLE v\nF({}) == 1\nAp(G({holes})) == 1\nInit == v = <<{}>>\n\\* cfg\nINIT Init\nNEXT Init\n",
        params.join(", "),
        vec!["Ap(F)"; 5000].join(", ")
    );
    for text in [deep, wide] {
        let start = Instant::now();
        good(&text);
        assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
    }
}

/// Each of these takes one step more for each definition, or is refused soon.
#[test]
fn time_of_levels() {
    let config = "\\* cfg\nINIT Init\nNEXT Init\n";
    let count = 20_000;
    // The level of the first one is known last, and then all others change.
    let mut ring = "VARIABLE v\nRECURSIVE A0(_)\n".to_string();
    for i in 1..count {
        ring += &format!("A{i}(x) == A{}(x)\n", i - 1);
    }
    ring += &format!(
        "A0(x) == IF x = 0 THEN v ELSE A{}(x)\nInit == A0(v)\n",
        count - 1
    );
    // Calls inside of operators that are arguments.
    let mut term = "1".to_string();
    for i in 0..20 {
        term = format!("Ap(LAMBDA x{i}, y{i} : <<{term}, x{i}>>, v)");
    }
    let nested = format!("VARIABLE v\nAp(o(_, _), x) == o(x, 1)\nInit == v = {term}\n");
    // Arguments that take each other's places.
    let names = |from: usize| {
        (from..30)
            .map(|i| format!("p{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let turns = format!(
        "VARIABLE v\nRECURSIVE r({})\nr({}) == IF p0 = 0 THEN p1 ELSE IF p0 = 1 THEN r({}, p0) \
         ELSE r(v, {})\nInit == r({}) = v\n",
        vec!["_"; 30].join(", "),
        names(0),
        names(1),
        names(1),
        vec!["1"; 30].join(", ")
    );
    // What an argument cannot be is found often, and no message is needed. The comment is long.
    let comment = "\\* A comment.\n".repeat(50_000);
    let quiet = format!(
        "{comment}VARIABLE v\nP(y) == y'\nA(o(_)) == o(1)\nInit == v = 1 /\\ <<{}>> = 1\n",
        vec!["A(LAMBDA y : ENABLED P(y))"; 10_000].join(", ")
    );
    // Definitions of a `LET` that are named from the last to the first, and with what they need.
    let params = |name: &str, count: usize| {
        let all: Vec<_> = (0..count)
            .map(|i| name.replace('#', &i.to_string()))
            .collect();
        all.join(", ")
    };
    let lets: String = (1..1500)
        .map(|i| format!("D{i} == <<D{}, {i}>> ", i - 1))
        .collect();
    let back: Vec<_> = (0..1500).rev().map(|i| format!("D{i}")).collect();
    let back = format!(
        "VARIABLE v\nF({}) == LET D0 == <<{}>> {lets} IN <<{}>>\nInit == v = F({})\n",
        params("x#", 20),
        params("x#", 20),
        back.join(", "),
        params("v", 20)
    );
    // Many operators with many values.
    let pairs = |other: &str, count: usize, uses: usize| {
        format!(
            "VARIABLE v\nG({0}, {1}) == <<o0(x0), x1>>\nF({0}, {1}) == G({2}, {1})\n\
             H({0}, {1}) == LET L(q) == q IN <<{3}>>\nInit == v = <<F({4}, {5}), H({4}, {5})>>\n",
            params("o#(_)", count),
            params("x#", count),
            params("o#", count),
            params("L(#)", uses),
            params(other, count),
            params("v", count)
        )
    };
    let (same, other) = (
        pairs("LAMBDA y : y", 200, 1000),
        pairs("LAMBDA y : <<y, v>>", 100, 20),
    );
    for text in [ring, nested, turns, quiet, back, same, other] {
        let start = Instant::now();
        let spec = good(&(text + config));
        let init = spec.defs.iter().find(|def| def.name == "Init").unwrap();
        assert_eq!(init.level, Level::State);
        assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
    }
    // Definitions of a `LET` with many names around them.
    let many = |names: usize, uses: usize| {
        let list = |one: &dyn Fn(usize) -> String, count: usize| {
            (0..count).map(one).collect::<Vec<_>>().join(", ")
        };
        let params = list(&|i| format!("p{i}"), names);
        let args = list(&|_| "v".to_string(), names);
        let lets: String = (0..uses)
            .map(|i| format!("L{i}(q) == <<q, p1>> "))
            .collect();
        let used = list(&|i| format!("L{i}(p{})", i % names), uses);
        format!("VARIABLE v\nF({params}) == LET {lets} IN <<{used}>>\nInit == v = F({args})\n")
    };
    good(&(many(300, 1000) + config));
    for text in [many(9000, 6000), pairs("LAMBDA y : <<y, v>>", 500, 500)] {
        let start = Instant::now();
        let message = message(&(text + config));
        assert!(message.contains("too large for Qedo"), "{message}");
        assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
    }
}

/// The highest level that each line of the `.cfg` file may have. `tests/flat_errors.txt` has those
/// that are too high.
#[test]
fn highest_levels_of_rules() {
    good(
        "CONSTANT C
VARIABLE v
Constant == {1} = {1}
None == {}
State == v = 1
Step == v' = 1
Later == <>State
\\* cfg
CONSTANT C <- None
INIT State
NEXT Step
INVARIANT State
CONSTRAINT State
ACTION_CONSTRAINT Step
VIEW State
ALIAS Step
SYMMETRY C
POSTCONDITION Constant
PROPERTIES Later State",
    );
}

/// The level of a term that is no definition.
#[test]
fn levels_of_terms() {
    let spec = good(
        "VARIABLE v
Can(A) == ENABLED A
Step == v' = 1
Next ==
    /\\ Can(Step)
    /\\ v = 1
    /\\ \\E x \\in {1} : v' = x
Init == v = 1
\\* cfg
INIT Init
NEXT Next",
    );
    let mut levels = Levels::new(&spec);
    let next = spec.defs.iter().find(|def| def.name == "Next").unwrap();
    let FlatBody::Term(next) = &next.body else {
        panic!("a term")
    };
    let mut all = vec![next];
    all.extend(next.kind.inside());
    let found: Vec<_> = all.iter().map(|term| levels.level(term)).collect();
    let expected = [Level::Step, Level::State, Level::State, Level::Step];
    assert_eq!(found, expected.map(Some));
    // The same again, and `(Can(Step) /\ …)'`, which cannot be.
    assert_eq!(levels.level(next), Some(Level::Step));
    let prime = qedo_tla::ops::OPS.iter().find(|op| op.name == "'").unwrap();
    let wrong = Term::new(TermKind::Op(prime, vec![next.clone()]), next.span);
    let mut levels = Levels::new(&spec);
    assert_eq!(levels.level(&wrong), None);
    assert_eq!(levels.level(next), Some(Level::Step));

    // Each may have the whole limit, and one that is too large does not matter for others.
    let tuple = |term: &Term, count: usize| {
        let items = vec![term.clone(); count];
        Term::new(TermKind::Tuple(items), term.span)
    };
    let row = tuple(next, 1000);
    let (large, too_large) = (tuple(&row, 100), tuple(&row, 2000));
    let mut levels = Levels::new(&spec);
    for _ in 0..2 {
        assert_eq!(levels.level(&too_large), None);
        assert_eq!(levels.level(&large), Some(Level::Step));
        assert_eq!(levels.level(next), Some(Level::Step));
    }

    // An operator that is an argument.
    let spec = good(
        "VARIABLE v
A(o(_)) == o(1)
Init == A(LAMBDA y : y = v)
\\* cfg
INIT Init
NEXT Init",
    );
    let init = spec.defs.iter().find(|def| def.name == "Init").unwrap();
    let FlatBody::Term(init) = &init.body else {
        panic!("a term")
    };
    let lambda = init.kind.inside()[0];
    let mut levels = Levels::new(&spec);
    for term in [lambda, init, lambda] {
        assert_eq!(levels.level(term), Some(Level::State));
    }
}

/// The level of each term in `tests/levels.txt` with something constant, a state, a step, and a
/// formula about behaviours in the place of `?`. `-` is where that cannot stand. The script
/// `tests/sany/levels.py` compares them with those of TLC.
#[test]
fn levels() {
    let text = fs::read_to_string(folder("levels.txt")).unwrap();
    let (definitions, terms) = text.split_once("=====\n").unwrap();
    let level = |term: &str| {
        let spec = split(&format!(
            "{definitions}R == {term}\nInit == v = 1\nLater == []R\n\\* cfg\nCONSTANTS c = 1 K = 1\n\
             INIT Init\nNEXT Init\nPROPERTY Later\n"
        ));
        match spec {
            Ok(spec) => {
                let of = |name: &str| spec.defs.iter().find(|def| def.name == name);
                (of("R").unwrap().level as u8).to_string()
            }
            Err(message) => {
                let signs = [
                    " cannot be ",
                    " cannot stand ",
                    "speaks of the next state already",
                ];
                assert!(signs.iter().any(|sign| message.contains(sign)), "{message}");
                "-".to_string()
            }
        }
    };
    let mut out = String::new();
    for term in terms.lines() {
        let with = |what: &str| level(&term.replace('?', what));
        let all = ["(1)", "(v)", "(v')", "([]v)"].map(with).join(" ");
        out += &format!("{all}  {term}\n");
    }
    golden(&folder("levels.out"), &out);
}
