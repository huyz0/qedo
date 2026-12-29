//! The branches of steps.
//!
//! Each folder in `tests/branches` has a module `M` with `M.cfg`. Its steps are taken apart, put
//! together again and printed as the module `Flat`. `tests/sany/flat.py` checks that TLC finds the
//! same with both. `UPDATE_GOLDEN=1` writes the expected files.

#[path = "support/flat.rs"]
mod flat;
#[path = "support/golden.rs"]
mod golden;
#[path = "support/models.rs"]
mod models;
#[path = "support/time.rs"]
mod parts;
#[path = "support/branches.rs"]
mod steps;

use golden::{folder, golden};
use models::{flatten_text, split as model};
use qedo_tla::branches::*;
use qedo_tla::flat::*;
use qedo_tla::names::TermKind;
use qedo_tla::time;
use std::fs;
use std::time::Instant;

const HEAD: &str = "EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Tick == x' = 1 - x /\\ y' = y
Give(n) == x' = n /\\ y' = n
Pick == x' = 0 \\/ x' = 1
";

/// `defs` may end with other modules, as in [`model`].
fn read(defs: &str, next: &str) -> Result<(Spec, Vec<Branch>), String> {
    let (defs, modules) = defs.split_once("\\* A\n").unwrap_or((defs, ""));
    let modules = format!("\\* A\n{modules}\\* cfg\nINIT Init\nNEXT Next");
    let text = format!("{HEAD}{defs}Next == {next}\n{modules}");
    let mut spec = model(&text)?;
    let time = time::read(&mut spec).map_err(|problem| problem.render())?;
    let action = &time.next.unwrap().action;
    let branches = split(&mut spec, action).map_err(|problem| problem.render())?;
    Ok((spec, branches))
}

/// The branches as `Put/1 E..`: the definitions after `Next`, with how many arguments they have, and
/// `E` for `\E` and `.` for a condition or a step.
fn shape(defs: &str, next: &str) -> Vec<String> {
    let (spec, branches) = read(defs, next).unwrap_or_else(|message| panic!("{message}"));
    let one = |branch: &Branch| {
        let mut words = Vec::new();
        for call in branch.path.iter().skip(1) {
            let name = &spec.defs[call.def.at()].name;
            words.push(match call.args.len() {
                0 => name.clone(),
                count => format!("{name}/{count}"),
            });
        }
        let kind = |item: &Item| match item {
            Item::Some(_) => 'E',
            Item::Part(_) => '.',
            Item::Fail(_) => '!',
        };
        words.push(branch.items.iter().map(kind).collect());
        words.join(" ")
    };
    branches.iter().map(one).collect()
}

#[test]
fn models() {
    let mut count = 0;
    for folder in fs::read_dir(folder("branches")).unwrap() {
        let folder = folder.unwrap().path();
        let find = |name: &str| fs::read_to_string(folder.join(format!("{name}.tla"))).ok();
        let config = fs::read_to_string(folder.join("M.cfg")).unwrap();
        let mut spec = flatten_text(&find, &config).unwrap();
        let mut time = time::read(&mut spec).unwrap();
        steps::rebuild(&mut spec, &mut time).unwrap();
        let (module, config) = flat::print(&parts::rebuild(spec, &time));
        golden(&folder.join("Flat.tla"), &module);
        golden(&folder.join("Flat.cfg"), &config);
        count += 1;
    }
    assert!(count >= 2);
}

#[test]
fn shapes() {
    for (next, expected) in [
        ("Tick", &["Tick .."][..]),
        ("Tick \\/ Give(1)", &["Tick ..", "Give/1 .."]),
        ("\\E n \\in 0..1 : x = n /\\ Give(n)", &["Give/1 E..."]),
        ("x = 0 /\\ \\E n \\in 0..1 : Give(n)", &["Give/1 .E.."]),
        ("\\E n \\in 0..1, m \\in {1} : Give(n)", &["Give/1 E.."]),
        // The part with branches gives the path, or the only one that is a definition.
        ("Pick /\\ y' = 0", &["Pick ..", "Pick .."]),
        (
            "Pick /\\ LET a(n) == y' = n IN a(0)",
            &["Pick ..", "Pick .."],
        ),
        ("(Tick /\\ TRUE) /\\ x > 5", &["Tick ...."]),
        ("Tick /\\ Give(1)", &["...."]),
        // The branches have no names, but another part has.
        (
            "\\E n \\in 0..1 : Give(n) /\\ (y' = 0 \\/ y' = 1)",
            &["Give/1 E...", "Give/1 E..."],
        ),
        (
            "Tick /\\ Give(1) /\\ (y' = 0 \\/ y' = 1)",
            &[".....", "....."],
        ),
        ("Tick /\\ (y' = 0 \\/ Give(1))", &["...", "Give/1 ...."]),
        (
            "(x' = 1 \\/ x' = 0) /\\ (y' = 0 \\/ y' = 1)",
            &["..", "..", "..", ".."],
        ),
        (
            "Pick /\\ Pick",
            &[
                "Pick Pick ..",
                "Pick Pick ..",
                "Pick Pick ..",
                "Pick Pick ..",
            ],
        ),
        (
            "\n  /\\ x = 0\n  /\\ \\/ x' = 0\n     \\/ /\\ x' = 1\n        /\\ y' = 1",
            &["..", "..."],
        ),
        // Only what is about a step is taken apart.
        (
            "Tick /\\ (x = 0 \\/ x = 1) /\\ \\E n \\in 0..1 : n = x",
            &["Tick ...."],
        ),
        ("Tick /\\ ENABLED (x' = 0 \\/ x' = 1)", &["Tick ..."]),
        (
            "Tick /\\ \\A n \\in 0..1 : x' = n \\/ x' # n",
            &["Tick ..."],
        ),
        ("IF x = 0 THEN Tick ELSE Give(1)", &["."]),
        (
            "IF x = 0 THEN Tick ELSE Pick",
            &["Tick ...", "Pick ..", "Pick .."],
        ),
        (
            "IF x = 0 THEN \\E n \\in 0..1 : Give(n) ELSE Tick",
            &["Give/1 .E..", "Tick ..."],
        ),
        ("CASE x = 0 -> Tick [] OTHER -> Give(0)", &["."]),
        (
            "CASE x = 0 -> Tick [] x = 1 -> Pick [] x = 2 -> Tick [] OTHER -> Give(0)",
            &[
                "Tick ...",
                "Pick ...",
                "Pick ...",
                "Tick .....",
                "Give/1 .....",
            ],
        ),
        (
            "CASE x = 0 -> Tick [] x = 1 -> Pick",
            &["Tick ...", "Pick ...", "Pick ...", "..!"],
        ),
        ("[Pick]_x", &["Pick .", "Pick .", "."]),
        ("[x = 0]_x", &[".", "."]),
        ("<<Pick>>_x", &["Pick ..", "Pick .."]),
        // An argument that is a step.
        ("LET on(A) == x = 0 /\\ A IN on(Tick)", &["on/1 Tick ..."]),
        (
            "LET on(A) == x = 0 /\\ A IN on(x' = 0 \\/ x' = 1)",
            &["on/1 ..", "on/1 .."],
        ),
        (
            "LET all(A(_)) == A(0) \\/ A(1) IN all(Give)",
            &["all/1 Give/1 ..", "all/1 Give/1 .."],
        ),
        (
            "LET all(F(_, _)) == F(x' = 0, y' = 1) IN all(\\/)",
            &["all/1 .", "all/1 ."],
        ),
        ("x > 5", &["."]),
    ] {
        assert_eq!(shape("", next), expected, "{next}");
    }
    // One that uses itself stays whole.
    let count = "RECURSIVE Down(_)\nDown(n) == IF n = 0 THEN Tick ELSE Down(n - 1) \\/ Pick\n";
    assert_eq!(shape(count, "Down(2) \\/ Tick"), [".", "Tick .."]);
}

/// `ENABLED` in an instance with parameters cannot be copied. A definition with it stays whole.
#[test]
fn enabled_in_an_instance() {
    let defs = "I(p) == INSTANCE A WITH z <- x + p
J == INSTANCE A WITH z <- x + y
Local(k) == LET K(p) == INSTANCE A WITH z <- x + p IN K(k)!Go
\\* A
VARIABLE z
Go == ENABLED (z' = 1) /\\ (z' = 1 \\/ z' = 2)
Up == (z' = 1 \\/ z' = 2)
";
    assert_eq!(shape(defs, "I(1)!Go \\/ Tick"), [".", "Tick .."]);
    assert_eq!(shape(defs, "I(1)!Up"), ["I!Up/1 .", "I!Up/1 ."]);
    assert_eq!(shape(defs, "J!Go"), ["J!Go ..", "J!Go .."]);
    assert_eq!(shape(defs, "Local(1) \\/ Tick"), [".", "Tick .."]);
    // As an argument of the step itself.
    let text = format!(
        "{HEAD}When(c, A) == c /\\ A
Spec == Init /\\ [][When(LET I(p) == INSTANCE A WITH z <- x + p IN I(1)!Can, Pick)]_x
\\* A\nVARIABLE z\nCan == ENABLED (z' = 1)\n\\* cfg\nSPECIFICATION Spec"
    );
    let mut spec = model(&text).unwrap();
    let action = time::read(&mut spec).unwrap().next.unwrap().action;
    assert_eq!(split(&mut spec, &action).unwrap().len(), 2);
}

/// Each branch has the place of what makes it another one.
#[test]
fn places() {
    let text = |next: &str| {
        let (spec, branches) = read("", next).unwrap();
        let one = |branch: &Branch| {
            let (file, span) = (branch.place.file, branch.place.span);
            spec.files[file.at()].text[span.start as usize..span.end as usize].to_string()
        };
        branches.iter().map(one).collect::<Vec<_>>()
    };
    assert_eq!(text("Pick /\\ y' = 0"), ["x' = 0", "x' = 1"]);
    let both = "(x' = 1 \\/ x' = 2) /\\ (y' = 3 \\/ y' = 4)";
    assert_eq!(text(both), ["y' = 3", "y' = 4", "y' = 3", "y' = 4"]);
    // Steps in two files, also behind each other.
    let other = "INSTANCE A WITH z <- y
\\* A\nEXTENDS Naturals\nVARIABLE z\nGo == \\E a \\in {0} : z' = a \\/ z' = 5
All == (z' = 6 \\/ Go)\n";
    let items = |spec: &Spec, branches: &[Branch]| {
        let one = |item: &Item| {
            let (file, span) = match item {
                Item::Some(bounds) => (bounds.file, bounds.span),
                Item::Part(part) => (part.file, part.term.span),
                Item::Fail(place) => (place.file, place.span),
            };
            spec.files[file.at()].text[span.start as usize..span.end as usize].to_string()
        };
        let one = |branch: &Branch| branch.items.iter().map(one).collect::<Vec<_>>().join(" & ");
        branches.iter().map(one).collect::<Vec<_>>()
    };
    let go = "\\E a \\in {0} : z' = a \\/ z' = 5";
    let expected = [
        "z' = 6 & x' = 0".to_string(),
        format!("{go} & z' = a & x' = 0"),
        format!("{go} & z' = 5 & x' = 0"),
    ];
    let (spec, branches) = read(&format!("I == {other}"), "I!All /\\ x' = 0").unwrap();
    assert_eq!(items(&spec, &branches), expected);
    // An action that is itself in another file.
    let text = format!(
        "{HEAD}I == INSTANCE A WITH z <- y
Spec == Init /\\ [][Tick]_x /\\ I!Fair
\\* A\nVARIABLE z\nFair == WF_z(z' = 1 \\/ z' = 2)\n\\* cfg\nSPECIFICATION Spec"
    );
    let mut spec = model(&text).unwrap();
    let promise = time::read(&mut spec).unwrap().promises.remove(0);
    let branches = split(&mut spec, &promise.fair.act.action).unwrap();
    assert_eq!(items(&spec, &branches), ["z' = 1", "z' = 2"]);
}

/// Two uses of a `LET` definition give the same definition in the path, but not the same names.
#[test]
fn copies() {
    let next = "LET go == \\E n \\in 0..1 : Give(n) IN (go /\\ go) \\/ (go /\\ x = 0)";
    let (spec, branches) = read("", next).unwrap();
    let defs = |branch: &Branch| branch.path.iter().map(|call| call.def).collect::<Vec<_>>();
    assert_eq!(branches[1].path.len(), 3);
    let go = defs(&branches[1])[1];
    assert_eq!(spec.defs[go.at()].name, "go");
    let names = |branch: &Branch| {
        let mut names = Vec::new();
        for item in &branch.items {
            if let Item::Some(bounds) = item {
                let bounds = bounds.bounds.iter();
                bounds.for_each(|bound| names.push(format!("{:?}", bound.names)));
            }
        }
        names
    };
    let [a, b] = &names(&branches[0])[..] else {
        panic!("{branches:?}");
    };
    assert_ne!(a, b);
}

/// Each name in the path is a definition of the model, in its order, also in promises that
/// `time::read` has written out.
#[test]
fn names_in_promises() {
    let text = format!(
        "{HEAD}Turn(n) == Give(n) \\/ Tick
Fair(A) == WF_x(A)
Two(p) == LET go == Turn(p) IN WF_x(go) /\\ SF_x(go /\\ x = p)
Next == \\E n \\in 0..1 : Turn(n) /\\ Pick
Spec == Init /\\ [][Next]_x /\\ Fair(Turn(1)) /\\ Two(0) /\\ Two(1)
\\* cfg\nSPECIFICATION Spec"
    );
    let mut spec = model(&text).unwrap();
    let known = spec.defs.len();
    let time = time::read(&mut spec).unwrap();
    let mut actions = vec![time.next.unwrap().action];
    actions.extend(
        time.promises
            .into_iter()
            .map(|promise| promise.fair.act.action),
    );
    let mut paths = Vec::new();
    for action in &actions {
        let branch = split(&mut spec, action).unwrap().remove(0);
        let defs = branch.path.iter().map(|call| call.def.at());
        paths.push(defs.collect::<Vec<_>>());
    }
    assert!(paths.iter().flatten().all(|def| *def < known), "{paths:?}");
    let names = |path: &Vec<usize>| {
        let names = path.iter().map(|def| spec.defs[*def].name.clone());
        names.collect::<Vec<_>>().join(" ")
    };
    let expected = [
        "Next Turn Give Pick",
        "Turn Give",
        "go Turn Give",
        "go Turn Give",
        "go Turn Give",
        "go Turn Give",
    ];
    assert_eq!(paths.iter().map(names).collect::<Vec<_>>(), expected);
    assert_eq!(paths[2], paths[4]);
}

/// New definitions get their level, and conditions among the arguments no name.
#[test]
fn arguments() {
    let when = "When(test, A(_), v) == test /\\ A(v)\n";
    let next = "When(x = 0, LAMBDA n : LET m == n m2 == x' IN x' = m /\\ m2 = 1, x + 1)";
    let (spec, branches) = read(when, next).unwrap();
    let level = |name: &str| {
        let mut found = spec.defs.iter().rev().filter(|def| def.name == name);
        found.next().unwrap().level
    };
    assert_eq!(level("v"), Level::State);
    assert_eq!(level("m"), Level::State);
    assert_eq!(level("m2"), Level::Step);
    let [Item::Part(test), ..] = &branches[0].items[..] else {
        panic!("{branches:?}");
    };
    assert!(matches!(&*test.term.kind, TermKind::Op(..)), "{test:?}");
    assert_eq!(branches[0].path[1].args.len(), 3);
}

/// Long and deep steps end soon with a message or a result.
#[test]
fn time() {
    let check = |defs: &str, next: &str, expected: Result<usize, &str>| {
        let start = Instant::now();
        match (read(defs, next), expected) {
            (Ok((_, branches)), Ok(count)) => assert_eq!(branches.len(), count),
            (Err(message), Err(part)) => {
                let message: String = message.chars().take(300).collect();
                assert!(message.contains(part), "{message}");
            }
            (Ok((_, branches)), Err(part)) => panic!("{} and not `{part}`", branches.len()),
            (Err(message), Ok(_)) => panic!("{}", message.chars().take(300).collect::<String>()),
        }
        assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
    };
    let row = |one: &str, sign: &str, count: usize| format!("\n  {sign} {one}").repeat(count);
    let many = "more than 1000 branches";
    check("", &row("Tick", "\\/", 1000), Ok(1000));
    check("", &row("Tick", "\\/", 1001), Err(many));
    check("", &row("Pick", "/\\", 9), Ok(512));
    check("", &row("Pick", "/\\", 10), Err(many));
    let ten = "Ten == x' \\in {0} \\/ Pick \\/ Pick \\/ Pick \\/ Pick \\/ Tick\n";
    check(ten, &row("Ten", "/\\", 3), Ok(1000));
    check("", &row("x' = 1", "/\\", 50_000), Ok(1));
    check("", &(row("x' = 1", "/\\", 50_000) + "\n  /\\ Pick"), Ok(2));
    check(
        "",
        &format!("[{}\n]_x", row("Tick", "\\/", 1000)),
        Err(many),
    );
    let chain = |first: &str, count: usize, next: &dyn Fn(usize) -> String| {
        let mut text = format!("D0 == {first}\n");
        for i in 1..count {
            text += &format!("D{i} == {}\n", next(i - 1));
        }
        (text, format!("D{}", count - 1))
    };
    let (defs, last) = chain("Tick", 40, &|i| format!("D{i} \\/ D{i}"));
    check(&defs, &last, Err(many));
    let (defs, last) = chain("Tick", 40, &|i| format!("D{i} /\\ D{i}"));
    check(&defs, &last, Err("definitions with steps are written out"));
    let wide = format!("Wide == {}\n", row("x' = 1", "/\\", 50_000));
    let next = row("Pick", "/\\", 9) + "\n  /\\ Wide";
    check(&wide, &next, Err("too large"));
    // What each branch gets a copy of.
    let names = |name: &str| (0..1100).map(|i| format!("{name}{i}")).collect::<Vec<_>>();
    let ticks = row("Tick", "\\/", 1000);
    let some = format!("\\E {} \\in {{0}} :{ticks}", names("n").join(" \\in {0}, "));
    check("", &some, Err("too large"));
    let wide = format!("Wide({}) =={ticks}\n", names("n").join(", "));
    let next = format!("Wide({})", vec!["0"; 1100].join(", "));
    check(&wide, &next, Err("too large"));
    // A large definition that stays whole.
    let zs = row("z' = 0", "\\/", 1000);
    let defs = format!(
        "I(p) == INSTANCE A WITH z <- x + p\n\\* A\nVARIABLE z\nGo == ENABLED (z' = 1) /\\ ({zs}\n)\n"
    );
    check(&defs, &row("I(1)!Go", "/\\", 1000), Err("too large"));
    check(&defs, &row("I(1)!Go", "/\\", 10), Ok(1));
    let (defs, last) = chain("Tick", 90, &|i| format!("D{i}"));
    check(&defs, &last, Ok(1));
    let (defs, last) = chain("Tick", 5000, &|i| format!("D{i}"));
    check(&defs, &last, Err("too deep"));
    let (defs, last) = chain("Tick", 45, &|i| format!("IF x = {i} THEN D{i} ELSE D{i}"));
    check(&defs, &last, Err("too large"));
}
