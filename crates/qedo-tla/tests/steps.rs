//! The plain branches of steps.
//!
//! Each folder in `tests/steps` has a module `M` with `M.cfg`. Its steps are made plain, put together
//! again and printed as the module `Flat`. `tests/sany/flat.py` checks that TLC finds the same with
//! both. `UPDATE_GOLDEN=1` writes the expected files.

#[path = "support/steps.rs"]
mod again;
#[path = "support/flat.rs"]
mod flat;
#[path = "support/golden.rs"]
mod golden;
#[path = "support/models.rs"]
mod models;
#[path = "support/time.rs"]
mod parts;

use golden::{folder, golden};
use models::{flatten_text, split as model};
use qedo_tla::flat::*;
use qedo_tla::names::{Names, TermKind};
use qedo_tla::steps::*;
use qedo_tla::time;
use std::fs;
use std::time::Instant;

const HEAD: &str = "EXTENDS Naturals, Sequences
VARIABLES x, y
Init == x = 0 /\\ y = 0
Sum == x + y
Ap(Op(_), v) == Op(v)
Add(v) == v + x
RECURSIVE Up(_), Loop(_)
Up(n) == IF n = 0 THEN x ELSE Up(n - 1)
Loop(n) == IF n = 0 THEN x' = 1 ELSE Loop(n - 1)
Same(n) == x
Two == <<x, y>>
Set(n) == x' = n
New == x'
New2 == New
Me == x
Is(a, b) == a = b
Sets[n \\in 1..2] == x' = n
First(a, b) == IF a THEN b ELSE 0
RECURSIVE Self
Self == Self
";

fn read(defs: &str, next: &str) -> Result<(Spec, Vec<Plain>), String> {
    let text = format!("{HEAD}{defs}Next == {next}\n\\* cfg\nINIT Init\nNEXT Next");
    let mut spec = model(&text)?;
    let time = time::read(&mut spec).map_err(|problem| problem.render())?;
    let action = &time.next.unwrap().action;
    let branches = plain(&mut spec, action).map_err(|problem| problem.render())?;
    Ok((spec, branches))
}

fn read_start(defs: &str, start: &str) -> Result<(Spec, Vec<Plain>), String> {
    let text =
        format!("{HEAD}{defs}Start == {start}\nNext == TRUE\n\\* cfg\nINIT Start\nNEXT Next");
    let mut spec = model(&text)?;
    let time = time::read(&mut spec).map_err(|problem| problem.render())?;
    let branches = starts(&mut spec, &time.init).map_err(|problem| problem.render())?;
    Ok((spec, branches))
}

/// Each branch in a line: `E` for `\E`, `new_x` for one that gives `x` its value, `.` for a
/// condition, `x` for a change of `x`, and what is wrong.
fn shape(next: &str) -> String {
    let (spec, branches) = read("", next).unwrap_or_else(|message| panic!("{message}"));
    let lines = branches.iter().map(|branch| body(&spec, &branch.body));
    lines.collect::<Vec<_>>().join(" | ")
}

fn body(spec: &Spec, own: &Body) -> String {
    let mut words = Vec::new();
    for item in &own.items {
        words.push(match item {
            Item::Some(bounds) => match &bounds.bounds[0].names {
                Names::Each(names) => {
                    let name = &*spec.locals[names[0].at()].name;
                    let is_one =
                        matches!(&*bounds.bounds[0].set.kind, TermKind::Set(own) if own.len() == 1);
                    match (name.starts_with("new_"), is_one) {
                        (true, true) => name.to_string(),
                        (true, false) => format!("{name}?"),
                        _ => "E".to_string(),
                    }
                }
                Names::Tuple(_) => "E".to_string(),
            },
            Item::When(_) => ".".to_string(),
            Item::Fail(_, message) => format!("! {message}"),
        });
    }
    for change in &own.changes {
        words.push(match change {
            New::Value(id, _) => spec.symbols[id.at()].name.to_string(),
            New::If(one) => format!("[{} / {}]", body(spec, &one.then), body(spec, &one.other)),
        });
    }
    words.join(" ")
}

#[test]
fn models() {
    let mut count = 0;
    for folder in fs::read_dir(folder("steps")).unwrap() {
        let folder = folder.unwrap().path();
        let find = |name: &str| fs::read_to_string(folder.join(format!("{name}.tla"))).ok();
        let config = fs::read_to_string(folder.join("M.cfg")).unwrap();
        let mut spec = flatten_text(&find, &config).unwrap();
        let mut time = time::read(&mut spec).unwrap();
        again::rebuild(&mut spec, &mut time)
            .unwrap_or_else(|problem| panic!("{}", problem.render()));
        let (module, config) = flat::print(&parts::rebuild(spec, &time));
        golden(&folder.join("Flat.tla"), &module);
        golden(&folder.join("Flat.cfg"), &config);
        count += 1;
    }
    assert!(count >= 3);
}

#[test]
fn shapes() {
    let mut wrong = String::new();
    for (next, expected) in [
        // Only a value that something else reads has a name.
        ("x' = 1 /\\ y' = 2", "x y"),
        ("x' = 1 /\\ y' = x'", "new_x x y"),
        ("x' = 1 /\\ y' = 1 /\\ x' = 1", "new_x . x y"),
        ("x' = 1 /\\ UNCHANGED y", "x"),
        ("x' = x /\\ y' = y", ""),
        ("x' = x /\\ y' = x'", "y"),
        ("x' = y /\\ y' = x", "x y"),
        ("x' \\in {1, 2} /\\ y' = 0", "new_x? x y"),
        ("x' \\in {1} /\\ y' = 0", "new_x x y"),
        ("x' = 1 /\\ \\E n \\in {x'} : y' = n", "new_x E x y"),
        ("x' = 1 /\\ y' = 0 /\\ TRUE", "x y"),
        (
            "(x' = 1 /\\ y' = 0 /\\ FALSE) \\/ (x' = 1 /\\ y' = 0)",
            "x y",
        ),
        // An `IF` stays if nothing needs to know more.
        (
            "(IF x = 0 THEN x' = 1 ELSE x' = 2) /\\ TRUE /\\ y' = 0",
            "[x / x] y",
        ),
        ("(IF x = 0 THEN x' = 1 ELSE x' = 2) /\\ y' = 0", "[x / x] y"),
        (
            "y' = 0 /\\ IF x = 0 THEN x' = y' ELSE x' = 2",
            "new_y y [x / x]",
        ),
        (
            "(IF x = 0 THEN x' = 1 ELSE UNCHANGED x) /\\ y' = 0",
            "[x / ] y",
        ),
        (
            "(IF x = 0 THEN x' = 1 ELSE x' = 2) /\\ y' = x'",
            ". new_x x y | . new_x x y",
        ),
        (
            "(IF x = 0 THEN x' = 1 ELSE x' = 2) /\\ y' = 0 /\\ y = 0",
            ". . x y | . . x y",
        ),
        (
            "(IF x = 0 THEN x' = 1 ELSE x' = 2) /\\ IF y = 0 THEN y' = 1 ELSE y' = 2",
            "[x / x] [y / y]",
        ),
        (
            "(IF x = 0 THEN x' = 1 ELSE x' = 2) /\\ IF y = 0 THEN y' \\in {1, 2} ELSE y' = 2",
            ". x [new_y? y / y] | . x [new_y? y / y]",
        ),
        (
            "IF x = 0 THEN x' = 1 /\\ y' = 0 ELSE x > 5",
            ". x y | . . ! the step does not say what `x` becomes",
        ),
        (
            "(IF x = 0 THEN x' = 1 /\\ UNCHANGED y ELSE x' = 2 /\\ y' = y) /\\ y' = 0",
            ". . x | . . x",
        ),
        (
            "y' = 0 /\\ IF x = 0\n  THEN /\\ x' = 1\n       /\\ x = 0\n  ELSE Set(2)",
            "y [. x / x]",
        ),
        (
            "y' = 0 /\\ IF x = 0 THEN <<Set(1)>>_x ELSE Set(2)",
            "y [new_x . x / x]",
        ),
        (
            "y' = 0 /\\ IF x = 0 THEN <<Set(1)>>_x ELSE [Set(2)]_x",
            ". new_x . y x | . y x | . y",
        ),
        // The other side of a comparison is no change.
        ("y' = 0 /\\ x + 1 = y' /\\ x' = 1", "new_y . y x"),
        ("y' = 0 /\\ x + 1 = y' /\\ UNCHANGED x", "new_y . y"),
        ("y' = 0 /\\ y = x + y' /\\ x' = 1", "new_y . y x"),
        (
            "(IF x = 0 THEN x' = x' + 1 ELSE x' = 2) /\\ y' = 0",
            "[! `x'` has no value here yet / x] y",
        ),
        (
            "(IF x = 0 THEN UNCHANGED x ELSE x' = 2) /\\ y' = x'",
            ". y | . new_x x y",
        ),
        (
            "(IF x = 0 THEN x' = 2 ELSE UNCHANGED x) /\\ y' = x'",
            ". new_x x y | . y",
        ),
        ("UNCHANGED (LET t == Two IN t)", ""),
        ("UNCHANGED (LET t == x IN <<t, y>>)", ""),
        ("x' = 1 /\\ y' = 0 /\\ UNCHANGED Up(1)", "new_x . x y"),
        ("x' = 1 /\\ y' = 0 /\\ ~<<x' = 1>>_x", "new_x . x y"),
        // Choices inside of `=>`.
        (
            "(x = 0 => Set(1) \\/ Set(2)) /\\ y' = 0",
            ". x y | . x y | . ! the step does not say what `x` becomes",
        ),
        ("y' = 0 /\\ x' = 0 /\\ (x = 0 => y = 0 \\/ y = 1)", ". y x"),
        (
            "y' = 0 /\\ (x = 0 => \n  \\/ Set(1)\n  \\/ y = 1 /\\ Set(2))",
            ". y x | . . y x | . ! the step does not say what `x` becomes",
        ),
        (
            "(x = 0 => \\E n \\in {x, 1}, m \\in {2} : Set(n + m)) /\\ y' = 0",
            ". E x y | . ! the step does not say what `x` becomes",
        ),
        (
            "(x = 0 => \\E n \\in {x'} : Set(n)) /\\ y' = 0",
            ". ! `x'` has no value here yet | . ! the step does not say what `x` becomes",
        ),
        // Only `x'` can get a value here.
        ("y' = 1 /\\ x = y' /\\ x' = 0", "new_y . y x"),
        ("y' = 1 /\\ x \\in {y'} /\\ x' = 0", "new_y . y x"),
        ("y' = 1 /\\ DOMAIN x = {y'} /\\ x' = 0", "new_y . y x"),
        (
            "y' = 0 /\\ (x = 0 => [x' = 1 /\\ y = 2]_x) /\\ x' < 9",
            ". new_x . . y x | . . y | . ! `x'` has no value here yet",
        ),
        // What TLC stops at.
        (
            "Same(1)' = 3 /\\ x' = 1 /\\ y' = 0",
            "! `x'` has no value here yet",
        ),
        (
            "<<TRUE>>[x'] /\\ x' = 1 /\\ y' = 0",
            "! `x'` has no value here yet",
        ),
        (
            "[a |-> x'].a = 1 /\\ x' = 1 /\\ y' = 0",
            "! `x'` has no value here yet",
        ),
        ("x' = 1", "! the step does not say what `y` becomes"),
        (
            "x = 5 /\\ x' = 1",
            ". ! the step does not say what `y` becomes",
        ),
        ("y' = x' /\\ x' = 1", "! `x'` has no value here yet"),
        ("x' = x' + 1 /\\ y' = 0", "! `x'` has no value here yet"),
        (
            "x' < 1 /\\ x' = 0 /\\ y' = 0",
            "! `x'` has no value here yet",
        ),
        // TLC looks through names for what gets a value.
        ("New = 1 /\\ New2 \\in {New} /\\ y' = 0", "new_x . x y"),
        ("(LET n == Me' IN n = 1) /\\ y' = 0", "x y"),
        ("Is(Me', 1) /\\ y' = 0", "x y"),
        ("~(x' = 1) /\\ y' = 0", "! `x'` has no value here yet"),
        (
            "~(x' = 1 /\\ x = 0) /\\ y' = 0",
            "! `x'` has no value here yet",
        ),
        (
            "~(\n  /\\ x' = 1\n  /\\ x = 0) /\\ y' = 0",
            "! `x'` has no value here yet",
        ),
        (
            "y' = 0 /\\ CASE x = 0 -> x' = 1 [] x = 1 -> x' = 2",
            "y [x / [x / ! none of the conditions of this `CASE` is true]]",
        ),
        (
            "(x = 0 => x' = 1) /\\ y' = 0",
            ". x y | . ! the step does not say what `x` becomes",
        ),
        // After a mistake, nothing is left over for the next branch.
        (
            "(IF x = 0 THEN x' = 1 ELSE x = 1) /\\ y' = (Same(1) + y)'",
            ". ! `y'` has no value here yet | . . ! `x'` has no value here yet",
        ),
    ] {
        let found = shape(next);
        if found != expected {
            wrong += &format!("{next}\n  {found}\n  {expected}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

const MAYBE: &str = "TLC may not need it here";

/// The start gives a value with `x = 1`.
#[test]
fn start_shapes() {
    let mut wrong = String::new();
    for (start, expected) in [
        ("x = 1 /\\ y = x", "new_x x y"),
        ("x \\in {1, 2} /\\ y \\in {0}", "new_x? new_y x y"),
        ("(x = 1 \\/ x = 2) /\\ y = 0", "x y | x y"),
        ("(\\E n \\in {1, 2} : x = n) /\\ y = 0", "E x y"),
        (
            "y = 0 /\\ IF y = 0 THEN x = 1 ELSE x \\in {1, 2}",
            "new_y . y x | new_y . new_x? y x",
        ),
        (
            "y = 0 /\\ (y = 0 => x = 1)",
            "new_y . y x | new_y . ! the start does not say what `x` is",
        ),
        ("x = 1 /\\ x < 2 /\\ y = 0", "new_x . x y"),
        ("Me = 1 /\\ y = 0", "x y"),
        ("x < 2 /\\ x = 1 /\\ y = 0", "! `x` has no value here yet"),
        ("x = 1", "! the start does not say what `y` is"),
    ] {
        let found = read_start("", start).unwrap_or_else(|message| panic!("{message}"));
        let (spec, branches) = found;
        let lines = branches.iter().map(|branch| body(&spec, &branch.body));
        let found = lines.collect::<Vec<_>>().join(" | ");
        if found != expected {
            wrong += &format!("{start}\n  {found}\n  {expected}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
    let maybe = "x = 1 /\\ y = (IF x = 1 THEN 1 ELSE y)";
    let Err(message) = read_start("", maybe) else {
        panic!("it is refused");
    };
    assert!(message.contains(MAYBE), "{message}");
}

/// A mistake in a definition of another file.
#[test]
fn places() {
    let a = format!(
        "---- MODULE A ----\nEXTENDS Naturals\n{}VARIABLE y\nP == y' > 0\nQ(a) == a > 0\nR == y > 0\n====",
        "\n".repeat(399)
    );
    for (next, expected) in [
        ("P", "A.tla 403"),
        ("Q(y' + 1)", "M.tla 5"),
        ("Q(y')", "A.tla 404"),
        // All of `R` is about the new state, so its use says it.
        ("R'", "M.tla 5"),
        (
            "(\\A i \\in {1} : P)",
            "A.tla: error: `y'` has no value here yet\n   --> 403:6",
        ),
    ] {
        let module = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nINSTANCE A\nNext == x' = 1 /\\ {next} /\\ y' = 1\n\
             Init == x = 0 /\\ y = 0\n===="
        );
        let find = |name: &str| match name {
            "M" => Some(module.clone()),
            "A" => Some(a.clone()),
            _ => None,
        };
        let mut spec = flatten_text(&find, "INIT Init\nNEXT Next").unwrap();
        let action = time::read(&mut spec).unwrap().next.unwrap().action;
        let found = match plain(&mut spec, &action) {
            Err(problem) => problem.render(),
            Ok(branches) => {
                let Some(Item::Fail(place, _)) = branches[0].body.items.last() else {
                    panic!("{next}");
                };
                let file = &spec.files[place.file.at()];
                let before = &file.text[..place.span.start as usize];
                format!("{}.tla {}", file.name, before.lines().count())
            }
        };
        assert!(found.starts_with(expected), "{next}: {found}");
    }
}

/// What Qedo cannot take.
#[test]
fn messages() {
    for (next, expected) in [
        (
            "Loop(2) /\\ y' = 0",
            "Qedo cannot import `Loop` here, which has something about a step",
        ),
        (
            "x' = 1 /\\ y' = Ap(LAMBDA v : v + x', 1)",
            "Qedo cannot import a `LAMBDA` about a step",
        ),
        (
            "x' = 1 /\\ y' = 0 /\\ (ENABLED (x' = 5))'",
            "whether a step is possible in the state after",
        ),
        (
            "(\\A i \\in {1} : x' = i) /\\ y' = 0",
            "help: write it with `/\\`, `\\/`, `\\E` and `IF`",
        ),
        // Maybe TLC needs no value here.
        ("Up(1)' = 0 /\\ x' = 0 /\\ y' = 0", MAYBE),
        ("y' = (IF x = 0 THEN 1 ELSE x') /\\ x' = 0", MAYBE),
        ("y' = (CASE x = 0 -> 1 [] x' = 0 -> 2) /\\ x' = 0", MAYBE),
        ("~(x = 0 /\\ x' = 2) /\\ x' = 0 /\\ y' = 0", MAYBE),
        (
            "~(\n  /\\ x = 0\n  /\\ x' = 2) /\\ x' = 0 /\\ y' = 0",
            MAYBE,
        ),
        ("y' = First(x = 1, x') /\\ x' = 0", MAYBE),
        ("y' = [n \\in {} |-> x'] /\\ x' = 0", MAYBE),
        ("y' = {n \\in {} : n = x'} /\\ x' = 0", MAYBE),
        ("y' = {x' : n \\in {}} /\\ x' = 0", MAYBE),
        ("~(\\E n \\in {} : n = x') /\\ x' = 0 /\\ y' = 0", MAYBE),
        ("(\\E n \\in {1} : Sets[n]) /\\ y' = 0", MAYBE),
    ] {
        match read("", next) {
            Ok(_) => panic!("{next}"),
            Err(message) => assert!(message.contains(expected), "{message}"),
        }
    }
}

/// Long and deep steps end soon with a message or a result.
#[test]
fn time() {
    // Without optimization, each term needs much more stack.
    let run = std::thread::Builder::new().stack_size(16 << 20);
    run.spawn(ends_soon).unwrap().join().unwrap();
}

fn ends_soon() {
    let check = |defs: &str, next: &str, expected: Result<usize, &str>| {
        let start = Instant::now();
        let about: String = next.chars().take(60).collect();
        match (read(defs, next), expected) {
            (Ok((_, branches)), Ok(count)) => assert_eq!(branches.len(), count, "{about}"),
            (Err(message), Err(part)) => {
                let message: String = message.chars().take(300).collect();
                assert!(message.contains(part), "{message}");
            }
            (Ok((_, branches)), Err(part)) => {
                panic!("{about}: {} and not `{part}`", branches.len())
            }
            (Err(message), Ok(_)) => panic!("{}", message.chars().take(300).collect::<String>()),
        }
        assert!(
            start.elapsed().as_secs() < 20,
            "{about}: {:?}",
            start.elapsed()
        );
    };
    let row = |one: &str, sign: &str, count: usize| format!("\n  {sign} {one}").repeat(count);
    let done = "\n  /\\ x' = 1\n  /\\ y' = 1";
    check(
        "",
        &(done.to_string() + &row("x' = 1", "/\\", 50_000)),
        Ok(1),
    );
    check(
        "",
        &(done.to_string() + &row("Sum' > 0", "/\\", 5_000)),
        Ok(1),
    );
    check(
        "",
        &(done.to_string() + "\n  /\\ 1 < x'" + &" + x'".repeat(50)),
        Ok(1),
    );
    check("", &row("(x' = 1 /\\ y' = x')", "\\/", 1000), Ok(1000));
    // The limit counts all branches.
    let two = "IF x = 0 THEN y = 0 /\\ y' = 1 ELSE y' = 2 /\\ y = 1";
    let ticks = |count| {
        let row = row("x' = 0", "\\/", count);
        format!("({row})\n  /\\ ({two}) /\\ y' > 0")
    };
    check("", &ticks(500), Ok(1000));
    check("", &ticks(501), Err("more than 1000 branches"));
    let or = |count| format!("y' = 0 /\\ (x = 0 => {})", row("x' = 1", "\\/", count));
    check("", &or(999), Ok(1000));
    check("", &or(1000), Err("more than 1000 branches"));
    check(
        "",
        &format!("y' = 0 /\\ (x' = 1{})", " \\/ x' = 1".repeat(300)),
        Ok(301),
    );
    // An arm is read once and not twice for each `=>` around it.
    let deep = |count| {
        let (open, close) = ("(x = 0 => ".repeat(count), ")".repeat(count));
        format!("y' = 0 /\\ {open}(x' = 1 \\/ x' = 2){close}")
    };
    check("", &deep(40), Ok(42));
    // Each of these is two branches with the condition behind it.
    let either = "(IF x = 1 THEN x' = 1 ELSE x' = 2)";
    let some = "IF x = 1 THEN y = 1 ELSE y = 2";
    check("", &(done.to_string() + &row(some, "/\\", 50)), Ok(1));
    check("", &format!("{either} /\\ y' = 0 /\\ x' > 0"), Ok(2));
    let ifs = |count: usize| {
        let vars: Vec<_> = (0..count).map(|i| format!("v{i}")).collect();
        let each = |text: &dyn Fn(&String) -> String| vars.iter().map(text).collect::<String>();
        let choices = each(&|v| format!("\n  /\\ IF {v} = 0 THEN {v}' = 1 ELSE {v}' = 0"));
        let asks = each(&|v| format!("\n  /\\ {v}' > 0"));
        let defs = format!("VARIABLES {}\n", vars.join(", "));
        (defs, format!("{done}{choices}"), asks)
    };
    let (defs, next, _) = ifs(45);
    check(&defs, &next, Ok(1));
    let (defs, next, asks) = ifs(9);
    check(&defs, &(next + &asks), Ok(512));
    let (defs, next, _) = ifs(9);
    check(&defs, &(next + "\n  /\\ x = 0"), Ok(512));
    let (defs, next, asks) = ifs(20);
    check(&defs, &(next + &asks), Err("more than 1000 branches"));
    // Definitions that use the one before twice.
    let chain = |count: usize| {
        let mut text = "D0 == x\n".to_string();
        for i in 1..count {
            text += &format!("D{i} == D{} + D{}\n", i - 1, i - 1);
        }
        text
    };
    check(&chain(40), &format!("{done}\n  /\\ D39' > 0"), Ok(1));
    let around = |step: &str| format!("LET k == 1 IN{step}");
    check(
        &chain(40),
        &around(&format!("{done}\n  /\\ D39' > k")),
        Ok(1),
    );
    // Many that are not inside of each other.
    let many: String = (0..60).map(|i| format!("D{i} == x\n")).collect();
    let uses: String = (0..60).map(|i| format!(" + D{i}'")).collect();
    check(&many, &format!("{done}\n  /\\ 0{uses} > 0"), Ok(1));
    // Definitions with `'` inside of each other.
    let primed = |count: usize, brackets: usize| {
        let mut text = "D0 == x'\n".to_string();
        let (open, close) = ("{".repeat(brackets), "}".repeat(brackets));
        for i in 1..count {
            text += &format!("D{i} == {open}D{}{close}\n", i - 1);
        }
        text
    };
    let deep = Err("too many definitions inside");
    check(&primed(50, 1), &format!("{done}\n  /\\ D49 # 1"), Ok(1));
    check(&primed(3000, 1), &format!("{done}\n  /\\ D2999 # 1"), deep);
    check(&primed(40, 50), &format!("{done}\n  /\\ D39 # 1"), deep);
    // Long rows in each of them, which are no deeper for the stack.
    for more in [" \\cup x", "[1]", ".a"] {
        let mut text = "D0 == x\n".to_string();
        for i in 1..30 {
            text += &format!("D{i} == D{}{}\n", i - 1, more.repeat(400));
        }
        check(&text, &format!("{done}\n  /\\ D29' > 0"), Ok(1));
    }
    check(
        &chain(5000),
        &format!("{done}\n  /\\ D4999' > 0"),
        Err("too many definitions inside"),
    );
    let cases = |count: usize| {
        let arms = (0..count).map(|i| format!("x = {i} -> x' = 1"));
        format!("y' = 0 /\\ CASE {}", arms.collect::<Vec<_>>().join(" [] "))
    };
    check("", &cases(50), Ok(1));
    check("", &cases(51), Err("too many choices in a row"));
}

/// Long starts take no longer than long steps.
#[test]
fn starts_in_time() {
    let start = Instant::now();
    let row = |one: &str, sign: &str, count: usize| format!(" {sign} {one}").repeat(count);
    let lines = |one: &str, count: usize| format!("\n  /\\ {one}").repeat(count);
    let values = "x = 0 /\\ y = 0";
    for (text, count) in [
        (values.to_string() + &row("x < 1", "/\\", 450), 1),
        (values.to_string() + &row("y = 0", "/\\", 450), 1),
        (lines("x = 0", 50_000) + &lines("y = 0", 1), 1),
        (lines("(x = 0 /\\ x < 1)", 20_000) + &lines("y = 0", 1), 1),
        (
            format!("{values} /\\ (x = 1{})", row("x < 1", "\\/", 450)),
            1,
        ),
        (
            format!("y = 0 /\\ (x = 1{})", row("x = 2", "\\/", 450)),
            451,
        ),
        (
            format!(
                "{}{}",
                lines(values, 1),
                lines(&format!("({values}{})", row("x < 1", "/\\", 400)), 30)
            ),
            1,
        ),
    ] {
        let about: String = text.chars().take(60).collect();
        assert_eq!(
            read_start("", &text).map(|(_, all)| all.len()),
            Ok(count),
            "{about}"
        );
        assert!(start.elapsed().as_secs() < 20, "{about}");
    }
    // Each of these has one branch, but the next one is inside of it.
    let choices = |count: usize| {
        let names: Vec<_> = (0..count).map(|i| format!("v{i}")).collect();
        let each = names
            .iter()
            .map(|v| lines(&format!("(FALSE \\/ {v} = 0)"), 1));
        let each: String = each.collect();
        let defs = format!("VARIABLES {}\n", names.join(", "));
        read_start(&defs, &(lines(values, 1) + &each)).map(|(_, all)| all.len())
    };
    assert_eq!(choices(50), Ok(1));
    let message = choices(51).expect_err("it has a limit");
    let expected = "too many choices in a row";
    assert!(message.contains(expected), "{message}");
}
