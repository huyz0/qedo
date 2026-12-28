//! What names mean across modules, and the error messages.
//!
//! `tests/modules` holds modules, each with what the names in it and in the modules that it uses
//! mean. `tests/sany/compare.py` checks that SANY finds the same. `UPDATE_GOLDEN=1` writes the
//! expected files.

#[path = "support/golden.rs"]
mod golden;
#[path = "support/names.rs"]
mod names;

use golden::{folder, golden};
use qedo_tla::names::*;
use std::collections::HashMap;
use std::fs;
use std::time::Instant;

fn result(root: &str, files: &dyn Fn(&str) -> Option<String>) -> String {
    match resolve(root, files) {
        Ok((_, modules)) => names::print(&modules),
        Err(problem) => problem.render() + "\n",
    }
}

/// The modules in a text: the body of `M`, and after a line `\* A` the body of `A`.
fn split(text: &str) -> HashMap<String, String> {
    let mut bodies = vec![("M".to_string(), String::new())];
    for line in text.split_inclusive('\n') {
        let name = line.trim_end().strip_prefix("\\* ");
        match name.filter(|name| name.len() == 1) {
            Some(name) => bodies.push((name.to_string(), String::new())),
            None => bodies.last_mut().unwrap().1 += line,
        }
    }
    let module = |(name, body): (String, String)| {
        let text = format!("---- MODULE {name} ----\n{body}====\n");
        (name, text)
    };
    bodies.into_iter().map(module).collect()
}

fn find(files: &HashMap<String, String>) -> impl Fn(&str) -> Option<String> + '_ {
    |name| files.get(name).cloned()
}

fn resolved(text: &str) -> (ModuleId, Modules) {
    let files = split(text);
    let result = resolve("M", &find(&files));
    result.unwrap_or_else(|problem| panic!("{}", problem.render()))
}

#[test]
fn modules() {
    let folder = folder("modules");
    let find = |name: &str| fs::read_to_string(folder.join(format!("{name}.tla"))).ok();
    let mut count = 0;
    for file in fs::read_dir(&folder).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_some_and(|end| end == "tla") {
            let root = path.file_stem().unwrap().to_str().unwrap();
            golden(&path.with_extension("out"), &result(root, &find));
            count += 1;
        }
    }
    assert!(count > 10);
}

/// The blocks of `tests/names_errors.txt`, each followed by its message in
/// `tests/names_errors.out`.
#[test]
fn errors() {
    let blocks = fs::read_to_string(folder("names_errors.txt")).unwrap();
    let mut out = String::new();
    for block in blocks.split("=====\n") {
        let files = split(block);
        let problem = resolve("M", &find(&files)).expect_err(block);
        out += &format!("{}\n\n", problem.render());
    }
    golden(&folder("names_errors.out"), &out);
}

#[test]
fn no_file() {
    let problem = resolve("Bank", &|_| None).unwrap_err();
    assert_eq!(problem.file, "Bank");
    assert_eq!(problem.diagnostic.message, "there is no file `Bank.tla`");
}

fn def<'m>(modules: &'m Modules, root: ModuleId, name: &str) -> &'m Def {
    match &modules.modules[root.at()].names[name].meaning {
        Meaning::Def(_, id) => &modules.defs[id.at()],
        other => panic!("{other:?}"),
    }
}

fn body<'m>(modules: &'m Modules, root: ModuleId, name: &str) -> &'m Term {
    match &def(modules, root, name).body {
        Body::Term(_, term) => term,
        other => panic!("{other:?}"),
    }
}

/// The instances on the way to each item of the tuple `z`.
fn paths(modules: &Modules, root: ModuleId) -> Vec<usize> {
    let TermKind::Tuple(items) = &body(modules, root, "z").kind else {
        panic!("no tuple");
    };
    let path = |item: &Term| match &item.kind {
        TermKind::Use { path, .. } => path.len(),
        other => panic!("{other:?}"),
    };
    items.iter().map(path).collect()
}

/// A definition that comes through a nameless `INSTANCE` is the same one only if its module has
/// nothing to replace. A `.cfg` file tells the others apart.
#[test]
fn copies() {
    let (root, modules) = resolved(
        "INSTANCE A\nINSTANCE B WITH c <- 1\nLOCAL INSTANCE C\nI == INSTANCE B WITH c <- 2\n\
         z == <<a, b, x, I!b, deep, I!deep>>\n\
         \\* A\na == 1\n\\* B\nCONSTANT c\nb == c\nINSTANCE D WITH d <- c\n\
         \\* C\nx == 1\n\\* D\nCONSTANT d\ndeep == d\n",
    );
    assert_eq!(paths(&modules, root), [0, 1, 1, 1, 2, 2]);

    // `d` uses a constant of `A`, although its own module has none.
    let (root, modules) = resolved(
        "INSTANCE A WITH c <- 1\nz == <<d>>\n\
         \\* A\nCONSTANT c\n---- MODULE I ----\nd == c\n====\nINSTANCE I\n",
    );
    assert_eq!(paths(&modules, root), [2]);
}

#[test]
fn symbols_and_assumptions() {
    let (root, modules) = resolved(
        "EXTENDS A, B, D\nVARIABLE v\nCONSTANT c\nASSUME c = 1\nI == INSTANCE C\nz == b\n\
         \\* A\nCONSTANT c\nASSUME c = 2\n\\* B\nCONSTANTS d, c\nb == c\nASSUME N == c = 3\n\
         \\* C\nCONSTANT c\nASSUME c = 4\n\\* D\nEXTENDS A\n",
    );
    let root = &modules.modules[root.at()];
    let names = |ids: &[SymbolId]| -> Vec<&str> {
        ids.iter()
            .map(|id| &*modules.symbols[id.at()].name)
            .collect()
    };
    assert_eq!(names(&root.symbols), ["c", "d", "v"]);
    // `c` of `B` stands for `c` of `A`.
    let (second, first) = root.same.iter().next().unwrap();
    assert_eq!(root.same.len(), 1);
    assert_eq!(*first, root.symbols[0]);
    let file = |id: SymbolId| &*modules.files[modules.symbols[id.at()].place.file.at()].name;
    assert_eq!([file(*first), file(*second)], ["A", "B"]);
    // Those of the instance do not count, and `A` counts once.
    let named: Vec<&str> = root
        .assumes
        .iter()
        .map(|id| &*modules.defs[id.at()].name)
        .collect();
    assert_eq!(named, ["", "N", ""]);
}

#[test]
fn recursion() {
    let (root, modules) = resolved(
        "RECURSIVE r(_)\nr(x) == r(x)\nn(x) == x\n\
         f[x \\in {}] == f[x]\ng[x \\in {}] == x\nh == [f |-> 1].f\n",
    );
    let recursive = ["r", "n", "f"].map(|name| def(&modules, root, name).recursive);
    assert_eq!(recursive, [true, false, false]);
    let itself = ["f", "g"].map(|name| match &body(&modules, root, name).kind {
        TermKind::Function { itself, .. } => itself.is_some(),
        other => panic!("{other:?}"),
    });
    assert_eq!(itself, [true, false]);
}

/// `Inv!2` is a definition of its own, the same one for every use.
#[test]
fn parts() {
    let (root, modules) = resolved(
        "f(x) == /\\ x\n        /\\ IF x THEN {1, <<7, x>>} ELSE 3 \\cup 4\n\
         z == <<f(1)!2, f(2)!2, f(1)!2!2!2!1, f(1)!2!3!1, f(1)!: >>\n",
    );
    let TermKind::Tuple(items) = &body(&modules, root, "z").kind else {
        panic!("no tuple");
    };
    let part = |item: &Term| match &item.kind {
        TermKind::Use { def, args, .. } => {
            assert_eq!(args.len(), 1);
            *def
        }
        other => panic!("{other:?}"),
    };
    let ids: Vec<DefId> = items.iter().map(part).collect();
    assert_eq!(ids[0], ids[1]);
    let term = |at: usize| match &modules.defs[ids[at].at()].body {
        Body::Term(params, term) => {
            assert_eq!(params.len(), 1);
            &term.kind
        }
        other => panic!("{other:?}"),
    };
    assert!(matches!(term(0), TermKind::If(_)));
    assert!(matches!(term(2), TermKind::Number(text) if text == "7"));
    assert!(matches!(term(3), TermKind::Number(text) if text == "3"));
    assert!(matches!(term(4), TermKind::List { and: true, .. }));
    let whole = &modules.defs[ids[4].at()];
    assert_eq!(whole.name, "f!:");
}

/// Qedo has its own standard modules, and says so if there is a file with such a name.
#[test]
fn own_standard_module() {
    let files = split("EXTENDS Naturals\na == 1 + 1\n");
    let find = |name: &str| match name {
        "Naturals" => Some("nonsense".to_string()),
        name => files.get(name).cloned(),
    };
    let (_, modules) = resolve("M", &find).unwrap();
    let notes: Vec<&str> = modules
        .notes
        .iter()
        .map(|note| &*note.diagnostic.message)
        .collect();
    let expected = "`Naturals` is a standard module, so the file `Naturals.tla` is not read";
    assert_eq!(notes, [expected]);
    assert_eq!(modules.files.len(), 1);
}

/// Every name of the standard modules that `tests/modules` does not use has the right arguments.
#[test]
fn standard_modules() {
    for module in standard::STANDARD {
        let mut text = format!("EXTENDS {}\n", module.name);
        for (at, (name, params)) in module.operators.iter().enumerate() {
            if name.starts_with(|c: char| c.is_alphabetic()) {
                let arg = |args: &usize| ["1", "", "LAMBDA x, y : x"][*args];
                let one = |args: &usize| {
                    if *args == 1 {
                        "LAMBDA x : x"
                    } else {
                        arg(args)
                    }
                };
                let args: Vec<&str> = params.iter().map(one).collect();
                let args = if args.is_empty() {
                    String::new()
                } else {
                    format!("({})", args.join(", "))
                };
                text += &format!("a{at} == {name}{args}\n");
            }
        }
        resolved(&text);
    }
}

/// Modules that use each other in a row have a limit, so that no input makes the program run out
/// of stack.
#[test]
fn depth() {
    let chain = |length: usize| {
        let find = move |name: &str| {
            let at: usize = name[1..].parse().unwrap();
            let next = if at < length {
                format!("EXTENDS M{}\n", at + 1)
            } else {
                String::new()
            };
            Some(format!("---- MODULE {name} ----\n{next}a{at} == 1\n====\n"))
        };
        resolve("M1", &find)
    };
    assert!(chain(200).is_ok());
    let problem = chain(201).unwrap_err();
    assert_eq!(
        problem.diagnostic.message,
        "too many modules use each other in a row"
    );
    assert_eq!(problem.file, "M200");
}

/// Text that is cut off or lacks a line is an error or another model, never a panic.
#[test]
fn broken_text() {
    let folder = folder("modules");
    let find = |name: &str| fs::read_to_string(folder.join(format!("{name}.tla"))).ok();
    for root in ["Base", "Shapes", "Instances", "Inner", "Extends"] {
        let text = find(root).unwrap();
        let lines: Vec<&str> = text.split_inclusive('\n').collect();
        for at in 0..lines.len() {
            for with in ["", "zz == 1\n"] {
                let changed = lines[..at].concat() + with + &lines[at + 1..].concat();
                let find = |name: &str| {
                    if name == root {
                        Some(changed.clone())
                    } else {
                        find(name)
                    }
                };
                result(root, &find);
            }
        }
        // Without one word.
        let ends = |at: usize| text[at..].find([' ', '\n', ',', '(']).map(|end| at + end);
        for (at, _) in text.match_indices([' ', '(', '\n']) {
            let end = ends(at + 1).unwrap_or(text.len());
            let changed = format!("{}{}", &text[..=at], &text[end..]);
            let find = |name: &str| {
                if name == root {
                    Some(changed.clone())
                } else {
                    find(name)
                }
            };
            result(root, &find);
        }
    }
}

/// The time grows with the length of the text, not with its square.
#[test]
fn time() {
    let start = Instant::now();
    let many = |line: fn(usize) -> String| -> String { (0..20_000).map(line).collect() };
    let names = many(|i| format!("a{i}, "));
    let after = many(|i| format!("f{i}(x) == x\n"));
    for text in [
        many(|i| format!("a{i} == a{}\n", i.max(1) - 1)).replacen("a0 == a0", "a0 == 1", 1),
        many(|i| format!("RECURSIVE f{i}(_)\nf{i}(x) == f{i}(x)\n")),
        format!(
            "RECURSIVE {}\n{after}",
            many(|i| format!("f{i}(_), ")).trim_end_matches(", ")
        ),
        format!("CONSTANT {names}z\nb == <<{names}z>>\nI == INSTANCE A\n"),
        format!("a == \\A {names}z \\in {{}} : TRUE\n"),
        format!("a == LET {} IN 1\n", many(|i| format!("a{i} == {i} "))),
        many(|i| format!("a{i} == \\A x \\in {{}} : LET y == x IN y\n")),
        "I == INSTANCE A\n".to_string() + &many(|i| format!("a{i} == I!b\n")),
        many(|i| format!("I{i} == INSTANCE A\n")),
        "a == <<".to_string()
            + &names.replace('a', "")
            + "1>>\n"
            + &many(|i| format!("b{i} == a!{}\n", i + 1)),
        many(|i| format!("a{i} == INSTANCE A\n")),
        many(|i| format!("a == {i}\n")),
        many(|_| "ASSUME TRUE\n".to_string()),
    ] {
        let files = split(&format!("{text}\\* A\nb == 1\n"));
        result("M", &find(&files));
    }
    let seconds = start.elapsed().as_secs();
    assert!(seconds < 30, "{seconds} s");
}
