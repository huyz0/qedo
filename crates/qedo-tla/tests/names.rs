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
    assert_eq!(problem.file, "Bank.tla");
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
    let TermKind::Tuple(items) = &*body(modules, root, "z").kind else {
        panic!("no tuple");
    };
    let path = |item: &Term| match &*item.kind {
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

/// Each item of the tuple `z` with all instances on the way to it.
fn full_paths(modules: &Modules, root: ModuleId) -> Vec<String> {
    let TermKind::Tuple(items) = &*body(modules, root, "z").kind else {
        panic!("no tuple");
    };
    let path = |item: &Term| {
        let TermKind::Use { path, def, .. } = &*item.kind else {
            panic!("{item:?}");
        };
        let mut text = String::new();
        for (id, _) in path {
            let instance = &modules.instances[id.at()];
            let module = &modules.modules[instance.module.at()].name;
            text += &format!("{}:{module} ", instance.name.as_deref().unwrap_or(""));
        }
        let def = &modules.defs[def.at()];
        let module = &modules.modules[def.module.at()].name;
        text + &format!("{module}.{}", def.name)
    };
    items.iter().map(path).collect()
}

/// The instances stand in the order in which their values have to replace the names.
#[test]
fn order_of_instances() {
    let (root, modules) = resolved(
        "INSTANCE A WITH a <- 1\nK == INSTANCE A WITH a <- 2\nz == <<x, J!x, K!x, K!J!x>>\n\
         \\* A\nCONSTANT a\nINSTANCE B WITH b <- a\nJ == INSTANCE B WITH b <- {a}\n\
         \\* B\nCONSTANT b\nINSTANCE C WITH c <- b\n\\* C\nCONSTANT c\nx == c\n",
    );
    let expected = [
        ":A :B :C C.x",
        ":A J:B :C C.x",
        "K:A :B :C C.x",
        "K:A J:B :C C.x",
    ];
    assert_eq!(full_paths(&modules, root), expected);
}

/// `I!F` as an argument first takes what `I(p)` needs, then what `F` needs.
#[test]
fn operators_of_instances() {
    let (root, modules) = resolved(
        "I(p) == INSTANCE A WITH a <- p\nG(F(_, _)) == F(1, 2)\nz == G(I!f)\n\
         \\* A\nCONSTANT a\nf(x) == <<a, x>>\n",
    );
    let TermKind::Use { args, .. } = &*body(&modules, root, "z").kind else {
        panic!("no use");
    };
    let TermKind::Lambda(params, body) = &*args[0].kind else {
        panic!("{args:?}");
    };
    let TermKind::Use { path, args, .. } = &*body.kind else {
        panic!("{body:?}");
    };
    let local = |term: &Term| match *term.kind {
        TermKind::Local(id, _) => id,
        _ => panic!("{term:?}"),
    };
    assert_eq!(params.len(), 2);
    assert_eq!([local(&path[0].1[0]), local(&args[0])], params[..]);
}

/// `\X(a, b)` is the same as `a \X b`.
#[test]
fn products_in_front() {
    let (root, modules) = resolved("a == \\X({1}, {2})\nb == {1} \\X {2}\n");
    for name in ["a", "b"] {
        let kind = &*body(&modules, root, name).kind;
        assert!(matches!(kind, TermKind::Product(sets) if sets.len() == 2));
    }
}

/// With its own arguments, an instance needs no more, and only those of the operator are open.
#[test]
fn given_arguments_of_instances() {
    let (root, modules) = resolved(
        "I(p) == INSTANCE A WITH a <- p\nG(F(_)) == F(1)\nz == G(I(3)!f)\n\
         \\* A\nCONSTANT a\nf(x) == <<a, x>>\n",
    );
    let TermKind::Use { args, .. } = &*body(&modules, root, "z").kind else {
        panic!("no use");
    };
    let TermKind::Lambda(params, body) = &*args[0].kind else {
        panic!("{args:?}");
    };
    let TermKind::Use { path, args, .. } = &*body.kind else {
        panic!("{body:?}");
    };
    assert!(matches!(&*path[0].1[0].kind, TermKind::Number(text) if &**text == "3"));
    assert!(matches!(&*args[0].kind, TermKind::Local(id, _) if [*id] == params[..]));
}

/// A second instance with the same name does not count, and Qedo says so.
#[test]
fn repeated_instances() {
    let (root, modules) = resolved(
        "I == INSTANCE A WITH c <- 1\nI == INSTANCE A WITH c <- 2\n\
         ---- MODULE N ----\nI == INSTANCE A WITH c <- 3\nz == <<I!b>>\n====\n\
         K == INSTANCE N\nz == <<I!b, K!z>>\n\\* A\nCONSTANT c\nb == c\n",
    );
    let first = |module: ModuleId| {
        let TermKind::Tuple(items) = &*body(&modules, module, "z").kind else {
            panic!("no tuple");
        };
        let TermKind::Use { path, .. } = &*items[0].kind else {
            panic!("no use");
        };
        path[0].0
    };
    let inner = modules.modules[root.at()].inner["N"];
    assert_eq!(first(root), first(inner));
    let value = &modules.instances[first(root).at()].with[0].1;
    assert!(matches!(&*value.kind, TermKind::Number(text) if &**text == "1"));
    let lines: Vec<String> = modules.notes.iter().map(|note| note.render()).collect();
    assert_eq!(lines.len(), 2);
    assert!(lines[0].contains("there is an instance `I` already, so this one does not count"));
    assert!(
        lines[0].contains("3:1") && lines[1].contains("5:1"),
        "{lines:?}"
    );
}

/// Where a name could mean two things, the module of the one that counts.
#[test]
fn which_one_counts() {
    // Of two inner modules with one name, the first.
    let inner = |value| format!("---- MODULE N ----\na == {value}\n====\n");
    let (root, modules) = resolved(&format!(
        "EXTENDS A, B\nK == INSTANCE N\nz == <<K!a>>\n\\* A\n{}\\* B\n{}",
        inner(1),
        inner(2)
    ));
    let TermKind::Tuple(items) = &*body(&modules, root, "z").kind else {
        panic!("no tuple");
    };
    let TermKind::Use { def, .. } = &*items[0].kind else {
        panic!("no use");
    };
    let place = modules.defs[def.at()].place.unwrap();
    assert_eq!(modules.files[place.file.at()].name, "A");

    // What an inner module extends hides a name only inside it.
    let (root, modules) = resolved(
        "x == 1\n---- MODULE N ----\nEXTENDS A\ny == x\n====\nz == <<x>>\n\\* A\nx == 2\n",
    );
    assert_eq!(full_paths(&modules, root), ["M.x"]);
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

/// However modules extend each other, each constant stands for the one that counts.
#[test]
fn stand_ins() {
    for text in [
        "EXTENDS B, A\n\\* A\nEXTENDS D, B\n\\* B\nCONSTANT c\n\\* D\nCONSTANT c\n",
        "EXTENDS P, Q\n\\* P\nEXTENDS A, B\n\\* Q\nEXTENDS C, D\n\
         \\* A\nCONSTANT c\n\\* B\nCONSTANT c\n\\* C\nCONSTANT c\n\\* D\nCONSTANT c\n",
    ] {
        let (root, modules) = resolved(text);
        let root = &modules.modules[root.at()];
        assert_eq!(root.symbols.len(), 1);
        assert_eq!(root.same.len(), modules.symbols.len() - 1);
        for (id, counts) in &root.same {
            assert_eq!(*counts, root.symbols[0]);
            assert_ne!(id, counts);
        }
    }
}

#[test]
fn recursion() {
    let (root, modules) = resolved(
        "RECURSIVE r(_)\nr(x) == r(x)\nn(x) == x\n\
         f[x \\in {}] == f[x]\ng[x \\in {}] == x\nh == [f |-> 1].f\n",
    );
    let recursive = ["r", "n", "f"].map(|name| def(&modules, root, name).recursive);
    assert_eq!(recursive, [true, false, false]);
    // Also a function may be declared with `RECURSIVE`. Then it uses its definition.
    let (other, more) = resolved("RECURSIVE f\ng(n) == f[n]\nf[n \\in {f}] == g(n)\n");
    assert!(def(&more, other, "f").recursive);
    let itself = ["f", "g"].map(|name| match &*body(&modules, root, name).kind {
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
    let TermKind::Tuple(items) = &*body(&modules, root, "z").kind else {
        panic!("no tuple");
    };
    let part = |item: &Term| match &*item.kind {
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
            &*term.kind
        }
        other => panic!("{other:?}"),
    };
    assert!(matches!(term(0), TermKind::If(_)));
    assert!(matches!(term(2), TermKind::Number(text) if &**text == "7"));
    assert!(matches!(term(3), TermKind::Number(text) if &**text == "3"));
    assert!(matches!(term(4), TermKind::List { and: true, .. }));
    let whole = &modules.defs[ids[4].at()];
    assert_eq!(whole.name, "f!:");

    // A part belongs to the module of its definition, and is no assumption itself.
    let (root, modules) =
        resolved("I == INSTANCE A\nz == I!N!1\n\\* A\nn == 1\nASSUME N == TRUE /\\ n = 1\n");
    let TermKind::Use { def, .. } = &*body(&modules, root, "z").kind else {
        panic!("no part");
    };
    let part = &modules.defs[def.at()];
    assert_eq!(part.name, "I!N!1");
    assert_eq!(modules.modules[part.module.at()].name, "A");
    let file = part.place.unwrap().file;
    assert_eq!(modules.files[file.at()].name, "A");
    assert_eq!([part.recursive, part.fact], [false, false]);
}

/// Which part a number means: a definition, the part and its text in each line. TLC gives the same
/// values for them, apart from the last lines, which are no values.
#[test]
fn numbers_of_parts() {
    let lines = fs::read_to_string(folder("parts.txt")).unwrap();
    for line in lines.lines() {
        let [definition, part, expected] = line.split(" | ").collect::<Vec<_>>()[..] else {
            panic!("{line}");
        };
        let definition = match definition.starts_with("k[") {
            true => definition.to_string(),
            false => format!("k == {definition}"),
        };
        let text = format!(
            "EXTENDS Integers, TLC\nVARIABLE v\nS == {{1, 2}}\nr == [a |-> 3]\nf(x) == x\n\
             a ++ b == a\nI(p) == INSTANCE A\n{definition}\nz == k!{part}\n\
             \\* A\ng(x) == x\nJ(q) == INSTANCE B\n\\* B\ng(x) == x\n"
        );
        let (root, modules) = resolved(&text);
        let TermKind::Use { def, .. } = &*body(&modules, root, "z").kind else {
            panic!("{line}");
        };
        let Body::Term(_, term) = &modules.defs[def.at()].body else {
            panic!("{line}");
        };
        let file = &modules.files[modules.modules[root.at()].file.unwrap().at()];
        assert_eq!(&file.text[term.span.range()], expected, "{line}");
    }
}

/// A part of a `LET` keeps the definitions around it.
#[test]
fn parts_in_let() {
    let (root, modules) = resolved("a == LET y == 5 IN {y, LET z == y IN z}\nz == a!1!2!1\n");
    let TermKind::Use { def, .. } = &*body(&modules, root, "z").kind else {
        panic!("no part");
    };
    let Body::Term(_, term) = &modules.defs[def.at()].body else {
        panic!("no term");
    };
    let TermKind::Let { defs, body, .. } = &*term.kind else {
        panic!("{term:?}");
    };
    assert_eq!(modules.defs[defs[0].at()].name, "y");
    let TermKind::Let { defs, .. } = &*body.kind else {
        panic!("{term:?}");
    };
    assert_eq!(modules.defs[defs[0].at()].name, "z");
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
    for uses in ["EXTENDS ", "INSTANCE ", "I == INSTANCE "] {
        let chain = |length: usize| {
            let find = move |name: &str| {
                let at: usize = name[1..].parse().unwrap();
                let next = if at < length {
                    format!("{uses}M{}\n", at + 1)
                } else {
                    format!("deep == {}1{}\n", "{".repeat(55), "}".repeat(55))
                };
                Some(format!("---- MODULE {name} ----\n{next}a{at} == 1\n====\n"))
            };
            resolve("M1", &find)
        };
        assert!(chain(100).is_ok());
        let problem = chain(101).unwrap_err();
        assert_eq!(
            problem.diagnostic.message,
            "too many modules use each other in a row"
        );
        assert_eq!(problem.file, "M100.tla");
    }
}

/// Any number of modules may stand side by side.
#[test]
fn many_modules() {
    let find = |name: &str| {
        let uses = |i| format!("I{i} == INSTANCE A{i}\n");
        let uses: String = match name {
            "M" => (0..300).map(uses).collect(),
            _ => String::new(),
        };
        Some(format!("---- MODULE {name} ----\n{uses}====\n"))
    };
    resolve("M", &find).unwrap();
}

/// Modules inside others count too.
#[test]
fn depth_of_inner_modules() {
    let result = |last: usize| {
        let find = move |name: &str| {
            let at: usize = name[1..].parse().unwrap();
            let next = match at < last {
                true => format!("I == INSTANCE M{}\n", at + 1),
                false => String::new(),
            };
            let inner = |i| format!("---- MODULE I{i} ----\n");
            let begin: String = (0..9).map(inner).collect();
            let end = "====\n".repeat(9);
            Some(format!("---- MODULE {name} ----\n{begin}{next}{end}====\n"))
        };
        resolve("M1", &find)
    };
    assert!(result(10).is_ok());
    let problem = result(11).unwrap_err();
    assert_eq!(
        problem.diagnostic.message,
        "too many modules use each other in a row"
    );
}

/// A file with the name of a module inside another one does not matter where that one is visible.
#[test]
fn files_named_like_inner_modules() {
    let inner = "---- MODULE I ----\na == 1\n====\n";
    let uses = "K == INSTANCE I\nc == LET L == INSTANCE I IN K!a + L!a\n";
    for file in ["z == ", "INSTANCE M\n"] {
        let naturals = "EXTENDS Naturals\n";
        resolved(&format!("{naturals}{inner}{uses}\\* I\n{file}"));
        resolved(&format!(
            "{naturals}{inner}---- MODULE B ----\n{uses}====\n\\* I\n{file}"
        ));
        resolved(&format!(
            "EXTENDS A, Naturals\n{uses}\\* A\n{inner}\\* I\n{file}"
        ));
    }
}

/// Modules are loaded before the expressions that use them are read, so their depths do not add up.
#[test]
fn deep_expressions_in_a_row() {
    let find = |name: &str| {
        let at: usize = name[1..].parse().unwrap();
        let next = match at < 100 {
            true => format!("LET I == INSTANCE M{} IN 1", at + 1),
            false => "1".to_string(),
        };
        let more = " \\cup 1".repeat(300);
        Some(format!(
            "---- MODULE {name} ----\nb == {{{next}}}{more}\n====\n"
        ))
    };
    resolve("M1", &find).unwrap();
}

/// Long rows of operators take no stack for each one.
#[test]
fn long_rows() {
    let names = "EXTENDS Integers\nCONSTANTS a, b\n";
    for text in [
        "~".repeat(900) + "a",
        "a".to_string() + &"'".repeat(900),
        "a".to_string() + &".b".repeat(900),
        "a".to_string() + &"[b]".repeat(900),
        "a".to_string() + &" + b".repeat(900),
        "a".to_string() + &" /\\ ~ b".repeat(450),
        "a".to_string() + &" + ~ b".repeat(450),
    ] {
        // A part is a copy.
        resolved(&format!("{names}z == {text}\ny == z!:\nx == z!1\n"));
    }
}

/// A module that only a proof uses may be missing.
#[test]
fn modules_in_proofs() {
    resolved("THEOREM TRUE\n<1> INSTANCE Missing\n<1> QED OBVIOUS\n");
}

/// A short text cannot fill the memory.
#[test]
fn many_names() {
    let many =
        |count: usize, line: fn(usize) -> String| -> String { (0..count).map(line).collect() };
    let message = |text: String| {
        let files = split(&text);
        let result = resolve("M", &find(&files));
        result.map_or_else(|problem| problem.diagnostic.message, |_| String::new())
    };
    let names = many(2_000, |i| format!("a{i} == 1\n"));
    let inner = many(2_000, |i| format!("---- MODULE I{i} ----\n====\n"));
    assert_eq!(message(names.clone() + &inner), "");
    let extending = many(2_000, |i| {
        format!("---- MODULE I{i} ----\nEXTENDS A\n====\n")
    });
    let expected = "this model is too large: too many names and parameters";
    assert_eq!(message(format!("{extending}\\* A\n{names}")), expected);
    let constants = many(2_000, |i| format!("CONSTANT c{i}\n"));
    let instances = many(2_000, |i| format!("I{i} == INSTANCE A\n"));
    assert_eq!(
        message(format!("{constants}{instances}\\* A\n{constants}")),
        expected
    );
    let nameless = "INSTANCE A\n".repeat(600);
    assert_eq!(message(format!("{nameless}\\* A\n{names}")), expected);
    // Each counts, not only the names.
    let extending = |count| {
        many(count, |i| {
            format!("---- MODULE I{i} ----\nEXTENDS A\n====\n")
        })
    };
    let twice = format!(
        "{}\\* A\nEXTENDS B, C\n\\* B\n{constants}\\* C\n{constants}",
        extending(100)
    );
    assert_eq!(message(twice), expected);
    let assumes = "ASSUME TRUE\n".repeat(2_000);
    assert_eq!(message(extending(200) + "\\* A\n" + &assumes), expected);
    // Every name has the instances on its way, also where something uses it.
    let mut chain = "---- MODULE I0 ----\nq == c\n====\n".to_string();
    chain += &many(700, |i| {
        format!("---- MODULE I{} ----\nINSTANCE I{i}\n====\n", i + 1)
    });
    let chain = format!("CONSTANT c\n{chain}INSTANCE I700\n");
    assert_eq!(message(format!("{chain}z == <<q, q>>\n")), "");
    let uses = "q, ".repeat(100);
    assert_eq!(message(format!("{chain}z == <<{uses}1>>\n")), expected);
    let named = chain.replacen("q == c\n", "J == INSTANCE A\n", 1) + "\\* A\nr == 1\n";
    let with = |uses: &str| named.replace("\\* A", &format!("z == <<{uses}1>>\n\\* A"));
    assert_eq!(message(with("J!r, J!r, ")), "");
    assert_eq!(message(with(&"J!r, ".repeat(100))), expected);
    // The parameters of an instance that the text does not write.
    let params = |of: &str| vec![of; 1_000].join(", ");
    let calls = many(400, |i| format!("b{i} == G(I!q)\n"));
    let all = many(999, |i| format!("p{i}, "));
    let text = format!("G(F({})) == 1\nI({all}p) == INSTANCE A\n", params("_"));
    assert_eq!(message(format!("{text}b == G(I!q)\n\\* A\nq == 1\n")), "");
    assert_eq!(message(format!("{text}{calls}\\* A\nq == 1\n")), expected);
    let parts = many(400, |i| format!("b{i} == G(f!{})\n", i + 1));
    let ones = params("1");
    let text = format!("G(F({})) == 1\nf({all}p) == <<{ones}>>\n", params("_"));
    assert_eq!(message(text + &parts), expected);
    let inner = many(2_000, |i| format!("---- MODULE J{i} ----\n====\n"));
    assert_eq!(message(extending(200) + "\\* A\n" + &inner), expected);
}

/// Many parts of a long definition share its content.
#[test]
fn many_parts() {
    let many = |line: fn(usize) -> String| -> String { (0..10_000).map(line).collect() };
    let ones = "1, ".repeat(10_000);
    let lets = many(|i| format!("d{i} == 1 "));
    let uses = many(|i| format!("b{i} == a!1!{}\n", i + 1));
    resolved(&format!("a == LET {lets}IN <<{ones}1>>\n{uses}"));
    let lets = many(|i| format!("I{i} == INSTANCE A "));
    resolved(&format!("a == LET {lets}IN <<{ones}1>>\n{uses}\\* A\n"));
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
    let many = |line: fn(usize) -> String| -> String { (0..10_000).map(line).collect() };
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
        format!(
            "EXTENDS A{}\n\\* C\n\\* A\nEXTENDS B\nCONSTANT {names}z\n{}\\* B\n",
            ", C".repeat(10_000),
            "ASSUME TRUE\n".repeat(10_000)
        ),
        format!(
            "INSTANCE C WITH {}z <- 1\n\\* C\nCONSTANT {names}z\n",
            many(|i| format!("a{i} <- 1, "))
        ),
    ] {
        let files = split(&match text.contains("\\* A\n") {
            true => text,
            false => format!("{text}\\* A\nb == 1\n"),
        });
        result("M", &find(&files));
    }
    let seconds = start.elapsed().as_secs();
    assert!(seconds < 30, "{seconds} s");
}
