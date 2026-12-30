//! Terms and models of TLA+ as Qedo writes them.
//!
//! The checker of Qedo has to find the same values for the terms in `tests/types` as TLC, whose
//! values are in `states` there.

#[path = "support/golden.rs"]
mod golden;
#[path = "support/models.rs"]
mod models;
#[path = "support/parts.rs"]
mod parts;

use golden::{folder, golden};
use models::{flatten_text, split};
use qedo_checker::Verdict;
use qedo_tla::enabled::Enabled;
use qedo_tla::flat::*;
use qedo_tla::names::*;
use qedo_tla::steps;
use qedo_tla::time::{self, Time};
use qedo_tla::to_qedo::write;
use qedo_tla::types::Part;
use std::collections::BTreeMap;
use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

/// The name and the value of each variable, as TLC writes it.
fn states(text: &str) -> BTreeMap<&str, &str> {
    let mut all = BTreeMap::new();
    for state in text.trim_end().split("\n\n") {
        let (_, value) = state.split_once("\n/\\ ").expect("a variable has a value");
        let (name, value) = value.split_once(" = ").expect("it is `x = value`");
        all.insert(name, value);
    }
    all
}

/// The parts of the start, by the variable that each gives a value.
fn starts(spec: &Spec) -> BTreeMap<String, Part> {
    let mut all = BTreeMap::new();
    let (mut waiting, _) = parts::parts(spec);
    while let Some(Part { file, term }) = waiting.pop() {
        match &*term.kind {
            TermKind::List { items, .. } => waiting.extend(items.iter().map(|term| Part {
                file,
                term: term.clone(),
            })),
            TermKind::Op(_, args) => {
                let TermKind::Symbol(id, _) = &*args[0].kind else {
                    panic!("a start is `x = value`");
                };
                all.insert(spec.symbols[id.at()].name.to_string(), Part { file, term });
            }
            _ => panic!("a start is `x = value`"),
        }
    }
    all
}

/// The model that only gives `name` its value, with the rule that TLC's value is the same. `M` may
/// not have the names of all model values.
fn one(name: &str, value: &str, find: &dyn Fn(&str) -> Option<String>, config: &str) -> String {
    let module = find("M").unwrap();
    let start = "CONSTANTS ";
    let own = module.lines().find_map(|line| line.strip_prefix(start));
    let own: Vec<_> = own.unwrap().split(", ").collect();
    let more: Vec<_> = ["b", "c"]
        .into_iter()
        .filter(|name| !own.contains(name))
        .collect();
    let set: String = more
        .iter()
        .map(|name| format!("{name} = {name}\n"))
        .collect();
    let more = match more.is_empty() {
        true => String::new(),
        false => format!("CONSTANTS {}\n", more.join(", ")),
    };
    let find = |file: &str| match file {
        // The module with the rule stands for `M`, which is `Terms` here.
        "M" => Some(format!(
            "---- MODULE M ----\nEXTENDS Terms\n{more}Same == {name} = ({value})\n====\n"
        )),
        "Terms" => Some(module.replace("MODULE M ", "MODULE Terms ")),
        _ => find(file),
    };
    let mut spec = flatten_text(
        &find,
        &format!("{config}\nCONSTANTS\n{set}\nINVARIANT Same\n"),
    )
    .unwrap();
    let start = starts(&spec).remove(name).expect("it has a start");
    // The model has only this one.
    let symbols = &spec.symbols;
    spec.variables.retain(|id| symbols[id.at()].name == name);
    match only(&mut spec, &[start]) {
        Ok(text) => text,
        Err(problem) => problem.render(),
    }
}

fn holds(text: &str) -> bool {
    let reports = match qedo_checker::check(text) {
        Ok(reports) => reports,
        Err(problems) => panic!("{text}\n{}", problems[0].message),
    };
    let report = &reports[0];
    assert!(report.error.is_none(), "{text}\n{:?}", report.error);
    let rule = report.results.iter().find(|result| result.name == "Same");
    matches!(rule.expect("it is there").verdict, Verdict::Holds)
}

/// Each term with what is written for it.
fn compare(name: &str, at_least: usize) {
    let folder = folder(name);
    let find = |name: &str| fs::read_to_string(folder.join(format!("{name}.tla"))).ok();
    let config = fs::read_to_string(folder.join("M.cfg")).unwrap();
    let values = fs::read_to_string(folder.join("states")).unwrap();
    let module = find("M").unwrap();
    let mut all: Vec<_> = states(&values).into_iter().collect();
    all.sort_by_key(|(name, _)| name[1..].parse::<usize>().unwrap());
    let next = AtomicUsize::new(0);
    let work = || {
        let mut found = Vec::new();
        while let Some((name, value)) = all.get(next.fetch_add(1, Ordering::Relaxed)) {
            let text = one(name, value, &find, &config);
            let is_model = text.starts_with("model");
            // TLC reads `n` in `LAMBDA k : <<n>>` only when it uses this, and then finds another `n`.
            let is_wrong_in_tlc = module.contains(&format!("{name} = Wrap("));
            let is_right = !is_model || holds(&text) != is_wrong_in_tlc;
            assert!(is_right, "{name} is not {value}:\n{text}");
            found.push((*name, text));
        }
        found
    };
    let found: Vec<_> = thread::scope(|scope| {
        let all: Vec<_> = (0..4).map(|_| scope.spawn(work)).collect();
        all.into_iter()
            .flat_map(|one| one.join().unwrap())
            .collect()
    });
    let count = found.iter().filter(|(_, text)| text.starts_with("model"));
    let count = count.count();
    assert!(count >= at_least, "{count}");
    let texts: BTreeMap<_, _> = found.into_iter().collect();
    let mut out = String::new();
    for (name, _) in &all {
        let start = format!("    /\\ {name} = ");
        let line = module.lines().find_map(|line| line.strip_prefix(&start));
        let term = line.expect("each term is one line");
        let text = match texts[name].strip_prefix("model \"M\"\n") {
            Some(text) => text.split_once("\nexpect \"Same\"").unwrap().0.to_string(),
            // The place is not the one in the file.
            None => {
                let lines: Vec<_> = texts[name].lines().collect();
                format!("\n{}\n{}\n", lines[0], lines.last().unwrap())
            }
        };
        out += &format!("{term}{}\n", text.replace("\n\n", "\n"));
    }
    golden(&folder.join("written.out"), &out);
}

#[test]
fn values() {
    compare("types/values", 120);
}

/// The operators of the modules that Qedo brings along.
#[test]
fn library() {
    compare("types/library", 190);
}

#[test]
fn written() {
    compare("types/written", 230);
}

/// Values of different kinds that come together.
#[test]
fn forms() {
    compare("types/forms", 100);
}

/// Names of loops that could catch others.
#[test]
fn loops() {
    compare("types/loops", 200);
}

/// Values that TLC computes once, or not at all.
#[test]
fn shared() {
    compare("types/shared", 84);
}

/// Strings and names that the import would like to give loops and helpers.
#[test]
fn clashes() {
    compare("types/clashes", 21);
}

/// The model without its steps.
fn only(spec: &mut Spec, init: &[Part]) -> Result<String, Problem> {
    spec.check_deadlock = false;
    let starts = steps::starts(spec, init)?;
    write(
        spec,
        "M",
        &starts,
        &[],
        &Time::default(),
        &Enabled::default(),
    )
}

/// The whole model.
fn model(spec: &mut Spec) -> Result<String, Problem> {
    let time = time::read(spec)?;
    let starts = steps::starts(spec, &time.init)?;
    let next = &time.next.as_ref().expect("it has steps").action;
    let steps = steps::plain(spec, next)?;
    write(spec, "M", &starts, &steps, &time, &Enabled::default())
}

/// The blocks of `tests/to_qedo.txt`, each followed by what is written for it.
#[test]
fn models() {
    let blocks = fs::read_to_string(folder("to_qedo.txt")).unwrap();
    let mut out = String::new();
    for block in blocks.split("=====\n") {
        let mut spec = split(block).unwrap_or_else(|message| panic!("{block}\n{message}"));
        let result = match model(&mut spec) {
            Ok(text) => {
                // Most of these are about values.
                let text = text.replace("action Next (unfair):\n    when true\n\n", "");
                let result = qedo_core::parser::parse(&text);
                assert!(!result.has_errors(), "{text}\n{:?}", result.diagnostics);
                let result = qedo_checker::compile::compile(&text, &result.model);
                assert!(result.is_ok(), "{text}\n{:?}", result.err());
                text
            }
            Err(problem) => problem.render() + "\n",
        };
        out += &format!("{block}-----\n{result}=====\n");
    }
    golden(&folder("to_qedo.out"), &out);
}

/// Without a behavior, there are only assumptions to check.
#[test]
fn assumptions() {
    let text = |spec: &Spec| {
        let text = write(spec, "M", &[], &[], &Time::default(), &Enabled::default());
        text.unwrap_or_else(|one| panic!("{}", one.render()))
    };
    let spec = split("EXTENDS Integers\nASSUME 1 + 1 = 2\n\\* cfg\n").unwrap();
    let found = text(&spec);
    assert!(found.contains("\"assumption\": 1 + 1 == 2"), "{found}");
    let spec = split("N == 1\n\\* cfg\n").unwrap();
    let found = text(&spec);
    assert_eq!(found, "model \"M\"\n\ncheck:\n    deadlock off\n");
    let spec = split("Inv == 1 = 2\n\\* cfg\nINVARIANT Inv\n").unwrap();
    let found = text(&spec);
    assert!(found.contains("expect \"Inv\": always 1 == 2"), "{found}");
    assert!(qedo_checker::check(&found).is_ok());
}

/// The model with one variable that starts with `value`, or the message.
fn start_with(defs: &str, value: &str) -> String {
    let text = format!(
        "EXTENDS Integers, Sequences, TLC\n{defs}\nVARIABLE x\nInit == x = ({value})\nNext == x' = x\n\
         \\* cfg\nINIT Init\nNEXT Next\n"
    );
    let mut spec = split(&text).unwrap();
    let (starts, _) = parts::parts(&spec);
    only(&mut spec, &starts).unwrap_or_else(|problem| problem.render())
}

/// How long lines are broken: each kind of expression with longer and longer names. `tests/lines.out`
/// has each length of the names that changes where the lines end.
#[test]
fn lines() {
    let terms = fs::read_to_string(folder("lines.txt")).unwrap();
    let mut out = String::new();
    for term in terms.lines().filter(|line| !line.is_empty()) {
        out += &format!("=== {term}\n");
        let mut last = String::new();
        for length in 1..=45 {
            let long = |name: &str| match name {
                "a" | "b" | "c" | "s" => name.repeat(length),
                "w" => name.repeat(3 * length),
                _ => name.to_string(),
            };
            let mut words = Vec::new();
            for part in term.split_inclusive(|c: char| !c.is_alphanumeric()) {
                let end = part.len() - usize::from(!part.ends_with(char::is_alphanumeric));
                words.push(long(&part[..end]) + &part[end..]);
            }
            let [a, b, c, s, w] = ["a", "b", "c", "s", "w"].map(long);
            let text = format!(
                "EXTENDS Integers, Sequences, FiniteSets, TLC\nCONSTANTS {a}, {b}, {c}, {s}\nVARIABLE x\n\
                 F(p, q, r) == p + q + r\nD(p, q) == [i \\in 1..9 |-> p + q + i]\n\
                 R(p, q) == [f |-> p, g |-> q]\nE(p) == p = 1\n{w} == {a} = 1\n\
                 Init == x = ({})\nNext == x' = x\n\\* cfg\n\
                 CONSTANTS\n{a} = 1\n{b} = 2\n{c} = 3\n{s} = {{1, 2, 3}}\nINIT Init\nNEXT Next\n",
                words.concat()
            );
            let mut spec = split(&text).unwrap_or_else(|message| panic!("{text}\n{message}"));
            let (starts, _) = parts::parts(&spec);
            let text = only(&mut spec, &starts).unwrap_or_else(|one| one.render());
            let result = qedo_core::parser::parse(&text);
            assert!(!result.has_errors(), "{text}\n{:?}", result.diagnostics);
            let start = text.find("var x").unwrap_or_else(|| panic!("{text}"));
            let text = &text[start..text.find("\ncheck:").unwrap()];
            let text = text.split("\ndef ").next().unwrap();
            // The same lines, whatever the length of the names.
            let mut lines = text.to_string();
            for name in [&a, &b, &c, &s, &w] {
                lines = lines.replace(name.as_str(), &name[..1]);
            }
            let lines: Vec<_> = lines.lines().map(|line| line.trim_end()).collect();
            let lines = lines.join("\n");
            if last != lines {
                out += &format!("--- {length}\n{}\n", text.trim_end());
            }
            last = lines;
        }
    }
    golden(&folder("lines.out"), &out);
}

/// The last number of definitions without end inside of each other that works, and the first one that
/// does not.
#[test]
fn levels() {
    let all = |count: usize| {
        let next = |i: usize| format!("S{} == S{i} \\cup {{-{i}}}\n", i + 1);
        let defs = (0..count).map(next).collect::<String>();
        start_with(&format!("S0 == Nat\n{defs}"), &format!("5 \\in S{count}"))
    };
    let text = all(39);
    assert!(text.contains("5 >= 0"), "{text}");
    let text = all(40);
    let message = "this needs too many definitions inside of others";
    assert!(text.contains(message), "{text}");
    // A set that is an argument is written out inside of the definition that gets it.
    let all = |count: usize| {
        let next = |i: usize| format!("F{}(S) == F{i}(S \\cup {{-{i}}})\n", i + 1);
        let defs = (0..count).map(next).collect::<String>();
        start_with(
            &format!("F0(S) == 5 \\in S\n{defs}"),
            &format!("F{count}(Nat)"),
        )
    };
    let text = all(19);
    assert!(text.contains("5 >= 0"), "{text}");
    let text = all(20);
    assert!(text.contains(message), "{text}");
}

/// A text with 1,200 parts is still written with names for its values, and a longer one is not.
#[test]
fn long_texts() {
    let all = |count: usize| {
        let many = (0..count).map(|i| format!(", {i}")).collect::<String>();
        let defs = format!(
            "RECURSIVE R(_)\nR(n) == IF n = 0 THEN 1 ELSE LET h == R(n - 1) IN IF h \\in {{n{many}}} THEN h + 1 ELSE h"
        );
        start_with(&defs, "R(2)")
    };
    let last = (1170..1190)
        .rev()
        .find(|count| all(*count).contains("[R(n - 1)]"));
    assert_eq!(last, Some(1178));
}

/// Everything that could take the square of the time, use up the stack, or never end.
#[test]
fn time() {
    let list = |one: &dyn Fn(usize) -> String, count: usize, with: &str| {
        (0..count).map(one).collect::<Vec<_>>().join(with)
    };
    let defs = |first: &str, next: &dyn Fn(usize) -> String, count: usize| {
        first.to_string() + "\n" + &list(next, count, "\n")
    };
    let none = String::new;
    let long = "needs too many definitions inside of others";
    let deep = "nested too deeply";
    let numbers = |count| list(&|i| i.to_string(), count, ", ");
    let cases = |count| list(&|i| format!("N = {i} -> {i}"), count, " [] ");
    let changes = |count| list(&|i| format!("![{i}] = @ + 1"), count, ", ");
    for (what, defs, value, last) in [
        (
            "a chain of definitions",
            defs("D0 == 1", &|i| format!("D{} == D{i} + D{i}", i + 1), 3000),
            "D3000".to_string(),
            "def D0 = 1\n",
        ),
        (
            "a chain with a set without end",
            defs(
                "D0(S) == 1 \\in S",
                &|i| format!("D{}(S) == D{i}(S)", i + 1),
                1000,
            ),
            "D1000(Nat)".to_string(),
            long,
        ),
        (
            "the longest chain of these",
            defs("D0 == Nat", &|i| format!("D{} == D{i}", i + 1), 39),
            "1 \\in D39".to_string(),
            "x: bool = 1 >= 0\n",
        ),
        (
            "one more",
            defs("D0 == Nat", &|i| format!("D{} == D{i}", i + 1), 40),
            "1 \\in D40".to_string(),
            long,
        ),
        (
            "twice as many texts each time",
            defs(
                "D0(S) == 1 \\in S",
                &|i| format!("D{}(S) == D{i}(S) /\\ D{i}(S)", i + 1),
                13,
            ),
            "D13(Nat)".to_string(),
            long,
        ),
        (
            "a set that is needed twice in the next one",
            defs(
                "D0(S) == 1 \\in S",
                &|i| format!("D{}(S) == D{i}({{y \\in S : y \\in S}})", i + 1),
                30,
            ),
            "D30(Nat)".to_string(),
            long,
        ),
        (
            "a set from far outside with definitions in it",
            defs(
                "D0(S) == 1 \\in S",
                &|i| format!("D{}(S) == D{i}(S)", i + 1),
                25,
            ) + &defs(
                "\nE0(x, S) == x \\in S",
                &|i| format!("E{}(x, S) == E{i}(x, S)", i + 1),
                25,
            ),
            "D25({y \\in Nat : E25(y, Nat)})".to_string(),
            long,
        ),
        (
            "values that would be too long in one place",
            format!(
                "RECURSIVE R(_)\nR(n) == IF n = 0 THEN 1 ELSE LET h == R(n - 1)  b == <<{}>> IN h * b[1]",
                list(&|i| format!("h + {i}"), 500, ", ")
            ),
            "R(2)".to_string(),
            "def R(n: int) = 1 if n == 0 else H(n) * b(n)[0]\n",
        ),
        (
            "values that take too long to look at",
            {
                let next = |i| format!("b{} == b{i} + b{}", i + 2, i + 1);
                let chain = list(&next, 89, "  ");
                let long = |i| {
                    format!(
                        "RECURSIVE R{i}(_)\nR{i}(n) == IF n = 0 THEN {i} ELSE \
                         LET b0 == R{i}(n - 1)  b1 == b0 + 1  {chain} IN b90"
                    )
                };
                let short = "RECURSIVE Q(_)\n\
                             Q(n) == IF n = 0 THEN 1 ELSE LET q == Q(n - 1) IN q * q\n";
                short.to_string() + &list(&long, 8, "\n")
            },
            format!("{} + Q(2)", list(&|i| format!("R{i}(2)"), 8, " + ")),
            "def Q(n: int) = 1 if n == 0 else q(n) * q(n)\n",
        ),
        (
            "operators inside of operators",
            defs(
                "D0(F(_), y) == F(y)",
                &|i| format!("D{}(F(_), y) == D{i}(LAMBDA z : F(z) + 1, y)", i + 1),
                100,
            ),
            "D100(LAMBDA z : z, 1)".to_string(),
            long,
        ),
        (
            "a set",
            none(),
            format!("{{{}}}", numbers(20_000)),
            " 19999\n}\n",
        ),
        (
            "a tuple",
            none(),
            format!("<<{}>>", numbers(20_000)),
            " 19999\n)\n",
        ),
        (
            "names",
            none(),
            format!("{{{}}}", list(&|i| format!("\"s{i}\""), 5000, ", ")),
            " s4999\n}\n",
        ),
        (
            "kinds of records",
            none(),
            format!("<<{}>>", list(&|i| format!("[f{i} |-> 1]"), 500, ", ")),
            "F499 { f499: 1 }\n)\n",
        ),
        (
            "cases",
            "N == 3".to_string(),
            format!("CASE {}", cases(40)),
            "def N = 3\n",
        ),
        (
            "too many cases",
            "N == 3".to_string(),
            format!("CASE {}", cases(400)),
            deep,
        ),
        (
            "too many changes",
            none(),
            format!("[[k \\in 0..500 |-> k] EXCEPT {}]", changes(300)),
            deep,
        ),
    ] {
        let start = Instant::now();
        let text = start_with(&defs, &value);
        assert!(text.contains(last), "{what}: {:.1000}", text);
        eprintln!("{what}: {:?}", start.elapsed());
        assert!(start.elapsed().as_secs() < 20, "{what}");
    }
}
