//! Which values the variables of a model may have.
//!
//! Each folder in `tests/types` has a module `M` with `M.cfg`, and in `states` the values that
//! TLC finds, which `tests/sany/values.py` checks. All of them have to be in the types.

#[path = "support/dump.rs"]
mod dump;
#[path = "support/golden.rs"]
mod golden;
#[path = "support/parts.rs"]
mod parts;

use golden::{folder, golden};
use qedo_tla::cfg;
use qedo_tla::flat::*;
use qedo_tla::names::*;
use qedo_tla::types::{self, *};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::rc::Rc;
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

/// The types, as one line for each variable, or the message.
fn show(spec: &Spec) -> std::result::Result<(Types, String), String> {
    let (starts, steps) = parts::parts(spec);
    let found = types::find(spec, &starts, &steps).map_err(|problem| problem.render())?;
    let mut text = String::new();
    for id in &spec.variables {
        let name = &spec.symbols[id.at()].name;
        text += &format!("{name} : {}\n", found.kinds.show(found.variables[id]));
    }
    Ok((found, text))
}

fn types_of(text: &str) -> String {
    let spec = split(text).unwrap_or_else(|message| panic!("{message}"));
    show(&spec).unwrap_or_else(|message| panic!("{message}")).1
}

#[test]
fn values_of_tlc() {
    let mut count = 0;
    for folder in fs::read_dir(folder("types")).unwrap() {
        let folder = folder.unwrap().path();
        let find = |name: &str| fs::read_to_string(folder.join(format!("{name}.tla"))).ok();
        let config = fs::read_to_string(folder.join("M.cfg")).unwrap();
        let spec = flatten_text(&find, &config).unwrap();
        let (found, text) = show(&spec).unwrap_or_else(|message| panic!("{message}"));
        let states = dump::values(&fs::read_to_string(folder.join("states")).unwrap());
        for id in &spec.variables {
            let name = &*spec.symbols[id.at()].name;
            for value in &states[name] {
                let kind = found.variables[id];
                let shown = found.kinds.show(kind);
                assert!(
                    dump::is_in(&found.kinds, kind, value),
                    "{name}: {value} is no {shown}"
                );
                count += 1;
            }
        }
        // Next to its definition each type is easier to check.
        let module = find("M").unwrap();
        let mut out = String::new();
        for line in text.lines() {
            let (name, kind) = line.split_once(" : ").unwrap();
            let own = module.lines().filter(|line| {
                let words = |c: char| !c.is_alphanumeric();
                let first = line.trim_start().strip_prefix("/\\ ");
                first.is_some_and(|line| line.split(words).any(|word| word == name))
            });
            for line in own {
                out += line.trim_start().trim_start_matches("/\\ ");
                out.push('\n');
            }
            out += &format!("    {kind}\n");
        }
        golden(&folder.join("types.out"), &out);
    }
    assert!(count > 200, "{count}");
}

/// The blocks of `tests/types.txt`, each followed by its types or message in `tests/types.out`.
#[test]
fn models() {
    let blocks = fs::read_to_string(folder("types.txt")).unwrap();
    let mut out = String::new();
    for block in blocks.split("=====\n") {
        let spec = split(block).unwrap_or_else(|message| panic!("{message}"));
        let result = match show(&spec) {
            Ok((_, text)) => text,
            Err(message) => message + "\n",
        };
        out += &format!("{block}-----\n{result}=====\n");
    }
    golden(&folder("types.out"), &out);
}

/// Numbers that look random, always the same ones.
struct Random(u64);

impl Random {
    fn below(&mut self, end: usize) -> usize {
        let next = self.0.wrapping_mul(6_364_136_223_846_793_005);
        self.0 = next.wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as usize % end
    }

    /// Different ones have many parts in common.
    fn value(&mut self, depth: usize) -> Constant {
        let kinds = if depth == 0 { 3 } else { 7 };
        match self.below(kinds) {
            0 => Constant::Bool(self.below(2) == 0),
            1 => Constant::Int(self.below(3) as i64),
            2 => {
                let text = ["a", "b"][self.below(2)].into();
                Constant::Name(match self.below(2) {
                    0 => Name::String(text),
                    _ => Name::Model(text),
                })
            }
            3 => {
                let members = (0..self.below(3)).map(|_| self.value(depth - 1));
                Constant::Set(Rc::new(members.collect()))
            }
            kind => {
                let mut all = BTreeMap::new();
                for at in 0..self.below(4) {
                    let key = match kind {
                        4 => Constant::Int(at as i64 + 1),
                        5 => Constant::Name(Name::String(["a", "b", "c"][at].into())),
                        _ => self.value(0),
                    };
                    all.insert(key, self.value(depth - 1));
                }
                Constant::Function(Rc::new(all))
            }
        }
    }
}

/// It does not matter in which order types are joined, and nothing is lost.
#[test]
fn joined() {
    let mut random = Random(1);
    let mut kinds = Kinds::default();
    let mut exact = 0;
    for _ in 0..20_000 {
        let values: Vec<_> = (0..4).map(|_| random.value(2)).collect();
        let ids: Vec<_> = values.iter().map(|value| kinds.constant(value)).collect();
        for (value, id) in values.iter().zip(&ids) {
            if let Constant::Function(function) = value {
                let keys = kinds.exact(function.keys().cloned().collect());
                assert_eq!(kinds.operator("DOMAIN", &[*id]), keys, "{value}");
            }
            // It is `None` for a function whose values are not kept for each key.
            let known = kinds.known(*id);
            exact += usize::from(known.is_some());
            assert!(known.is_none_or(|known| known == *value), "{value}");
        }
        let [a, b, c, d] = ids[..] else {
            unreachable!("there are four")
        };
        let (ab, cd) = (kinds.join(a, b), kinds.join(c, d));
        let all = kinds.join(ab, cd);
        let (db, ca) = (kinds.join(d, b), kinds.join(c, a));
        assert_eq!(kinds.join(db, ca), all, "{values:?}");
        assert_eq!(kinds.join(all, b), all);
        for value in &values {
            let shown = kinds.show(all);
            assert!(dump::is_in(&kinds, all, value), "{value} is no {shown}");
        }
        let different: BTreeSet<_> = values.iter().collect();
        assert!(
            kinds.known(all).is_none() || different.len() == 1,
            "{values:?}"
        );
    }
    assert!(exact > 70_000, "{exact} of 80,000 values are known");
}

/// Everything that could take the square of the time, or never end.
#[test]
fn time() {
    let list = |one: &dyn Fn(usize) -> String, count: usize, with: &str| {
        (0..count).map(one).collect::<Vec<_>>().join(with)
    };
    let end = "\n\\* cfg\nINIT Init\nNEXT Next\n";
    let same = "Next == x' = x";
    let chain = format!(
        "EXTENDS Integers\nVARIABLE x\nD0(n) == <<n>>\n{}\nInit == x = D4999(1)\n{same}",
        list(
            &|i| format!("D{}(n) == IF n = 1 THEN D{i}(n) ELSE D{i}(2)", i + 1),
            4999,
            "\n"
        )
    );
    let uses = format!(
        "VARIABLE x\nF(n) == {{n}}\nInit == x = <<{}>>\n{same}",
        list(&|i| format!("F({i})"), 20_000, ", ")
    );
    // Variables that get their values from each other.
    let around = format!(
        "VARIABLES {}\nInit == {}\nNext == x0' = \"a\" /\\ {}",
        list(&|i| format!("x{i}"), 300, ", "),
        list(&|i| format!("x{i} = 0"), 300, " /\\ "),
        list(&|i| format!("x{}' = x{i}", i + 1), 299, " /\\ ")
    );
    let nested = format!(
        "EXTENDS Integers\nVARIABLE x\nF(n) == n + 1\nInit == x = {}1{}\n{same}",
        "F(".repeat(60),
        ")".repeat(60)
    );
    let fields = format!(
        "VARIABLE x\nInit == x = [{}]\nNext == {}",
        list(&|i| format!("a{i} |-> 0"), 2000, ", "),
        list(&|i| format!("x' = [x EXCEPT !.a{i} = \"a\"]"), 300, " \\/ ")
    );
    let steps = format!(
        "VARIABLE x\nSet(v, e) == v' = e\nInit == x = 0\nNext == {}",
        list(
            &|i| format!("\n    \\/ x = {i} /\\ Set(x, {})", i + 1),
            5000,
            ""
        )
    );
    let names = format!(
        "VARIABLE x\nInit == x \\in {{{}}}\n{same}",
        list(&|i| format!("\"a{i}\""), 9000, ", ")
    );
    let ring = "EXTENDS Integers, Sequences\nVARIABLE x\nRECURSIVE F(_, _)\n\
                F(n, s) == IF n = 0 THEN s ELSE F(n - 1, Append(s, n)) \\o F(n - 2, <<{n}>>)\n\
                Init == x = F(9, <<>>)\nNext == x' = F(Len(x), x)"
        .to_string();
    // Each definition is needed for twice as many numbers as the one before.
    let double = format!(
        "EXTENDS Integers\nVARIABLE x\nD0(n) == n\n{}\nInit == x = D25(1)\n{same}",
        list(
            &|i| format!("D{}(n) == D{i}(2 * n) + D{i}(2 * n + 1)", i + 1),
            25,
            "\n"
        )
    );
    let start = Instant::now();
    let message = show(&split(&(double + end)).unwrap()).unwrap_err();
    assert!(message.contains("this model is too large for Qedo"));
    assert!(message.contains("very many ways to use its definitions"));
    eprintln!("too large {:?}", start.elapsed());
    for (text, last) in [
        (chain, "x : <<int>>\n"),
        (uses, "set {19999}>>\n"),
        (around, "x299 : 0 | \"a\"\n"),
        (nested, "x : 61\n"),
        (fields, "a999: 0]\n"),
        (steps, "x : int\n"),
        (names, "\"a999\"\n"),
        (ring, "x : list of (int | set of (int))\n"),
    ] {
        let start = Instant::now();
        let found = types_of(&(text + end));
        assert!(found.ends_with(last), "{found:.300}");
        eprintln!("{last:.20} {:?}", start.elapsed());
        assert!(start.elapsed().as_secs() < 20, "{last}");
    }
}
