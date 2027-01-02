//! `qedo prove --lower` and `--flow`: finding a translator, running it and
//! reporting the proof. The translators themselves are tested by
//! `tools/lower/check.py`.
#![cfg(unix)]
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::Command,
};

const MODEL: &str = r#"@location("acc.go")
@bind("Acc")
model "Acc"
@field("n")
var n: 0..100 = 30
@bind("Take")
action take:
    when n >= 10
    n -= 10
check:
    deadlock off
"#;
const GO: &str = "package acc\n\ntype Acc struct{ n int32 }\n\nfunc (a *Acc) Take() bool { return true }\nfunc (a *Acc) Other() bool { return true }\nfunc Take() {}\n";

/// A method that refuses below 10 and subtracts `by`.
fn flow(by: &str, last: &str) -> String {
    format!(
        r#"{{"qedo_flow": 1, "entry": "Take", "functions": {{"Take": {{
  "name": "Take", "file": "acc.go", "line": 5, "result": "bool",
  "params": [{{"name": "a", "type": "ref"}}],
  "blocks": [
    [{{"op": "lock", "of": "a"}},
     {{"op": "get", "to": "n", "of": "a", "field": "n", "type": "i32"}},
     {{"op": "lt", "to": "low", "args": ["n", {{"int": 10}}]}},
     {{"op": "branch", "if": "low", "then": 1, "else": 2}}],
    [{{"op": "return", "value": false}}],
    [{{"op": "assume", "why": "logging changes nothing"}},
     {{"op": "sub", "to": "m", "type": "i32", "args": ["n", {by}]}},
     {{"op": "put", "of": "a", "field": "n", "type": "i32", "value": "m", "line": 9}},
     {last}]
  ]}}}}}}"#
    )
}
fn right() -> String {
    flow(r#"{"int": 10}"#, r#"{"op": "return", "value": true}"#)
}

/// `PATH` after these directories. The mutation job keeps the solver off
/// `PATH` for the slower proof tests, and names its directory instead.
fn path(first: &[PathBuf]) -> std::ffi::OsString {
    let mut dirs = first.to_vec();
    dirs.extend(std::env::var_os("QEDO_TEST_SOLVER").map(PathBuf::from));
    dirs.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap()));
    std::env::join_paths(dirs).unwrap()
}

struct Dir(PathBuf);
impl Dir {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("qedo-flow-{name}-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let dir = Dir(dir.canonicalize().unwrap());
        dir.write("acc.qed", MODEL);
        dir.write("acc.go", GO);
        dir.write("right.json", &right());
        dir
    }
    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.path(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, text).unwrap();
        path
    }
    fn script(&self, name: &str, text: &str) -> PathBuf {
        let path = self.write(name, &format!("#!/bin/sh\n{text}\n"));
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        path
    }
    /// `qedo prove acc.qed --action take`
    fn prove(&self, args: &[&str]) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
        c.current_dir(&self.0)
            .args(["prove", "acc.qed", "--action", "take"])
            .args(args)
            .env("QEDO_CACHE", self.path("cache"))
            .env("PATH", path(&[]));
        c
    }
    /// `PATH` with this directory's `bin` first.
    fn search(&self) -> std::ffi::OsString {
        path(&[self.path("bin")])
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run(cmd: &mut Command, code: i32) -> String {
    let out = cmd.output().unwrap();
    let text = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    assert_eq!(out.status.code(), Some(code), "{text}");
    text
}

const PROVED: &str = "PROVED Acc take (8 checks)
  calls of this method cannot interleave: every access holds the lock of the receiver
  other code that writes these fields is not checked
  assumes logging changes nothing
";

#[test]
fn a_proof_reports_what_it_covers_and_a_counterexample_its_line() {
    let dir = Dir::new("report");
    let text = run(&mut dir.prove(&["--flow", "right.json"]), 0);
    assert_eq!(
        text,
        format!("Acc take from compiler output, using z3\n{PROVED}")
    );

    let ret = r#"{"op": "return", "value": true}"#;
    dir.write("wrong.json", &flow(r#"{"int": 9}"#, ret));
    let text = run(&mut dir.prove(&["--flow", "wrong.json"]), 1);
    assert!(text.contains("COUNTEREXAMPLE update-2 "), "{text}");
    assert!(text.contains("(actual_n "), "{text}");
    assert!(text.ends_with("\n  at acc.go:9\n"), "{text}");
    assert!(!text.contains("PROVED"), "{text}");

    let open = right().replace(r#"{"op": "lock", "of": "a"},"#, "");
    dir.write("open.json", &open);
    let text = run(&mut dir.prove(&["--flow", "open.json"]), 0);
    assert!(
        text.contains("\n  one call at a time: concurrent calls may interleave\n"),
        "{text}"
    );

    dir.write(
        "odd.json",
        &flow(
            r#"{"int": 10}"#,
            r#"{"op": "unsupported", "why": "uses a channel"}"#,
        ),
    );
    let text = run(&mut dir.prove(&["--flow", "odd.json"]), 2);
    assert!(
        text.ends_with("UNSUPPORTED Acc take: uses a channel\n  at acc.go:5\n"),
        "{text}"
    );

    let unknown = right().replace(r#"["n", {"int": 10}]}, "#, "").replace(
        r#"{"op": "assume", "why": "logging changes nothing"}"#,
        r#"{"op": "unknown", "to": "n", "type": "i32"}"#,
    );
    dir.write("unknown.json", &unknown);
    let text = run(&mut dir.prove(&["--flow", "unknown.json"]), 2);
    assert!(
        text.ends_with(
            "UNKNOWN update-2: depends on a value the proof does not track\n  at acc.go:9\n"
        ),
        "{text}"
    );

    let text = run(&mut dir.prove(&["--flow", "absent.json"]), 2);
    assert!(
        text.contains("UNSUPPORTED Acc take: absent.json: "),
        "{text}"
    );
    dir.write("bad.json", "{}");
    let text = run(&mut dir.prove(&["--flow", "bad.json"]), 2);
    assert!(text.contains("expected \"qedo_flow\": 1"), "{text}");

    let never = MODEL.replace("when n >= 10", "when n > 100");
    dir.write("acc.qed", &never);
    let text = run(&mut dir.prove(&["--flow", "right.json"]), 2);
    assert!(
        text.ends_with("UNSUPPORTED Acc take: the model never allows this action\n"),
        "{text}"
    );
}

#[test]
fn queries_can_be_exported_once() {
    let dir = Dir::new("export");
    let args = ["--flow", "right.json", "--smt-out", "queries"];
    run(&mut dir.prove(&args), 0);
    let mut names: Vec<_> = fs::read_dir(dir.path("queries"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    assert_eq!(
        names,
        [
            "enabled.smt2",
            "guard-1.smt2",
            "guard-2.smt2",
            "initial-domain.smt2",
            "invariant.smt2",
            "refusal-after-write-2.smt2",
            "update-1.smt2",
            "update-2.smt2",
        ]
    );
    let query = fs::read_to_string(dir.path("queries/enabled.smt2")).unwrap();
    assert!(query.ends_with("(check-sat)\n"));
    let text = run(&mut dir.prove(&args), 2);
    assert!(text.starts_with("ERROR exporting to queries: "), "{text}");
}

#[test]
fn inconclusive_solver_answers_prove_nothing() {
    let dir = Dir::new("solver");
    for solver in ["z3", "cvc5"] {
        dir.script(
            &format!("bin/{solver}"),
            r#"while read -r line; do
  [ "$line" = "(check-sat)" ] && echo "$ANSWER" && { [ "$ANSWER" != unknown ] || echo "(:reason-unknown \"slow\")"; }
done
true"#,
        );
    }
    let ask = |answer: &str, solver: &str| {
        let mut c = dir.prove(&["--flow", "right.json", "--solver", solver]);
        c.env("PATH", dir.search()).env("ANSWER", answer);
        run(&mut c, 2)
    };
    let text = ask("unknown", "z3");
    assert!(
        text.contains("UNKNOWN initial-domain (:reason-unknown \"slow\")"),
        "{text}"
    );
    assert!(ask("what", "cvc5").contains("ERROR cvc5: what"));
    // The query that must have a solution has none.
    assert!(ask("unsat", "z3").contains("the model never allows this action"));
    let mut c = dir.prove(&["--flow", "right.json"]);
    let text = run(c.env("PATH", dir.path("nothing")), 2);
    assert!(text.contains("ERROR z3: "), "{text}");
}

#[test]
fn a_translator_can_be_named_or_found_on_the_path() {
    let dir = Dir::new("path");
    let tool = "echo \"$@\" > args\ncat right.json";
    let named = dir.script("my-tool", tool);
    let text = run(dir.prove(&["--lower"]).env("QEDO_LOWER_GO", &named), 0);
    assert!(text.contains(PROVED), "{text}");
    let args = || fs::read_to_string(dir.path("args")).unwrap();
    let expected = format!("{} Acc Take\n", dir.path("acc.go").display());
    assert_eq!(args(), expected);

    // A named translator wins over one on the path.
    dir.script("bin/qedo-lower-go", "echo from the path >&2; exit 3");
    let on_path = || {
        let mut c = dir.prove(&["--lower"]);
        c.env("PATH", dir.search());
        c
    };
    run(on_path().env("QEDO_LOWER_GO", &named), 0);
    let text = run(&mut on_path(), 2);
    let tool = dir.path("bin/qedo-lower-go");
    assert!(
        text.ends_with(&format!(
            "UNSUPPORTED Acc take: {}: from the path\n",
            tool.display()
        )),
        "{text}"
    );

    let text = run(
        dir.prove(&["--lower"]).env("QEDO_LOWER_GO", "absent-tool"),
        2,
    );
    assert!(
        text.contains("UNSUPPORTED Acc take: absent-tool: "),
        "{text}"
    );
    dir.script("binary", "printf '\\377'");
    let text = run(
        dir.prove(&["--lower"])
            .env("QEDO_LOWER_GO", dir.path("binary")),
        2,
    );
    assert!(text.contains("invalid utf-8"), "{text}");
}

#[test]
fn the_built_in_go_translator_is_built_once_from_the_embedded_source() {
    let dir = Dir::new("builtin");
    // Stands for the Go on the `PATH` and that of the code, if it is another one:
    // `go env GOVERSION …` in the folder of the code and `go build … -o <tool> .`
    dir.script(
        "bin/go",
        r#"if [ "$*" = "env GOVERSION GOROOT GOHOSTOS GOHOSTARCH" ] && [ "$PWD" = "$CODE_DIR" ]; then
    printf '%s\n' "${CODE:-go1.30.1}" "$ROOT/${CODE_ROOT:-${CODE:-.}}" linux riscv64
    exit
fi
[ "$1 $2 $3 $5" = "build -mod=readonly -o ." ] && [ -s main.go ] && [ -s go.mod ] && [ -s go.sum ] || exit 9
[ "$GOWORK $GOOS $GOARCH $GO111MODULE $GOTOOLCHAIN" = "off linux riscv64 on auto" ] || exit 9
[ "$0" -ef "$GOROOT/bin/go" ] || exit 9
echo "$0" >> "$LOG"
printf '#!/bin/sh\ncat right.json\n' > "$4"
chmod +x "$4""#,
    );
    let log = dir.path("log");
    let prove = || {
        let mut c = dir.prove(&["--lower"]);
        c.env("PATH", dir.search())
            .env("LOG", &log)
            .env("ROOT", dir.path(""))
            .env("CODE_DIR", &dir.0)
            .envs([("GOOS", "plan9"), ("GOARCH", "arm"), ("GOWORK", "work")])
            .envs([
                ("GO111MODULE", "off"),
                ("GOTOOLCHAIN", "go1.9+auto"),
                ("GOROOT", "old"),
            ]);
        c
    };
    let builds = || fs::read_to_string(&log).unwrap().lines().count();
    let text = run(&mut prove(), 0);
    assert!(
        text.contains("building the Go translator (first use)"),
        "{text}"
    );
    assert!(text.contains(PROVED), "{text}");
    assert!(!run(&mut prove(), 0).contains("building"));
    assert_eq!(builds(), 1);
    // The folder of the code counts, not the way or the link to it.
    use std::os::unix::fs::symlink;
    let [link, other] = ["link", "other"].map(|name| dir.path(name));
    symlink(&dir.0, &link).unwrap();
    fs::create_dir(&other).unwrap();
    for file in ["acc.qed", "acc.go", "right.json"] {
        symlink(dir.path(file), other.join(file)).unwrap();
    }
    for from in [link, other] {
        run(prove().current_dir(&from).env("PWD", &from), 0);
    }
    assert_eq!(builds(), 1);

    let built = |base: &Path| {
        let dirs: Vec<_> = fs::read_dir(base).unwrap().map(|e| e.unwrap()).collect();
        assert_eq!(dirs.len(), 1);
        let name = dirs[0].file_name().into_string().unwrap();
        assert!(name.starts_with("go-") && name.len() == 19, "{name}");
        dirs[0].path()
    };
    // Unpacked files are left alone unless they are wrong.
    let home = built(&dir.path("cache"));
    let real = include_str!("../../../tools/lower/go/main.go");
    assert_eq!(fs::read_to_string(home.join("main.go")).unwrap(), real);
    fs::write(home.join("main.go"), "broken").unwrap();
    fs::set_permissions(home.join("go.mod"), fs::Permissions::from_mode(0o444)).unwrap();
    let before = fs::metadata(home.join("go.sum"))
        .unwrap()
        .modified()
        .unwrap();
    run(&mut prove(), 0);
    assert_eq!(fs::read_to_string(home.join("main.go")).unwrap(), real);
    let after = fs::metadata(home.join("go.sum"))
        .unwrap()
        .modified()
        .unwrap();
    assert_eq!(before, after);

    // Other places for the cache.
    let clear = |c: &mut Command| {
        for key in ["QEDO_CACHE", "XDG_CACHE_HOME", "LOCALAPPDATA", "HOME"] {
            c.env_remove(key);
        }
    };
    for (key, below) in [
        ("XDG_CACHE_HOME", "qedo"),
        ("LOCALAPPDATA", "qedo"),
        ("HOME", ".cache/qedo"),
    ] {
        let mut c = prove();
        clear(&mut c);
        run(c.env(key, dir.path(key)), 0);
        built(&dir.path(key).join(below));
    }
    // One of an old Go cannot read the library of a newer one. The code can ask
    // for another Go than the usual one, which then has to build it.
    let script = fs::read_to_string(dir.path("bin/go")).unwrap();
    // With a GOROOT in the environment, the version can be that of another one.
    for (key, code) in [
        ("CODE", "go1.31rc1"),
        ("CODE", "devel go1.32-a1b2 X:nojsonv2"),
        ("CODE_ROOT", "other"),
    ] {
        let own = format!("{code}/bin/go");
        dir.script(&own, script.split_once('\n').unwrap().1);
        let again = || run(prove().env(key, code), 0);
        assert!(again().contains("building the Go translator"), "{code}");
        assert!(!again().contains("building"), "{code}");
        let log = fs::read_to_string(&log).unwrap();
        assert!(log.lines().last().unwrap().ends_with(&own), "{log}");
    }
    let mut c = prove();
    clear(&mut c);
    assert!(run(&mut c, 2).contains("set QEDO_CACHE to a writable directory"));
    let text = run(prove().env("QEDO_CACHE", dir.path("log")), 2);
    assert!(text.contains("UNSUPPORTED Acc take: "), "{text}");

    dir.script("bin/go", "echo go1.30.1");
    let text = run(&mut prove(), 2);
    assert!(text.contains("go env: unexpected answer"), "{text}");
    dir.script("bin/go", "echo no network >&2; exit 1");
    let text = run(prove().env("QEDO_CACHE", dir.path("empty")), 2);
    assert!(
        text.contains("UNSUPPORTED Acc take: go: no network"),
        "{text}"
    );
}

#[test]
fn the_built_in_jvm_translator_runs_from_its_class_files() {
    let dir = Dir::new("jvm");
    // Stands for the JDK: `javac --release 17 -d <classes> Lower.java` and
    // `java -cp <classes> Lower <source> <type> <method>`.
    dir.script(
        "bin/javac",
        r#"[ "$1 $2 $3 $5" = "--release 17 -d Lower.java" ] && [ -s Lower.java ] || exit 9
echo build >> "$LOG"
mkdir "$4""#,
    );
    dir.script(
        "bin/java",
        r#"[ "$1 $3 $5 $6" = "-cp Lower Acc take" ] && [ -d "$2" ] || exit 9
cat right.json"#,
    );
    let log = dir.path("log");
    for (file, source) in [
        ("Acc.java", "class Acc { boolean take() { return true; } }"),
        (
            "Acc.kt",
            "class Acc {\n    fun take(): Boolean {\n        return true\n    }\n}\n",
        ),
    ] {
        dir.write(file, source);
        let model = MODEL.replace("acc.go", file).replace("Take", "take");
        dir.write("acc.qed", &model);
        let mut c = dir.prove(&["--lower"]);
        let text = run(c.env("PATH", dir.search()).env("LOG", &log), 0);
        assert!(text.contains(PROVED), "{file}: {text}");
    }
    assert_eq!(fs::read_to_string(&log).unwrap(), "build\n");
}

#[test]
fn two_first_uses_can_build_a_translator_at_once() {
    let dir = Dir::new("twice");
    dir.write("Acc.java", "class Acc { boolean take() { return true; } }");
    let model = MODEL.replace("acc.go", "Acc.java").replace("Take", "take");
    dir.write("acc.qed", &model);
    dir.script("bin/java", "cat right.json");
    let ask = || {
        let mut c = dir.prove(&["--lower"]);
        c.env("PATH", dir.search());
        c
    };
    // A compiler that leaves nothing behind.
    dir.script("bin/javac", "true");
    let text = run(&mut ask(), 2);
    assert!(
        text.contains("UNSUPPORTED Acc take: No such file"),
        "{text}"
    );
    // Another process finishes first.
    dir.script("bin/javac", r#"mkdir "$4" lower && touch lower/other"#);
    let text = run(&mut ask(), 0);
    assert!(text.contains(PROVED), "{text}");
}

#[test]
fn the_built_in_typescript_translator_runs_in_node() {
    let dir = Dir::new("ts");
    dir.script(
        "bin/node",
        r#"[ "$3 $4" = "Acc take" ] && [ -s "$1" ] || exit 9
cat right.json"#,
    );
    dir.write("acc.ts", "class Acc { take(): boolean { return true; } }\n");
    let model = MODEL.replace("acc.go", "acc.ts").replace("Take", "take");
    dir.write("acc.qed", &model);
    let text = run(dir.prove(&["--lower"]).env("PATH", dir.search()), 0);
    assert!(text.contains(PROVED), "{text}");
}

const RUST: &str = "pub struct Acc { n: i32 }
pub struct Else { n: i32 }
impl Else { fn take(&self) {} }
impl Acc {
    pub fn take(&mut self) -> bool { true }
}
fn take() {}
";

#[test]
fn a_model_binds_directly_to_a_struct() {
    let dir = Dir::new("struct");
    dir.write("acc.rs", RUST);
    dir.write(
        "acc.qed",
        &MODEL.replace("acc.go", "acc.rs").replace("Take", "take"),
    );
    run(&mut dir.prove(&["--flow", "right.json"]), 0);
    // The translator for Rust is part of the command.
    let text = run(&mut dir.prove(&["--lower"]), 1);
    assert!(text.contains("COUNTEREXAMPLE guard-1"), "{text}");
    assert!(text.ends_with("at acc.rs:5\n"), "{text}");
    let one = MODEL.replace("acc.go", "acc.rs").replace("Take", "take");
    let two = one.replace("model \"Acc\"", "model \"My account\"");
    assert_ne!(one, two);
    dir.write("acc.qed", &two);
    assert_eq!(run(&mut dir.prove(&["--lower"]), 1), text);
    let mut bind = Command::new(env!("CARGO_BIN_EXE_qedo"));
    let text = run(bind.current_dir(&dir.0).args(["bind", "acc.qed"]), 0);
    assert!(text.contains("json!(self.0.n)"), "{text}");
    let fails = |file: &str, source: &str, why: &str| {
        dir.write(file, source);
        dir.write("acc.qed", &MODEL.replace("acc.go", file));
        let text = run(&mut dir.prove(&["--flow", "right.json"]), 2);
        assert!(text.contains(why), "{file}: {text}");
    };
    fails(
        "acc.rs",
        &RUST
            .replace("take", "Take")
            .replace("struct Acc", "struct Acd"),
        "Acc",
    );
    fails("acc.rs", RUST, "Take");
    fails(
        "acc.go",
        &GO.replace("(a *Acc) Take", "(a *Acd) Take"),
        "Take",
    );
    fails("acc.go", &GO.replace("type Acc", "type Acd"), "Acc");
    dir.write("acc.go", &GO.replace("(a *Acc) Take", "(a Acc) Take"));
    run(&mut dir.prove(&["--flow", "right.json"]), 0);
}

#[test]
fn a_nested_field_needs_compiler_output() {
    let dir = Dir::new("nested");
    dir.write(
        "acc.qed",
        &MODEL.replace(r#"@field("n")"#, r#"@field("box.n")"#),
    );
    let nested = right().replace(
        r#"{"op": "get", "to": "n", "of": "a""#,
        r#"{"op": "at", "to": "b", "of": "a", "field": "box"}, {"op": "get", "to": "n", "of": "b""#,
    );
    let nested = nested.replace(r#""put", "of": "a""#, r#""put", "of": "b""#);
    dir.write("nested.json", &nested);
    assert!(run(&mut dir.prove(&["--flow", "nested.json"]), 0).contains("PROVED"));
    run(&mut dir.prove(&["--flow", "right.json"]), 2);
    let text = run(&mut dir.prove(&["--impl", "Acc"]), 2);
    assert_eq!(text, "acc.qed: nested fields need --lower\n");
    for bad in ["box.", "box..n", "box.1", "box n"] {
        let field = format!(r#"@field("{bad}")"#);
        dir.write("acc.qed", &MODEL.replace(r#"@field("n")"#, &field));
        run(&mut dir.prove(&["--flow", "nested.json"]), 2);
    }
}

#[test]
fn a_contract_in_the_source_works_the_same_way() {
    let dir = Dir::new("contract");
    let contract = "package acc

// @qedo.model Acc Taker
// @qedo.state n
// @qedo.var n: 0..100 = 30
// @qedo.reset Set
// @qedo.observe Get
// @qedo.action take Take
// @qedo.enabled n >= 10
// @qedo.ensures n == old(n) - 10
type Taker interface {
	Set(n int32)
	Take() bool
	Get() int32
}
";
    let file = dir.write("taker.go", contract);
    let prove = |args: &[&str]| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
        c.current_dir(&dir.0)
            .arg("prove")
            .arg(&file)
            .args(args)
            .env("PATH", path(&[]));
        c
    };
    let flow = ["--flow", "right.json", "--action", "take"];
    // Without an implementation, the bound interface is named.
    let text = run(&mut prove(&flow), 0);
    assert!(text.contains("PROVED Taker take"), "{text}");
    let text = run(prove(&flow).args(["--impl", "Acc", "--model", "Acc"]), 0);
    assert!(text.contains("PROVED Acc take"), "{text}");
    assert!(run(prove(&flow).args(["--attach", "x.yaml"]), 2).contains("usage:"));
    run(prove(&flow).args(["--model", "Other"]), 2);
}

#[test]
fn options_that_do_not_fit_together_show_the_usage() {
    let dir = Dir::new("usage");
    for args in [
        &["--lower", "--compiler"][..],
        &["--lower", "--studio", "x.json"],
        &["--lower", "--flow", "right.json"],
        &["--flow", "right.json", "--model", "Acc"],
        &["--flow", "right.json", "--solver", "vampire"],
        &["--flow", "right.json", "--timeout-ms", "0"],
        &["--flow", "right.json", "--timeout-ms", "x"],
        &["--flow", "right.json", "acc.go"],
    ] {
        let text = run(&mut dir.prove(args), 2);
        assert!(text.contains("usage:"), "{args:?}: {text}");
    }
    let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
    c.current_dir(&dir.0)
        .args(["prove", "acc.qed", "--flow", "right.json"]);
    assert!(run(&mut c, 2).contains("usage:"));
    run(
        &mut dir.prove(&["--flow", "right.json", "--timeout-ms", "1000"]),
        0,
    );
    dir.write("acc.qed", "model \"Acc\"\nvar n: 0..1 = 0\n");
    run(&mut dir.prove(&["--flow", "right.json"]), 2);
}

#[test]
fn a_matching_method_can_still_break_a_model_rule() {
    let dir = Dir::new("rules");
    for rule in ["conserved n", "never n == 0"] {
        dir.write(
            "acc.qed",
            &MODEL.replace("check:", &format!("expect \"balance\": {rule}\ncheck:")),
        );
        let text = run(&mut dir.prove(&["--flow", "right.json"]), 1);
        assert!(text.contains("COUNTEREXAMPLE invariant "), "{text}");
    }
}

#[test]
fn a_method_may_choose_one_of_several_legal_amounts() {
    let dir = Dir::new("choice");
    dir.write(
        "acc.qed",
        &MODEL.replace("n -= 10", "pick amount from {5, 10}\n    n -= amount"),
    );
    run(&mut dir.prove(&["--flow", "right.json"]), 0);
    dir.write(
        "wrong.json",
        &flow(r#"{"int": 9}"#, r#"{"op": "return", "value": true}"#),
    );
    let text = run(&mut dir.prove(&["--flow", "wrong.json"]), 1);
    assert!(text.contains("COUNTEREXAMPLE update-2"), "{text}");
    assert!(text.contains("actual_n"), "{text}");
    assert!(!text.contains("expected_n"), "{text}");
}

#[test]
fn a_counterexample_names_only_failed_rules_and_shows_the_choice() {
    let dir = Dir::new("named");
    let action = MODEL.replace("n -= 10", "pick amount from {0, 10}\n    n -= amount");
    let model = action.replace(
        "check:",
        r#"expect "nonnegative": always n >= 0
expect "unchanged": conserved n
expect "never decreases": always n >= was n
check:"#,
    );
    dir.write("acc.qed", &model);
    let text = run(&mut dir.prove(&["--flow", "right.json"]), 1);
    for expected in [
        "COUNTEREXAMPLE invariant ",
        "(pick_0 10)",
        "(pre_n ",
        "(post_n ",
        "violated rule \"unchanged\"",
        "violated rule \"never decreases\"",
    ] {
        assert!(text.contains(expected), "{text}");
    }
    assert!(!text.contains("violated rule \"nonnegative\""), "{text}");
}

#[test]
fn initial_and_intermediate_failures_are_distinct() {
    let dir = Dir::new("initial");
    dir.write(
        "acc.qed",
        &MODEL.replace("check:", "expect \"limit\": always n <= 20\ncheck:"),
    );
    let text = run(&mut dir.prove(&["--flow", "right.json"]), 1);
    assert!(text.contains("COUNTEREXAMPLE initial-domain "), "{text}");
    assert!(!text.contains("(pre_n "), "{text}");
    assert!(text.contains("(initial_n 30)"), "{text}");
    assert!(text.contains("violated rule \"limit\""), "{text}");
    dir.write("acc.qed", &MODEL.replace("n -= 10", "n = 101\n    n = 0"));
    let text = run(&mut dir.prove(&["--flow", "right.json"]), 1);
    assert!(
        text.contains("violated range during assignment to n"),
        "{text}"
    );
    assert!(text.contains("(post_n 0)"), "{text}");
    assert!(!text.contains("violated range of n"), "{text}");
}

const INIT: &str = r#"{"qedo_flow":1,"entry":"Init","functions":{"Init":{
"name":"Init","file":"acc.go","line":1,"result":"other","params":[{"name":"a","type":"ref"}],
"blocks":[[{"op":"put","of":"a","field":"n","type":"i32","value":{"int":30}},{"op":"return"}]]}}}"#;

#[test]
fn verify_receiver_initialization() {
    let dir = Dir::new("init");
    assert!(run(&mut dir.prove(&["--init"]), 2).contains("usage:"));
    dir.write("init.json", INIT);
    let tool = dir.script("init-tool", "test \"$3\" = @init || exit 1\ncat init.json");
    assert!(run(
        dir.prove(&["--init", "--lower"]).env("QEDO_LOWER_GO", tool),
        0
    )
    .contains("PROVED Acc @init"));
    let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
    c.current_dir(&dir.0)
        .args([
            "prove",
            "acc.qed",
            "--action",
            "take",
            "--init",
            "--flow",
            "init.json",
        ])
        .env("PATH", path(&[]));
    assert!(run(&mut c, 0).contains("PROVED Acc @init"));
    dir.write("init.json", &INIT.replace("30", "31"));
    let text = run(&mut c, 1);
    assert!(
        text.contains("expected_n") && text.contains("actual_n"),
        "{text}"
    );
}

#[test]
fn all_bound_methods_share_the_same_model() {
    let dir = Dir::new("all");
    dir.write("acc.qed",&MODEL.replace("check:", "@bind(\"Other\")\naction second:\n    when n >= 10\n    n -= 10\nexpect \"bounded\": always n <= 100\ncheck:"));
    let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
    c.current_dir(&dir.0)
        .args(["prove", "acc.qed", "--action", "@all", "--flow", "flows"])
        .env("PATH", path(&[]));
    dir.write("flows/second.json", &right().replace("Take", "Other"));
    assert!(run(&mut c, 2).contains("take.json"));
    dir.write("flows/take.json", &right());
    let text = run(&mut c, 0);
    assert!(
        text.contains("PROVED Acc take") && text.contains("PROVED Acc second"),
        "{text}"
    );
    dir.write("flows/second.json", &right());
    assert!(run(&mut c, 2).contains("expected flow entry"));
    dir.write(
        "flows/second.json",
        &right().replace("Take", "Other").replace("10", "9"),
    );
    let text = run(&mut c, 1);
    assert!(
        text.contains("COUNTEREXAMPLE") && text.contains("PROVED Acc take"),
        "{text}"
    );
}

#[test]
fn group_uses_each_bound_method_and_requires_one_receiver() {
    let dir = Dir::new("groups");
    let command = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
        c.current_dir(&dir.0)
            .args(["prove", "acc.qed", "--action", "@all"])
            .env("PATH", path(&[]));
        c
    };
    let tool = dir.script("lower", "test \"$3\" = Take || exit 1\ncat right.json");
    assert!(run(command().arg("--lower").env("QEDO_LOWER_GO", tool), 0).contains("PROVED Acc take"));
    for extra in [vec!["--init"], vec!["--impl", "Acc"]] {
        assert!(run(command().args(["--flow", "flows"]).args(extra), 2).contains("usage:"));
    }
    dir.write("acc.qed", &MODEL.replace("@bind(\"Take\")", "@ignore"));
    assert!(run(command().arg("--lower"), 2).contains("one receiver"));
}

#[test]
fn object_report_distinguishes_bindings_from_possible_writers() {
    let dir = Dir::new("coverage");
    dir.write(
        "acc.qed",
        &MODEL.replace("check:", "@ignore\naction hidden:\n    n = 1\ncheck:"),
    );
    dir.write(
        "acc.go",
        &GO.replace(
            "Other() bool { return true }",
            "Other() bool { a.n = 0; return true }",
        ),
    );
    let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
    c.current_dir(&dir.0)
        .args(["prove", "acc.qed", "--action", "@all", "--flow", "flows"])
        .env("PATH", path(&[]));
    let text = run(&mut c, 2);
    assert!(
        text.contains("proved 0, counterexamples 0, inconclusive 1"),
        "{text}"
    );
    dir.write("flows/take.json", &right());
    let text = run(&mut c, 0);
    for line in [
        "Object proof for Acc",
        "Acc.Take -> take  proved",
        "proved 1, counterexamples 0, inconclusive 0",
        "unchecked method: Acc.Other",
        "ignored by model: hidden",
        "unchecked: initialization",
    ] {
        assert!(text.contains(line), "{line}: {text}");
    }
    assert!(!text.contains("unchecked method: Acc.Take"));
    assert_eq!(text.matches("assumes logging changes nothing").count(), 1);
    dir.write("flows/take.json", &right().replace("10", "9"));
    let text = run(&mut c, 1);
    for line in [
        "COUNTEREXAMPLE",
        "Acc.Take -> take  counterexample",
        "proved 0, counterexamples 1, inconclusive 0",
        "assumes logging changes nothing",
    ] {
        assert!(text.contains(line), "{line}: {text}");
    }
}

#[test]
fn unbound_methods_have_separate_effects() {
    let dir = Dir::new("unbound");
    let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
    c.current_dir(&dir.0)
        .args(["prove", "acc.qed", "--action", "@all", "--flow", "flows"])
        .env("PATH", path(&[]));
    dir.write("flows/take.json", &right());
    let file = "flows/unbound-Other.json";
    dir.write(file, &right());
    assert!(run(&mut c, 0).contains("expected flow entry for Other"));
    dir.write(file, &right().replace("Take", "Other"));
    assert!(run(&mut c, 0).contains("unbound writer: Acc.Other may write n"));
    dir.write(
        file,
        &INIT
            .replace("Init", "Other")
            .replace(r#"field":"n"#, r#"field":"other"#),
    );
    assert!(run(&mut c, 0).contains("read-only on mapped state: Acc.Other"));
}

#[test]
fn strict_requires_checked_results_rules_init_and_writer_coverage() {
    let dir = Dir::new("strict");
    let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
    c.current_dir(&dir.0)
        .args([
            "prove", "acc.qed", "--action", "@all", "--strict", "--flow", "flows",
        ])
        .env("PATH", path(&[]));
    assert!(run(&mut dir.prove(&["--strict", "--flow", "right.json"]), 2).contains("usage:"));
    let clean = right().replace(r#"{"op": "assume", "why": "logging changes nothing"},"#, "");
    dir.write("flows/take.json", &clean);
    let read = INIT
        .replace("Init", "Other")
        .replace(r#"field":"n"#, r#"field":"unmapped"#);
    dir.write("flows/unbound-Other.json", &read);
    assert!(run(&mut c, 2).contains("@init.json"));
    dir.write("flows/@init.json", INIT);
    let text = run(&mut c, 0);
    assert!(text.contains("PROVED Acc @init") && text.contains("PROVED Acc take"));
    dir.write(
        "flows/unbound-Other.json",
        &right().replace("Take", "Other"),
    );
    assert!(run(&mut c, 2).contains("unbound writer"));
    dir.write("flows/unbound-Other.json", "{}");
    assert!(run(&mut c, 2).contains("unknown effects"));
    dir.write("flows/unbound-Other.json", &read);
    dir.write("flows/take.json", &right());
    assert!(run(&mut c, 2).contains("depends on assumptions"));
    dir.write("flows/take.json", &clean.replace("\"bool\"", "\"other\""));
    assert!(run(&mut c, 2).contains("checked result"));
    dir.write("flows/take.json", &clean);
    dir.write(
        "acc.qed",
        &MODEL.replace("check:", "expect \"future\": eventually n == 0\ncheck:"),
    );
    assert!(run(&mut c, 2).contains("future"));
    dir.write(
        "acc.qed",
        &MODEL.replace("check:", "@ignore\naction hidden:\n    n = 1\ncheck:"),
    );
    assert!(run(&mut c, 2).contains("ignored by model"));
    dir.write("flows/@init.json", &INIT.replace("30", "31"));
    assert!(run(&mut c, 1).contains("COUNTEREXAMPLE"));
}

#[test]
fn strict_and_init_cannot_fall_back_to_source_proofs() {
    let dir = Dir::new("strict-fallback");
    assert!(run(&mut dir.prove(&["--init", "--impl", "Acc"]), 2).contains("usage:"));
    let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
    c.current_dir(&dir.0).args([
        "prove", "acc.qed", "--impl", "Acc", "--action", "@all", "--strict",
    ]);
    assert!(run(&mut c, 2).contains("usage:"));
}

#[test]
fn object_json_is_one_report_even_for_incomplete_checks() {
    let dir = Dir::new("object-json");
    let command = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
        c.current_dir(&dir.0)
            .args(["prove", "acc.qed", "--object", "--flow", "flows"])
            .env("PATH", path(&[]));
        c
    };
    let report = |expected: i32, strict: bool| {
        let mut c = command();
        if strict {
            c.arg("--strict");
        }
        let out = c.arg("--json").output().unwrap();
        assert!(out.stderr.is_empty(), "{out:?}");
        assert_eq!(out.status.code(), Some(expected), "{out:?}");
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    dir.write("flows/take.json", &right());
    let incomplete = report(2, false);
    assert!(run(command().args(["--jobs", "1"]), 2).contains("usage:"));
    assert!(run(command().args(["--json", "--jobs", "0"]), 2).contains("expected --jobs"));
    assert!(run(&mut command(), 2).contains("INCOMPLETE object coverage"));
    assert_eq!(incomplete["status"], "inconclusive");
    assert_eq!(incomplete["unbound"][0]["effect"], "unknown");
    assert!(incomplete["initialization"]["diagnostic"]
        .as_str()
        .unwrap()
        .contains("@init.json"));
    dir.write("flows/@init.json", INIT);
    let other = INIT.replace("Init", "Other");
    dir.write("flows/unbound-Other.json", &other);
    let writer = report(2, false);
    assert_eq!(writer["unbound"][0]["fields"][0], "n");
    assert_eq!(writer["coverage_gap"], true);
    dir.write(
        "flows/unbound-Other.json",
        &other.replace(r#"field":"n"#, r#"field":"other"#),
    );
    let ok = report(0, false);
    assert_eq!(ok["status"], "proved");
    assert_eq!(ok["initialization"]["status"], "proved");
    assert_eq!(ok["methods"][0]["method"], "Take");
    assert_eq!(ok["language"], "go");
    assert_eq!(ok["receiver"], "Acc");
    assert_eq!(
        ok["methods"][0]["assumptions"][0],
        "logging changes nothing"
    );
    assert_eq!(ok["unbound"][0]["effect"], "read-only");
    let strict_gap = report(2, true);
    assert_eq!(strict_gap["methods"][0]["status"], "inconclusive");
    assert_eq!(strict_gap["coverage_gap"], true);
    let clean = right().replace(r#"{"op": "assume", "why": "logging changes nothing"},"#, "");
    dir.write("flows/take.json", &clean);
    assert_eq!(report(0, true)["strict"], true);
    let human = run(&mut command(), 0);
    assert!(human.contains("PROVED Acc @init"));
    assert!(human.contains("Object result: proved"));
    dir.write("flows/take.json", &clean.replace("10", "9"));
    let wrong = report(1, true);
    assert_eq!(wrong["status"], "counterexample");
    assert!(wrong["methods"][0]["counterexample"]["witness"]
        .as_str()
        .unwrap()
        .contains("pre_n"));
    assert!(run(command().args(["--action", "take"]), 2).contains("usage:"));
    assert!(run(&mut dir.prove(&["--flow", "right.json", "--json"]), 2).contains("usage:"));
}

#[test]
fn object_needs_a_compiler_output_source() {
    let dir = Dir::new("object-usage");
    let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
    c.current_dir(&dir.0)
        .args(["prove", "acc.qed", "--impl", "Acc", "--object"]);
    assert!(run(&mut c, 2).contains("usage:"));
}

#[test]
fn concurrent_object_reports_bounded_schedules() {
    let dir = Dir::new("concurrent");
    let command = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
        c.current_dir(&dir.0)
            .args([
                "prove",
                "acc.qed",
                "--object",
                "--concurrent",
                "--flow",
                "flows",
            ])
            .env("PATH", path(&[]));
        c
    };
    let report = |code| {
        serde_json::from_str::<serde_json::Value>(&run(command().arg("--json"), code)).unwrap()
    };
    assert!(run(&mut dir.prove(&["--flow", "right.json", "--concurrent"]), 2).contains("usage:"));
    dir.write("flows/@init.json", INIT);
    dir.write(
        "flows/unbound-Other.json",
        &INIT
            .replace("Init", "Other")
            .replace(r#"field":"n"#, r#"field":"other"#),
    );
    dir.write("flows/take.json", &right());
    assert!(report(2)["pairs"][0]["diagnostic"]
        .as_str()
        .unwrap()
        .contains("depends on assumption"));
    let model = MODEL.replace("    when n >= 10\n    n -= 10", "    n = 100 - n");
    dir.write("acc.qed", &model);
    let flip = r#"{"qedo_flow":1,"entry":"Take","functions":{"Take":{
"name":"Take","file":"acc.go","line":5,"result":"bool","params":[{"name":"a","type":"ref"}],
"blocks":[[{"op":"get","of":"a","field":"n","type":"i32","to":"x","line":6},
{"op":"sub","args":[{"int":100},"x"],"to":"y","type":"i32"},
{"op":"put","of":"a","field":"n","type":"i32","value":"y","line":7},
{"op":"return","value":true}]]}}}"#;
    dir.write("flows/take.json", flip);
    let triples = |code| {
        serde_json::from_str::<serde_json::Value>(&run(
            command().args(["--triples", "--json"]),
            code,
        ))
        .unwrap()
    };
    let weak: serde_json::Value =
        serde_json::from_str(&run(command().args(["--store-buffer", "--json"]), 1)).unwrap();
    assert!(weak["scope"].as_str().unwrap().contains("FIFO"));
    assert!(weak["pairs"][0]["counterexample"]["schedule"]
        .as_str()
        .unwrap()
        .contains("flush("));
    assert!(run(command().args(["--store-buffer", "--triples"]), 2).contains("usage:"));
    assert!(run(
        &mut dir.prove(&["--flow", "right.json", "--store-buffer"]),
        2
    )
    .contains("usage:"));
    let lost = triples(1);
    assert_eq!(lost["triples"][0]["analysis"]["schedules"], 1680);
    assert_eq!(lost["triples"][0]["status"], "counterexample");
    assert!(lost["scope"].as_str().unwrap().contains("three"));
    let bad = report(1);
    assert_eq!(bad["coverage_gap"], false);
    let pair = &bad["pairs"][0];
    assert_eq!(pair["analysis"]["schedules"], 20);
    assert_eq!(pair["analysis"]["atomicity"], "unverified");
    assert_eq!(pair["analysis"]["interference"][0][0], "n");
    assert!(pair["counterexample"]["schedule"]
        .as_str()
        .unwrap()
        .contains("1@acc.go:6"));
    assert!(run(&mut command(), 1).contains("  schedule "));
    let locked = flip
        .replace("[[{", r#"[[{"op":"lock","of":"a"},{"#)
        .replace(
            r#"{"op":"return"#,
            r#"{"op":"unlock","of":"a"},{"op":"return"#,
        );
    dir.write("flows/take.json", &locked);
    dir.write(
        "acc.qed",
        &model.replace(
            "check:",
            "@bind(\"Other\")\naction second:\n    n = 100 - n\ncheck:",
        ),
    );
    dir.write("flows/second.json", &locked.replace("Take", "Other"));
    let progress = |n: &str, code| {
        serde_json::from_str::<serde_json::Value>(&run(
            command().args(["--progress-steps", n, "--json"]),
            code,
        ))
        .unwrap()
    };
    let slow = progress("9", 1);
    assert_eq!(slow["progress_steps"], 9);
    assert_eq!(
        slow["pairs"][1]["counterexample"]["query"],
        "progress-bound"
    );
    assert!(slow["pairs"][1]["counterexample"]["schedule"].is_string());
    assert_eq!(progress("10", 0)["status"], "proved");
    for opt in ["--store-buffer", "--triples"] {
        assert!(run(command().args([opt, "--progress-steps", "10"]), 2).contains("usage:"));
    }
    assert!(run(command().args(["--progress-steps", "0"]), 2).contains("usage:"));
    assert!(run(
        &mut dir.prove(&["--progress-steps", "10", "--flow", "right.json"]),
        2
    )
    .contains("usage:"));
    dir.write("flows/second.json", "{}");
    let blocked = report(2);
    assert_eq!(blocked["pairs"][2]["status"], "proved");
    for i in [0, 1] {
        assert!(blocked["pairs"][i]["diagnostic"]
            .as_str()
            .unwrap()
            .contains("prerequisite"));
    }
    dir.write("flows/second.json", &locked.replace("Take", "Other"));
    let histories = triples(0);
    assert_eq!(histories["triples"].as_array().unwrap().len(), 4);
    assert_eq!(histories["triples"][2]["status"], "proved");
    assert!(run(&mut dir.prove(&["--flow", "right.json", "--triples"]), 2).contains("usage:"));
    let ok = report(0);
    assert_eq!(ok["pairs"].as_array().unwrap().len(), 3);
    let cross = &ok["pairs"][1];
    assert_eq!(cross["status"], "proved");
    assert_ne!(cross["analysis"]["calls"][0], cross["analysis"]["calls"][1]);
    assert!(cross["analysis"]["atomicity"]["candidates"].is_array());
    assert!(run(command().arg("--strict"), 0).contains("two overlapping bound calls"));
}

#[test]
fn independent_methods_share_the_solver_budget() {
    let dir = Dir::new("parallel-methods");
    dir.write(
        "acc.qed",
        &MODEL.replace(
            "check:",
            "@bind(\"Other\")\naction second:\n    n = 1\ncheck:",
        ),
    );
    dir.write("flows/take.json", &right());
    dir.write("flows/second.json", &right().replace("Take", "Other"));
    // Neither solver can reply until both methods have started.
    dir.script(
        "bin/cvc5",
        r#"
while read -r line; do
  if test "$line" = "(check-sat)"; then break; fi
done
touch "$READY/solver-$$"
for i in $(seq 1 200); do
  set -- "$READY"/solver-*
  if test "$#" -ge 2; then break; fi
  sleep 0.05
done
test "$#" -ge 2 || exit 3
echo unknown
cat >/dev/null
"#,
    );
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_qedo"));
    cmd.current_dir(&dir.0)
        .env("READY", &dir.0)
        .env("PATH", path(&[dir.path("bin")]))
        .args([
            "prove", "acc.qed", "--object", "--json", "--flow", "flows", "--solver", "cvc5",
            "--jobs", "2",
        ]);
    let data: serde_json::Value = serde_json::from_str(&run(&mut cmd, 2)).unwrap();
    for (i, name) in ["second", "take"].iter().enumerate() {
        assert_eq!(data["methods"][i]["action"], *name);
        assert!(
            data["methods"][i]["diagnostic"]
                .as_str()
                .unwrap()
                .contains("UNKNOWN"),
            "{data}"
        );
    }
}

#[test]
fn automatic_verification_preserves_scope_and_evidence() {
    let dir = Dir::new("automatic");
    let tool = dir.script("translate", r#"cat "$3.json""#);
    let command = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_qedo"));
        c.current_dir(&dir.0)
            .env("QEDO_LOWER_GO", &tool)
            .env("PATH", path(&[]))
            .args(["verify", "acc.qed"]);
        c
    };
    let report = |jobs: &str, code| {
        serde_json::from_str::<serde_json::Value>(&run(
            command().args(["--jobs", jobs, "--json"]),
            code,
        ))
        .unwrap()
    };
    assert!(run(command().args(["--jobs", "0"]), 2).contains("usage:"));
    dir.write(
        "acc.qed",
        &MODEL
            .lines()
            .filter(|s| !s.starts_with('@'))
            .collect::<Vec<_>>()
            .join("\n"),
    );
    assert!(report("1", 0)["implementation"].is_null());
    assert!(run(&mut command(), 0).contains("no bindings"));
    dir.write(
        "acc.qed",
        &MODEL.replace("    when n >= 10\n    n -= 10", "    n = 30"),
    );
    dir.write("@init.json", INIT);
    dir.write(
        "Other.json",
        &INIT
            .replace("Init", "Other")
            .replace(r#"field":"n"#, r#"field":"other"#),
    );
    let take = INIT
        .replace("Init", "Take")
        .replace("other", "bool")
        .replace(r#""op":"return""#, r#""op":"return","value":true"#);
    dir.write("Take.json", &take);
    let ok = report("2", 0);
    assert_eq!(ok, report("1", 0));
    assert_eq!(ok["status"], "proved");
    assert_eq!(
        ok["implementation"]["evidence"]["pairs"][0]["status"],
        "proved"
    );
    assert_eq!(ok["implementation"]["evidence"]["progress_steps"], 64);
    dir.write("Take.json", &take.replace("30", "31"));
    assert_eq!(report("2", 1)["status"], "counterexample");
    assert_eq!(report("1", 1), report("4", 1));
    dir.write("acc.qed", &MODEL.replace("acc.go", "absent.go"));
    assert_eq!(report("1", 2)["status"], "incomplete");
    dir.write(
        "acc.qed",
        "# @qedo.attach\n# @qedo.end\nvar n: 0..1 = 0\naction flip:\n    n = 1 - n\n",
    );
    assert_eq!(report("1", 2)["implementation"]["status"], "incomplete");
    let mut missing = Command::new(env!("CARGO_BIN_EXE_qedo"));
    missing.current_dir(&dir.0);
    assert!(run(missing.args(["verify", "missing.qed"]), 2).contains("missing.qed"));
    let mut other = Command::new(env!("CARGO_BIN_EXE_qedo"));
    assert!(run(other.args(["verify", "x.log"]), 2).contains("usage:"));
}

/// Compare identical pre-lowered inputs, including solver startup, model
/// exploration, scheduling and JSON output. Timing is observational.
#[test]
fn verification_benchmark() {
    use std::time::Instant;
    let dir = Dir::new("verification-bench");
    let translator = dir.script("translate", r#"cat "$3.json""#);
    let model = MODEL
        .replace("    when n >= 10\n    n -= 10", "    n = 30")
        .replace(
            "check:",
            "@bind(\"Other\")\naction second:\n    n = 30\ncheck:",
        );
    dir.write("acc.qed", &model);
    dir.write("@init.json", INIT);
    for name in ["Take", "Other"] {
        dir.write(
            &format!("{name}.json"),
            &INIT
                .replace("Init", name)
                .replace("other", "bool")
                .replace(r#""op":"return""#, r#""op":"return","value":true"#),
        );
    }
    let measure = |jobs: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_qedo"));
        cmd.current_dir(&dir.0)
            .env("QEDO_LOWER_GO", &translator)
            .env("PATH", path(&[]))
            .args(["verify", "acc.qed", "--jobs", jobs, "--json"]);
        let start = Instant::now();
        let output = run(&mut cmd, 0);
        let elapsed = start.elapsed();
        let report: serde_json::Value = serde_json::from_str(&output).unwrap();
        let evidence = &report["implementation"]["evidence"];
        assert_eq!(evidence["methods"].as_array().unwrap().len(), 2);
        assert_eq!(evidence["pairs"].as_array().unwrap().len(), 3);
        assert_eq!(report["status"], "proved");
        (report, elapsed)
    };
    let repeats = std::env::var("QEDO_VERIFY_REPEATS")
        .map_or(1, |s| s.parse::<std::num::NonZeroUsize>().unwrap().get());
    let mut times = [Vec::new(), Vec::new()];
    for i in 0..repeats {
        let order = if i % 2 == 0 { [0, 1] } else { [1, 0] };
        let mut baseline = None;
        for j in order {
            let (report, duration) = measure(["1", "4"][j]);
            if let Some(previous) = baseline.replace(report.clone()) {
                assert_eq!(previous, report);
            }
            times[j].push(duration);
        }
    }
    for (jobs, mut samples) in [1, 4].into_iter().zip(times) {
        samples.sort();
        println!(
            "jobs={jobs} runs={repeats} median={:?}",
            samples[repeats / 2]
        );
    }
}
