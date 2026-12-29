use qedo_checker::conform::{
    native::{bindings_in, discover_bindings},
    sources::{Listing, Sources},
};
use std::{
    cell::Cell,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

/// A listing that counts how often a text is read.
struct Counted(Listing, Cell<usize>);
impl Sources for Counted {
    fn canonical(&self, path: &Path) -> Result<PathBuf, String> {
        self.0.canonical(path)
    }
    fn exists(&self, path: &Path) -> Result<bool, String> {
        self.0.exists(path)
    }
    fn is_dir(&self, path: &Path) -> bool {
        self.0.is_dir(path)
    }
    fn is_file(&self, path: &Path) -> bool {
        self.0.is_file(path)
    }
    fn is_link(&self, path: &Path) -> bool {
        self.0.is_link(path)
    }
    fn list(&self, dir: &Path) -> Result<Vec<PathBuf>, String> {
        self.0.list(dir)
    }
    fn read(&self, path: &Path) -> Result<String, String> {
        self.1.set(self.1.get() + 1);
        self.0.read(path)
    }
}

#[test]
fn many_actions_read_a_file_once() {
    // Good or broken, for a type with its package or without.
    for (text, host, reads, found) in [
        (
            "class Bank { void a() {} void b() {} void c() {} }",
            "Bank",
            1,
            3,
        ),
        ("class Bank {{{", "Bank", 1, 0),
        (
            "package p; class Bank { void a() {} void b() {} void c() {} }",
            "p.Bank",
            2,
            3,
        ),
        ("package p; class Bank {{{", "p.Bank", 2, 0),
    ] {
        let mut files = Listing::new(["Bank.java".to_owned()], []);
        files.provide("Bank.java", Ok(text.to_owned()));
        let at = Counted(files, Cell::new(0));
        let model = format!("@location(\".\")\n@bind(\"{host}\")\nmodel \"M\"\nvar n: 0..1 = 0\naction a:\n    n = 1\naction b:\n    n = 0\naction c:\n    n = 1\n");
        let model = qedo_core::parse(&model).model;
        let mut plan =
            bindings_in(&at, Path::new("m.qed"), &model, None, Some(Path::new(""))).unwrap();
        at.1.set(0);
        let results = plan.resolve_each(&at);
        assert_eq!(results.len(), 3);
        assert_eq!(
            results.iter().filter(|(_, r)| r.is_ok()).count(),
            found,
            "{text}"
        );
        assert_eq!(at.1.get(), reads, "{host}: {text}");
    }
}

#[test]
fn files_about_other_types_need_not_parse() {
    let dir = std::env::temp_dir().join(format!("qedo-unrelated-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("Bank.java"),
        "class Bank { void pay() {} void save() {} }",
    )
    .unwrap();
    fs::write(dir.join("Broken.java"), "class Broken {{{ ").unwrap();
    let source = "@location(\".\")\nmodel \"Bank\"\nvar n: 0..1 = 0\naction pay:\n    n = 1\naction save:\n    n = 0\n";
    let find = |source: &str| {
        discover_bindings(&dir.join("bank.qed"), &qedo_core::parse(source).model, None)
            .map(|plan| plan.report()["actions"].as_object().unwrap().len())
    };
    assert_eq!(find(source), Ok(2));
    // The same file under two types, and with a package that it does not have.
    let two = format!("{source}@bind(\"Broken\")\nactor Other:\n    action load:\n        n = 0\n");
    assert!(find(&two).unwrap_err().contains("cannot parse"));
    let packaged = source.replace("model", "@bind(\"a.Bank\")\nmodel");
    fs::remove_file(dir.join("Broken.java")).unwrap();
    assert_eq!(find(&packaged).unwrap_err(), "missing host a.Bank for pay");
    fs::remove_dir_all(dir).unwrap();
}
#[test]
fn conventions() {
    let dir = std::env::temp_dir().join(format!("qedo-discovery-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let file = dir.join("bank.qed");
    let java="package a; interface Bank { void reset(); int[] observe(); boolean debit(); void pay(); void pay(int n); }";
    fs::write(dir.join("A.java"), java).unwrap();
    fs::write(
        dir.join("B.java"),
        "package b; class Bank { boolean debit(){return true;} }",
    )
    .unwrap();
    fs::write(dir.join("C.java"), "package a; class Helper {}").unwrap();
    fs::write(dir.join("D.go"),"package d\ntype Bank interface { Debit() bool; Reset(); Observe() []int; custom() bool }\n").unwrap();
    let resolve = |s: &str| {
        let p = qedo_core::parse(s);
        assert!(!p.has_errors(), "{:?}", p.diagnostics);
        discover_bindings(&file, &p.model, None)
    };
    let model = |loc: &str| {
        format!("@location(\"{loc}\")\nmodel \"Bank\"\nvar amount: 0..5 = 0\nactor Teller:\n    action debit:\n        when true\n")
    };
    let simple = model("A.java");
    let plan = resolve(&simple).unwrap().report();
    assert_eq!(plan["fields"]["amount"], "amount");
    let t = &plan["actions"]["Teller.debit"];
    assert_eq!(t["definition"], java.find("debit").unwrap());
    assert_eq!(t["method"], "debit");
    assert_eq!(t["reset"], "reset");
    assert_eq!(t["observe"], "observe");
    let qualified = model(".").replace("model ", "@bind(\"a.Bank\")\nmodel ");
    assert_eq!(
        resolve(&qualified).unwrap().report()["actions"]["Teller.debit"]["files"],
        t["files"]
    );
    let go = resolve(&model("D.go")).unwrap().report();
    let g = &go["actions"]["Teller.debit"];
    assert_eq!(g["method"], "Debit");
    assert_eq!(g["reset"], "Reset");
    assert_eq!(g["observe"], "Observe");
    assert_eq!(
        resolve(&model("D.go").replace("    action", "    @bind(\"custom\")\n    action"))
            .unwrap()
            .report()["actions"]["Teller.debit"]["method"],
        "custom"
    );
    assert!(resolve(&model("B.java")).unwrap().actions["Teller.debit"]
        .observe
        .is_none());
    for (s, error) in [
        (model("."), "ambiguous host"),
        (model("C.java"), "missing host"),
        (simple.replace("debit", "pay"), "ambiguous method"),
        (simple.replace("debit", "absent"), "missing method"),
        (
            model("B.java").replace("model ", "@observe(\"absent\")\nmodel "),
            "missing method",
        ),
        (
            format!("{simple}\naction debit:\n    when true\n"),
            "ambiguous action",
        ),
    ] {
        assert!(resolve(&s).unwrap_err().contains(error), "{s}");
    }
    fs::write(&file, &simple).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_qedo"))
        .arg("bindings")
        .arg(&file)
        .arg("--resolve")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&output.stdout).unwrap(),
        plan
    );
    fs::remove_dir_all(dir).unwrap();
}

/// A folder with files, which is gone after the test.
struct Folder(PathBuf);

impl Folder {
    fn new(name: &str, files: &[(&str, &str)]) -> Self {
        let dir = std::env::temp_dir().join(format!("qedo-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        for (name, text) in files {
            fs::create_dir_all(dir.join(name).parent().unwrap()).unwrap();
            fs::write(dir.join(name), text).unwrap();
        }
        Self(dir)
    }

    /// The file and the text of the method of the only action.
    fn method(&self, model: &str) -> Result<(String, String), String> {
        let model = qedo_core::parse(model).model;
        let plan = discover_bindings(&self.0.join("m.qed"), &model, None)?;
        let target = plan.actions.values().next().unwrap();
        let file = target.method_file();
        let text = fs::read_to_string(file).unwrap()[target.definition.unwrap()..target.end].into();
        let base = self.0.canonicalize().unwrap();
        Ok((file.strip_prefix(base).unwrap().display().to_string(), text))
    }

    fn qedo(&self, args: &[&str]) -> (String, String) {
        let mut command = Command::new(env!("CARGO_BIN_EXE_qedo"));
        let out = command.args(args).current_dir(&self.0).output().unwrap();
        let text = |bytes| String::from_utf8(bytes).unwrap();
        (text(out.stdout), text(out.stderr))
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn jar(place: &str) -> String {
    format!("@location(\"{place}\")\nmodel \"Jar\"\nvar n: 0..1 = 0\naction take:\n    when n == 0\n    n = 1\n")
}

#[test]
fn methods_of_generic_types() {
    for (file, code) in [
        ("a.go", "package a\ntype Jar[T any] struct{ n T }\nfunc (j *Jar[T]) Take() {}\n"),
        ("a.go", "package a\ntype Jar[K comparable, V any] struct{}\nfunc (Jar[K, V]) Take() {}\n"),
        ("a.go", "package a\ntype Jar[T any] struct{}\nfunc (*Jar[_]) Take() {}\n"),
        ("a.go", "package a\ntype Jar struct{}\ntype Box[T any] struct{}\nfunc (b *Box[Jar]) Take() int {}\nfunc (j *Jar) Take() {}\n"),
        ("a.rs", "struct Jar<T>(T);\nimpl<T> Jar<T> { fn take() {} }\n"),
        ("a.rs", "struct Jar<'a, T: Copy>(&'a T);\nimpl<'a, T: Copy> Jar<'a, T> { pub fn take() {} }\n"),
        ("a.rs", "struct Jar<T>(T);\nimpl<T: Copy> Take for Jar<T> { fn take() {} }\n"),
        ("a.rs", "struct Jar;\nstruct Box<T>(T);\nimpl Box<Jar> { fn take() -> u8 {} }\nimpl From<Jar> for Box<u8> { fn take() -> u8 {} }\nimpl Jar { fn take() {} }\n"),
    ] {
        let dir = Folder::new("generic", &[(file, code)]);
        let (_, text) = dir.method(&jar(file)).expect(code);
        assert!(matches!(&*text, "Take() {}" | "take() {}"), "{code}: {text}");
    }
    // One for each argument.
    let two = "struct Jar<T>(T);\nimpl Jar<u8> { fn take() {} }\nimpl Jar<u16> { fn take() {} }\n";
    let dir = Folder::new("generic", &[("a.rs", two)]);
    assert_eq!(
        dir.method(&jar("a.rs")).unwrap_err(),
        "ambiguous method Jar.take"
    );
    // The one that `Jar` means.
    let usual =
        "struct Jar<T = u8>(T);\nimpl Jar<u16> { fn take() -> u8 {} }\nimpl Jar { fn take() {} }\n";
    let dir = Folder::new("generic", &[("a.rs", usual)]);
    assert_eq!(dir.method(&jar("a.rs")).unwrap().1, "take() {}");
    // There is no adapter for one, and that is what `qedo bind` says.
    let go = "package a\ntype Jar[T any] struct{ n int }\nfunc (j *Jar[T]) Take() {}\n";
    let dir = Folder::new("generic", &[("a.go", go), ("m.qed", &jar("a.go"))]);
    assert!(dir
        .qedo(&["bind", "m.qed"])
        .1
        .contains("Jar has type or lifetime parameters"));
    let prove = ["prove", "m.qed", "--impl", "Jar", "--action", "take"];
    let wrong = dir.qedo(&prove).1;
    assert!(
        wrong.contains("which this command does not support"),
        "{wrong}"
    );
    // A struct without parameters goes further.
    let plain = go.replace("[T any]", "").replace("[T]", "");
    let dir = Folder::new("generic", &[("a.go", &plain), ("m.qed", &jar("a.go"))]);
    let wrong = dir.qedo(&prove).1;
    assert!(wrong.starts_with("UNSUPPORTED Jar take"), "{wrong}");
    // Another type of that name does not matter.
    let two = "struct Jar { n: u8 }\nimpl Jar { fn take(&mut self) { self.n = 1; } }\nmod view { struct Jar<'a>(&'a u8); }\n";
    let dir = Folder::new("generic", &[("a.rs", two), ("m.qed", &jar("a.rs"))]);
    let wrong = dir.qedo(&prove).1;
    assert!(wrong.starts_with("UNSUPPORTED Jar take"), "{wrong}");
    let one = "struct Jar<'a>(&'a u8);\nimpl Jar<'_> { fn take() {} }\n";
    let dir = Folder::new("generic", &[("a.rs", one), ("m.qed", &jar("a.rs"))]);
    let wrong = dir.qedo(&prove).1;
    assert!(
        wrong.contains("which this command does not support"),
        "{wrong}"
    );
}

const TYPE: &str = "package a\n\ntype Jar struct{ n int }\n";
const TAKE: &str = "package a\n\nfunc (j *Jar) Take() { j.n = 1 }\n";

#[test]
fn methods_in_other_files_of_a_go_package() {
    let found = |files: &[(&str, &str)]| Folder::new("package", files).method(&jar("jar.go"));
    let own = "Take() { j.n = 1 }".to_owned();
    let at = |file: &str| Ok((file.to_owned(), own.clone()));
    assert_eq!(found(&[("jar.go", TYPE), ("take.go", TAKE)]), at("take.go"));
    // Files that are of no use here.
    let more = [
        ("jar.go", TYPE),
        ("take.go", TAKE),
        ("take_test.go", "package a_test\nfunc (j *Jar) Take() {}\n"),
        ("sub/take.go", TAKE),
        ("Take.java", "class Jar { void Take() {} }"),
        ("broken.go", "package a\nvar Jar {{{\n"),
        (
            "other.go",
            "package a\ntype Bin struct{}\nfunc (b *Bin) Take() {}\n",
        ),
    ];
    assert_eq!(found(&more), at("take.go"));
    // The file of the type wins.
    let whole = format!("{TYPE}{}", TAKE.replace("package a\n", ""));
    let two = [
        ("jar.go", whole.as_str()),
        ("take.go", "package a\nfunc (j *Jar) Take() {}\n"),
    ];
    assert_eq!(found(&two), at("jar.go"));
    for (files, why) in [
        (
            vec![("jar.go", TYPE), ("take.go", TAKE), ("two.go", TAKE)],
            "ambiguous method Jar.Take",
        ),
        (
            vec![("jar.go", TYPE), ("sub/take.go", TAKE)],
            "missing method Jar.Take",
        ),
        (
            vec![
                ("jar.go", TYPE),
                ("take.go", &TAKE.replace("package a", "package b")),
            ],
            "missing method Jar.Take",
        ),
        // An interface has all its methods in one place.
        (
            vec![
                ("jar.go", "package a\ntype Jar interface{ Grab() }\n"),
                ("take.go", "package a\n"),
            ],
            "missing method Jar.Take",
        ),
    ] {
        assert_eq!(found(&files).unwrap_err(), why, "{files:?}");
    }
    // Two actions still cannot share one.
    let shared = format!(
        "{}@bind(\"Take\")\naction grab:\n    n = 0\n",
        jar("jar.go")
    );
    let dir = Folder::new("package", &[("jar.go", TYPE), ("take.go", TAKE)]);
    assert!(dir
        .method(&shared)
        .unwrap_err()
        .contains("has the same method"));
}

#[test]
fn commands_for_a_method_in_another_file() {
    let more = format!("{TAKE}\nfunc (j *Jar) Reset(n int) {{ j.n = n }}\n");
    let dir = Folder::new(
        "apart",
        &[
            ("jar.go", TYPE),
            ("take.go", &more),
            ("m.qed", &jar("jar.go")),
        ],
    );
    let (report, _) = dir.qedo(&["bindings", "m.qed", "--resolve"]);
    let report: serde_json::Value = serde_json::from_str(&report).unwrap();
    let action = &report["actions"]["take"];
    assert!(action["files"][0].as_str().unwrap().ends_with("jar.go"));
    assert!(action["definition_file"]
        .as_str()
        .unwrap()
        .ends_with("take.go"));
    assert_eq!(action["definition"], more.find("Take").unwrap());
    assert_eq!(action["reset"], serde_json::Value::Null);
    let named = jar("jar.go").replace("model", "@reset(\"Reset\")\nmodel");
    fs::write(dir.0.join("m.qed"), named).unwrap();
    let (adapter, wrong) = dir.qedo(&["bind", "m.qed"]);
    assert!(
        adapter.contains(".Take()") && adapter.contains(".Reset("),
        "{adapter}{wrong}"
    );
    // A mapping finds it too.
    let mapping = "# @qedo.attach\n# source: jar.go\n# model: Jar\n# host: Jar\n# action.take: Take\n# @qedo.end\n";
    let plain = jar("jar.go").split_once('\n').unwrap().1.to_owned();
    fs::write(dir.0.join("mapped.qed"), format!("{mapping}{plain}")).unwrap();
    let (adapter, wrong) = dir.qedo(&["bind", "mapped.qed"]);
    assert!(adapter.contains(".Take()"), "{adapter}{wrong}");
    fs::write(dir.0.join("two.go"), TAKE).unwrap();
    assert!(dir
        .qedo(&["bind", "mapped.qed"])
        .1
        .contains("ambiguous method Jar.Take"));
    fs::remove_file(dir.0.join("two.go")).unwrap();
    // A proof reads one file.
    let wrong = dir
        .qedo(&["prove", "m.qed", "--impl", "Jar", "--action", "take"])
        .1;
    assert!(
        wrong.contains("Jar.Take is in ") && wrong.contains("not in the file of its type"),
        "{wrong}"
    );
}

#[test]
fn a_listing_is_asked_for_the_package() {
    let names = ["jar.go", "take.go", "sub/no.go", "no.java"].map(String::from);
    let mut files = Listing::new(names, []);
    files.provide("jar.go", Ok(TYPE.into()));
    let model = qedo_core::parse(&jar("jar.go")).model;
    let find = |files: &Listing| {
        let mut plan =
            bindings_in(files, Path::new("m.qed"), &model, None, Some(Path::new(""))).unwrap();
        let result = plan.resolve_each(files).remove(0).1;
        result.map(|()| plan.actions["take"].method_file().to_owned())
    };
    assert_eq!(find(&files).unwrap_err(), "some files are not loaded yet");
    assert_eq!(files.wanted(), [PathBuf::from("take.go")]);
    files.provide("take.go", Ok(TAKE.into()));
    assert_eq!(find(&files), Ok("take.go".into()));
    // One that is too large, for example.
    files.provide("take.go", Err("too large".into()));
    assert_eq!(
        find(&files).unwrap_err(),
        "missing method Jar.Take. A file of the package was not read: too large"
    );
    // Nobody asks for the others if the method is beside the type.
    let names = ["jar.go", "take.go"].map(String::from);
    let mut files = Listing::new(names, []);
    let whole = format!("{TYPE}func (j *Jar) Take() {{}}\n");
    files.provide("jar.go", Ok(whole));
    assert_eq!(find(&files), Ok("jar.go".into()));
    assert!(files.wanted().is_empty());
}

#[test]
fn other_types_of_the_same_name() {
    // `jar.go` alone is a whole program, and so is `other.go`.
    let other = "//go:build ignore\n\npackage a\n\ntype Jar struct{}\n\nfunc (j *Jar) Flush() {}\nfunc (j *Jar) Reset(n int) {}\n";
    let own = format!("{TYPE}\nfunc (j *Jar) Take() {{ j.n = 1 }}\n");
    let mapping = |method: &str| {
        format!("# @qedo.attach\n# source: jar.go\n# model: Jar\n# host: Jar\n# action.take: {method}\n# @qedo.end\nmodel \"Jar\"\nvar n: 0..1 = 0\naction take:\n    when n == 0\n    n = 1\n")
    };
    let files = [
        ("jar.go", own.as_str()),
        ("other.go", other),
        (
            "jar_windows.go",
            "package a\nfunc (j *Jar) Observe() int { return j.n }\n",
        ),
        ("m.qed", &jar("jar.go")),
        ("mapped.qed", &mapping("Flush")),
    ];
    let dir = Folder::new("same", &files);
    let flush = jar("jar.go").replace("action", "@bind(\"Flush\")\naction");
    assert_eq!(dir.method(&flush).unwrap_err(), "missing method Jar.Flush");
    assert!(dir
        .qedo(&["bind", "mapped.qed"])
        .1
        .contains("missing method Jar.Flush"));
    // Nor is the usual name taken from a file that may be for one system.
    let (adapter, wrong) = dir.qedo(&["bind", "m.qed"]);
    assert!(adapter.contains(".Take()"), "{wrong}");
    assert!(
        !adapter.contains(".Observe()") && !adapter.contains(".Reset("),
        "{adapter}"
    );
}

#[test]
fn receivers_of_go() {
    for (name, method) in [
        ("funcJar", "func (j *funcJar) Take() {}"),
        ("Jar", "func (funcs *Jar) Take() {}"),
        ("Jar", "func (j /* the jar (big) */ *Jar) Take() {}"),
        ("Jar", "func /* x */ (j *Jar) Take() {}"),
        ("Jar", "func (/* x */ j * /* y */ Jar) Take() {}"),
        ("Jar", "func (\n\t// the jar\n\tJar) Take() {}"),
        (
            "Jar",
            "func (j *Jar) Take() {}\nfunc f() { type Jar struct{}; _ = Jar{} }",
        ),
    ] {
        let own = format!("package a\ntype {name} struct{{ n int }}\n");
        let model = jar("jar.go").replace("\"Jar\"", &format!("\"{name}\""));
        let mapping = format!("# @qedo.attach\n# source: jar.go\n# model: {name}\n# host: {name}\n# action.take: Take\n# @qedo.end\nmodel \"{name}\"\nvar n: 0..1 = 0\naction take:\n    when n == 0\n    n = 1\n");
        for (own, other) in [
            (own.clone(), format!("package a\n{method}\n")),
            (own + method + "\n", "package a\n".into()),
        ] {
            let files = [
                ("jar.go", &*own),
                ("take.go", &*other),
                ("mapped.qed", &*mapping),
            ];
            let dir = Folder::new("receivers", &files);
            assert!(
                dir.method(&model).unwrap().1.starts_with("Take() {}"),
                "{method}"
            );
            let (adapter, wrong) = dir.qedo(&["bind", "mapped.qed"]);
            assert!(adapter.contains(".Take()"), "{method}: {wrong}");
        }
    }
}

#[test]
fn packages_of_several_models() {
    let files = [
        ("a.qed", &*jar("a/jar.go")),
        ("a/jar.go", TYPE),
        ("a/take.go", TAKE),
        ("b.qed", &*jar("b/jar.go")),
        ("b/jar.go", TYPE),
        ("b/take.go", &*format!("\n{TAKE}")),
    ];
    let dir = Folder::new("several", &files);
    let (found, wrong) = dir.qedo(&["links", "."]);
    let found: serde_json::Value = serde_json::from_str(&found).expect(&wrong);
    let code = |i: usize| &found["models"][i]["actions"][0]["code"];
    assert_eq!(code(0)["file"], "a/take.go", "{found}");
    assert_eq!(code(1)["file"], "b/take.go", "{found}");
    assert_eq!(code(1)["line"], 4);
}

#[test]
fn a_package_is_read_only_for_a_missing_method() {
    let names = ["jar.go", "take.go", "far.go"].map(String::from);
    let mut files = Listing::new(names, []);
    files.provide("jar.go", Ok(format!("{TYPE}func (j *Jar) Eat() {{}}\n")));
    files.provide("take.go", Ok(format!("{TAKE}func (j *Jar) Bake() {{}}\n")));
    files.provide("far.go", Ok("package a\nfunc far(j Jar) {}\n".into()));
    let at = Counted(files, Cell::new(0));
    for (actions, reads) in [("eat", 1), ("eat take bake", 5), ("take", 5)] {
        let mut model = "@location(\"jar.go\")\nmodel \"Jar\"\nvar n: 0..1 = 0\n".to_owned();
        for action in actions.split(' ') {
            model += &format!("action {action}:\n    n = 1\n");
        }
        let model = qedo_core::parse(&model).model;
        let root = Some(Path::new(""));
        let mut plan = bindings_in(&at, Path::new("m.qed"), &model, None, root).unwrap();
        at.1.set(0);
        assert!(plan
            .resolve_each(&at)
            .iter()
            .all(|(_, found)| found.is_ok()));
        assert!(at.1.get() <= reads, "{actions}: {}", at.1.get());
    }
}

#[cfg(unix)]
#[test]
fn a_folder_that_cannot_be_listed() {
    use std::os::unix::fs::PermissionsExt;
    let own = format!("{TYPE}\nfunc (j *Jar) Take() {{ j.n = 1 }}\n");
    let dir = Folder::new("closed", &[("in/jar.go", &own)]);
    let open = |mode| fs::set_permissions(dir.0.join("in"), fs::Permissions::from_mode(mode));
    open(0o311).unwrap();
    let found = dir.method(&jar("in/jar.go"));
    let missing = dir.method(&jar("in/jar.go").replace("take", "bake"));
    open(0o755).unwrap();
    assert_eq!(found.unwrap().0, "in/jar.go");
    assert_eq!(missing.unwrap_err(), "missing method Jar.Bake");
}
