//! `qedo links`: which code belongs to each model of a folder.
use serde_json::Value;
use std::{fs, path::PathBuf, process::Command};

const CODE: &str = "package jar\n\ntype Jar struct {\n\tcookies int\n}\n\nfunc (j *Jar) Take() bool {\n\tj.cookies--\n\treturn true\n}\n";
const MODEL: &str = "@location(\"jar.go\")\nmodel \"Jar\"\n\nvar cookies: 0..3 = 3\n\nactor Kid count 2:\n    action take:\n        when cookies > 0\n        cookies -= 1\n";

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("qedo-links-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("in")).unwrap();
        Self(dir)
    }

    fn write(&self, name: &str, text: &str) -> &Self {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
        self
    }

    /// Runs it in `in`, and gives the report.
    fn links(&self, args: &[&str]) -> Value {
        let out = Command::new(env!("CARGO_BIN_EXE_qedo"))
            .arg("links")
            .args(args)
            .current_dir(self.0.join("in"))
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0));
        assert!(out.stderr.is_empty());
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["version"], 1);
        report
    }

    /// The only model of `m.qed` with this text.
    fn model(&self, text: &str) -> Value {
        let report = self.write("in/m.qed", text).links(&["m.qed"]);
        assert_eq!(report["errors"].as_array().unwrap().len(), 0);
        assert_eq!(report["models"].as_array().unwrap().len(), 1);
        report["models"][0].clone()
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn texts(list: &Value) -> Vec<&str> {
    let list = list.as_array().unwrap().iter();
    list.map(|text| text.as_str().unwrap()).collect()
}

/// Why a model that can be read has no links.
fn unlinked(model: &Value) -> &str {
    assert_eq!(model["errors"], serde_json::json!([]));
    model["linkError"].as_str().unwrap()
}

#[test]
fn each_action_has_its_method() {
    let dir = Folder::new("action");
    dir.write("in/jar.go", CODE);
    for text in [MODEL.to_owned(), MODEL.replace('\n', "\r\n")] {
        let model = dir.model(&text);
        assert_eq!(model["name"], "Jar");
        assert_eq!(model["file"], "m.qed");
        assert_eq!(model["line"], 2);
        assert_eq!(model["link"], "annotations");
        assert_eq!(model["errors"], serde_json::json!([]));
        assert_eq!(model["linkError"], Value::Null);
        assert_eq!(model["fields"]["cookies"], "cookies");
        assert!(model.get("text").is_none());
        let take = serde_json::json!([{
            "name": "Kid.take", "line": 7,
            "code": {"file": "jar.go", "line": 7, "endLine": 10, "type": "Jar", "method": "Take"},
        }]);
        assert_eq!(model["actions"], take);
    }
}

#[test]
fn a_missing_method_leaves_the_other_actions() {
    let dir = Folder::new("missing");
    dir.write("in/jar.go", CODE);
    let more = "    action bake:\n        when cookies == 0\n        cookies = 3\n";
    let model = dir.model(&format!("{MODEL}{more}"));
    let actions = model["actions"].as_array().unwrap();
    let named = |name: &str| actions.iter().find(|a| a["name"] == name).unwrap();
    assert_eq!(named("Kid.take")["code"]["method"], "Take");
    assert_eq!(named("Kid.bake")["error"], "missing method Jar.Bake");
    assert_eq!(named("Kid.bake")["line"], 10);
}

#[test]
fn mistakes_hide_no_other_model() {
    let dir = Folder::new("mistakes");
    dir.write("in/jar.go", CODE)
        .write("in/a.qed", "model \"A\"\nvar x: = 3\n")
        .write("in/b.qed", &MODEL.replace("0..3", "Foo"))
        .write("in/c.qed", &MODEL.replace("jar.go", "gone.go"))
        .write("in/d.qed", MODEL)
        .write("in/e.qed", "");
    fs::write(dir.0.join("in/f.qed"), b"\xff\xfe").unwrap();
    let report = dir.links(&[".", "g.qed", "d.qed"]);
    let models = report["models"].as_array().unwrap();
    let files: Vec<_> = models.iter().map(|m| m["file"].as_str().unwrap()).collect();
    assert_eq!(files, ["a.qed", "b.qed", "c.qed", "d.qed", "e.qed"]);
    assert!(texts(&models[0]["errors"])[0].starts_with("line 2: "));
    // `qedo check` looks for other mistakes. The code still belongs to it.
    assert!(models[1]["actions"][0]["code"].is_object());
    assert!(unlinked(&models[2]).contains("gone.go"));
    assert!(models[3]["actions"][0]["code"].is_object());
    assert_eq!(models[4]["name"], Value::Null);
    assert_eq!(models[4]["line"], 1);
    let errors = report["errors"].as_array().unwrap();
    let files: Vec<_> = errors.iter().map(|e| e["file"].as_str().unwrap()).collect();
    assert_eq!(files, ["f.qed", "g.qed"]);
    assert_ne!(
        errors[1]["message"],
        "it is not in the folder of `--within`"
    );
}

#[test]
fn several_models_in_one_file() {
    let dir = Folder::new("several");
    dir.write("in/jar.go", CODE);
    let plain = "model \"Plain\"\nvar x: 0..1 = 0\n\n";
    dir.write("in/two.qed", &format!("{plain}{MODEL}"));
    let report = dir.links(&["two.qed"]);
    let models = report["models"].as_array().unwrap();
    assert_eq!(models.len(), 2);
    // The annotation above the second model is not one of the first.
    assert_eq!(models[0]["link"], Value::Null);
    assert_eq!(models[0]["text"], plain);
    assert_eq!(models[1]["link"], "annotations");
    assert_eq!(models[1]["text"], MODEL);
    assert_eq!(models[1]["line"], 5);
    assert_eq!(models[1]["textLine"], 4);
    assert_eq!(models[1]["actions"][0]["line"], 10);
    assert_eq!(models[1]["actions"][0]["code"]["line"], 7);
    // The same model by itself.
    assert_eq!(models[1]["digest"], dir.model(MODEL)["digest"]);
    // An error has the line in the file.
    let bad = MODEL.replace("0..3 =", "=");
    dir.write("in/two.qed", &format!("{plain}{bad}"));
    let report = dir.links(&["two.qed"]);
    assert_eq!(report["models"][0]["errors"], serde_json::json!([]));
    assert!(texts(&report["models"][1]["errors"])[0].starts_with("line 7: "));
}

#[test]
fn an_open_bracket_hides_no_later_model() {
    let dir = Folder::new("bracket");
    dir.write("in/jar.go", CODE);
    for open in [
        "var x: (0..1 = 0",
        "type T = {",
        "def f(x",
        "@location(\"a.go\"",
    ] {
        let text = format!("model \"A\"\n{open}\n\n# About jars.\n{MODEL}");
        dir.write("in/two.qed", &text);
        let report = dir.links(&["two.qed"]);
        let models = report["models"].as_array().unwrap();
        assert_eq!(models.len(), 2, "{open}");
        assert_eq!(models[0]["name"], "A");
        assert_ne!(models[0]["errors"], serde_json::json!([]));
        assert_eq!(models[1]["name"], "Jar");
        assert_eq!(models[1]["line"], 6);
        assert_eq!(models[1]["errors"], serde_json::json!([]));
        assert_eq!(models[1]["actions"][0]["code"]["method"], "Take");
    }
}

#[test]
fn a_mistake_leaves_a_later_model_its_annotations() {
    let dir = Folder::new("later");
    dir.write("in/jar.go", CODE);
    let plain = MODEL.split_once('\n').unwrap().1;
    for tag in [
        "@location(\"jar.go\")\n",
        "@location(\"jar.go\")\n\n",
        "@location(\"jar.go\")\n# with a note\n\n",
        "@location(\n  \"jar.go\")\n",
        "@location(\n  \"jar.go\"\n)\n\n@bind(\"Jar\")\n",
    ] {
        let digest = |first: &str| {
            let text = format!("model \"A\"\n{first}\n{tag}{plain}");
            dir.write("in/two.qed", &text);
            let report = dir.links(&["two.qed"]);
            let later = &report["models"][1];
            assert_eq!(later["name"], "Jar");
            assert_eq!(later["actions"][0]["code"]["method"], "Take", "{text}");
            assert_eq!(later["textLine"], 3, "{text}");
            later["digest"].clone()
        };
        assert_eq!(digest("var x: 0..1 = 0"), digest("var x: (0..1 = 0"));
    }
    // A bracket in a name closes nothing, also after a quote.
    #[cfg(unix)]
    for (file, named) in [("a)b.go", "a)b.go"), ("a\")b.go", "a\\\")b.go")] {
        dir.write(&format!("in/{file}"), CODE);
        let tag = format!("@location(\"{named}\")\n");
        dir.write(
            "in/two.qed",
            &format!("model \"A\"\nvar x: (0..1 = 0\n\n{tag}\n{plain}"),
        );
        let report = dir.links(&["two.qed"]);
        assert_eq!(report["models"][1]["actions"][0]["code"]["file"], file);
    }
    // Where the annotations of the second model start. The empty line below them
    // tells a whole one from one without its end.
    for (above, first) in [
        ("@plain", 3),
        ("@a(\")\")", 3),
        ("@a(\"(\")", 3),
        ("@a(\"\\\"\")", 3),
        ("@a(\"\\\\\")", 3),
        ("@a(\\)", 3),
        ("@a((1)\n,(2))", 3),
        ("@a(1", 4),
        ("@a(1) b", 4),
        ("@a(1) b(2)", 4),
        ("@plain\nvar y: f(1)", 5),
        ("@a(1)\nvar y: f(1)", 5),
    ] {
        let first_line = "model \"A\"\nvar x: (0..1 = 0\n";
        dir.write("in/two.qed", &format!("{first_line}{above}\n\n{plain}"));
        let report = dir.links(&["two.qed"]);
        let blank = first > 3;
        assert_eq!(
            report["models"][1]["textLine"],
            first + usize::from(blank),
            "{above}"
        );
    }
    // An annotation of a variable is not one of the model below it.
    let field = "model \"A\"\nvar x: (0..1 = 0\n@field(\"y\")\nvar y: 0..1 = 0\n";
    dir.write("in/two.qed", &format!("{field}{plain}"));
    let report = dir.links(&["two.qed"]);
    assert_eq!(report["models"][1]["link"], Value::Null);
    // A mistake in a header or right above it leaves the name.
    for wrong in ["model \"B\" junk\n", "@location(\"a\"\nmodel \"B\"\n"] {
        dir.write(
            "in/two.qed",
            &format!("model \"A\"\nvar x: 0..1 = 0\n{wrong}"),
        );
        let report = dir.links(&["two.qed"]);
        assert_eq!(report["models"][0]["errors"], serde_json::json!([]));
        assert_eq!(report["models"][1]["name"], "B");
        assert_ne!(report["models"][1]["errors"], serde_json::json!([]));
    }
}

#[test]
fn errors_have_the_line_in_the_file() {
    let dir = Folder::new("lines");
    let gone = MODEL.replace("jar.go", "gone.go");
    dir.write(
        "in/two.qed",
        &format!("model \"A\"\nvar x: 0..1 = 0\n\n{gone}"),
    );
    let report = dir.links(&["two.qed"]);
    let why = "no matching source for @location on line 4 (gone.go, package *)";
    assert_eq!(unlinked(&report["models"][1]), why);
}

#[test]
fn a_model_below_changes_nothing_above() {
    let dir = Folder::new("below");
    dir.write("in/jar.go", CODE);
    let alone = dir.model(MODEL);
    let mapping = "# @qedo.attach\n# source: jar.go\n# @qedo.end\n";
    let more = format!("{MODEL}\n# About B\n{mapping}\nmodel \"B\"\nvar x: 0..1 = 0\n");
    dir.write("in/two.qed", &more);
    let report = dir.links(&["two.qed"]);
    let (first, second) = (&report["models"][0], &report["models"][1]);
    assert_eq!(first["digest"], alone["digest"]);
    let comment = format!("{MODEL}        # inside\n\n# at the end\n");
    assert_eq!(dir.model(&comment)["digest"], alone["digest"]);
    assert_eq!(first["actions"], alone["actions"]);
    // Its comments and its mapping are its own.
    assert!(second["text"].as_str().unwrap().starts_with("# About B\n"));
    assert_eq!(second["link"], "mapping");
}

#[test]
fn a_model_that_reads_too_much() {
    let dir = Folder::new("much");
    dir.write("in/jar.go", CODE)
        .write("in/m0.qed", "model \"M\"\ndef v = 1\n");
    // Each of them reads the one before twice.
    for i in 1..20 {
        let uses = ["A", "B"].map(|name| format!("use \"m{}.qed\" as {name}\n", i - 1));
        let text = format!("model \"M\"\n{}def v = 1\n", uses.concat());
        dir.write(&format!("in/m{i}.qed"), &text);
    }
    dir.write("in/long.qed", &"#".repeat((1 << 20) + 1))
        .write("in/many.qed", "model \"M\"\nactor K count 1000000000:\n    var x: 0..1 = 0\ncheck:\n    N in 1..100000000\n")
        .write("in/ok.qed", MODEL);
    let report = dir.links(&["m2.qed", "m19.qed", "many.qed", "ok.qed", "long.qed"]);
    let models = report["models"].as_array().unwrap();
    assert_eq!(models[0]["errors"], serde_json::json!([]));
    assert!(texts(&models[1]["errors"])[0].contains("reads too many files"));
    assert_eq!(models[2]["errors"], serde_json::json!([]));
    assert!(models[3]["actions"][0]["code"].is_object());
    assert_eq!(report["errors"][0]["message"], "it is longer than 1 MB");
    // Exactly as much as is allowed, in one file or in what a model reads.
    let text = |more: usize| format!("model \"M\"\ndef v = 1\n{}", "#".repeat(more));
    let most = (1 << 20) - text(0).len();
    let read = |names: &[&str]| {
        let uses = names
            .iter()
            .map(|name| format!("use \"{name}.qed\" as X{name}\n"));
        let model = dir.model(&format!("{}model \"R\"\n", uses.collect::<String>()));
        model["errors"].as_array().unwrap().len()
    };
    dir.write("in/full.qed", &text(most))
        .write("in/small.qed", &text(0));
    let report = dir.links(&["full.qed"]);
    assert_eq!(report["models"][0]["errors"], serde_json::json!([]));
    assert_eq!(read(&["full"]), 0);
    assert_eq!(read(&["full", "small"]), 1);
}

#[cfg(unix)]
#[test]
fn a_folder_that_cannot_be_read() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Folder::new("locked");
    dir.write("in/jar.go", CODE)
        .write("in/m.qed", MODEL)
        .write("in/locked/n.qed", MODEL);
    let locked = dir.0.join("in/locked");
    let allow = |mode| fs::set_permissions(&locked, fs::Permissions::from_mode(mode)).unwrap();
    allow(0);
    // The administrator can read it all the same.
    let all = fs::read_dir(&locked).is_ok();
    let report = dir.links(&["."]);
    allow(0o700);
    assert_eq!(
        report["models"][0]["file"],
        if all { "locked/n.qed" } else { "m.qed" }
    );
    if !all {
        assert_eq!(report["errors"][0]["file"], "locked");
        assert_eq!(report["errors"][0]["message"], "this folder cannot be read");
    }
}

#[test]
fn what_links_a_model() {
    let dir = Folder::new("kind");
    dir.write("in/jar.go", CODE);
    let plain = MODEL.split_once('\n').unwrap().1;
    assert_eq!(dir.model(plain)["link"], Value::Null);
    let service = format!("@location(url=\"/jar\")\n{plain}");
    assert_eq!(dir.model(&service)["link"], "service");
    let mapped = format!("# @qedo.attach\n# target:\n#   file: jar.go\n# @qedo.end\n{plain}");
    let model = dir.model(&mapped);
    assert_eq!(model["link"], "mapping");
    assert_eq!(model["linkError"], Value::Null);
    assert_eq!(model["actions"], serde_json::json!([]));
    // One that cannot be read gets no links.
    for wrong in [
        MODEL.replace("cookies > 0", "cookies >"),
        plain.replace("cookies > 0", "cookies >"),
    ] {
        let model = dir.model(&wrong);
        assert_ne!(model["errors"], serde_json::json!([]));
        assert_eq!(model["linkError"], Value::Null);
        assert_eq!(model["actions"], serde_json::json!([]));
    }
    let broken = dir.model(&mapped.replace("# @qedo.end\n", ""));
    assert_eq!(broken["link"], "mapping");
    assert_eq!(unlinked(&broken), "missing # @qedo.end");
    let both = dir.model(&mapped.replace("model \"Jar\"", "@location(\"jar.go\")\nmodel \"Jar\""));
    assert!(unlinked(&both).contains("cannot combine"));
}

#[test]
fn the_digest_follows_what_the_model_reads() {
    let dir = Folder::new("digest");
    let deep = "model \"Deep\"\ndef one = 1\n";
    let near = "model \"Near\"\nuse \"deep.qed\" as Deep\ndef two = 2\n";
    let text = "use \"lib/near.qed\" as Near\nmodel \"M\"\nvar x: 0..Near.two = 0\naction go:\n    x = Near.two\n";
    dir.write("in/lib/deep.qed", deep)
        .write("in/lib/near.qed", near);
    let first = dir.model(text);
    assert_eq!(first["errors"], serde_json::json!([]));
    assert_eq!(texts(&first["reads"]), ["lib/deep.qed", "lib/near.qed"]);
    assert_eq!(dir.model(text)["digest"], first["digest"]);
    let more = format!("{text}var more: 0..1 = 0\n");
    assert_ne!(dir.model(&more)["digest"], first["digest"]);
    dir.write("in/lib/deep.qed", "model \"Deep\"\ndef one = 3\n");
    assert_ne!(dir.model(text)["digest"], first["digest"]);
    // Two modules that swap their texts are other modules.
    let both = "use \"one.qed\" as A\nuse \"two.qed\" as B\nmodel \"M\"\nvar x: 0..A.v = 0\n";
    let (one, two) = ("model \"T\"\ndef v = 1\n", "model \"T\"\ndef v = 2\n");
    let digest = |a: &str, b: &str| {
        dir.write("in/one.qed", a).write("in/two.qed", b);
        dir.model(both)["digest"].clone()
    };
    assert_ne!(digest(one, two), digest(two, one));
    // A simpler model too.
    dir.write(
        "in/simple.qed",
        "model \"S\"\nvar y: 0..2 = 0\naction go:\n    y = 2\n",
    );
    let refines = "model \"M\"\nvar x: 0..2 = 0\naction go:\n    x = 2\nrefines \"simple.qed\" where y means x\n";
    let model = dir.model(refines);
    assert_eq!(model["errors"], serde_json::json!([]), "{model}");
    assert_eq!(texts(&model["reads"]), ["simple.qed"]);
}

#[test]
fn nothing_outside_is_read() {
    let dir = Folder::new("within");
    dir.write("secret.txt", "hunter2 is it\n")
        .write("jar.go", CODE);
    let named = "use \"../secret.txt\"\nmodel \"M\"\n";
    dir.write("in/a.qed", named)
        .write("in/b.qed", &MODEL.replace("jar.go", "../jar.go"))
        .write("out.qed", MODEL);
    let report = dir.links(&["--within", ".", ".", "../out.qed"]);
    assert!(!report.to_string().contains("hunter2"));
    let models = report["models"].as_array().unwrap();
    assert_eq!(models.len(), 2);
    let why = "cannot read ../secret.txt: it is not in the folder of `--within`";
    assert_eq!(texts(&models[0]["errors"]), [why]);
    assert_eq!(models[0]["reads"], serde_json::json!([]));
    assert_eq!(unlinked(&models[1]), "source outside workspace");
    assert_eq!(models[1]["actions"], serde_json::json!([]));
    assert_eq!(report["errors"].as_array().unwrap().len(), 1);
    // Nor does it tell whether there is something.
    let report = dir.links(&["--within", ".", "../out.qed", "../none.qed", "none.qed"]);
    for error in report["errors"].as_array().unwrap() {
        let message = error["message"].as_str().unwrap();
        assert_eq!(message, "it is not in the folder of `--within`");
    }
    assert_eq!(report["errors"].as_array().unwrap().len(), 3);
    // Without the option they are.
    let report = dir.links(&["b.qed"]);
    assert!(report["models"][0]["actions"][0]["code"].is_object());
}

#[cfg(unix)]
#[test]
fn links_to_the_outside_are_not_followed() {
    use std::os::unix::fs::symlink;
    let dir = Folder::new("symlinks");
    dir.write("secret.txt", "hunter2 is it\n")
        .write("far/jar.go", CODE)
        .write("in/a.qed", "use \"text.qed\"\nmodel \"M\"\n")
        .write("in/b.qed", MODEL)
        .write("in/c.qed", &MODEL.replace("jar.go", "far/jar.go"));
    let link = |to: &str, name: &str| symlink(dir.0.join(to), dir.0.join("in").join(name)).unwrap();
    link("secret.txt", "text.qed");
    link("far/jar.go", "jar.go");
    link("far", "far");
    let report = dir.links(&["--within", ".", ".", "text.qed"]);
    assert!(!report.to_string().contains("hunter2"));
    let models = report["models"].as_array().unwrap();
    assert_eq!(models.len(), 3);
    assert_eq!(models[0]["errors"].as_array().unwrap().len(), 1);
    for model in &models[1..] {
        assert!(unlinked(model).contains("symlinks"), "{model}");
        assert_eq!(model["actions"], serde_json::json!([]));
    }
    // Nor another file of the package of Go.
    let (package, method) = CODE.split_once("\n\n").unwrap();
    let (own, method) = method.split_once("\n\n").unwrap();
    let method = format!("{package}\n{method}");
    dir.write("in/apart/jar.go", &format!("{package}\n{own}\n"))
        .write("in/apart/jar.qed", MODEL)
        .write("far/take.go", &method);
    link("far/take.go", "apart/take.go");
    let take = |report: Value| report["models"][0]["actions"][0].clone();
    let apart = take(dir.links(&["--within", ".", "apart"]));
    assert_eq!(apart["error"], "missing method Jar.Take");
    dir.write("in/apart/own.go", &method);
    let apart = take(dir.links(&["--within", ".", "apart"]));
    assert_eq!(apart["code"]["file"], "apart/own.go");
    assert_eq!(apart["code"]["endLine"], 5);
    // By the name of the link, which tells nothing of where it leads.
    assert_eq!(report["errors"][0]["file"], "text.qed");
    // Nor is a folder listed, by whatever way it is outside.
    dir.write("far/private.qed", MODEL);
    for outside in ["far", "..", "../far"] {
        let report = dir.links(&["--within", ".", outside, "b.qed"]);
        assert!(!report.to_string().contains("private"));
        assert_eq!(report["errors"][0]["file"], outside);
        assert_eq!(report["models"].as_array().unwrap().len(), 1);
    }
}

#[test]
fn a_wrong_command_exits_2() {
    let dir = Folder::new("usage");
    for args in [
        &["links"][..],
        &["links", "--within", "gone", "."],
        &["links", "--within"],
        &["links", "--other", "."],
    ] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_qedo"));
        let out = command.args(args).current_dir(&dir.0).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty());
    }
}
