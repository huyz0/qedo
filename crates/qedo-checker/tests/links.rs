//! `qedo links`: which code belongs to each model of a folder.
use serde_json::Value;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::{fs, path::PathBuf, process::Command};

const CODE: &str = "package jar\n\ntype Jar struct {\n\tcookies int\n}\n\nfunc (j *Jar) Take() bool {\n\tj.cookies--\n\treturn true\n}\n";
const MODEL: &str = "@location(\"jar.go\")\nmodel \"Jar\"\n\nvar cookies: 0..3 = 3\n\nactor Kid count 2:\n    action take:\n        when cookies > 0\n        cookies -= 1\n";

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        // Tests that run at the same time may use the same name.
        static COUNT: AtomicUsize = AtomicUsize::new(0);
        let (id, count) = (std::process::id(), COUNT.fetch_add(1, Ordering::Relaxed));
        let dir = std::env::temp_dir().join(format!("qedo-links-{name}-{id}-{count}"));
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
    // At the end of a line.
    let model = dir.model("model \"A\"\nvar x: 0..1 =\nvar y: 0..1 = 0\n");
    let why = "line 2: expected an expression, found end of line";
    assert_eq!(texts(&model["errors"])[0], why);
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
    let mapped = format!("{}{plain}", header(MAPPING));
    let model = dir.model(&mapped);
    assert_eq!(model["link"], "mapping");
    assert_eq!(model["linkError"], Value::Null);
    assert_eq!(model["mappings"], serde_json::json!([]));
    assert_eq!(model["fields"]["cookies"], "cookies");
    let action = &model["actions"][0];
    assert_eq!(action["name"], "Kid.take");
    assert_eq!(action["line"], 12);
    assert_eq!(action["code"]["file"], "jar.go");
    assert_eq!(action["code"]["line"], 7);
    let wrong = dir.model(&mapped.replace("# host: Jar\n", ""));
    assert_eq!(unlinked(&wrong), "missing attachment field host");
    let service = "model: Jar\nreset: /reset\nobserve: /jar\naction.Kid.take: /take\n";
    let model = dir.model(&format!("{}{plain}", header(service)));
    assert_eq!(model["link"], "service");
    assert_eq!(model["linkError"], Value::Null);
    // One that cannot be read gets no links.
    for wrong in [
        MODEL.replace("cookies > 0", "cookies >"),
        plain.replace("cookies > 0", "cookies >"),
        mapped.replace("cookies > 0", "cookies >"),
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

const MAPPING: &str = "model: Jar\nsource: jar.go\nhost: Jar\naction.Kid.take: Take\n";

/// A mapping as the comment above a model.
fn header(mapping: &str) -> String {
    let lines = mapping.lines().map(|line| format!("# {line}\n"));
    format!("# @qedo.attach\n{}# @qedo.end\n", lines.collect::<String>())
}

fn plain() -> &'static str {
    MODEL.split_once('\n').unwrap().1
}

/// Each error with its file.
fn wrong(report: &Value) -> Vec<String> {
    let all = report["errors"].as_array().unwrap().iter();
    let text = |e: &Value, key: &str| e[key].as_str().unwrap().to_owned();
    all.map(|e| text(e, "file") + ": " + &text(e, "message"))
        .collect()
}

#[test]
fn a_mapping_file() {
    let dir = Folder::new("mapping");
    let take = CODE.split_once("\n\nfunc").unwrap();
    dir.write(
        "in/src/jar.go",
        &format!("{}\nfunc (j *Jar) Fill(n int) {{}}\n", take.0),
    );
    dir.write("in/src/take.go", &format!("package jar\nfunc{}", take.1));
    // An action and a variable of a module, and names with a space.
    dir.write(
        "in/lid.qed",
        "model \"Lid\"\nvar open: bool = false\naction lift:\n    open = true\n",
    );
    let model = plain().replace(
        "Jar\"\n",
        "Cookie jar\"\nuse \"lid.qed\" as Lid\nvar eaten: 0..3 = 0\n",
    ) + "\naction put:\n    cookies = 3\n";
    dir.write("in/jar.qed", &model);
    let mapping = "# For people.\n\nmodel: Cookie_jar\nsource: src/jar.go\nhost: Jar\nreset: Fill\nfield.cookies: inside\nignore: eaten\naction.Kid.take: Take\naction.Lid.lift: Take\n";
    dir.write("in/maps/jar.attach.yaml", mapping);
    for args in [
        &["."][..],
        &["--within", ".", "."],
        &["jar.qed", "maps/jar.attach.yaml"],
    ] {
        let report = dir.links(args);
        assert_eq!(wrong(&report), [""; 0]);
        let models = report["models"].as_array().unwrap();
        let model = models.iter().find(|m| m["name"] == "Cookie jar").unwrap();
        assert_eq!(model["link"], "mapping");
        assert_eq!(model["actions"], serde_json::json!([]));
        assert_eq!(model["mappings"].as_array().unwrap().len(), 1);
        let model = &model["mappings"][0];
        assert_eq!(model["file"], "maps/jar.attach.yaml");
        assert_eq!(model["linkError"], Value::Null);
        assert_eq!(model["fields"]["cookies"], "inside");
        assert_eq!(model["fields"].get("eaten"), None);
        assert_eq!(texts(&model["ignored"]), ["eaten"]);
        let actions = model["actions"].as_array().unwrap();
        assert_eq!(actions.len(), 3);
        let action = |name: &str| actions.iter().find(|a| a["name"] == name).unwrap();
        for (name, line) in [("Kid.take", 8), ("Lid.lift", 2)] {
            let action = action(name);
            assert_eq!(action["line"], line);
            assert_eq!(action["code"]["file"], "src/take.go");
            assert_eq!(action["code"]["line"], 2);
            assert_eq!(action["code"]["method"], "Take");
        }
        let put = action("put");
        assert_eq!(put["line"], 12);
        assert_eq!(put["error"], "the mapping has no line for action.put");
    }
    for (from, to, why) in [
        (
            "action.Kid.take",
            "action.Kid.eat",
            "the model has no action Kid.eat",
        ),
        (
            "host: Jar",
            "host: Jar\nstate: cookies gone",
            "the model has no variable gone",
        ),
        (
            "ignore: eaten",
            "ignore: eaten gone",
            "the model has no variable gone",
        ),
        (
            "field.cookies",
            "field.sweets",
            "the model has no variable sweets",
        ),
        (
            "src/jar.go",
            "src/gone.go",
            "the source src/gone.go cannot be used: it is not there",
        ),
        (
            "src/jar.go",
            "src",
            "the source src cannot be used: it is not a file",
        ),
    ] {
        dir.write("in/maps/jar.attach.yaml", &mapping.replace(from, to));
        let report = dir.links(&["jar.qed", "maps"]);
        let model = &report["models"][0];
        assert_eq!(model["link"], "mapping");
        assert_eq!(model["mappings"][0]["linkError"], why);
        assert_eq!(model["mappings"][0]["actions"], serde_json::json!([]));
    }
    for (from, to, why) in [
        ("Fill", "Pour", "missing method Jar.Pour"),
        (
            "reset: Fill",
            "observe: Look first",
            "missing method Jar.Look",
        ),
        ("host: Jar", "host: Tin", "missing host Tin for Kid.take"),
    ] {
        dir.write("in/maps/jar.attach.yaml", &mapping.replace(from, to));
        let report = dir.links(&["jar.qed", "maps"]);
        assert_eq!(
            report["models"][0]["mappings"][0]["actions"][0]["error"],
            why
        );
    }
    dir.write("in/maps/jar.attach.yaml", "model Jar\n");
    let report = dir.links(&["jar.qed", "maps"]);
    assert_eq!(
        wrong(&report),
        ["maps/jar.attach.yaml: line 1: expected key: value"]
    );
    assert_eq!(report["models"][0]["link"], Value::Null);
    dir.write(
        "in/maps/jar.attach.yaml",
        "model: Cookie_jar\nsource: src/jar.go\n",
    );
    let report = dir.links(&["jar.qed", "maps"]);
    assert_eq!(
        wrong(&report),
        ["maps/jar.attach.yaml: missing attachment field host"]
    );
}

/// The links of each model: its kind, and for each mapping file what is wrong or
/// where the only action is.
fn found(report: &Value) -> Vec<String> {
    let models = report["models"].as_array().unwrap().iter();
    let one = |model: &Value| {
        let mut out = format!("{} {}", model["file"].as_str().unwrap(), model["link"]);
        for mapping in model["mappings"].as_array().unwrap() {
            let says = match mapping["linkError"].as_str() {
                Some(why) => why,
                None => mapping["actions"][0]["code"]["file"]
                    .as_str()
                    .unwrap_or("-"),
            };
            out += &format!("; {}: {says}", mapping["file"].as_str().unwrap());
        }
        out.replace('"', "")
    };
    models.map(one).collect()
}

#[test]
fn copies_of_a_model_and_its_mapping() {
    let dir = Folder::new("copies");
    for name in ["a", "a/b", "c"] {
        dir.write(&format!("in/{name}/jar.qed"), plain());
        dir.write(&format!("in/{name}/jar.attach.yaml"), MAPPING);
        dir.write(&format!("in/{name}/jar.go"), CODE);
    }
    for args in [
        &["."][..],
        &["--within", ".", "."],
        &["a", "c", "a/b", "./a"],
    ] {
        let report = dir.links(args);
        assert_eq!(wrong(&report), [""; 0]);
        let mut found = found(&report);
        found.sort();
        let all = ["a/b/", "a/", "c/"]
            .map(|at| format!("{at}jar.qed mapping; {at}jar.attach.yaml: {at}jar.go"));
        assert_eq!(found, all);
    }
}

fn unfit(file: &str) -> String {
    format!("{file}: no model fits: it needs the name Jar and no other link to code, and has to find jar.go from its folder")
}

#[test]
fn a_broken_link_does_not_move_to_a_copy() {
    let dir = Folder::new("moved");
    for name in ["v1", "v2"] {
        dir.write(&format!("in/{name}/jar.qed"), plain());
        dir.write(&format!("in/{name}/jar.attach.yaml"), MAPPING);
        dir.write(&format!("in/{name}/jar.go"), CODE);
    }
    let second = "v2/jar.qed mapping; v2/jar.attach.yaml: v2/jar.go";
    fs::remove_file(dir.0.join("in/v1/jar.go")).unwrap();
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report), [""; 0]);
    let first =
        "v1/jar.qed mapping; v1/jar.attach.yaml: the source jar.go cannot be used: it is not there";
    assert_eq!(found(&report), [first, second]);
    // The model has another name, and then it cannot be read.
    dir.write("in/v1/jar.qed", &plain().replace("\"Jar", "\"Pot"));
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report), [unfit("v1/jar.attach.yaml")]);
    assert_eq!(found(&report), ["v1/jar.qed null", second]);
    fs::write(dir.0.join("in/v1/jar.qed"), b"model \"Jar\xff\"").unwrap();
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report)[1..], [unfit("v1/jar.attach.yaml")]);
    assert_eq!(found(&report), [second]);
}

#[test]
fn a_mapping_below_or_apart_from_its_model() {
    let dir = Folder::new("line");
    dir.write("in/jar.qed", plain()).write("in/jar.go", CODE);
    dir.write("in/a/b.qed", "model \"B\"\n")
        .write("in/a/m.attach.yaml", MAPPING);
    let above = "jar.qed mapping; a/m.attach.yaml: jar.go";
    assert_eq!(found(&dir.links(&["."]))[1], above);
    // The model above has its own, so the one below is for another that is gone.
    dir.write("in/m.attach.yaml", MAPPING);
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report), [unfit("a/m.attach.yaml")]);
    assert_eq!(found(&report)[1], "jar.qed mapping; m.attach.yaml: jar.go");
    // Models and mappings in folders of their own.
    let dir = Folder::new("apart");
    for name in ["v1", "v2"] {
        dir.write(&format!("in/{name}/spec/jar.qed"), plain());
        dir.write(&format!("in/{name}/spec/jar.go"), CODE);
        dir.write(&format!("in/{name}/maps/jar.attach.yaml"), MAPPING);
    }
    let both = ["v1", "v2"]
        .map(|v| format!("{v}/spec/jar.qed mapping; {v}/maps/jar.attach.yaml: {v}/spec/jar.go"));
    assert_eq!(found(&dir.links(&["."])), both);
    for name in ["jar.go", "jar.qed"] {
        fs::remove_file(dir.0.join("in/v1/spec").join(name)).unwrap();
        let report = dir.links(&["."]);
        assert_eq!(wrong(&report), [unfit("v1/maps/jar.attach.yaml")]);
        assert_eq!(found(&report).last(), Some(&both[1]));
    }
}

#[test]
fn a_mapping_beside_a_model_with_its_own_link() {
    let dir = Folder::new("beside");
    dir.write("in/a.qed", MODEL).write("in/b.qed", plain());
    dir.write("in/jar.go", CODE)
        .write("in/m.attach.yaml", MAPPING);
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report), [""; 0]);
    let second = "b.qed mapping; m.attach.yaml: jar.go";
    assert_eq!(found(&report), ["a.qed annotations", second]);
}

#[test]
fn too_much_in_mapping_files() {
    let dir = Folder::new("much");
    let mut model = "model \"Jar\"\nvar n: 0..1 = 0\n".to_owned();
    for i in 0..5000 {
        model += &format!("action a{i}:\n    n = 1\n");
    }
    dir.write("in/m.qed", &model).write("in/jar.go", CODE);
    for i in 10..21 {
        dir.write(
            &format!("in/{i}.attach.yaml"),
            "model: Jar\nsource: jar.go\nhost: Jar\n",
        );
    }
    let report = dir.links(&["."]);
    assert_eq!(
        wrong(&report),
        ["20.attach.yaml: the mapping files have too many actions"]
    );
    assert_eq!(
        report["models"][0]["mappings"].as_array().unwrap().len(),
        10
    );
}

/// With many folders of the name, only those above count.
#[test]
fn a_mapping_among_many_folders() {
    let dir = Folder::new("many");
    dir.write("in/a/m.qed", plain()).write("in/a/jar.go", CODE);
    dir.write("in/a/b/m.attach.yaml", MAPPING);
    dir.write(
        "in/z/m.attach.yaml",
        &MAPPING.replace("jar.go", "../y/own.go"),
    );
    dir.write("in/y/m.qed", plain()).write("in/y/own.go", CODE);
    for i in 0..498 {
        dir.write(&format!("in/f{i}/x/m.qed"), plain());
    }
    let above = "a/m.qed mapping; a/b/m.attach.yaml: a/jar.go";
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report), [""; 0]);
    let all = found(&report);
    assert_eq!(all[0], above);
    assert_eq!(all[499], "y/m.qed mapping; z/m.attach.yaml: y/own.go");
    dir.write("in/f/x/m.qed", plain());
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report).len(), 1);
    assert_eq!(found(&report)[0], above);
    assert_eq!(found(&report)[500], "y/m.qed null");
}

#[test]
fn many_folders_with_a_mapping() {
    let dir = Folder::new("many-files");
    dir.write("in/y/m.qed", plain()).write("in/y/jar.go", CODE);
    dir.write("in/z/m.attach.yaml", MAPPING);
    let gone = MAPPING.replace("jar.go", "gone.go");
    for i in 0..499 {
        dir.write(&format!("in/f{i}/m.attach.yaml"), &gone);
    }
    let report = dir.links(&["."]);
    assert_eq!(
        found(&report),
        ["y/m.qed mapping; z/m.attach.yaml: y/jar.go"]
    );
    assert_eq!(wrong(&report).len(), 499);
    dir.write("in/f/m.attach.yaml", &gone);
    assert_eq!(found(&dir.links(&["."])), ["y/m.qed null"]);
}

#[test]
fn the_model_of_a_mapping() {
    let dir = Folder::new("which");
    let gone = MAPPING.replace("jar.go", "gone.go");
    dir.write("in/a/jar.go", CODE).write("in/a/m.qed", plain());
    dir.write("in/b/m.qed", plain());
    dir.write("in/c/jar.go", CODE).write("in/c/m.qed", MODEL);
    dir.write("in/a/x/m.attach.yml", MAPPING);
    // The nearest that has the source.
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report), [""; 0]);
    let first = "a/m.qed mapping; a/x/m.attach.yml: a/jar.go";
    assert_eq!(
        found(&report),
        [first, "b/m.qed null", "c/m.qed annotations"]
    );
    // Two are as near, or more.
    dir.write("in/b/jar.go", CODE)
        .write("in/m.attach.yml", MAPPING);
    fs::remove_file(dir.0.join("in/c/m.qed")).unwrap();
    let report = dir.links(&["."]);
    assert_eq!(
        wrong(&report),
        ["m.attach.yml: several models fit: a/m.qed, b/m.qed"]
    );
    assert_eq!(found(&report), [first, "b/m.qed null"]);
    for name in ["d", "e", "f"] {
        dir.write(
            &format!("in/{name}/m.qed"),
            &format!("{}\n{}", plain(), plain()),
        );
        dir.write(&format!("in/{name}/jar.go"), CODE);
    }
    let three = "m.attach.yml: several models fit: a/m.qed, b/m.qed, d/m.qed";
    let report = dir.links(&["a", "b", "d", "m.attach.yml"]);
    assert_eq!(wrong(&report), [three]);
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report), [format!("{three} and others")]);
    // One that has its own link is not left out.
    dir.write("in/c/m.qed", MODEL)
        .write("in/c/m.attach.yml", MAPPING);
    let report = dir.links(&["b", "c"]);
    let why = "c/m.attach.yml: no model fits: it needs the name Jar and no other link to code, and has to find jar.go from its folder";
    assert_eq!(wrong(&report), [why]);
    assert_eq!(found(&report), ["b/m.qed null", "c/m.qed annotations"]);
    // Without the source, only a model in the line of folders can be meant.
    dir.write("in/a/x/m.attach.yml", &gone);
    let report = dir.links(&["a", "b"]);
    assert_eq!(wrong(&report), [""; 0]);
    let first =
        "a/m.qed mapping; a/x/m.attach.yml: the source gone.go cannot be used: it is not there";
    assert_eq!(found(&report), [first, "b/m.qed null"]);
    let report = dir.links(&["a/x", "b"]);
    let why = "a/x/m.attach.yml: no model fits: it needs the name Jar and no other link to code, and has to find gone.go from its folder";
    assert_eq!(wrong(&report), [why]);
    assert_eq!(found(&report), ["b/m.qed null"]);
    dir.write("in/c/m.attach.yml", &gone);
    let report = dir.links(&["c"]);
    let why = "c/m.attach.yml: no model fits: it needs the name Jar and no other link to code, and has to find gone.go from its folder";
    assert_eq!(wrong(&report), [why]);
    dir.write("in/c/x/m.qed", plain());
    assert_eq!(wrong(&dir.links(&["c"])), [why]);
    // Two mappings, such as for two languages, and one of them is broken.
    dir.write("in/a/n.attach.yaml", MAPPING);
    let report = dir.links(&["a"]);
    let both =
        "a/m.qed mapping; a/n.attach.yaml: a/jar.go; a/x/m.attach.yml: the source gone.go cannot be used: it is not there";
    assert_eq!(wrong(&report), [""; 0]);
    assert_eq!(found(&report), [both]);
    // A model with a mistake keeps its mapping.
    dir.write("in/a/m.qed", &plain().replace("> 0", ">"));
    let report = dir.links(&["a"]);
    let both = "a/m.qed mapping; a/n.attach.yaml: -; a/x/m.attach.yml: -";
    assert_eq!(found(&report), [both]);
}

#[test]
fn a_mapping_for_a_service() {
    let dir = Folder::new("service");
    let service =
        "model: Cookie jar\nreset: /reset\nobserve: /jar\naction.Kid.take: /take\nid: kid\n";
    let model = plain().replace("\"Jar", "\"Cookie jar");
    dir.write("in/m.qed", &model).write("in/jar.go", CODE);
    for text in [service, &service.replace("Cookie jar", "Cookie_jar")] {
        dir.write("in/s.attach.yaml", text);
        let report = dir.links(&["."]);
        assert_eq!(wrong(&report), [""; 0]);
        assert_eq!(found(&report), ["m.qed service"]);
        assert_eq!(report["models"][0]["linkError"], Value::Null);
    }
    // The code says more, in either order.
    for name in ["a", "z"] {
        let name = format!("in/{name}.attach.yaml");
        dir.write(&name, &MAPPING.replace(": Jar\ns", ": Cookie_jar\ns"));
        let report = dir.links(&["."]);
        assert!(found(&report)[0].starts_with("m.qed mapping; "));
        fs::remove_file(dir.0.join(&name)).unwrap();
    }
    // One wrong line does not make it one.
    let wrong_line = MAPPING.replace(": Take", ": /Take");
    dir.write("in/s.attach.yaml", &wrong_line);
    let report = dir.links(&["."]);
    let why = "s.attach.yaml: line 4: invalid or duplicate attachment field action.Kid.take";
    assert_eq!(wrong(&report), [why]);
    assert_eq!(found(&report), ["m.qed null"]);
    let model = dir.model(&format!("{}{}", header(&wrong_line), plain()));
    assert_eq!(model["link"], "mapping");
    let model = dir.model(&format!(
        "{}{}",
        header("model: Jar\nreset: /reset\n"),
        plain()
    ));
    assert_eq!(model["link"], "mapping");
    // Not for one that only has the same name.
    fs::remove_file(dir.0.join("in/m.qed")).unwrap();
    fs::remove_file(dir.0.join("in/s.attach.yaml")).unwrap();
    dir.write("in/far/m.qed", &plain().replace("\"Jar", "\"Cookie jar"))
        .write("in/api/s.attach.yaml", service);
    let report = dir.links(&["far", "api"]);
    assert_eq!(wrong(&report), [""; 0]);
    assert_eq!(found(&report), ["far/m.qed null"]);
    fs::remove_dir_all(dir.0.join("in/far")).unwrap();
    // Without its model it names no code, so nothing is wrong.
    dir.write("in/s.attach.yaml", service)
        .write("in/m.qed", MODEL);
    let report = dir.links(&["."]);
    assert_eq!(wrong(&report), [""; 0]);
    assert_eq!(found(&report), ["m.qed annotations"]);
}

/// They took minutes when lines were counted from the start for each action.
#[test]
fn thousands_of_actions() {
    let dir = Folder::new("thousands");
    let mut part = "model \"Part\"\nvar n: 0..1 = 0\n".to_owned();
    for i in 0..5000 {
        part += &format!("action a{i}:\n    n = 1\n");
    }
    let model = "model \"Jar\"\nuse \"part.qed\" as P\n";
    dir.write("in/part.qed", &part).write("in/m.qed", model);
    dir.write("in/jar.go", CODE);
    dir.write(
        "in/m.attach.yaml",
        "model: Jar\nsource: jar.go\nhost: Jar\naction.P.a4999: Take\n",
    );
    let start = std::time::Instant::now();
    let report = dir.links(&["."]);
    assert!(start.elapsed().as_secs() < 20);
    let actions = &report["models"][0]["mappings"][0]["actions"];
    assert_eq!(actions[4999]["code"]["method"], "Take");
    assert_eq!(actions[4999]["line"], 2);
}

#[cfg(unix)]
#[test]
fn a_mapping_names_nothing_outside() {
    use std::os::unix::fs::symlink;
    let dir = Folder::new("mapping-outside");
    dir.write("out/jar.go", CODE).write("in/m.qed", plain());
    dir.write("in/real/jar.go", CODE);
    let at = |path: &str| dir.0.join(path);
    symlink(at("out"), at("in/link")).unwrap();
    symlink(at("gone"), at("in/dead")).unwrap();
    symlink(at("in/real/jar.go"), at("out/back.go")).unwrap();
    symlink(at("out/m.yaml"), at("in/n.attach.yaml")).unwrap();
    // `..` starts where a link leads to.
    dir.write("in/real/below/x.go", "");
    symlink("real/below", at("in/near")).unwrap();
    symlink("../out/../in/real/jar.go", at("in/through.go")).unwrap();
    symlink("../gone/../in/real/jar.go", at("in/nowhere.go")).unwrap();
    symlink(
        at("in").canonicalize().unwrap().join("real/jar.go"),
        at("in/back.go"),
    )
    .unwrap();
    symlink("round.go", at("in/round.go")).unwrap();
    let absolute = at("in/real/jar.go").display().to_string();
    for (source, why) in [
        (
            "../out/jar.go",
            "the source ../out/jar.go cannot be used: it is not in the folder of `--within`",
        ),
        (
            "../gone/jar.go",
            "the source ../gone/jar.go cannot be used: it is not in the folder of `--within`",
        ),
        // Whether these work must not tell what is there.
        (
            "../out/../in/real/jar.go",
            "the source ../out/../in/real/jar.go cannot be used: it is not in the folder of `--within`",
        ),
        (
            "../gone/../in/real/jar.go",
            "the source ../gone/../in/real/jar.go cannot be used: it is not in the folder of `--within`",
        ),
        (
            "link/jar.go",
            "the source link/jar.go cannot be used: it is not in the folder of `--within`",
        ),
        (
            "dead/jar.go",
            "the source dead/jar.go cannot be used: it is not in the folder of `--within`",
        ),
        (
            "link/back.go",
            "the source link/back.go cannot be used: it is not in the folder of `--within`",
        ),
        ("real/gone.go", "the source real/gone.go cannot be used: it is not there"),
        ("real", "the source real cannot be used: it is not a file"),
        ("link/../real/jar.go", "the source link/../real/jar.go cannot be used: it is not in the folder of `--within`"),
        ("dead/../real/jar.go", "the source dead/../real/jar.go cannot be used: it is not in the folder of `--within`"),
        ("near/../jar.go", "real/jar.go"),
        ("through.go", "the source through.go cannot be used: it is not in the folder of `--within`"),
        ("nowhere.go", "the source nowhere.go cannot be used: it is not in the folder of `--within`"),
        ("back.go", "back.go"),
        ("round.go", "the source round.go cannot be used: it is not there"),
        ("./real//jar.go", "real/jar.go"),
    ] {
        dir.write("in/m.attach.yaml", &MAPPING.replace("jar.go", source));
        // The paths start at the folder, wherever it is run.
        for args in [
            ["--within", ".", "m.qed", "m.attach.yaml"],
            ["--within", "../in", "../in/m.qed", "../in/m.attach.yaml"],
        ] {
            let report = dir.links(&args);
            assert_eq!(
                found(&report),
                [format!("m.qed mapping; m.attach.yaml: {why}")],
                "{source}"
            );
        }
    }
    if !absolute.contains(|c: char| !c.is_ascii_alphanumeric() && !"/._-".contains(c)) {
        dir.write("in/m.attach.yaml", &MAPPING.replace("jar.go", &absolute));
        let report = dir.links(&["m.qed", "m.attach.yaml"]);
        assert_eq!(
            found(&report),
            ["m.qed mapping; m.attach.yaml: real/jar.go"]
        );
    }
    dir.write("out/m.yaml", MAPPING);
    let report = dir.links(&["--within", ".", "m.qed", "n.attach.yaml"]);
    let why = "n.attach.yaml: it is not in the folder of `--within`";
    assert_eq!(wrong(&report), [why]);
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

/// A model in comments, of a jar with this variable.
const COMMENTS: &str = "package jar\n\n// @qedo.model Jar Jar\n// @qedo.actor Kid count 2\n// @qedo.action Kid.take Take\n// @qedo.enabled cookies > 0\n// @qedo.ensures cookies == old(cookies) - 1\n";
const VAR: &str = "// @qedo.var cookies: 0..3 = 3\n";

fn in_comments() -> String {
    CODE.replace("package jar\n\n", &format!("{COMMENTS}{VAR}"))
}

#[test]
fn a_model_in_comments() {
    let dir = Folder::new("comments");
    let code = in_comments();
    for code in [code.clone(), code.replace('\n', "\r\n")] {
        let report = dir.write("in/a/jar.go", &code).links(&["a"]);
        assert_eq!(report["errors"], serde_json::json!([]));
        let [model] = report["models"].as_array().unwrap().as_slice() else {
            panic!("{report}")
        };
        let mut model = model.clone();
        let digest = model["digest"].take();
        assert_eq!(digest.as_str().unwrap().len(), 16);
        let text = "model \"Jar\"\n\nvar cookies: 0..3 = 3\n\nactor Kid count 2:\n    action take:\n        when cookies > 0\n        let qedoNext0 = cookies - 1\n        cookies = qedoNext0\n";
        let whole = serde_json::json!({
            "name": "Jar", "file": "a/jar.go", "line": 3, "digest": null, "reads": [],
            "text": text, "link": "comments", "mappings": [], "linkError": null,
            "fields": {"cookies": "cookies"}, "ignored": [], "errors": [],
            "actions": [{"name": "Kid.take", "line": 5, "code":
                {"file": "a/jar.go", "line": 13, "endLine": 16, "type": "Jar", "method": "Take"}}],
        });
        assert_eq!(model, whole);
        // The file can be named, too, and once is enough.
        assert_eq!(
            dir.links(&["a/jar.go", "a"])["models"]
                .as_array()
                .unwrap()
                .len(),
            1
        );
    }
    // A folder can have files that are no code.
    dir.write("in/a/notes.md", "model \"Notes\"\n")
        .write("in/a/go.mod", "module a\n");
    assert_eq!(dir.links(&["a"])["models"].as_array().unwrap().len(), 1);
    // Only a comment of its own counts.
    let text = format!("package jar\n\nconst s = `\n{COMMENTS}{VAR}`\n/*\n{COMMENTS}*/\n");
    let report = dir.write("in/a/jar.go", &text).links(&["a"]);
    assert_eq!(report["models"], serde_json::json!([]));
    assert_eq!(report["errors"], serde_json::json!([]));
}

#[test]
fn what_comments_say_about_code() {
    let dir = Folder::new("comments-code");
    let model = |text: &str| {
        let report = dir.write("in/jar.go", text).links(&["."]);
        assert_eq!(report["errors"], serde_json::json!([]));
        report["models"][0].clone()
    };
    let code = in_comments();
    let more = "// @qedo.var lit: bool = true\n// @qedo.var hot: bool = true\n// @qedo.field cookies left\n// @qedo.ignore lit\n// @qedo.ignore hot\n// @qedo.state cookies\n";
    let full = code.replace(VAR, &format!("{VAR}{more}"));
    let full = full.replace("- 1\n", "- 1\n// @qedo.unchanged lit hot\n");
    let one = model(&full);
    assert_eq!(one["errors"], serde_json::json!([]));
    assert_eq!(one["fields"], serde_json::json!({"cookies": "left"}));
    assert_eq!(one["ignored"], serde_json::json!(["hot", "lit"]));
    assert_eq!(one["actions"][0]["code"]["method"], "Take");
    for (from, to, why) in [
        (
            "field cookies left",
            "field cookies",
            "invalid directive: field cookies",
        ),
        (
            "field cookies left",
            "field crumbs left",
            "the model has no variable crumbs",
        ),
        (
            "ignore lit",
            "ignore crumbs",
            "the model has no variable crumbs",
        ),
        (
            "state cookies",
            "state cookies\n// @qedo.state lit",
            "invalid or duplicate directive state",
        ),
    ] {
        let one = model(&full.replace(from, to));
        assert_eq!(unlinked(&one), why);
        assert_eq!(one["actions"], serde_json::json!([]));
    }
    for (from, to, why) in [
        ("Kid.take Take", "Kid.take", "the comment names no method"),
        ("Kid.take Take", "Kid.take Grab", "missing method Jar.Grab"),
        ("Jar Jar", "Jar Box", "missing host Box for Kid.take"),
        (
            "field",
            "reset Clear\n// @qedo.field",
            "missing method Jar.Clear",
        ),
    ] {
        let one = model(&full.replace(from, to));
        assert_eq!(one["actions"][0]["error"], why);
        assert_eq!(one["linkError"], Value::Null);
    }
    // A type that a part has, too.
    dir.write(
        "in/b/jar.go",
        "package b\n\n// @qedo.part Jar\ntype Jar struct{}\n",
    );
    let one = model(&code);
    let why = "ambiguous host Jar in jar.go and b/jar.go";
    assert_eq!(one["actions"][0]["error"], why);
    dir.write("in/b/jar.go", "package b\n");
    // Without a type, the model says nothing about code.
    let one = model(&code.replace("Jar Jar", "Jar"));
    assert_eq!(one["link"], Value::Null);
    assert_eq!(one["actions"], serde_json::json!([]));
    assert_eq!(one["errors"], serde_json::json!([]));
}

/// The models in comments: file, line, what they read, and their mistakes. Then
/// the errors of the report.
fn told(report: &Value) -> Vec<String> {
    let models = report["models"].as_array().unwrap().iter().map(|model| {
        format!(
            "{}:{} {} {}",
            model["file"].as_str().unwrap(),
            model["line"],
            texts(&model["reads"]).join(" "),
            texts(&model["errors"]).join(" ")
        )
    });
    models.chain(wrong(report)).collect()
}

#[test]
fn a_model_in_several_files() {
    let dir = Folder::new("parts");
    let part = format!("package jar\n\n// @qedo.part Jar\n{VAR}");
    let root = format!("{COMMENTS}{}", CODE.replace("package jar\n", ""));
    let include =
        |file: &str| root.replace("Jar Jar", &format!("Jar Jar\n// @qedo.include {file}"));
    dir.write("in/a/jar.go", &root)
        .write("in/a/deep/part.go", &part);
    assert_eq!(told(&dir.links(&["."])), ["a/jar.go:3 a/deep/part.go "]);
    // The nearest one gets it.
    dir.write("in/jar.go", &in_comments());
    assert_eq!(
        told(&dir.links(&["."])),
        ["a/jar.go:3 a/deep/part.go ", "jar.go:3  "]
    );
    // One that names its parts gets only those.
    dir.write("in/a/jar.go", &include("other.go"))
        .write("in/a/other.go", &part);
    fs::remove_file(dir.0.join("in/jar.go")).unwrap();
    let lost = "line 3: the part Jar has no model: no model includes this file or is in its folder or above it";
    let both = [
        "a/jar.go:3 a/other.go ".to_owned(),
        "a/deep/part.go: line 3: the part Jar has no model: the one in this folder or above names other files".to_owned(),
    ];
    assert_eq!(told(&dir.links(&["."])), both);
    // Also if the command does not name it.
    assert_eq!(told(&dir.links(&["a/jar.go"])), both[..1]);
    assert_eq!(
        told(&dir.links(&["a/other.go"])),
        [format!("a/other.go: {lost}")]
    );
    // One for another language is not the same model.
    dir.write("in/a/deep/part.go", "package deep\n")
        .write("in/a/part.rs", &part[13..]);
    assert_eq!(
        told(&dir.links(&["a"]))[1..],
        [format!("a/part.rs: {}", lost.replace("line 3", "line 1"))]
    );
    fs::remove_file(dir.0.join("in/a/part.rs")).unwrap();
    // Two that could have it.
    dir.write("in/a/jar.go", &root).write("in/a/jam.go", &root);
    let report = told(&dir.links(&["a"]));
    assert_eq!(report.len(), 3);
    assert!(report[2].ends_with("several models of one folder have the name"));
    // An action in another file.
    fs::remove_file(dir.0.join("in/a/jam.go")).unwrap();
    let (vars, action) = COMMENTS.split_once("// @qedo.actor").unwrap();
    let action = format!("package jar\n\n// @qedo.part Jar\n// @qedo.actor{action}");
    dir.write("in/a/other.go", &action).write(
        "in/a/jar.go",
        &format!("{vars}{VAR}\ntype Jar struct{{}}\nfunc (j Jar) Take() {{}}\n"),
    );
    let report = dir.links(&["a"]);
    let one = &report["models"][0]["actions"][0];
    assert_eq!(
        (&one["file"], &one["line"]),
        (&"a/other.go".into(), &5.into())
    );
    assert_eq!(one["code"]["file"], "a/jar.go");
}

#[test]
fn mistakes_in_comments_hide_nothing() {
    let dir = Folder::new("comments-wrong");
    let good = format!("// @qedo.model Good\n{VAR}// @qedo.action a\n// @qedo.enabled true\n// @qedo.unchanged cookies\n");
    for (bad, told_too) in [
        (
            "// @qedo.model 1\n// @qedo.what\n",
            "a.go: line 3: invalid project header",
        ),
        ("// @qedo.part\n", "a.go: line 3: invalid project header"),
        (
            "// @qedo.model Bad\n// @qedo.var x\n",
            "a.go:3  a.go:4: expected name: type = initial",
        ),
        (
            "// @qedo.model Bad\n// @qedo.include ../x.go\n",
            "a.go:3  a.go:4: expected a relative include of the same language",
        ),
        (
            "// @qedo.model Bad\n// @qedo.include x.go\n",
            "a.go:3  a.go:3: expected a unique @qedo.part Bad in x.go",
        ),
        (
            "// @qedo.model Bad B\n// @qedo.include x.go\n",
            "a.go:3  a.go:4: expected a unique @qedo.part Bad in x.go",
        ),
        (
            "// @qedo.model Bad\n// @qedo.what a\n// @qedo.var x: bool = true\n",
            "a.go:3  a.go:4: unknown, malformed or duplicate directive what",
        ),
    ] {
        let line = 3 + bad.lines().count();
        dir.write("in/a.go", &format!("package a\n\n{bad}{good}"));
        let mut both = told(&dir.links(&["."]));
        let at = both.iter().position(|one| *one == format!("a.go:{line}  "));
        both.remove(at.unwrap_or_else(|| panic!("{both:?}")));
        let told_too = told_too.replace(
            "a.go:3  a.go:3: expected a unique",
            "a.go:3  a.go:4: expected a unique",
        );
        assert_eq!(both, [told_too]);
    }
    // A mistake in one `include` leaves the model its other parts.
    dir.write(
        "in/a.go",
        "package a\n\n// @qedo.model Bad\n// @qedo.include ../x.go\n",
    );
    dir.write("in/b.go", &format!("package a\n// @qedo.part Bad\n{VAR}"));
    let why = "a.go:3 b.go a.go:4: expected a relative include of the same language";
    assert_eq!(told(&dir.links(&["."])), [why]);
    dir.write("in/a.go", "package a\n// @qedo.state x\n");
    dir.write("in/b.go", "package a\n// @qedo.yield x\n");
    assert_eq!(
        told(&dir.links(&["."])),
        ["a.go: missing @qedo.model or @qedo.part"]
    );
}

/// They say where the code of a model in a `.qed` file is, but not where that file is.
#[test]
fn comments_without_a_model_of_their_own() {
    let dir = Folder::new("comments-only");
    let code = CODE.replace(
        "\n\n",
        "\n\n// @qedo.model Jar Jar\n// @qedo.action Kid.take Take\n",
    );
    dir.write("in/jar.go", &code).write("in/jar.qed", plain());
    let report = dir.links(&["."]);
    assert_eq!(told(&report), ["jar.qed:1  "]);
    assert_eq!(report["models"][0]["link"], Value::Null);
}

#[test]
fn the_digest_of_a_model_in_comments() {
    let dir = Folder::new("comments-digest");
    let digest = |file: &str, code: &str| {
        let report = dir.write(file, code).links(&["."]);
        fs::remove_file(dir.0.join(file)).unwrap();
        report["models"][0]["digest"].clone()
    };
    let code = in_comments();
    let first = digest("in/jar.go", &code);
    for (from, to, same) in [
        ("j.cookies--", "j.cookies -= 1 // eat", true),
        (
            "\tj.cookies--",
            "\t// @qedo.commit t \"x\" 1 Kid.take\n\tj.cookies--",
            true,
        ),
        ("cookies > 0", "cookies > 1", false),
        ("Kid.take Take", "Kid.take Grab", false),
        ("Jar Jar", "Jar Box", false),
    ] {
        assert_ne!(code, code.replace(from, to));
        assert_eq!(
            first == digest("in/jar.go", &code.replace(from, to)),
            same,
            "{to}"
        );
    }
    assert_eq!(first, digest("in/far/jam.go", &code));
}

#[test]
fn comments_name_nothing_outside() {
    let dir = Folder::new("comments-out");
    let part = format!("package jar\n\n// @qedo.part Jar\n{VAR}");
    dir.write("part.go", &part).write("jar.go", &in_comments());
    let root = COMMENTS.replace("Jar Jar", "Jar Jar\n// @qedo.include sub/part.go");
    dir.write("in/jar.go", &root).write("sub/part.go", &part);
    #[cfg(unix)]
    std::os::unix::fs::symlink("../sub", dir.0.join("in/sub")).unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink("../jar.go", dir.0.join("in/link.go")).unwrap();
    #[cfg(unix)]
    assert_eq!(
        told(&dir.links(&["--within", ".", "."])),
        ["jar.go:3  jar.go:4: symlink in include path"]
    );
    let closed = |file: &str| {
        let report = dir.links(&["--within", ".", file]);
        assert_eq!(report["models"], serde_json::json!([]));
        wrong(&report)[0].clone()
    };
    for file in ["../jar.go", "../none.go", "../none/jar.go", "none.go"] {
        assert!(
            closed(file).ends_with("it is not in the folder of `--within`"),
            "{file}"
        );
    }
    #[cfg(unix)]
    assert!(closed("link.go").ends_with("it is not in the folder of `--within`"));
    assert_eq!(
        dir.links(&["../jar.go"])["models"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
}

#[test]
fn long_code_and_long_comments() {
    let dir = Folder::new("comments-long");
    let report = |text: &str| told(&dir.write("in/a.go", text).links(&["."]));
    let long = format!("package a\n{}", "// x\n".repeat(220_000));
    assert!(report(&long).is_empty());
    // The mark can lie across two parts of what is read at once.
    for at in (1 << 16) - 10..(1 << 16) + 2 {
        let text = format!("package a\n{}\n// @qedo.state x\n", " ".repeat(at - 11));
        assert_eq!(
            report(&text),
            ["a.go: missing @qedo.model or @qedo.part"],
            "{at}"
        );
    }
    assert_eq!(
        report(&format!("{long}// @qedo.state x\n")),
        ["a.go: it is longer than 1 MB"]
    );
    fs::write(dir.0.join("in/a.go"), b"package a\n// \xff\n").unwrap();
    assert!(told(&dir.links(&["."])).is_empty());
    fs::write(
        dir.0.join("in/a.go"),
        b"package a\n// \xff\n// @qedo.state x\n",
    )
    .unwrap();
    assert_eq!(told(&dir.links(&["."])).len(), 1);
    // As many parts as may be, and one more.
    let part = "package a\n// @qedo.part Jar\n";
    let root = format!("{COMMENTS}{VAR}");
    dir.write("in/a.go", &root);
    for i in 0..256 {
        dir.write(&format!("in/p{i}.go"), part);
    }
    let model = |report: Value| report["models"][0]["errors"].clone();
    assert_eq!(model(dir.links(&["."])), serde_json::json!([]));
    dir.write("in/q.go", part);
    let many = serde_json::json!(["the model reads too many files"]);
    assert_eq!(model(dir.links(&["."])), many);
    let includes: String = (0..256)
        .map(|i| format!("// @qedo.include p{i}.go\n"))
        .collect();
    dir.write("in/a.go", &format!("{root}{includes}"));
    assert_eq!(model(dir.links(&["."])), serde_json::json!([]));
    dir.write(
        "in/a.go",
        &format!("{root}{includes}// @qedo.include q.go\n"),
    );
    assert_eq!(model(dir.links(&["."])), many);
    // Together longer than one file may be.
    let long = format!("// @qedo.invariant \"{}\": true\n", "x".repeat(600_000));
    dir.write("in/a.go", &format!("{root}// @qedo.include p0.go\n{long}"));
    assert_eq!(model(dir.links(&["."])), serde_json::json!([]));
    dir.write(
        "in/p0.go",
        &format!("{part}{}", long.replace("xx\"", "xy\"")),
    );
    assert_eq!(model(dir.links(&["."])), many);
}

#[test]
fn models_in_comments_of_each_language() {
    let dir = Folder::new("comments-languages");
    let rules = COMMENTS.split_once("\n\n").unwrap().1;
    for (file, before, code, method) in [
        ("a.go", "package a\n", "type Jar struct{ cookies int }\n\nfunc (j *Jar) Take() {\n\tj.cookies--\n}\n", "Take"),
        ("a.rs", "use std::fmt;\n", "struct Jar { cookies: i32 }\nimpl Jar {\n    fn take(&mut self) {\n        self.cookies -= 1\n    }\n}\n", "take"),
        ("a.kt", "package a\n", "class Jar(var cookies: Int) {\n\n    fun take() {\n        cookies -= 1\n    }\n}\n", "take"),
        ("a.ts", "import x from './x'\n", "export class Jar {\n    cookies = 3\n    take() {\n        this.cookies--\n    }\n}\n", "take"),
        ("A.java", "package a;\n", "class Jar {\n    int cookies = 3;\n    void take() {\n        cookies--;\n    }\n}\n", "take"),
    ] {
        let rules = rules.replace(" Take\n", &format!(" {method}\n"));
        let text = format!("{before}{rules}{VAR}{code}");
        let report = dir.write(&format!("in/{file}"), &text).links(&[file]);
        assert_eq!(told(&report), [format!("{file}:2  ")]);
        let one = &report["models"][0]["actions"][0];
        assert_eq!(one["line"], 4);
        let there = serde_json::json!({"file": file, "line": 10, "endLine": 12, "type": "Jar", "method": method});
        assert_eq!(one["code"], there, "{file}");
    }
}

/// The parser finds no comments after some code that it does not know.
#[test]
fn comments_in_code_that_cannot_be_parsed() {
    let dir = Folder::new("comments-parse");
    let rules = in_comments()
        .split_once("\n\n")
        .unwrap()
        .1
        .split_once("\ntype")
        .unwrap()
        .0
        .to_owned();
    let new = "fun f(a: Any) = when (a) {\n    is String if a.length > 1 -> 1\n    else -> 2\n}\n";
    let lost = "Qedo cannot parse the code of this file, and may miss comments from here on";
    dir.write("in/a.kt", &format!("package a\n{new}{rules}"));
    assert_eq!(told(&dir.links(&["."])), [format!("a.kt: line 6: {lost}")]);
    // What it finds stays, and other code that it does not know does no harm.
    let more = rules.replace("Jar", "Jam");
    dir.write("in/a.kt", &format!("package a\n{rules}\n{new}{more}"));
    let report = told(&dir.links(&["."]));
    assert_eq!((report.len(), &*report[0]), (2, "a.kt:2  "));
    assert!(report[1].ends_with(lost));
    dir.write("in/a.kt", &format!("package a\n{rules}\n{new}"));
    assert_eq!(told(&dir.links(&["."])), ["a.kt:2  "]);
}

#[test]
fn a_part_whose_model_is_gone_breaks_no_other() {
    let dir = Folder::new("parts-gone");
    let part = format!("package jar\n\n// @qedo.part Jar\n{VAR}");
    dir.write("in/jar.go", &in_comments())
        .write("in/sub/part.go", &part);
    let lost = |why: &str| {
        format!("sub/part.go: line 3: the part Jar is left out of the model in jar.go: {why}")
    };
    let complete = lost("sub/part.go:4: invalid or duplicate variable cookies");
    dir.write("in/sub/jar.go", COMMENTS);
    assert_eq!(
        told(&dir.links(&["."])),
        ["jar.go:3  ", "sub/jar.go:3 sub/part.go "]
    );
    for (name, more) in [
        ("Jar-2", vec!["sub/jar.go: line 3: invalid project header"]),
        ("Jam", vec![]),
    ] {
        let other = COMMENTS.replace("Jar Jar", &format!("{name} Jar"));
        let report = told(&dir.write("in/sub/jar.go", &other).links(&["."]));
        assert_eq!(report[0], "jar.go:3  ");
        assert!(report.contains(&complete), "{report:?}");
        assert!(
            more.iter().all(|one| report.iter().any(|two| one == two)),
            "{report:?}"
        );
    }
    fs::remove_file(dir.0.join("in/sub/jar.go")).unwrap();
    assert_eq!(
        told(&dir.links(&["."])),
        ["jar.go:3  ".to_owned(), complete]
    );
    // If the model is wrong without it too, it may be its own.
    let bad = in_comments().replace("cookies > 0", "crumbs > 0");
    dir.write("in/jar.go", &bad);
    let report = told(&dir.links(&["."]));
    assert_eq!(report.len(), 1);
    assert!(
        report[0].starts_with("jar.go:3 sub/part.go sub/part.go:4: invalid or duplicate"),
        "{report:?}"
    );
    // One beside it is its own in any case.
    dir.write("in/jar.go", &in_comments())
        .write("in/part.go", &part);
    fs::remove_file(dir.0.join("in/sub/part.go")).unwrap();
    let report = told(&dir.links(&["."]));
    assert!(
        report[0].starts_with("jar.go:3 part.go part.go:4: invalid or duplicate"),
        "{report:?}"
    );
}

/// Comments that only name code for a `.qed` file take no parts from a model beside them.
#[test]
fn parts_beside_comments_that_only_name_code() {
    let dir = Folder::new("parts-doubtful");
    let part = format!("package jar\n\n// @qedo.part Jar\n{VAR}");
    let names = "package jar\n// @qedo.model Jar Jar\n// @qedo.action Kid.take Take\n";
    dir.write("in/a/jar.go", COMMENTS)
        .write("in/a/sub/part.go", &part);
    dir.write("in/a/names.go", names);
    assert_eq!(told(&dir.links(&["."])), ["a/jar.go:3 a/sub/part.go "]);
    fs::remove_file(dir.0.join("in/a/names.go")).unwrap();
    // Its rules can all be in the parts.
    let rules = COMMENTS.split_once("// @qedo.actor").unwrap().1;
    dir.write("in/a/sub/part.go", &format!("{part}// @qedo.actor{rules}"));
    dir.write(
        "in/a/jar.go",
        "package jar\n// @qedo.model Jar Jar\n// @qedo.state cookies\n",
    );
    assert_eq!(told(&dir.links(&["."])), ["a/jar.go:2 a/sub/part.go "]);
}

#[test]
fn mistakes_in_comments_that_only_name_code() {
    let dir = Folder::new("comments-names");
    let report = |text: &str| {
        told(
            &dir.write("in/a.go", &format!("package a\n{text}"))
                .links(&["."]),
        )
    };
    let head = "// @qedo.model Jar Jar\n";
    let all = "// @qedo.package a\n// @qedo.state c\n// @qedo.reset R\n// @qedo.observe O\n// @qedo.field c d\n// @qedo.ignore e\n// @qedo.action a A\n// @qedo.yield t \"x\"\n// @qedo.commit t \"x\" 1 a\n";
    assert!(report(&format!("{head}{all}")).is_empty());
    let missing = "inline model requires model, var and action directives";
    for (text, why) in [
        (
            "// @qedo.model Jar Jar\n// @qedo.acton a A\n",
            "a.go:2  a.go:3: unknown, malformed or duplicate directive acton",
        ),
        (
            "// @qedo.model Jar Jar Jar\n",
            "a.go:2  a.go:2: unknown, malformed or duplicate directive model",
        ),
        ("// @qedo.model Jar\n", &format!("a.go:2  {missing}")),
        (
            "// @qedo.model Jar Jar\n// @qedo.action a\n",
            &format!(
                "a.go:2  {}",
                "a.go:3: a needs enabled (use true if unconditional)"
            ),
        ),
        (
            "// @qedo.model Jar Jar\n// @qedo.state c\n// @qedo.state d\n",
            "a.go: line 2: invalid or duplicate directive state",
        ),
        (
            "// @qedo.model Jar a.Jar\n// @qedo.state c\n",
            "a.go: line 2: invalid or duplicate directive host",
        ),
    ] {
        let report = report(text);
        assert_eq!(report.len(), 1, "{text}");
        assert!(
            report[0] == *why || text.ends_with("action a\n"),
            "{report:?}"
        );
    }
    // Parts that are there, not there, or twice.
    let root = format!("{head}// @qedo.include p.go\n// @qedo.include q.go\n// @qedo.state c\n");
    let part = "package a\n// @qedo.part Jar\n// @qedo.reset R\n";
    dir.write("in/p.go", part)
        .write("in/q.go", "package a\n// @qedo.part Jar\n");
    assert!(report(&root).is_empty());
    let why = |file: &str| format!("expected a unique @qedo.part Jar in {file}");
    dir.write("in/q.go", "package a\n");
    assert!(report(&root)[0].ends_with(&why("q.go")));
    dir.write("in/q.go", "package a\n// @qedo.part Jar\n");
    dir.write(
        "in/p.go",
        &format!("{part}{}", part.replace("package a\n", "")),
    );
    assert!(report(&root)[0].ends_with(&why("p.go")));
}

#[test]
fn many_models_with_one_long_part() {
    let dir = Folder::new("comments-many");
    let label = "x".repeat(900_000);
    let part = format!("package a\n// @qedo.part Jar\n{VAR}// @qedo.action a\n// @qedo.enabled true\n// @qedo.unchanged cookies\n// @qedo.invariant \"{label}\": true\n");
    dir.write("in/p.go", &part);
    let root = "// @qedo.model Jar\n// @qedo.include p.go\n";
    let report = dir
        .write("in/a.go", &format!("package a\n{}", root.repeat(30)))
        .links(&["."]);
    let errors = report["models"]
        .as_array()
        .unwrap()
        .iter()
        .map(|model| texts(&model["errors"]).join(""));
    let errors: Vec<_> = errors.collect();
    assert_eq!(errors.len(), 30);
    assert_eq!(errors.iter().filter(|why| why.is_empty()).count(), 18);
    assert_eq!(errors[29], "the models in comments are too long together");
    // Thousands of parts of one name in the file.
    let parts = format!("package a\n{}", "// @qedo.part Jar\n".repeat(30_000));
    dir.write("in/p.go", &parts)
        .write("in/a.go", &format!("package a\n{}", root.repeat(3_000)));
    assert_eq!(dir.links(&["."])["models"].as_array().unwrap().len(), 3_000);
    // Each file that a model includes has one, also if it includes too many.
    let includes: String = (0..300)
        .map(|i| format!("// @qedo.include p{i}.go\n"))
        .collect();
    dir.write(
        "in/a.go",
        &format!("package a\n// @qedo.model Jar\n{includes}"),
    )
    .write("in/p.go", "package a\n");
    for i in 0..300 {
        dir.write(&format!("in/p{i}.go"), "package a\n// @qedo.part Jar\n");
    }
    let report = dir.links(&["."]);
    assert_eq!(
        texts(&report["models"][0]["errors"]),
        ["the model reads too many files"]
    );
    assert_eq!(report["errors"], serde_json::json!([]));
}

/// Whether two links to the outside lead to one file, or anywhere.
#[test]
#[cfg(unix)]
fn what_is_outside_does_not_show() {
    let dir = Folder::new("outside-same");
    dir.write("x.go", "package x\n").write("sub/x.qed", MODEL);
    let report = |to: &str| {
        for name in ["l.go", "m.go"] {
            let _ = fs::remove_file(dir.0.join("in").join(name));
            std::os::unix::fs::symlink(to, dir.0.join("in").join(name)).unwrap();
        }
        dir.write("in/z.qed", "")
            .links(&["--within", ".", "z.qed", "l.go", "m.go"])
            .to_string()
    };
    assert_eq!(report("../x.go"), report("../none.go"));
    assert_eq!(report("../x.go"), report("../sub"));
    // Through a folder outside and back.
    dir.write("in/a.go", &in_comments());
    assert_eq!(report("../sub/../in/a.go"), report("../none/../in/a.go"));
    assert_eq!(
        report("a.go"),
        report(
            dir.0
                .canonicalize()
                .unwrap()
                .join("in/a.go")
                .to_str()
                .unwrap()
        )
    );
    let named = |file: &str| {
        dir.links(&["--within", ".", file])["models"]
            .as_array()
            .unwrap()
            .len()
    };
    let own = dir.0.join("in/a.go");
    assert_eq!(
        [
            named("../in/a.go"),
            named("a.go"),
            named("./l.go"),
            named(own.to_str().unwrap())
        ],
        [1; 4]
    );
}

/// A model that is nearer than another keeps the parts there from it, also if it
/// does not take them.
#[test]
fn a_part_goes_to_no_model_further_up() {
    let dir = Folder::new("parts-near");
    let more = "package jar\n// @qedo.part Jar\n// @qedo.field cookies count\n// @qedo.action more Take\n// @qedo.enabled true\n// @qedo.unchanged cookies\n";
    dir.write("in/jar.go", &in_comments())
        .write("in/sub/more.go", more);
    dir.write(
        "in/sub/part.go",
        &format!("package jar\n// @qedo.part Jar\n{VAR}"),
    );
    let report = |text: &str| {
        let report = dir.write("in/sub/jar.go", text).links(&["."]);
        let told = told(&report);
        assert_eq!(told[0], "jar.go:3  ");
        assert_eq!(report["models"][0]["fields"]["cookies"], "cookies");
        told[1..].to_vec()
    };
    let include = COMMENTS.replace("Jar Jar\n", "Jar Jar\n// @qedo.include part.go\n");
    let why = "sub/more.go: line 2: the part Jar has no model: the one in this folder or above names other files";
    assert_eq!(report(&include), ["sub/jar.go:3 sub/part.go ", why]);
    let wrong = include.replace("part.go", "../part.go");
    let why = "sub/jar.go:3 sub/more.go sub/part.go sub/jar.go:4: expected a relative include of the same language";
    assert_eq!(report(&wrong), [why]);
    let names = "package jar\n// @qedo.model Jar Jar\n// @qedo.state cookies\n";
    assert_eq!(report(names), ["sub/jar.go:2 sub/more.go sub/part.go "]);
}

/// Of the parts below, only those with a mistake are left out.
#[test]
fn a_mistake_in_a_part_below() {
    let dir = Folder::new("parts-below");
    let action = |name: &str| {
        format!("package jar\n// @qedo.part Jar\n// @qedo.action {name} Take\n// @qedo.enabled true\n// @qedo.ensures cookies == 0\n")
    };
    let var = format!("package jar\n// @qedo.part Jar\n{VAR}");
    dir.write("in/jar.go", COMMENTS)
        .write("in/lib/good.go", &action("good"));
    dir.write("in/lib/var.go", &var)
        .write("in/lib/typo.go", &action("typo").replace("== 0", "= 0"));
    dir.write("in/old/part.go", &var);
    let report = dir.links(&["."]);
    let left = |file: &str, why: &str| {
        format!("{file}: line 2: the part Jar is left out of the model in jar.go: {file}:{why}")
    };
    let expected = [
        "jar.go:3 lib/good.go lib/var.go ".to_owned(),
        left("old/part.go", "3: invalid or duplicate variable cookies"),
        left("lib/typo.go", "5: expected variable == expression"),
    ];
    assert_eq!(told(&report), expected);
    assert!(report["models"][0]["text"]
        .as_str()
        .unwrap()
        .contains("action good"));
    // Not more than ten, and then the first reason counts.
    for i in 0..8 {
        dir.write(&format!("in/old/more{i}.go"), &var);
    }
    let ten = told(&dir.links(&["."]));
    assert!(ten.len() == 11 && ten[0] == expected[0], "{ten:?}");
    dir.write("in/old/more8.go", &var);
    let report = told(&dir.links(&["."]));
    assert_eq!(report.len(), 1);
    assert!(
        report[0].contains("lib/good.go lib/typo.go lib/var.go")
            && report[0].ends_with("invalid or duplicate variable cookies"),
        "{report:?}"
    );
}

#[test]
fn long_names_and_deep_folders() {
    let dir = Folder::new("comments-size");
    let size = |text: &str| dir.write("in/a.go", text).links(&["."]).to_string().len();
    let actions = |method: &str| -> String {
        (0..500).map(|i| format!("// @qedo.action a{i}{method}\n// @qedo.enabled true\n// @qedo.ensures cookies == 0\n")).collect()
    };
    // What the text of the model calls its own names.
    let long = format!("qedoNext{}", "X".repeat(100_000));
    let text = format!("package a\n// @qedo.model Jar\n{VAR}// @qedo.action {long}\n// @qedo.enabled true\n// @qedo.unchanged cookies\n{}", actions(""));
    assert!(size(&text) < 500_000);
    // The type of all actions.
    let long = "H".repeat(100_000);
    for (host, more) in [(&*long, ""), ("Jar", "reset"), ("Jar", "observe")] {
        let more = match more {
            "" => String::new(),
            more => format!("// @qedo.{more} {long}\n"),
        };
        let text = format!(
            "package a\n// @qedo.model Jar {host}\n{VAR}{more}{}",
            actions(" T")
        );
        assert!(size(&text) < 500_000);
        let model = &dir.links(&["."])["models"][0];
        assert!(unlinked(model).ends_with("is too long"));
    }
    let most = "H".repeat(1000);
    let short = |host: &str| {
        format!(
            "package a\n// @qedo.model Jar {host}\n{VAR}{}",
            actions(" T")
        )
    };
    size(&short(&most));
    assert_eq!(dir.links(&["."])["models"][0]["linkError"], Value::Null);
    size(&short(&format!("{most}H")));
    assert_eq!(
        unlinked(&dir.links(&["."])["models"][0]),
        "the name for host is too long"
    );
    // The same with annotations.
    fs::remove_file(dir.0.join("in/a.go")).unwrap();
    let bound = MODEL.replace("@location", &format!("@bind(\"{most}\")\n@location"));
    dir.write("in/jar.go", CODE);
    assert_eq!(dir.model(&bound)["linkError"], Value::Null);
    let bound = bound.replace(&most, &format!("{most}H"));
    assert_eq!(
        unlinked(&dir.model(&bound)),
        "a name in an annotation is too long"
    );
    let named = MODEL.replace("\"Jar\"", &format!("\"{most}\""));
    assert_eq!(dir.model(&named)["linkError"], Value::Null);
    let named = named.replace(&most, &format!("{most}H"));
    assert_eq!(
        unlinked(&dir.model(&named)),
        "the name of the model is too long for a type"
    );
    // Many mistakes in one file, deep down.
    let deep = "p/".repeat(300);
    for (line, last) in [("// @qedo.part 1\n", "line 101: invalid project header, and more from here on"), ("// @qedo.part M\n", "line 2: the part M has no model: no model includes this file or is in its folder or above it")] {
        dir.write(&format!("in/{deep}a.go"), &format!("package a\n{}", line.repeat(50_000)));
        let report = wrong(&dir.links(&["p"]));
        assert_eq!(report.last().unwrap(), &format!("{deep}a.go: {last}"));
    }
    let parts: String = (0..200).map(|i| format!("// @qedo.part M{i}\n")).collect();
    dir.write(&format!("in/{deep}a.go"), &format!("package a\n{parts}"));
    let report = wrong(&dir.links(&["p"]));
    assert_eq!(report.len(), 100);
    assert_eq!(
        report[99],
        format!("{deep}a.go: line 101: more parts from here on have no model")
    );
}

#[test]
fn names_that_the_text_does_not_use() {
    let dir = Folder::new("comments-fresh");
    let used = |names: &[&str]| {
        let vars: String = names
            .iter()
            .map(|name| format!("// @qedo.var {name}: bool = true\n"))
            .collect();
        let rules = format!("// @qedo.action a\n// @qedo.enabled true\n// @qedo.unchanged {}\n// @qedo.ensures x == 1\n", names.join(" "));
        let report = dir
            .write(
                "in/a.go",
                &format!("package a\n// @qedo.model M\n// @qedo.var x: 0..1 = 0\n{vars}{rules}"),
            )
            .links(&["."]);
        assert_eq!(told(&report), ["a.go:2  "]);
        let text = report["models"][0]["text"].as_str().unwrap();
        text.split_once("let ")
            .unwrap()
            .1
            .split_once(" =")
            .unwrap()
            .0
            .to_owned()
    };
    assert_eq!(used(&["y"]), "qedoNext0");
    assert_eq!(used(&["qedoNext"]), "qedoNextX0");
    assert_eq!(used(&["qedoNextXX"]), "qedoNextXXX0");
    assert_eq!(used(&["qedoNextXXX"]), "qedoNext0_0");
    assert_eq!(
        used(&["qedoNextXXX", "qedoNext0_9", "qedoNext1_"]),
        "qedoNext2_0"
    );
}

/// A mark of the encoding, and a file that is named and included.
#[test]
fn a_mark_of_the_encoding_and_a_file_twice() {
    let dir = Folder::new("comments-mark");
    let rules = in_comments()
        .split_once("\n\n")
        .unwrap()
        .1
        .split_once("\ntype")
        .unwrap()
        .0
        .to_owned();
    dir.write("in/a.rs", &format!("\u{feff}{rules}\nstruct Jar {{}}\n"));
    assert_eq!(told(&dir.links(&["."])), ["a.rs:1  "]);
    fs::remove_file(dir.0.join("in/a.rs")).unwrap();
    dir.write(
        "in/a.go",
        "package a\n// @qedo.model M\n// @qedo.include p.go\n",
    );
    dir.write(
        "in/p.go",
        &format!("package a\n// @qedo.part M\n{}", "// x\n".repeat(220_000)),
    );
    let report = told(&dir.links(&["."]));
    assert_eq!(report[1..], ["p.go: it is longer than 1 MB"]);
}
