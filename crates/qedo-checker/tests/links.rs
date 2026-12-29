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
        assert_eq!(model["fields"]["cookies"], "cookies");
        assert!(model.get("text").is_none());
        let take = serde_json::json!([{
            "name": "Kid.take", "line": 7,
            "code": {"file": "jar.go", "line": 7, "type": "Jar", "method": "Take"},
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
    assert!(texts(&models[1]["errors"])[0].contains("no type named `Foo`"));
    assert!(texts(&models[2]["errors"])[0].contains("gone.go"));
    assert!(models[3]["actions"][0]["code"].is_object());
    assert_eq!(models[4]["name"], Value::Null);
    assert_eq!(models[4]["line"], 1);
    let errors = report["errors"].as_array().unwrap();
    let files: Vec<_> = errors.iter().map(|e| e["file"].as_str().unwrap()).collect();
    assert_eq!(files, ["f.qed", "g.qed"]);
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
    assert_eq!(model["actions"], serde_json::json!([]));
    let broken = dir.model(&mapped.replace("# @qedo.end\n", ""));
    assert_eq!(broken["link"], "mapping");
    assert_eq!(texts(&broken["errors"]), ["missing # @qedo.end"]);
    let both = dir.model(&mapped.replace("model \"Jar\"", "@location(\"jar.go\")\nmodel \"Jar\""));
    assert!(texts(&both["errors"])[0].contains("cannot combine"));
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
    dir.write("in/lib/deep.qed", "model \"Deep\"\ndef one = 3\n");
    assert_ne!(dir.model(text)["digest"], first["digest"]);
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
    let why = "cannot read ../secret.txt: it is outside of the folder of `--within`";
    assert_eq!(texts(&models[0]["errors"]), [why]);
    assert_eq!(models[0]["reads"], serde_json::json!([]));
    assert_eq!(models[1]["errors"].as_array().unwrap().len(), 1);
    assert_eq!(models[1]["actions"], serde_json::json!([]));
    assert_eq!(report["errors"].as_array().unwrap().len(), 1);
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
    for model in models {
        assert_eq!(model["errors"].as_array().unwrap().len(), 1, "{model}");
        assert_eq!(model["actions"], serde_json::json!([]));
    }
    // By the name of the link, which tells nothing of where it leads.
    assert_eq!(report["errors"][0]["file"], "text.qed");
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
