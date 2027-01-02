//! `qedo import --tla`: the files that it reads and writes, and what it says. What a model becomes is
//! tested in the crate `qedo-tla`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

const BANK: &str = "---- MODULE Bank ----\r
EXTENDS Money\r
VARIABLE x\r
Init == x = 0\r
Next == x' = Other(x)\r
Small == x < 2\r
====\r
";
const MONEY: &str = "---- MODULE Money ----\nEXTENDS Integers\nOther(n) == 1 - n\n====\n";
const CONFIG: &str = "\u{feff}INIT Init\nNEXT Next\nINVARIANT Small\n";

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Folder {
        let name = format!("qedo-import-{}-{name}", std::process::id());
        let folder = Folder(std::env::temp_dir().join(name));
        fs::create_dir_all(folder.0.join("shared")).unwrap();
        folder.write("Bank.tla", BANK);
        folder.write("Bank.cfg", CONFIG);
        folder.write("shared/Money.tla", MONEY);
        folder
    }

    fn write(&self, name: &str, text: impl AsRef<[u8]>) {
        fs::write(self.0.join(name), text).unwrap();
    }

    fn read(&self, name: &str) -> String {
        fs::read_to_string(self.0.join(name)).unwrap()
    }

    /// The exit code, the output and the messages of `qedo` with these arguments.
    fn run(&self, args: &str) -> (i32, String, String) {
        let mut command = Command::new(env!("CARGO_BIN_EXE_qedo"));
        let command = command.args(args.split(' ')).current_dir(&self.0);
        let done = command.output().unwrap();
        let text = |bytes| String::from_utf8(bytes).unwrap().replace('\\', "/");
        let code = done.status.code().unwrap();
        (code, text(done.stdout), text(done.stderr))
    }

    /// The messages of an import that gives no model.
    fn fails(&self, args: &str) -> String {
        let (code, out, messages) = self.run(&format!("import --tla {args}"));
        assert_eq!((code, &*out), (2, ""), "{messages}");
        messages
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.0));
    }
}

#[test]
fn a_model_is_printed_or_written() {
    let folder = Folder::new("model");
    let (code, model, messages) = folder.run("import --tla Bank.tla --modules shared");
    assert_eq!((code, &*messages), (0, ""));
    assert!(model.starts_with("model \"Bank\"\n"), "{model}");

    let args = "import --modules . --tla Bank.tla --modules shared --out bank.qed";
    assert_eq!(folder.run(args), (0, "bank.qed\n".into(), String::new()));
    assert_eq!(folder.read("bank.qed"), model);
    let (code, result, _) = folder.run("check bank.qed");
    assert_eq!(code, 0);
    assert!(result.contains("\"Small\" holds"), "{result}");
}

#[test]
fn the_settings_can_be_in_another_file() {
    let folder = Folder::new("settings");
    folder.write(
        "shared/tight.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Tight\n",
    );
    let args = "Bank.tla --modules shared --config shared/tight.cfg";
    let messages = folder.fails(args);
    assert!(messages.starts_with("shared/tight.cfg: "), "{messages}");
    assert!(messages.contains("Tight"), "{messages}");
}

/// With several folders, the name of the file alone would not say which one it is.
#[test]
fn a_mistake_has_the_folder() {
    let folder = Folder::new("place");
    folder.write("shared/Money.tla", MONEY.replace("1 - n", "1 -"));
    let messages = folder.fails("Bank.tla --modules shared");
    assert!(
        messages.starts_with("shared/Money.tla: error: "),
        "{messages}"
    );
}

/// A file in the folder of the model goes before one of another folder.
#[test]
fn the_own_folder_goes_first() {
    let folder = Folder::new("first");
    folder.write("Money.tla", MONEY.replace("1 - n", "2 - n"));
    let (_, model, _) = folder.run("import --tla Bank.tla --modules shared");
    assert!(model.contains("2 - ") && !model.contains("1 - "), "{model}");
}

#[test]
fn notes_do_not_stop_the_import() {
    let folder = Folder::new("notes");
    folder.write("Bank.cfg", format!("{CONFIG}CONSTANT Rent = 1\n"));
    let (code, model, messages) = folder.run("import --tla Bank.tla --modules shared");
    assert_eq!(code, 0);
    assert!(model.starts_with("model "), "{model}");
    assert!(messages.starts_with("Bank.cfg: warning: "), "{messages}");
}

#[test]
fn what_is_missing_is_named() {
    let folder = Folder::new("missing");
    let messages = folder.fails("Bank.tla");
    assert!(messages.starts_with("Bank.tla: "), "{messages}");
    assert!(
        messages.ends_with("Missing: Money.tla. Name their folder with `--modules`\n"),
        "{messages}"
    );
    // Another folder may have a file with this name.
    let messages = folder.fails("Money.tla --config Bank.cfg --modules shared");
    assert!(
        messages.starts_with("ERROR cannot read Money.tla: "),
        "{messages}"
    );
    let messages = folder.fails("Other.tla");
    assert!(
        messages.starts_with("ERROR cannot read Other.tla: "),
        "{messages}"
    );
    let messages = folder.fails("Bank.tla --modules shared --modules Bank.cfg");
    assert_eq!(messages, "ERROR there is no folder Bank.cfg\n");
    let messages = folder.fails("shared/Money.tla");
    assert!(
        messages.starts_with("ERROR there is no shared/Money.cfg, "),
        "{messages}"
    );
    let messages = folder.fails("Bank.tla --config No.cfg");
    assert!(
        messages.starts_with("ERROR there is no No.cfg, "),
        "{messages}"
    );
}

#[test]
fn files_that_are_no_text_are_named() {
    let folder = Folder::new("bytes");
    folder.write(
        "shared/Money.tla",
        b"---- MODULE Money ----\n\\* \xe9\n====\n",
    );
    let messages = folder.fails("Bank.tla --modules shared");
    let expected = "ERROR cannot read shared/Money.tla: it is not UTF-8. Save it in that form\n";
    assert_eq!(messages, expected);
    for name in ["Bank.cfg", "Bank.tla"] {
        folder.write(name, b"\xff\xfe");
        let messages = folder.fails("Bank.tla");
        let expected = format!("ERROR cannot read {name}: it is not UTF-8");
        assert!(messages.starts_with(&expected), "{messages}");
        folder.write("Bank.cfg", CONFIG);
    }
}

/// A slip must not write over the model for TLC.
#[test]
fn other_kinds_of_files_are_refused() {
    let folder = Folder::new("kinds");
    let messages = folder.fails("Bank.tla --modules shared --out Bank.tla");
    assert!(messages.contains("`.qed`"), "{messages}");
    assert_eq!(folder.read("Bank.tla"), BANK);
    assert!(folder.fails("Bank.cfg").contains("`.tla`"));
    let messages = folder.fails("Bank.tla --modules shared --out none/bank.qed");
    assert!(
        messages.starts_with("ERROR cannot write none/bank.qed: "),
        "{messages}"
    );
    for args in [
        "Bank.tla",
        "--tla",
        "--tla Bank.tla Bank.cfg",
        "--tla Bank.tla --all",
    ] {
        let (code, _, messages) = folder.run(&format!("import {args}"));
        assert!(code == 2 && messages.starts_with("usage: "), "{messages}");
    }
}

/// The page about the import shows what the command writes.
#[test]
fn the_example_of_the_page() {
    let page = concat!(env!("CARGO_MANIFEST_DIR"), "/../../design/tla-import.md");
    let page = fs::read_to_string(page).unwrap().replace("\r\n", "\n");
    let block = |start: &str| {
        let (_, rest) = page.split_once(&format!("```{start}\n")).unwrap();
        rest.split_once("```\n").unwrap().0
    };
    let folder = Folder::new("page");
    for name in ["Jar.tla", "Jar.cfg"] {
        folder.write(name, block(&format!("text title=\"{name}\"")));
    }
    let expected = (0, block("qedo").to_string(), String::new());
    assert_eq!(folder.run("import --tla Jar.tla"), expected);
    folder.write("jar.qed", block("qedo"));
    let (_, result, _) = folder.run("check jar.qed");
    assert!(result.starts_with(block("text")), "{result}");
}

#[test]
fn replay_reads_only_its_own_data_file() {
    let folder = Folder::new("replay");
    let module = include_str!("../../../qedo-tla/tests/import/Bank.tla");
    folder.write("Bank.tla", module);
    folder.write(
        "Bank.cfg",
        "SPECIFICATION Spec ACTION_CONSTRAINT Guard POSTCONDITION Accepted",
    );
    let data = r#"{"N":1}
{"vc":{"0":1},"node":0,"number":1}"#;
    folder.write("Bank.ndjson", data);
    let report = folder.report("", 0);
    assert_eq!(report["fidelity"], "abstracted");
    assert_eq!(
        report["effects"],
        serde_json::json!(["action_constraint", "one_trace_order"])
    );
    let (code, model, messages) = folder.run("import --tla Bank.tla");
    assert_eq!(code, 0, "{messages}");
    assert!(model.contains(r#"expect "Accepted": possible"#));
    folder.write("Bank.tla", module.replace("Bank.ndjson", "Other.ndjson"));
    folder.fails("Bank.tla");
    #[cfg(unix)]
    {
        folder.write("Bank.tla", module);
        fs::rename(folder.0.join("Bank.ndjson"), folder.0.join("Other.ndjson")).unwrap();
        std::os::unix::fs::symlink("Other.ndjson", folder.0.join("Bank.ndjson")).unwrap();
        folder.fails("Bank.tla");
    }
}

impl Folder {
    fn report(&self, args: &str, code: i32) -> serde_json::Value {
        let done = Command::new(env!("CARGO_BIN_EXE_qedo"))
            .args(["import", "--tla", "Bank.tla", "--json"])
            .args(args.split_whitespace())
            .current_dir(&self.0)
            .output()
            .unwrap();
        assert_eq!(done.status.code(), Some(code), "{done:?}");
        assert!(done.stderr.is_empty(), "{done:?}");
        serde_json::from_slice(&done.stdout).unwrap()
    }
}

#[test]
fn translation_scope_and_effects() {
    use serde_json::json;
    let f = Folder::new("scope");
    let args = "--modules shared";
    let r = f.report(args, 0);
    assert_eq!(r["version"], 1);
    assert_eq!(r["status"], "imported");
    assert_eq!(r["effects"], json!([]));
    assert_eq!(r["fidelity"], "exact");
    assert!(r["model"].as_str().unwrap().starts_with("model"));
    assert!(r["scope"].as_str().unwrap().contains("Translation only"));
    f.write("Bank.cfg", format!("{CONFIG}CONSTRAINT Small\n"));
    let r = f.report("--modules shared --out bank.qed", 0);
    assert_eq!(r["output"], "bank.qed");
    assert!(r["model"].is_null());
    assert!(f.read("bank.qed").starts_with("model"));
    assert_eq!(r["effects"], json!(["state_constraint"]));
    assert_eq!(r["fidelity"], "bounded");
    let print = BANK
        .replace("EXTENDS Money", "EXTENDS Money, TLC")
        .replace("Other(x)", "Print(x,Other(x))");
    f.write("Bank.tla", &print);
    let r = f.report(args, 0);
    assert_eq!(r["effects"], json!(["ignored_output", "state_constraint"]));
    assert_eq!(r["fidelity"], "abstracted");
    f.write(
        "Bank.tla",
        print.replace("Other(x)", "RandomElement({0,1})"),
    );
    let r = f.report(args, 0);
    assert_eq!(r["fidelity"], "sampled");
    assert_eq!(
        r["effects"],
        json!(["ignored_output", "random_element", "state_constraint"])
    );
    let warning = &r["diagnostics"][0];
    assert_eq!(warning["severity"], "warning");
    assert_eq!(warning["file"], "Bank.tla");
    assert_eq!(warning["line"], 5);
    assert!(warning["column"].as_u64().unwrap() > 0);
}

#[test]
fn import_errors_are_machine_readable() {
    let f = Folder::new("json-errors");
    let r = f.report("", 2);
    assert_eq!(r["status"], "error");
    assert_eq!(r["fidelity"], "unsupported");
    assert_eq!(r["missing"], serde_json::json!(["Money"]));
    assert_eq!(r["diagnostics"][0]["severity"], "error");
    assert_eq!(r["diagnostics"][0]["file"], "Bank.tla");
    let r = f.report("--out Bank.tla", 2);
    assert_eq!(r["fidelity"], "input_error");
    assert!(r["diagnostics"][0]["message"]
        .as_str()
        .unwrap()
        .contains(".qed"));
}

#[test]
fn report_records_tlc_display_and_symmetry_settings() {
    let f = Folder::new("display");
    f.write(
        "Bank.tla",
        BANK.replace("EXTENDS Money", "EXTENDS Money, TLC").replace(
            "====",
            "Show == [value |-> x]\nPerms == Permutations({1,2})\n====",
        ),
    );
    f.write("Bank.cfg", format!("{CONFIG}ALIAS Show\nSYMMETRY Perms\n"));
    let r = f.report("--modules shared", 0);
    assert_eq!(
        r["effects"],
        serde_json::json!(["automatic_symmetry", "ignored_alias"])
    );
    assert_eq!(r["fidelity"], "abstracted");
}
