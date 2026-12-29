//! Which `z3` the command starts. Nothing here uses the network.
#![cfg(unix)]
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const TESTED: &str = include_str!("../z3.txt");

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let dir = std::env::temp_dir().join(format!("qedo-z3-{name}-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        Dir(dir)
    }

    fn script(&self, path: &str, text: &str) -> PathBuf {
        let path = self.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, format!("#!/bin/sh\n{text}\n")).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        path
    }

    /// A solver that says its name in the place of an answer.
    fn solver(&self, path: &str, version: &str, name: &str) -> PathBuf {
        let text = format!(
            "if [ \"$1\" = --version ]; then echo \"Z3 version {version} - 64 bit\"; exit; fi\n\
             while read -r line && [ \"$line\" != \"(check-sat)\" ]; do :; done\necho \"this is {name}\""
        );
        self.script(path, &text)
    }

    fn curl(&self) {
        let log = self.0.join("curl.log");
        let text = "echo \"$@\" >> LOG\necho 'no network' >&2\nexit 6";
        self.script(
            "bin/curl",
            &text.replace("LOG", &format!("'{}'", log.display())),
        );
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_qedo"));
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        command.args(args).current_dir(root);
        command.env("QEDO_CACHE", self.0.join("cache"));
        command
            .env("PATH", self.0.join("bin"))
            .env_remove("QEDO_Z3");
        command
    }

    fn induct(&self) -> Command {
        self.command(&["induct", "examples/lock.qed"])
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// What the command says about its problem.
fn errors(out: Output) -> String {
    assert_eq!(out.status.code(), Some(2));
    String::from_utf8(out.stderr).unwrap()
}

fn tested() -> &'static str {
    let version = TESTED.lines().find_map(|l| l.strip_prefix("version "));
    version.unwrap()
}

/// The name of the download for this system.
fn file() -> &'static str {
    let system = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let line = TESTED.lines().find(|l| l.starts_with(&system)).unwrap();
    line.split(' ').nth(1).unwrap()
}

#[test]
fn the_tested_version_on_the_path() {
    let dir = Dir::new("same");
    dir.curl();
    dir.solver("bin/z3", tested(), "it");
    let text = errors(dir.induct().output().unwrap());
    assert!(text.starts_with("ERROR z3: this is it\n"), "{text}");
    assert!(!dir.0.join("curl.log").exists());
    // The user names another one.
    let own = dir.solver("own", "1.0.0", "my own");
    let text = errors(dir.induct().env("QEDO_Z3", own).output().unwrap());
    assert!(text.starts_with("ERROR z3: this is my own\n"), "{text}");
    // Without a name, the variable says nothing.
    let text = errors(dir.induct().env("QEDO_Z3", "").output().unwrap());
    assert!(text.starts_with("ERROR z3: this is it\n"), "{text}");
}

/// The current folder can have a program from anybody.
#[test]
fn nothing_from_the_current_folder() {
    let dir = Dir::new("current");
    dir.curl();
    let folder = file().trim_end_matches(".whl");
    for place in ["", "qedo/"] {
        dir.solver(&format!("{place}{folder}/z3"), tested(), "a trap");
    }
    let model = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/lock.qed");
    let home = dir.0.join("home");
    for (name, value) in [
        ("QEDO_CACHE", ""),
        ("XDG_CACHE_HOME", ""),
        ("XDG_CACHE_HOME", "."),
    ] {
        let mut command = dir.command(&["induct", model.to_str().unwrap()]);
        command.current_dir(&dir.0).env("HOME", &home);
        command
            .env_remove("QEDO_CACHE")
            .env_remove("XDG_CACHE_HOME");
        let text = errors(command.env(name, value).output().unwrap());
        assert!(text.contains("curl: no network"), "{text}");
    }
    assert!(home.join(".cache/qedo").exists());
}

#[test]
fn a_program_that_is_not_there() {
    let dir = Dir::new("none");
    let mut command = dir.induct();
    // The questions can go to another solver.
    let questions = dir.0.join("questions");
    command.arg("--smt-out").arg(&questions);
    let text = errors(command.env("QEDO_Z3", "/none/z3").output().unwrap());
    let want = "ERROR z3: QEDO_Z3 names /none/z3, which is no file\n";
    assert!(text.starts_with(want), "{text}");
    assert!(fs::read_dir(questions).unwrap().count() > 0);
}

#[test]
fn without_a_download() {
    let dir = Dir::new("offline");
    dir.curl();
    let first = format!("downloading Z3 {} (first use)\n", tested());
    let why = format!("Z3 {} is not available: ", tested());
    let text = errors(dir.induct().output().unwrap());
    let known = ["linux", "macos"].contains(&std::env::consts::OS);
    assert!(known, "no other system runs this test");
    let want = format!("{first}ERROR z3: {why}curl: no network\n");
    assert!(text.starts_with(&want), "{text}");
    assert!(text.contains("set `QEDO_Z3` to the program"), "{text}");
    let asked = fs::read_to_string(dir.0.join("curl.log")).unwrap();
    let url = format!(
        "https://github.com/Z3Prover/z3/releases/download/z3-{0}/z3_solver-{0}.",
        tested()
    );
    assert!(asked.contains(&url), "{asked}");
    // Another version is better than none.
    dir.solver("bin/z3", "4.8.12", "old");
    let text = errors(dir.induct().output().unwrap());
    let own = "(QEDO_Z3=z3 always uses the one from PATH)";
    let note = format!("{first}using Z3 4.8.12 from PATH, because {why}curl: no network {own}\n");
    let want = format!("{note}ERROR z3: this is old\n");
    assert!(text.starts_with(&want), "{text}");
}

#[test]
fn a_download_counts_more_than_another_version() {
    let dir = Dir::new("kept");
    dir.curl();
    dir.solver("bin/z3", "4.8.12", "old");
    let folder = file().trim_end_matches(".whl");
    dir.solver(&format!("cache/{folder}/z3"), tested(), "kept");
    let text = errors(dir.induct().output().unwrap());
    assert!(text.starts_with("ERROR z3: this is kept\n"), "{text}");
    // The same for a method, in both kinds of proof.
    let bank = "examples/attached/Bank.java";
    let args = [
        &["prove", "examples/bank.qed"][..],
        &["--attach", "examples/attached/bank.attach.yaml"],
        &["--impl", "Bank", "--action", "Teller.transfer"],
    ];
    assert!(Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(bank)
        .exists());
    let text = errors(dir.command(&args.concat()).output().unwrap());
    assert!(text.contains("ERROR z3: this is kept"), "{text}");
    assert!(!dir.0.join("curl.log").exists());
}
