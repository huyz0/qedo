//! From the texts of the files to a model for Qedo, or the message.

use qedo_tla::import::{import, Failed, Imported};
use qedo_tla::names::File;

/// `files` are the bodies of the modules, by name.
fn read(files: &[(&str, &str)], config: &str) -> Result<Imported, Box<Failed>> {
    let find = |name: &str| {
        let (_, body) = files.iter().find(|(known, _)| *known == name)?;
        Some(format!("---- MODULE {name} ----\n{body}\n===="))
    };
    let config = File {
        name: "Bank.cfg".to_string(),
        text: config.into(),
    };
    import("Bank", config, &find)
}

const BANK: &str = "EXTENDS Integers\nVARIABLE x\nInit == x \\in 0..1\nNext == x' = 1 - x
Spec == Init /\\ [][Next]_x\nSmall == x < 2\nAgain == []<>(x = 0)\nView == x\nFine == 1 = 1";

#[test]
fn a_model_is_written() {
    for config in ["INIT Init\nNEXT Next\n", "SPECIFICATION Spec\n"] {
        let found = read(&[("Bank", BANK)], &format!("{config}INVARIANT Small\n")).unwrap();
        assert!(found.notes.is_empty(), "{:?}", found.notes);
        let report = &qedo_checker::check(&found.text).unwrap()[0];
        assert_eq!(report.states, 2, "{}", found.text);
        assert!(found.text.contains("Small"), "{}", found.text);
    }
}

#[test]
fn settings_that_cannot_be_written_yet_are_mistakes() {
    for (rule, what) in [
        ("PROPERTY Again", "rules about time"),
        ("CONSTRAINT Small", "limits"),
        ("ACTION_CONSTRAINT Small", "limits"),
        ("POSTCONDITION Fine", "a check after the run"),
    ] {
        let config = format!("INIT Init\nNEXT Next\n{rule}\n");
        let failed = read(&[("Bank", BANK)], &config).unwrap_err();
        let text = failed.problem.render();
        assert!(
            text.starts_with("Bank.cfg: ") && text.contains(what),
            "{text}"
        );
        assert_eq!(
            failed.problem.diagnostic.span.start as usize,
            config.rfind(' ').unwrap() + 1
        );
        assert!(failed.missing.is_empty());
    }
}

#[test]
fn all_missing_modules_are_named() {
    let bank = "EXTENDS Integers, Money, Account\nVARIABLE x\nM == INSTANCE Money";
    let failed = read(&[("Bank", bank)], "INIT Init").unwrap_err();
    assert_eq!(failed.missing, ["Money", "Account"]);
    assert_eq!(failed.problem.file, "Bank.tla");
    // What a file needs is known only once it is there.
    let money = ("Money", "I == INSTANCE Coins");
    let failed = read(&[("Bank", bank), money], "INIT Init").unwrap_err();
    assert_eq!(failed.missing, ["Coins", "Account"]);
    assert_eq!(failed.problem.file, "Money.tla");
    // Other mistakes do not hide them.
    let bank = "EXTENDS Integers, Money\nx == y";
    let failed = read(&[("Bank", bank)], "INIT Init").unwrap_err();
    assert_eq!(failed.missing, ["Money"]);
    let failed = read(&[("Bank", bank), ("Money", "y == z")], "INIT Init").unwrap_err();
    assert!(failed.missing.is_empty());
    assert_eq!(failed.problem.file, "Money.tla");
    let failed = read(&[], "INIT Init").unwrap_err();
    assert_eq!(failed.missing, ["Bank"]);
    // Names that only a missing file has, and those of modules inside of others.
    let bank = "EXTENDS Money\nVARIABLE x\nA == Coin\nI == INSTANCE Later WITH x <- A
---- MODULE Later ----\nEXTENDS Notes, Sequences\n====\nJ == LET K == INSTANCE Other IN K!x";
    let failed = read(&[("Bank", bank)], "INIT Init").unwrap_err();
    assert_eq!(failed.missing, ["Money", "Notes", "Other"]);
    let after = "x == 1\n====\nINSTANCE Gone";
    let failed = read(&[("Bank", after)], "INIT Init").unwrap_err();
    assert!(failed.missing.is_empty(), "{:?}", failed.missing);
}
