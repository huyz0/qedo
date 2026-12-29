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
        as_written: None,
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

#[test]
fn modules_of_the_community_need_no_file() {
    let bank = "EXTENDS Integers, SequencesExt, TLCExt, Json, FunctionTheorems
VARIABLE x\nInit == x = SumSet({1, 2})\nNext == x' = Reverse(<<x, 1>>)[1]";
    let config = "INIT Init\nNEXT Next";
    let found = read(&[("Bank", bank)], config).unwrap();
    let report = &qedo_checker::check(&found.text).unwrap()[0];
    assert_eq!(report.states, 2, "{}", found.text);
    // A file of the model goes first, and may need others.
    let own = ("FiniteSetsExt", "EXTENDS Numbers\nSumSet(S) == Zero");
    let failed = read(&[("Bank", bank), own], config).unwrap_err();
    assert_eq!(failed.missing, ["Numbers"]);
    let bank =
        "EXTENDS FiniteSetsExt, Json\nVARIABLE x\nInit == x = SumSet({1})\nNext == x' = Seven";
    let files = [
        ("Bank", bank),
        own,
        ("Numbers", "Zero == 0"),
        ("Json", "Seven == 7"),
    ];
    let found = read(&files, config).unwrap();
    assert!(found.text.contains("Zero") && found.text.contains("Seven"));
    assert!(found.notes.is_empty());
    // What TLC does itself is not read from a file.
    let files = [
        (
            "Bank",
            "EXTENDS TLCExt\nVARIABLE x\nInit == x = TLCNoOp(1)\nNext == x' = x",
        ),
        ("TLCExt", "TLCNoOp(v) == 2"),
    ];
    let found = read(&files, config).unwrap();
    assert!(found.text.contains("TLCNoOp(1)"), "{}", found.text);
    assert_eq!(found.notes.len(), 1);
}

/// Checks a model and gives the number of its states.
fn states(files: &[(&str, &str)], config: &str) -> u64 {
    let found = read(files, config).unwrap_or_else(|failed| panic!("{:?}", failed.problem));
    let report = &qedo_checker::check(&found.text).unwrap()[0];
    assert!(report.all_hold(), "{}", found.text);
    report.states as u64
}

/// What an operator of the community gives can be given to it again. The numbers are from TLC.
#[test]
fn operators_of_the_community_in_steps() {
    let models = [
        (
            3,
            "<<1>>",
            "Len(x) < 3 /\\ x' = FlattenSeq(Interleave(x, x))",
        ),
        (
            3,
            "<<1>>",
            "Len(x) < 3 /\\ x' = FlattenSeq([i \\in 1..Len(x) |-> <<x[i], x[i]>>])",
        ),
        (
            2,
            "<<2, 1>>",
            "x' = SortSeq(Append(Tail(x), 3), LAMBDA a, b : a > b)",
        ),
        (
            4,
            "SetToBag({1})",
            "BagCardinality(x) < 4 /\\ x' = x (+) SetToBag({1})",
        ),
        (
            3,
            "<<1, 2, 3>>",
            "x' = IF x[1] = 1 THEN Reverse(x) ELSE SetToSeq({x[1], 7})",
        ),
    ];
    for (count, init, next) in models {
        let bank = format!(
            "EXTENDS Integers, SequencesExt, Bags, TLC\nVARIABLE x\nInit == x = {init}\nNext == {next}"
        );
        let config = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE";
        assert_eq!(states(&[("Bank", &bank)], config), count, "{next}");
    }
}

/// The Java code of TLC takes the first element first, unlike the texts of the modules.
#[test]
fn folds_have_the_order_of_tlc() {
    let bank = "EXTENDS Integers, SequencesExt, FiniteSetsExt, Functions, BagsExt, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Set == FoldSet(LAMBDA e, a : 10 * a + e, 0, {1, 2, 3}) = 123
Function == FoldFunction(LAMBDA e, a : 10 * a + e, 0, <<3, 1, 2>>) = 312
Some == FoldFunctionOnSet(LAMBDA e, a : 10 * a + e, 0, <<3, 1, 2>>, {2, 3}) = 12
Bag == FoldBag(LAMBDA a, e : 10 * a + e, 7, BagAdd(SetToBag({1, 2}), 2)) = 7122
All == AllSubSeqs(<<3, 1>>) = {<<>>, <<3>>, <<1>>, <<3, 1>>}
None == ~BagIn(1, 1 :> 0) /\\ BagIn(1, 1 :> 1) /\\ ~IsABag(1 :> 0)";
    let config = "INIT Init\nNEXT Next\nINVARIANTS Set Function Some Bag All None";
    assert_eq!(states(&[("Bank", bank)], config), 1);
}

/// A model may bring a module of the community along, or have names that such a module uses.
#[test]
fn files_of_the_model_go_first() {
    let config = "INIT Init\nNEXT Next";
    let bank = "EXTENDS Integers, SequencesExt\nVARIABLE x
Max(S) == 7\nInit == x = Max({1})\nNext == x' = Len(SetToSeq(1..9)) - 1";
    assert_eq!(states(&[("Bank", bank)], config), 2);
    // The same if `Max` is from another module, before or after ours.
    for extends in ["SequencesExt, Own", "Own, SequencesExt"] {
        let bank = format!(
            "EXTENDS Integers, {extends}\nVARIABLE x\nInit == x = Max({{1}})\nNext == x' = 7"
        );
        let files = [("Bank", &*bank), ("Own", "Max(S) == 7")];
        assert_eq!(states(&files, config), 1, "{extends}");
    }
    let bank = "EXTENDS Integers, Own, SequencesExt\nInit == Max = 1\nNext == Max' = Len(<<1, 2>>)";
    let files = [("Bank", bank), ("Own", "VARIABLE Max")];
    assert_eq!(states(&files, config), 2);
    // Its text is as slow as ours would be, so the same definitions are changed.
    let copy = "LOCAL INSTANCE Integers\nLOCAL INSTANCE FiniteSets\nIsInjective(f) == \\A a, b \\in DOMAIN f : f[a] = f[b] => a = b
SetToSeq(S) == \n  CHOOSE f \\in [1..Cardinality(S) -> S] : IsInjective(f) \\* slow";
    let bank = "EXTENDS Integers, Sequences, SequencesExt\nVARIABLE x
Init == x = 1\nNext == x' = Len(SetToSeq(1..9))";
    let sequences = format!("LOCAL INSTANCE Sequences\n{copy}");
    let part = ("SequencesExt", copy);
    let copy = ("SequencesExt", &*sequences);
    assert_eq!(states(&[("Bank", bank), copy], config), 2);
    // The new text needs `Sequences`.
    let bank = bank.replace("1..9", "1..3");
    assert_eq!(states(&[("Bank", &bank), part], config), 2);
    let bank =
        "EXTENDS Integers, SequencesExt\nVARIABLE x\nInit == x = 1\nNext == x' = Reverse(<<1>>)[1]";
    let failed = read(&[("Bank", bank), copy], config).unwrap_err();
    let help = failed.problem.diagnostic.help.unwrap();
    assert!(help.contains("has its own `SequencesExt.tla`"), "{help}");
    // TLC has its own code for this module, and Qedo knows the operators of `CSV`.
    let bank = "EXTENDS Bags, CSV\nVARIABLE x\nInit == x = BagCardinality(EmptyBag)
Next == x' = x /\\ CSVWrite(\"%1$s\", <<x>>, \"x.csv\")";
    let files = [
        ("Bank", bank),
        ("Bags", "EmptyBag == 1"),
        ("CSV", "CSVWrite(a, b, c) == FALSE"),
    ];
    let found = read(&files, config).unwrap();
    assert_eq!(found.notes.len(), 1);
    assert_eq!(states(&files, config), 1);
}

/// Messages about a copy of such a module speak of the lines that it has.
#[test]
fn lines_of_a_changed_copy() {
    let config = "INIT Init\nNEXT Next";
    let bank = "EXTENDS Integers, Relation\nVARIABLE x\nInit == x = 1\nNext == x' = Last";
    let at = |copy: &str| {
        let problem = read(&[("Bank", bank), ("Relation", copy)], config)
            .unwrap_err()
            .problem;
        assert_eq!(problem.file, "Relation.tla");
        let span = problem.diagnostic.span.range();
        assert!(problem.text.contains("trcl"), "the file as it is");
        let line = problem.text[..span.start].matches('\n').count() + 1;
        let message = problem.diagnostic.message;
        format!("{line}: {}: {message}", &problem.text[span])
    };
    let copy = |after: &str| {
        format!(
            "EXTENDS Integers, FiniteSets
First == 1
TransitiveClosure(R, S) ==
  LET N == Cardinality(S)
      trcl[n \\in Nat] ==
          [x,y \\in S |-> IF n=0 THEN R[x,y]
                         ELSE \\/ trcl[n-1][x,y]
                              \\/ \\E z \\in S : trcl[n-1][x,z] /\\ trcl[n-1][z,y]]
  IN  trcl[N]
{after}"
        )
    };
    let found = [
        at(&copy("Last == Gone")),
        at(&copy("Last == LET a == 1 IN 1\nLast == 2")),
        at(&copy("Last == 1").replace("First == 1", "First == Gone")),
        at(&copy(
            "Last == TransitiveClosure([a, b \\in 1..2 |-> TRUE], Nat)",
        )),
    ];
    let lines: Vec<_> = found.iter().map(String::as_str).collect();
    let expected = [
        "11: Gone: unknown name `Gone`",
        "12: Last: the name `Last` has a meaning already, on line 11",
        "3: Gone: unknown name `Gone`",
        "4: TransitiveClosure: this gives a set without end to a definition that uses itself",
    ];
    assert_eq!(lines, expected);
}
