//! What became of the rules of an older version of a model.

use qedo_core::older::{compare, Asked, Change, Now};
use qedo_core::outline;

type Files<'f> = &'f [(&'f str, &'f str)];

fn load(files: Files<'_>) -> impl Fn(&str) -> Result<String, String> + '_ {
    |path| {
        let found = files.iter().find(|(name, _)| *name == path);
        found
            .map(|(_, text)| text.to_string())
            .ok_or("no such file".into())
    }
}

fn with_files(old: &str, new: &str, before: Files, now: Files) -> Asked {
    let asked = compare(
        (new, Some(&load(now))),
        "was/old.qed",
        (old, Some(&load(before))),
    );
    asked.unwrap_or_else(|e| panic!("{e:?}"))
}

fn asked(old: &str, new: &str) -> Asked {
    with_files(old, new, &[], &[])
}

/// One line for each rule: its name, what became of it, and why it cannot be
/// asked.
fn rules(asked: &Asked) -> Vec<String> {
    let rule = |r: &qedo_core::older::Rule| {
        let now = match r.now {
            Now::Removed => "removed",
            Now::Reworded => "reworded",
            Now::Redefined => "redefined",
        };
        match &r.why_not {
            Some(why) => format!("{} {now}: {why}", r.name),
            None => format!("{} {now}", r.name),
        }
    };
    asked.rules.iter().map(rule).collect()
}

/// The lines that asking adds to the model without its rules.
fn added(asked: &Asked) -> Vec<String> {
    let base = outline(&asked.model(|_| false));
    let all = outline(&asked.model(|r| r.why_not.is_none()));
    let more = all.strip_prefix(&base).expect("the model comes first");
    more.lines().map(str::to_owned).collect()
}

const VARS: &str = "var x: 0..9 = 0\nvar y: 0..9 = 0\n";

fn both(old: &str, new: &str) -> Asked {
    asked(&format!("{VARS}{old}"), &format!("{VARS}{new}"))
}

#[test]
fn a_rule_that_is_as_it_was_is_left_out() {
    let rule = "expect \"few\": always x < 3\n";
    for new in [
        rule,
        "# why\nexpect \"few\":   always (x < 3) # so\n",
        "expect \"another name\": always x < 3\n",
        "expect \"few\": always x < 3\nexpect \"new\": always y < 3\n",
        "expect \"new\": always y < 3\nexpect \"few\": always x < 3\n",
    ] {
        let asked = both(rule, new);
        assert_eq!(rules(&asked), [""; 0], "{new}");
        assert_eq!(added(&asked), [""; 0], "{new}");
    }
}

#[test]
fn a_rule_that_is_gone_or_says_something_else_is_asked() {
    let old = "expect \"few\": always x < 3\n\
               scenario \"full\": [x == 9]\n\
               monitor \"up\":\n  var last: 0..9 = 0\n  assert x >= last\n";
    let new = "expect \"few\": always x < 5\n\
               expect \"full\": possible x == 9\n\
               monitor \"up\":\n  var last: 0..9 = 1\n  assert x >= last\n";
    let asked = both(old, new);
    assert_eq!(
        rules(&asked),
        ["few reworded", "full removed", "up reworded"]
    );
    let texts: Vec<_> = asked.rules.iter().map(|r| r.piece.clone()).collect();
    assert_eq!(texts[0].text, "expect \"few\": always x < 3");
    assert_eq!(texts[0].place.as_deref(), Some("was/old.qed, line 3"));
    assert_eq!(texts[1].place.as_deref(), Some("was/old.qed, line 4"));
    let lines = added(&asked);
    assert_eq!(lines[0], "expect \"few\": (always (< x 3))");
    assert_eq!(lines[1], "scenario \"full\": (list (== x 9))");
    assert_eq!(lines[2], "monitor \"up\":");
    let own = outline(&asked.model(|_| false));
    assert_eq!(own, "var x: 0..9 = 0\nvar y: 0..9 = 0\n");
}

#[test]
fn a_scenario_that_should_be_impossible_differs_from_one_that_should_not() {
    let old = "scenario \"full\" (impossible): [x == 9]\n";
    let asked = both(old, "scenario \"full\": [x == 9]\n");
    assert_eq!(rules(&asked), ["full reworded"]);
    assert_eq!(
        added(&asked),
        ["scenario \"full\" (impossible): (list (== x 9))"]
    );
}

#[test]
fn definitions_that_differ_come_along() {
    let old = "const most = 3\n\
               def twice(n: 0..9) = n * 2\n\
               def few = twice(x) <= most\n\
               def low = y < 9\n\
               expect \"few\": always few and low\n";
    let new = old.replace("n * 2", "n");
    let asked = both(old, &new);
    assert_eq!(rules(&asked), ["few redefined"]);
    assert_eq!(
        added(&asked),
        [
            "def old.twice(n: 0..9) = (* n 2)",
            "def old.few = (<= (call old.twice x) most)",
            "expect \"few\": (always (and old.few low))",
        ]
    );
}

#[test]
fn a_definition_that_no_changed_rule_uses_stays_away() {
    let old = "def few = x < 3\n\
               def low = y < 3\n\
               expect \"few\": always few\n\
               expect \"low\": always low\n\
               expect \"any\": always x >= 0\n";
    let new = old.replace("def low = y < 3", "def low = y < 4");
    let asked = both(old, &new);
    assert_eq!(rules(&asked), ["low redefined"]);
    assert_eq!(
        added(&asked),
        ["def old.low = (< y 3)", "expect \"low\": (always old.low)"]
    );
}

#[test]
fn a_definition_that_is_gone_comes_along() {
    let old = "def few = x < 3\nexpect \"few\": always few\n";
    let asked = both(old, "expect \"few\": always x < 3\n");
    assert_eq!(rules(&asked), ["few reworded"]);
    assert_eq!(
        added(&asked),
        ["def old.few = (< x 3)", "expect \"few\": (always old.few)"]
    );
}

#[test]
fn a_limit_that_only_rules_use_comes_along_and_a_size_does_not() {
    let rule = "expect \"few\": always x <= most\n";
    let limit = |n: u32| format!("const most = {n}\n{rule}");
    let asked = both(&limit(3), &limit(5));
    assert_eq!(rules(&asked), ["few redefined"]);
    assert_eq!(added(&asked)[0], "const old.most = 3");
    for uses in [
        "action Up:\n  when x < most\n  x += 1\n",
        "type T = 0..most\n",
        "var z: 0..most = 0\n",
        "actor A count most:\n  var z: bool = false\n",
        "assume x < most\n",
        "check:\n  most in 2..4\n",
        "const more = most + 1\ndef full = x == more\naction Up:\n  when not full\n  x += 1\n",
    ] {
        // Also if only one of the versions uses it for that.
        for (old, new) in [(uses, uses), (uses, ""), ("", uses)] {
            let asked = both(&(limit(3) + old), &(limit(5) + new));
            assert_eq!(rules(&asked), [""; 0], "{old} / {new}");
        }
    }
    // It is not a size any more.
    let asked = both(&(limit(3) + "type T = 0..most\n"), "");
    assert_eq!(rules(&asked), ["few removed"]);
    assert_eq!(added(&asked)[0], "const old.most = 3");
}

#[test]
fn a_view_does_not_make_a_limit_a_size() {
    let old = "const most = 3\nexpect \"few\": always x <= most\nview:\n  show left = most - x\n";
    let asked = both(old, &old.replace("= 3", "= 5"));
    assert_eq!(rules(&asked), ["few redefined"]);
}

#[test]
fn a_new_name_is_never_one_that_is_there() {
    let old = "use \"m.qed\" as old\ndef few = x < 3\nexpect \"few\": always few\n";
    let files = [("m.qed", "var few: bool = true\n")];
    let old = format!("{VARS}{old}");
    let asked = with_files(&old, &old.replace("< 3", "< 5"), &files, &files);
    assert_eq!(rules(&asked), ["few redefined"]);
    assert_eq!(
        added(&asked),
        [
            "def older_old.few = (< x 3)",
            "expect \"few\": (always older_old.few)"
        ]
    );
}

#[test]
fn a_rule_about_something_that_is_gone_is_not_asked() {
    for (old, name) in [
        ("var z: 0..9 = 0\nexpect \"r\": always z < 3\n", "z"),
        (
            "type T = a | b\nvar z: T = a\nexpect \"r\": always z != b\n",
            "b",
        ),
        (
            "type T = a | b\nexpect \"r\": always all t in {a}: t != b\n",
            "a",
        ),
        (
            "action Up:\n  x += 1\nexpect \"r\": always (last step is Up implies x > 0)\n",
            "Up",
        ),
        (
            "var z: 0..9 = 0\ndef low = z < 3\nexpect \"r\": always low\n",
            "z",
        ),
        (
            "type T = 0..3\ndef low(t: T) = x > t\nexpect \"r\": always low(1)\n",
            "T",
        ),
    ] {
        let asked = both(old, "expect \"r\": always x < 9\n");
        let why = format!("r reworded: `{name}` is not in the model any more");
        assert_eq!(rules(&asked), [why], "{old}");
        assert_eq!(added(&asked), [""; 0]);
    }
}

#[test]
fn a_name_that_means_something_else_now_is_not_asked() {
    // `n` stood for the amount of any message, and `len` was built in.
    let old = "type Msg = Pay(n: 0..3)\nchannel net: Msg max 2\n\
               actor A:\n  var z: bool = false\n  on Pay(n) from net:\n    z = true\n\
               expect \"r\": always (last step is A receives Pay(n) implies x == 0)\n\
               expect \"s\": always len([x]) == 1\n";
    let asked = both(old, &(old.to_owned() + "const n = 2\n"));
    assert_eq!(rules(&asked), ["r redefined: `n` means something else now"]);
    let asked = both(old, &(old.to_owned() + "def len(a: 0..9) = a\n"));
    assert_eq!(
        rules(&asked),
        ["s redefined: `len` means something else now"]
    );
}

#[test]
fn values_come_along_with_the_constant_that_declares_them() {
    let old = "const Names = {ana, ben}\nexpect \"r\": some n in Names: n == ana\n";
    let asked = both(old, &old.replace("ana", "amy").replace("ben", "bob"));
    assert_eq!(rules(&asked), ["r reworded"]);
    assert_eq!(added(&asked)[0], "const old.Names = (set old.ana old.ben)");
    // The rule does not name the constant.
    let old = "const Names = {ana, ben}\nexpect \"r\": all n in {ana}: n == ana\n";
    let asked = both(old, "");
    assert_eq!(added(&asked)[0], "const old.Names = (set old.ana old.ben)");
}

#[test]
fn modules_are_read_for_each_version() {
    let main = format!("{VARS}use \"lock.qed\" as Lock\nexpect \"own\": always Lock.free\n");
    let lock = |most: u32| {
        format!(
            "var held: 0..9 = 0\ndef free = held < {most}\n\
             expect \"few\": always free\n\nexpect \"low\": always held < 5\n"
        )
    };
    let (before, now) = (lock(3), lock(4).replace("< 5", "< 6"));
    let asked = with_files(
        &main,
        &main,
        &[("lock.qed", &before)],
        &[("lock.qed", &now)],
    );
    assert_eq!(
        rules(&asked),
        [
            "own redefined",
            "few (Lock) redefined",
            "low (Lock) reworded"
        ]
    );
    assert_eq!(added(&asked)[0], "def old.Lock.free = (< Lock.held 3)");
    let places: Vec<_> = asked.rules.iter().map(|r| r.piece.place.clone()).collect();
    let place = |s: &str| Some(s.to_owned());
    assert_eq!(
        places,
        [
            place("was/old.qed, line 4"),
            place("was/lock.qed, line 3"),
            place("was/lock.qed, line 5")
        ]
    );
}

#[test]
fn refines_is_never_asked() {
    let old = "refines \"simple.qed\" where money means x\n";
    assert_eq!(rules(&both(old, old)), [""; 0]);
    let why = "`refines` of an older version is not checked";
    let with_def = "def total = x\nrefines \"simple.qed\" where money means total\n";
    let changed = both(with_def, &with_def.replace("= x", "= y"));
    assert_eq!(rules(&changed), [format!("simple.qed redefined: {why}")]);
    let other = old.replace("means x", "means y");
    let changed = both(old, &other);
    assert_eq!(rules(&changed), [format!("simple.qed reworded: {why}")]);
    assert_eq!(
        rules(&both(old, "")),
        [format!("simple.qed removed: {why}")]
    );
    assert_eq!(added(&changed), [""; 0]);
}

#[test]
fn what_a_check_assumes_is_compared() {
    let old = "action Up:\n  when x < 9\n  x += 1\n\
               assume x < 3\nfair: Up\ndone when x == 9\n\
               check:\n  max depth 5\n  seed 1\n";
    assert_eq!(
        both(old, &old.replace("seed 1", "seed 1 # one")).premises,
        []
    );
    let new = old
        .replace("fair: Up\n", "strongly fair: Up\n")
        .replace("depth 5", "depth 4")
        .replace("  seed 1\n", "")
        .replace("assume x < 3", "assume x < 2")
        .replace("done when x == 9\n", "");
    let premises = both(old, &new).premises;
    let line = |p: &qedo_core::older::Premise| {
        let place = p.piece.place.as_deref().unwrap_or("nowhere");
        let sign = match p.now {
            Change::Added => '+',
            Change::Removed => '-',
            Change::Redefined => '~',
        };
        format!("{sign} {} ({place})", p.piece.text)
    };
    assert_eq!(
        premises.iter().map(line).collect::<Vec<_>>(),
        [
            "- assume x < 3 (was/old.qed, line 6)",
            "- fair: Up (was/old.qed, line 7)",
            "- done when x == 9 (was/old.qed, line 8)",
            "- max depth 5 (was/old.qed, line 10)",
            "- seed 1 (was/old.qed, line 11)",
            "+ assume x < 2 (line 6)",
            "+ strongly fair: Up (line 7)",
            "+ max depth 4 (line 9)",
        ]
    );
}

#[test]
fn mistakes_say_which_version_has_them() {
    let message = |old: &str, new: &str| {
        let errors = compare((new, Some(&load(&[]))), "old.qed", (old, Some(&load(&[]))));
        let errors = errors.expect_err("a mistake");
        errors[0].message.clone()
    };
    let bad = "var x: 0..3 = 0\nexpect always\n";
    let fine = "var x: 0..3 = 0\n";
    assert!(message(bad, fine).starts_with("old.qed, line 2: "));
    assert!(!message(fine, bad).contains("old.qed"));
    let module = "\n\nuse \"gone.qed\" as Gone\n";
    assert!(message(module, fine).starts_with("old.qed, line 3: cannot read"));
    assert!(message(fine, module).starts_with("cannot read"));
}

#[test]
fn long_chains_of_definitions_are_followed_quickly() {
    let chain = |first: &str| {
        let mut text = format!("def d0 = {first}\n");
        for i in 1..1500 {
            text += &format!("def d{i} = d{}\nexpect \"r{i}\": always d{i}\n", i - 1);
        }
        text
    };
    let asked = both(&chain("x < 3"), &chain("x < 4"));
    assert_eq!(asked.rules.len(), 1499);
    assert!(asked.rules.iter().all(|r| r.now == Now::Redefined));
}

#[test]
fn a_limit_is_no_size_because_something_else_has_its_name() {
    let rule = "const most = 3\ndef few = x <= most\nexpect \"few\": always few\n";
    for other in [
        "actor A:\n  var most: 0..9 = 1\n  action Up:\n    when most > 0\n    x += 1\n",
        "type O = { most: 0..9, few: bool }\nvar o: O = O { most: 1, few: true }\n\
         action Up:\n  when o.most > 0 and o.few\n  x += 1\n",
        "action Up(most: 1..3):\n  x += most\n",
        "action Up:\n  pick most from 1..3\n  x += most\n",
    ] {
        let old = other.to_owned() + rule;
        let asked = both(&old, &old.replace("most = 3", "most = 5"));
        assert_eq!(rules(&asked), ["few redefined"], "{other}");
    }
    // In a definition of an actor it is one.
    let actor = "actor A:\n  def fine = x < most\n  action Up:\n    when fine\n    x += 1\n";
    let old = actor.to_owned() + rule;
    let asked = both(&old, &old.replace("most = 3", "most = 5"));
    assert_eq!(rules(&asked), [""; 0]);
}

#[test]
fn what_an_actor_or_monitor_declares_is_no_definition_of_the_model() {
    let old = "def low = x < 3\nexpect \"r\": always low\n\
               actor Q:\n  var low: bool = false\n\
               expect \"q\": always Q.low or x < 9\n\
               monitor \"m\":\n  var low: bool = true\n  assert low\n";
    let asked = both(old, &old.replace("x < 3", "x < 4"));
    assert_eq!(rules(&asked), ["r redefined"]);
}

#[test]
fn a_definition_that_reads_the_same_can_mean_something_else() {
    let old = "def first_one = len([x]) == 1\ndef fine = first_one\nexpect \"r\": always fine\n";
    let asked = both(old, &(old.to_owned() + "def len(a: 0..9) = a\n"));
    let why = "`len` means something else now";
    assert_eq!(rules(&asked), [format!("r redefined: {why}")]);
    let old = "type Msg = Pay(n: 0..3)\nchannel net: Msg max 2\n\
               actor A:\n  var z: bool = false\n  on Pay(k) from net:\n    z = true\n\
               def paid = last step is A receives Pay(n)\n\
               expect \"r\": always not paid\n";
    let asked = both(old, &(old.to_owned() + "const n = 2\n"));
    let why = "`n` means something else now";
    assert_eq!(rules(&asked), [format!("r redefined: {why}")]);
}

#[test]
fn a_variable_that_becomes_a_definition_is_noticed() {
    let old = "var seen: 0..9 = 0\ndef few = seen <= 3\n\
               expect \"r\": always seen <= 3\nexpect \"s\": always few\nexpect \"t\": always x < 9\n";
    let asked = both(old, &old.replace("var seen: 0..9 = 0", "def seen = 0"));
    assert_eq!(rules(&asked), ["r redefined", "s redefined"]);
    assert_eq!(added(&asked).len(), 2, "with what `seen` is now");
    let asked = both(
        old,
        &old.replace("var seen: 0..9 = 0", "action seen:\n  x += 1"),
    );
    let why = "`seen` means something else now";
    assert_eq!(rules(&asked)[0], format!("r redefined: {why}"));
}

#[test]
fn constants_come_along_in_the_order_that_they_had() {
    let old = "const Big = {ana, ben, cy}\nconst Alpha = {ana, ben}\n\
               expect \"r\": always all a in Alpha: a in Big\n\
               expect \"s\": always len(Alpha) == 2\n";
    let asked = both(old, "");
    let lines = added(&asked);
    assert_eq!(lines[0], "const old.Big = (set old.ana old.ben old.cy)");
    assert_eq!(lines[1], "const old.Alpha = (set old.ana old.ben)");
    // Also for a rule that names only the second.
    let model = asked.model(|r| r.name == "s");
    assert!(outline(&model).contains("const old.Big"));
}

#[test]
fn a_value_that_is_gone_is_not_declared_again() {
    let old = "const Names = {ana, ben}\nconst Vips = {ana}\n\
               var holder: Names or none = none\n\
               expect \"r\": always holder not in Vips\nexpect \"s\": always holder != ana\n";
    let new = old
        .replace("{ana, ben}", "{amy, ben}")
        .replace("Vips = {ana}", "Vips = {amy}")
        .replace("ana", "amy");
    let why = "`ana` is not in the model any more";
    let asked = both(old, &new);
    let both_rules = [format!("r redefined: {why}"), format!("s reworded: {why}")];
    assert_eq!(rules(&asked), both_rules);
    // Some of its values are there, so it cannot declare the others.
    let old = "const Names = {ana, ben}\nexpect \"r\": always len(Names) == 2\n";
    let asked = both(old, "const Others = {ben, cy}\n");
    assert_eq!(rules(&asked), [format!("r removed: {why}")]);
    // It is a variable now.
    let asked = both(old, "var ana: bool = true\n");
    assert_eq!(rules(&asked), ["r removed"]);
    assert_eq!(added(&asked)[0], "const old.Names = (set old.ana old.ben)");
}

#[test]
fn an_assumption_that_uses_a_changed_definition_is_named() {
    let old = "def ready = x < 2\naction Up:\n  when x < 9\n  x += 1\n\
               fair: Up when ready\nassume ready\ndone when x == 9\n";
    let premises = both(old, &old.replace("x < 2", "x < 3")).premises;
    let texts: Vec<_> = premises
        .iter()
        .map(|p| (p.piece.text.as_str(), p.now))
        .collect();
    let now = Change::Redefined;
    assert_eq!(texts, [("fair: Up when ready", now), ("assume ready", now)]);
}

#[test]
fn a_constant_in_a_set_is_no_value_that_the_set_declares() {
    // Steps use `n`, and only rules use the set.
    let old = "const n = 5\nconst Good = {n, 0, 1}\naction Jump:\n  when x == 0\n  x = n\n\
               expect \"r\": always x in Good\n";
    let asked = both(old, &old.replace("0, 1}", "0, 1, 7}"));
    assert_eq!(rules(&asked), ["r redefined"]);
    assert_eq!(added(&asked)[0], "const old.Good = (set n 0 1)");
    // One of the set is no other constant than before.
    let old = "const lo = 1\nconst hi = 3\nconst Ends = {lo, hi}\n\
               expect \"lo\": always x >= lo\nexpect \"ends\": always x in Ends\n";
    let asked = both(old, &old.replace("{lo, hi}", "{lo, 4}"));
    assert_eq!(rules(&asked), ["ends redefined"]);
    assert_eq!(added(&asked)[0], "const old.Ends = (set lo hi)");
}

#[test]
fn a_limit_comes_along_if_its_name_is_something_else_now() {
    let old = "const most = 3\nexpect \"few\": always x <= most\n";
    for now in [
        "var most: 0..9 = 9\naction Q:\n  when most == 9\n  most = 8\n",
        "def most = 9\naction Q:\n  when x > most\n  x = 0\n",
        "type T = most | b\nvar z: T = b\naction Q:\n  z = most\n",
        "action most:\n  x += 1\n",
    ] {
        let asked = both(old, now);
        assert_eq!(rules(&asked), ["few removed"], "{now}");
        assert_eq!(added(&asked)[0], "const old.most = 3");
    }
    // In a pattern, a constant is compared, and a variable is not.
    let old = "type Msg = Pay(n: 0..3)\nchannel net: Msg max 2\nconst k = 3\n\
               actor A:\n  var z: 0..9 = 0\n  on Pay(m) from net:\n    z = m\n\
               expect \"r\": never last step is A receives Pay(k)\n";
    let asked = both(old, &old.replace("const k = 3", "var k: 0..3 = 3"));
    assert_eq!(rules(&asked), ["r redefined"]);
    let rule = "expect \"r\": (never (last-step (receives A (call Pay old.k))))";
    assert_eq!(added(&asked)[1], rule);
}

#[test]
fn a_size_that_had_several_values_does_not_come_along() {
    let old = "const Size = 2\nvar z: 0..Size = Size\nexpect \"r\": always z <= Size\n\
               check:\n  Size in 1..3\n";
    let asked = both(old, &old.replace("Size", "Slots"));
    let why = "`Size` is not a constant of the model any more";
    assert_eq!(rules(&asked), [format!("r reworded: {why}")]);
    let asked = both(old, &old.replace("check:\n  Size in 1..3\n", ""));
    assert_eq!(rules(&asked), [""; 0]);
}

#[test]
fn a_value_that_is_still_there_needs_no_old_constant() {
    let old = "const Names = {ana, ben}\nvar holder: Names = ben\naction Swap:\n  holder = ben\n\
               expect \"r\": always holder != ana\n";
    let asked = both(
        old,
        &old.replace("Names", "People")
            .replace("ben", "cy")
            .replace("expect", "# "),
    );
    assert_eq!(rules(&asked), ["r removed"]);
    assert_eq!(added(&asked), ["expect \"r\": (always (!= holder ana))"]);
}

#[test]
fn a_variable_of_an_actor_or_a_field_that_is_gone_is_noticed() {
    let old = "type O = { most: 0..9 }\nvar o: O = O { most: 1 }\n\
               type Msg = Pay(n: 0..3)\nvar m: Msg = Pay(1)\n\
               actor A count 2:\n  var z: 0..9 = 0\n\
               expect \"r\": always all a in A: a.z < 3\n\
               expect \"s\": always o.most < 3\n\
               expect \"t\": always m.n < 3\n";
    for (name, rule) in [("z", 0), ("most", 1), ("n", 2)] {
        // A changed name everywhere is no other rule, and nothing to report.
        let new = old
            .replace(&format!("{name}: 0"), "other: 0")
            .replace(&format!("{name}: 1"), "other: 1")
            .replace(&format!(".{name} "), ".other ");
        let asked = both(old, &new);
        assert_eq!(asked.rules.len(), 1);
        let why = format!("`{name}` is not in the model any more");
        assert_eq!(asked.rules[0].name, ["r", "s", "t"][rule]);
        assert_eq!(asked.rules[0].why_not, Some(why));
    }
}

#[test]
fn a_monitor_with_another_name_is_left_out() {
    let old = "monitor \"up\":\n  var last: 0..9 = 0\n  assert x >= last\n";
    let asked = both(old, &old.replace("up", "never down"));
    assert_eq!(rules(&asked), [""; 0]);
}

#[test]
fn a_rule_knows_its_own_part_of_the_model() {
    let old = "expect \"few\": always x < 3\n\
               monitor \"up\":\n  var last: 0..9 = 0\n  assert x >= last\n";
    let asked = both(old, "expect \"mine\": always x < 9\n");
    let monitors: Vec<_> = asked.rules.iter().map(|r| r.is_monitor()).collect();
    assert_eq!(monitors, [false, true]);
    let few = &asked.rules[0];
    let items = asked.model(|_| true).items;
    let inside: Vec<_> = items.iter().filter(|item| few.has(item.span)).collect();
    assert_eq!(inside.len(), 1);
    let own = inside[0].span;
    let of = |start, end| few.has(qedo_core::Span { start, end });
    assert!(of(own.start + 1, own.end - 1));
    assert!(!of(own.start - 1, own.end));
    assert!(!of(own.start, own.end + 1));
}

#[test]
fn the_older_version_starts_behind_all_files_of_the_new_one() {
    let few = "expect \"few\": always x < 3\n";
    let lib = "var x: 0..9 = 0\nvar y: 0..9 = 0\n";
    let new = &format!("use \"lib.qed\" as l\n{lib}");
    let old = format!("{few}{lib}");
    // Where the items start, in order. The last one is the rule.
    let starts = |new: &str, files: Files| {
        let asked = with_files(&old, new, &[], files);
        assert_eq!(rules(&asked), ["few removed"]);
        let items = asked.model(|_| true).items;
        let mut starts: Vec<_> = items.iter().map(|i| i.span.start as usize).collect();
        starts.sort();
        starts
    };
    assert_eq!(starts(lib, &[]).last(), Some(&(lib.len() + 1)));
    let found = starts(new, &[("lib.qed", lib)]);
    let used = found.iter().find(|&&start| start >= new.len()).unwrap();
    assert_eq!(found.last(), Some(&(used + lib.len() + 1)));
}
