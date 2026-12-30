//! Rules of an older version, asked of the model as it is now.

use qedo_checker::explore::{DiskOptions, Options, Verdict};
use qedo_checker::{check_older, check_with, Older, Report};
use qedo_core::ast::{Item, ItemKind};
use qedo_core::older::{Asked, Now};
use std::path::Path;
use std::sync::Arc;

fn loader(folder: &Path) -> qedo_checker::explore::LoadFn {
    let folder = folder.to_owned();
    Arc::new(move |path| std::fs::read_to_string(folder.join(path)).map_err(|e| e.to_string()))
}

fn ask(old: &str, new: &str) -> (Vec<Report>, Asked) {
    let older = Older {
        path: "old.qed".into(),
        text: old.into(),
        load: loader(Path::new("")),
    };
    check_older(new, &Options::default(), &older).unwrap_or_else(|e| panic!("{e:?}"))
}

/// The names of the rules in the first report and what became of them.
fn results(reports: &[Report]) -> Vec<(String, &'static str)> {
    let results = reports.iter().flat_map(|r| &r.results);
    let result = |r: &qedo_checker::PropResult| {
        let verdict = match &r.verdict {
            Verdict::Holds => "holds",
            Verdict::Witnessed(_) => "found",
            Verdict::Fails(_) => "fails",
            Verdict::Unknown(_) => "unknown",
        };
        (format!("{}{}", r.name, r.binding), verdict)
    };
    results.map(result).collect()
}

fn is_rule(item: &Item) -> bool {
    matches!(
        item.kind,
        ItemKind::Expect { .. } | ItemKind::Scenario { .. } | ItemKind::Monitor(_)
    )
}

/// The model without its rules, and without the definitions that only rules
/// use.
fn without_rules(src: &str) -> String {
    let mut text = src.to_owned();
    let mut items = qedo_core::parse(src).model.items;
    let mut blank = |item: &Item| {
        let part = &src[item.span.range()];
        let empty: String = part
            .chars()
            .map(|c| if c == '\n' { "\n" } else { " " })
            .collect();
        // Keep the length, in bytes.
        let empty = empty + &" ".repeat(part.len() - part.chars().count());
        text.replace_range(item.span.range(), &empty);
    };
    items.retain(|item| {
        if is_rule(item) || matches!(item.kind, ItemKind::Refines { .. }) {
            blank(item);
        }
        !is_rule(item) && !matches!(item.kind, ItemKind::Refines { .. })
    });
    loop {
        let words = |item: &Item| {
            let part = src[item.span.range()].to_owned();
            let split = part.split(|c: char| !c.is_alphanumeric() && c != '_');
            split.map(str::to_owned).collect::<Vec<_>>()
        };
        let all: Vec<_> = items.iter().map(words).collect();
        let used = |name: &str, own: usize| {
            let mut others = all.iter().enumerate().filter(|(i, _)| *i != own);
            others.any(|(_, words)| words.iter().any(|w| w == name))
        };
        let gone = items
            .iter()
            .enumerate()
            .position(|(i, item)| match &item.kind {
                ItemKind::Def(d) => !used(&d.name.name, i),
                _ => false,
            });
        let Some(gone) = gone else { return text };
        blank(&items.remove(gone));
    }
}

#[test]
fn each_rule_gives_the_same_when_the_model_lost_it() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let folders = [
        "tests/cases",
        "../../examples",
        "../../examples/patterns",
        "../../skills/qedo/examples",
    ];
    let mut count = 0;
    for folder in folders.map(|folder| root.join(folder)) {
        let files = std::fs::read_dir(&folder).unwrap();
        let mut files: Vec<_> = files.map(|f| f.unwrap().path()).collect();
        files.retain(|path| path.extension().is_some_and(|e| e == "qed"));
        files.sort();
        for path in files {
            let src = std::fs::read_to_string(&path).unwrap();
            let opts = Options {
                load: Some(loader(&folder)),
                max_states: Some(3000),
                workers: 2,
                ..Options::default()
            };
            // Some have mistakes on purpose.
            let Ok(before) = check_with(&src, &opts) else {
                continue;
            };
            let older = Older {
                path: "old.qed".into(),
                text: src.clone(),
                load: loader(&folder),
            };
            let (reports, asked) = check_older(&src, &opts, &older).unwrap();
            assert!(reports.is_empty(), "{path:?}");
            assert!(asked.rules.is_empty(), "{path:?}: {:?}", asked.rules);
            assert!(asked.premises.is_empty(), "{path:?}");

            let (reports, asked) = check_older(&without_rules(&src), &opts, &older).unwrap();
            let refines = "`refines` of an older version is not checked";
            for rule in &asked.rules {
                assert_eq!(rule.now, Now::Removed, "{path:?}: {}", rule.name);
                let why = rule.why_not.as_deref();
                assert!(why.is_none_or(|w| w == refines), "{path:?}: {why:?}");
            }
            let rules = asked.rules.iter().filter(|r| r.why_not.is_none());
            let names: Vec<_> = rules.map(|r| r.name.as_str()).collect();
            count += names.len();
            let of_rules = |reports: &[Report]| {
                let mut results = results(reports);
                results.retain(|(name, _)| {
                    let monitor = name.rsplit_once(": ").map(|(monitor, _)| monitor);
                    names.contains(&name.as_str()) || monitor.is_some_and(|m| names.contains(&m))
                });
                results
            };
            assert_eq!(of_rules(&reports), of_rules(&before), "{path:?}");
        }
    }
    assert!(count > 500, "{count}");
}

const COUNTER: &str = "\
var n: 0..9 = 0
action Up:
  when n < 5
  n += 1
action Down:
  when n > 0
  n -= 1
";

#[test]
fn a_rule_that_a_change_loosened_fails() {
    let old = COUNTER.to_owned() + "def few = n <= 3\nexpect \"few\": always few\n";
    let (reports, asked) = ask(&old, &old.replace("<= 3", "<= 5"));
    assert_eq!(asked.rules[0].now, Now::Redefined);
    assert_eq!(results(&reports)[0], ("few".into(), "fails"));
    // One that means the same holds, and so does one that the model never
    // needed.
    let (reports, _) = ask(&old.replace("<= 3", "< 6"), &old.replace("<= 3", "<= 5"));
    assert_eq!(results(&reports)[0], ("few".into(), "holds"));
}

#[test]
fn the_rules_of_the_model_itself_are_left_out() {
    let old = COUNTER.to_owned() + "expect \"same name\": always n <= 5\n";
    let new =
        COUNTER.to_owned() + "expect \"same name\": always n < 2\nexpect \"b\": always n < 1\n";
    let (reports, _) = ask(&old, &new);
    let names = ["same name", "no runtime errors", "no deadlock"];
    let all = names.map(|name| (name.to_owned(), "holds"));
    assert_eq!(results(&reports), all);
}

#[test]
fn a_rule_that_does_not_fit_any_more_hides_no_other() {
    let old = COUNTER.to_owned()
        + "expect \"a\": always n < 4\n\
           expect \"b\": always n in {1, 2} or n == 0\n\
           expect \"c\": always n != 1\n\
           scenario \"d\": [n == 5]\n";
    let new = "type T = a | b\nvar n: T = a\naction Up:\n  n = b\n";
    let (reports, asked) = ask(&old, new);
    let whys: Vec<_> = asked.rules.iter().map(|r| r.why_not.clone()).collect();
    assert_eq!(whys[0], None, "it fails when it is checked");
    for (why, line) in [(&whys[1], 9), (&whys[2], 10), (&whys[3], 11)] {
        let why = why.as_ref().unwrap();
        assert!(why.starts_with(&format!("old.qed, line {line}: ")), "{why}");
    }
    assert_eq!(results(&reports)[0], ("a".into(), "fails"));
}

#[test]
fn a_model_from_code_has_no_lines() {
    let older = Older {
        path: "old.qed".into(),
        text: COUNTER.to_owned() + "fair: Down\n",
        load: loader(Path::new("")),
    };
    let new = COUNTER.to_owned() + "fair: Up\n";
    for (made, place) in [(true, None), (false, Some("line 8"))] {
        let opts = Options {
            made,
            ..Options::default()
        };
        let (_, asked) = check_older(&new, &opts, &older).unwrap();
        let places = asked.premises.iter().map(|p| p.piece.place.as_deref());
        assert_eq!(places.collect::<Vec<_>>(), [Some("old.qed, line 8"), place]);
    }
}

#[test]
fn each_combination_of_a_sweep_is_asked() {
    let new = "const N = 2\nvar n: 0..9 = 0\naction Up:\n  when n < N\n  n += 1\n\
               done when n == N\ncheck:\n  N in 2..4\n";
    let old = new.to_owned() + "expect \"few\": always n < 4\n";
    let (reports, _) = ask(&old, new);
    let few: Vec<_> = reports
        .iter()
        .map(|r| results(std::slice::from_ref(r))[0].1)
        .collect();
    assert_eq!(few, ["holds", "holds", "fails"]);
}

#[test]
fn a_mistake_is_one_of_its_own_version() {
    let mistake = |old: &str, new: &str| {
        let older = Older {
            path: "old.qed".into(),
            text: old.into(),
            load: loader(Path::new("")),
        };
        let checked = check_older(new, &Options::default(), &older).map(|_| ());
        let mistakes = checked.expect_err("a mistake");
        let line = |text: &str| text[..mistakes.list[0].span.range().start].lines().count();
        (
            mistakes.in_older,
            line(if mistakes.in_older { old } else { new }),
        )
    };
    let old = COUNTER.to_owned() + "expect \"few\": always n < 4\n";
    let bad = COUNTER.replace("n -= 1", "m -= 1");
    assert_eq!(mistake(&old, &bad), (false, 7));
    assert_eq!(
        mistake(COUNTER, &bad),
        (false, 7),
        "also with nothing to ask"
    );
    let bad_rule = old.clone() + "expect \"b\": always m\n";
    assert_eq!(mistake(&old, &bad_rule), (false, 9), "in a rule of its own");
    assert_eq!(mistake(&bad, COUNTER), (true, 7));
    assert_eq!(mistake("\nexpect always\n", COUNTER), (true, 2));
}

#[test]
fn values_that_come_along_take_no_name_in_the_steps() {
    let old = COUNTER.to_owned()
        + "const Known = {who, she}\nexpect \"few\": always n <= 3 or len(Known) == 3\n";
    let new = COUNTER.replace("  n -= 1", "  match n:\n    case who:\n      n = who - 1");
    let (reports, asked) = ask(&old, &new);
    assert_eq!(asked.rules[0].why_not, None);
    assert_eq!(results(&reports)[0], ("few".into(), "fails"));
}

#[test]
fn many_rules_that_do_not_fit_are_all_found() {
    let mut old = COUNTER.to_owned();
    for i in 0..40 {
        let rule = if i % 7 == 3 { "n in {1, 2}" } else { "n < 9" };
        old += &format!("expect \"r{i}\": always n == 0 or {rule}\n");
    }
    let new = "type T = a | b\nvar n: T = a\naction Up:\n  n = b\n";
    let old = old.replace("n == 0 or n < 9", "n == n");
    let (_, asked) = ask(&old, new);
    for (i, rule) in asked.rules.iter().enumerate() {
        assert_eq!(rule.why_not.is_some(), i % 7 == 3, "{i}");
    }
}

#[test]
fn checks_of_single_monitors_do_not_continue_the_one_on_disk() {
    let stops = "monitor \"m\":\n  on Up:\n    let v = n\n    assert v < 3\n";
    let fine = "monitor \"fine\":\n  assert n < 9\n";
    let dir = std::env::temp_dir().join(format!("qedo-suite-older-{}-disk", std::process::id()));
    let older = Older {
        path: "old.qed".into(),
        text: COUNTER.to_owned() + stops + fine,
        load: loader(Path::new("")),
    };
    for resume in [false, true] {
        let opts = Options {
            disk: Some(DiskOptions {
                dir: dir.clone(),
                resume,
                every: std::time::Duration::from_secs(3600),
                model: 0,
            }),
            ..Options::default()
        };
        let (reports, _) = check_older(COUNTER, &opts, &older).unwrap();
        // One for each monitor, and none for other rules, as there are none.
        assert_eq!(reports.len(), 2, "{resume}");
        assert!(reports.iter().all(|r| r.error.is_none()), "{resume}");
        let failed = results(&reports[..1]);
        assert_eq!(failed[0], ("no runtime errors".into(), "fails"));
        let held = results(&reports[1..]);
        assert_eq!(held[0], ("fine: assertion".into(), "holds"));
        assert_eq!(reports[1].states, 6, "{resume}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_mistake_in_what_a_rule_brings_along_is_one_of_that_rule() {
    let rules = [
        "big or true",
        "n == n",
        "not big",
        "big",
        "n in {1}",
        "n == n or n == n",
    ];
    let mut old = COUNTER.to_owned() + "def big = n in {1, 2}\n";
    for (i, rule) in rules.iter().enumerate() {
        old += &format!("expect \"r{i}\": always {rule}\n");
    }
    let new = "type T = a | b\nvar n: T = a\ndef big = n == b\naction Up:\n  n = b\n";
    let (reports, asked) = ask(&old, new);
    let whys: Vec<_> = asked.rules.iter().map(|r| r.why_not.as_deref()).collect();
    for (i, line) in [(0, 8), (2, 8), (3, 8), (4, 13)] {
        let why = whys[i].unwrap_or_else(|| panic!("{i} fits"));
        let place = format!("old.qed, line {line}: ");
        assert!(
            why.starts_with(&place) && why.len() > place.len(),
            "{i}: {why}"
        );
    }
    assert_eq!((whys[1], whys[5]), (None, None));
    let held = [("r1".into(), "holds"), ("r5".into(), "holds")];
    assert_eq!(results(&reports)[..2], held);
}

#[test]
fn a_monitor_that_stops_does_not_stop_the_others() {
    let few = "expect \"few\": always n <= 3\n";
    // It cannot start.
    let old = COUNTER.to_owned() + "monitor \"m\":\n  var top: 0..3 = n\n  assert top <= 3\n" + few;
    let (reports, _) = ask(&old, &COUNTER.replace("= 0", "= 5"));
    assert_eq!(results(&reports[..1])[0], ("few".into(), "fails"));
    assert!(reports[1].error.as_ref().unwrap().contains("top"));
    assert_eq!(reports.len(), 2);
    // A mistake in a step of it.
    let old = COUNTER.to_owned()
        + few
        + "monitor \"w\":\n  on Up:\n    let v = n\n    assert v < 3\n\
               monitor \"fine\":\n  assert n < 9\n";
    let (reports, _) = ask(&old, COUNTER);
    assert_eq!(reports.len(), 3);
    assert_eq!(results(&reports[..1])[0], ("few".into(), "fails"));
    assert_eq!(
        results(&reports[1..2])[..1],
        [("no runtime errors".into(), "fails")]
    );
    assert_eq!(
        results(&reports[2..])[0],
        ("fine: assertion".into(), "holds")
    );
    // Without such a mistake there is one report for all.
    let (reports, _) = ask(&old.replace("v < 3", "v < 9"), COUNTER);
    assert_eq!(reports.len(), 1);
}
