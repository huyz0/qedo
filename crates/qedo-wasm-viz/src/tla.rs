//! Turns TLA+ modules and a `.cfg` file into a Qedo model, for Studio.

use qedo_core::diagnostic::Severity;
use qedo_core::span::LineIndex;
use qedo_tla::import::import_with_data;
use qedo_tla::names::{File, Problem};
use serde_json::{json, Value};

/// The model for the module `root`, given without `.tla`, and the settings in the file `config`.
/// `names` are all files that are open, with `texts` in the same order.
///
/// The answer is `{"qedo": text, "notes": [N]}`, or `{"error": N, "missing": [module]}` with the
/// modules that no open file gives. Each `N` is `{file, from, to, line, column, severity, message,
/// help}`: `from` and `to` count UTF-16 units, as CodeMirror does, `line` and `column` start at 1.
#[cfg_attr(target_arch = "wasm32", wasm_bindgen::prelude::wasm_bindgen)]
pub fn import_tla(root: &str, config: &str, names: Vec<String>, texts: Vec<String>) -> String {
    let text = |name: &str| {
        let at = names.iter().position(|n| n == name);
        at.and_then(|at| texts.get(at)).cloned()
    };
    let settings = File {
        name: config.to_string(),
        text: text(config).unwrap_or_default().into(),
        as_written: None,
    };
    let data = |path: &str| {
        let file = path.rsplit('/').next()?;
        (file == format!("{root}.ndjson"))
            .then(|| text(file))
            .flatten()
    };
    match import_with_data(
        root,
        settings,
        &|module| text(&format!("{module}.tla")),
        &data,
    ) {
        Ok(model) => json!({
            "qedo": model.text,
            "notes": model.notes.iter().map(note).collect::<Vec<_>>(),
        }),
        Err(failed) => json!({"error": note(&failed.problem), "missing": failed.missing}),
    }
    .to_string()
}

/// What Studio shows for a problem in one of the files.
fn note(problem: &Problem) -> Value {
    let src = &*problem.text;
    let file = &problem.file;
    let problem = &problem.diagnostic;
    let units = |offset: u32| {
        src.char_indices()
            .take_while(|(at, _)| *at < offset as usize)
            .map(|(_, c)| c.len_utf16())
            .sum::<usize>()
    };
    let (line, column) = LineIndex::new(src).line_col(src, problem.span.start);
    json!({
        "file": file,
        "from": units(problem.span.start),
        "to": units(problem.span.end),
        "line": line,
        "column": column,
        "severity": match problem.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        },
        "message": problem.message,
        "help": problem.help,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use qedo_core::diagnostic::Diagnostic;
    use qedo_core::span::Span;

    const GOOD: &str = "---- MODULE Bank ----\nVARIABLE x\n====\n";

    fn answer_to(module: &str, config: &str) -> Value {
        let names = ["Other.tla", "Bank.tla", "Bank.cfg"].map(String::from);
        let texts = ["", module, config].map(String::from);
        let answer = import_tla("Bank", "Bank.cfg", names.into(), texts.into());
        serde_json::from_str(&answer).unwrap()
    }

    #[test]
    fn a_mistake_has_its_file_and_place() {
        let answer = answer_to("---- MODULE Bank ----\nx == 1 +\n====\n", "INIT");
        assert_eq!(answer["error"]["file"], "Bank.tla", "{answer}");
        assert_eq!(answer["error"]["line"], 3);
        assert_eq!(answer["error"]["column"], 1);
        assert_eq!(answer["error"]["severity"], "error");
        assert_eq!(answer["missing"], json!([]));

        let answer = answer_to(GOOD, "INIT Init\nINIT Next\n");
        assert_eq!(answer["error"]["file"], "Bank.cfg", "{answer}");
        assert_eq!(answer["error"]["line"], 2);
    }

    #[test]
    fn files_become_a_model() {
        let bank = "---- MODULE Bank ----\nVARIABLE x\nInit == x = 1\nNext == x' = x\n====\n";
        let answer = answer_to(bank, "INIT Init\nNEXT Next\n");
        let model = answer["qedo"].as_str().unwrap_or_default();
        assert!(qedo_checker::check(model).is_ok(), "{answer}");
        assert_eq!(answer["notes"], json!([]));
    }

    #[test]
    fn modules_without_a_file_are_named() {
        let bank = "---- MODULE Bank ----\nEXTENDS Money\n====\n";
        let answer = answer_to(bank, "INIT Init");
        assert_eq!(answer["missing"], json!(["Money"]));
        assert_eq!(answer["error"]["line"], 2, "{answer}");
    }

    #[test]
    fn places_count_utf_16_units() {
        let src = "é 😀 x\n😀 bad";
        let start = src.find("bad").unwrap();
        let in_file = |diagnostic| Problem {
            file: "A.tla".to_string(),
            text: src.into(),
            diagnostic,
        };
        let problem = Diagnostic::warning(Span::new(start, src.len()), "no").with_help("yes");
        assert_eq!(
            note(&in_file(problem)),
            json!({
                "file": "A.tla", "from": 10, "to": 13, "line": 2, "column": 3,
                "severity": "warning", "message": "no", "help": "yes",
            })
        );
        let end = note(&in_file(Diagnostic::error(Span::at(src.len()), "no")));
        assert_eq!((&end["from"], &end["to"]), (&json!(13), &json!(13)));
        assert_eq!(end["help"], Value::Null);
    }
}
