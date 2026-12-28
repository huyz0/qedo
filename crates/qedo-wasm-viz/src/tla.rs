//! Turns TLA+ modules and a `.cfg` file into a Qedo model, for Studio.

use qedo_core::diagnostic::{Diagnostic, Severity};
use qedo_core::span::{LineIndex, Span};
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
        at.and_then(|i| texts.get(i)).map_or("", String::as_str)
    };
    let module = format!("{root}.tla");
    // The importer is not there yet, so this finds only mistakes in the syntax.
    let (file, problem) = if let Err(d) = qedo_tla::parse(text(&module)) {
        (module.as_str(), d)
    } else if let Err(d) = qedo_tla::cfg::parse(text(config)) {
        (config, d)
    } else {
        let message = "Studio cannot import TLA+ yet";
        (module.as_str(), Diagnostic::error(Span::at(0), message))
    };
    json!({"error": note(file, text(file), &problem), "missing": []}).to_string()
}

/// What Studio shows for a problem in one of the files.
fn note(file: &str, src: &str, problem: &Diagnostic) -> Value {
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

    const GOOD: &str = "---- MODULE Bank ----\nVARIABLE x\n====\n";

    fn import(module: &str, config: &str) -> Value {
        let names = ["Other.tla", "Bank.tla", "Bank.cfg"].map(String::from);
        let texts = ["", module, config].map(String::from);
        let answer = import_tla("Bank", "Bank.cfg", names.into(), texts.into());
        serde_json::from_str(&answer).unwrap()
    }

    #[test]
    fn a_mistake_has_its_file_and_place() {
        let answer = import("---- MODULE Bank ----\nx == 1 +\n====\n", "INIT");
        assert_eq!(answer["error"]["file"], "Bank.tla", "{answer}");
        assert_eq!(answer["error"]["line"], 3);
        assert_eq!(answer["error"]["column"], 1);
        assert_eq!(answer["error"]["severity"], "error");
        assert_eq!(answer["missing"], json!([]));

        let answer = import(GOOD, "INIT Init\nINIT Next\n");
        assert_eq!(answer["error"]["file"], "Bank.cfg", "{answer}");
        assert_eq!(answer["error"]["line"], 2);
    }

    #[test]
    fn files_without_mistakes_are_not_imported_yet() {
        let answer = import(GOOD, "INIT Init\nNEXT Next\n");
        assert_eq!(answer["error"]["message"], "Studio cannot import TLA+ yet");
        assert_eq!(answer["error"]["from"], 0);
    }

    #[test]
    fn places_count_utf_16_units() {
        let src = "é 😀 x\n😀 bad";
        let start = src.find("bad").unwrap();
        let problem = Diagnostic::warning(Span::new(start, src.len()), "no").with_help("yes");
        assert_eq!(
            note("A.tla", src, &problem),
            json!({
                "file": "A.tla", "from": 10, "to": 13, "line": 2, "column": 3,
                "severity": "warning", "message": "no", "help": "yes",
            })
        );
        let end = note("A.tla", src, &Diagnostic::error(Span::at(src.len()), "no"));
        assert_eq!((&end["from"], &end["to"]), (&json!(13), &json!(13)));
        assert_eq!(end["help"], Value::Null);
    }
}
