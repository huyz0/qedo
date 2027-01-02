//! Validate a generated model without exploring it.
use std::process::ExitCode;

fn main() -> ExitCode {
    let path = std::env::args_os()
        .nth(1)
        .expect("usage: compile <model.qed>");
    let src = std::fs::read_to_string(path).expect("readable model");
    let parsed = qedo_core::parse(&src);
    let diagnostics = if parsed.has_errors() {
        parsed.diagnostics
    } else {
        match qedo_checker::compile::compile(&src, &parsed.model) {
            Ok(_) => return ExitCode::SUCCESS,
            Err(errors) => errors,
        }
    };
    let index = qedo_core::LineIndex::new(&src);
    for d in diagnostics {
        let (line, column) = index.line_col(&src, d.span.start);
        eprintln!("{line}:{column}: {}", d.message);
    }
    ExitCode::FAILURE
}
