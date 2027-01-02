//! Model-only verification or a model and its annotated receiver.
//! Invoke the existing commands to preserve engine selection and isolate
//! their output streams, including any first-use translator diagnostics.
use super::{usage, Args, ExitCode};
use qedo_checker::verification::{
    jobs,
    summary::{Section, Summary},
};
use std::process::Command;

fn section(args: &[&str]) -> Section {
    let output =
        std::env::current_exe().and_then(|exe| Command::new(exe).args(args).arg("--json").output());
    let output = match output {
        Ok(o) => o,
        Err(e) => return Section::incomplete(&e.to_string()),
    };
    match serde_json::from_slice(&output.stdout) {
        Ok(doc) => Section::checked(output.status.code(), doc),
        Err(e) => Section::incomplete(&format!(
            "{e}: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )),
    }
}

fn automatic(path: &str, n: usize, src: &str) -> Summary {
    let model = |count: usize| section(&["check", path, "--workers", &count.to_string()]);
    let needs_proof = {
        !qedo_core::parse(src).model.annotations.is_empty()
            || !matches!(super::attach::header(src), Ok(None))
    };
    if !needs_proof {
        return Summary {
            model: model(n),
            implementation: None,
        };
    }
    // At most 32 instructions per call. A pair that can always advance
    // must finish in 64 events. Requesting progress exposes lock cycles.
    let proof = |count: usize| {
        section(&[
            "prove",
            path,
            "--object",
            "--strict",
            "--lower",
            "--concurrent",
            "--progress-steps",
            "64",
            "--jobs",
            &count.to_string(),
        ])
    };
    let (model, implementation) = match n {
        1 => (model(1), proof(1)),
        _ => std::thread::scope(|scope| {
            let checking = scope.spawn(|| model(1));
            let implementation = proof(n.saturating_sub(1));
            (checking.join().unwrap(), implementation)
        }),
    };
    Summary {
        model,
        implementation: Some(implementation),
    }
}

pub(super) fn run(path: &str, args: &Args) -> ExitCode {
    let Ok(count) = jobs(args.value("--jobs")) else {
        return usage();
    };
    if !path.ends_with(".qed") {
        return usage();
    }
    let report = match std::fs::read_to_string(path) {
        Ok(src) => {
            let mut report = automatic(path, count.get(), &src);
            if std::fs::read_to_string(path).as_deref().ok() != Some(src.as_str()) {
                report.model = Section::incomplete("model changed during verification");
            }
            report
        }
        Err(e) => Summary {
            model: Section::incomplete(&format!("{path}: {e}")),
            implementation: None,
        },
    };
    if args.flag("--json") {
        println!("{}", report.json());
    } else {
        print!("{}", report.text());
    }
    ExitCode::from(report.verdict().code())
}
