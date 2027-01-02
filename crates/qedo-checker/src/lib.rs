//! The Qedo model checker.
//!
//! [`check`] parses a model, compiles it to a transition system
//! ([`ir::Model`]), explores every reachable state, and decides each
//! property: invariants, deadlock and runtime errors, `possible` and
//! `always possible`, `conserved`, event patterns and scenarios, and
//! temporal formulas under fairness (with lasso counterexamples).
//!
//! ```
//! let src = "var x: 0..3 = 0\naction Up:\n    when x < 3\n    x += 1\nexpect \"small\": always x <= 3\n";
//! let reports = qedo_checker::check(src).unwrap();
//! assert!(reports[0].all_hold() || reports[0].result("small").is_some());
//! ```
//!
//! Checking a model does no I/O unless [`explore::Options::disk`] asks for it,
//! so the same code runs in the browser. [`conform`] compares models with the
//! source code and the logs of programs, and brings in a parser per language.

#![deny(unsafe_op_in_unsafe_fn)]

pub mod checkpoint;
mod circle;
pub mod cli;
pub mod column;
pub mod compile;
pub mod conform;
mod conservation;
#[cfg(any(not(target_family = "wasm"), feature = "debugger"))]
pub mod debug;
#[cfg(unix)]
pub mod disk;
#[cfg(any(not(target_family = "wasm"), feature = "debugger"))]
pub mod engines;
pub mod eval;
pub mod exec;
pub mod explore;
pub mod fxhash;
mod ignored;
pub mod infer;
pub mod ir;
pub mod json;
pub mod live;
pub mod places;
mod reads;
mod reduce;
mod relies;
pub mod report;
pub mod sorted;
pub mod store;
#[cfg(not(target_family = "wasm"))]
pub mod suggest;
pub mod symmetry;
pub mod tla;
pub mod ty;
mod unforced;
mod unreached;
mod vacuity;
pub mod value;
#[cfg(not(target_family = "wasm"))]
pub mod verification;
pub mod visit;
pub mod waiting;
pub mod walk;
#[cfg(any(not(target_family = "wasm"), feature = "debugger"))]
pub mod witness;
mod workers;

pub use explore::{PropResult, Trace, Verdict};
pub use report::{render, Report};

use qedo_core::older::{Asked, Change, Rule};
use qedo_core::Diagnostic;

/// Parses, compiles and checks a model. A `check:` sweep gives one report per
/// combination of constants. Syntax and model errors come back as diagnostics.
pub fn check(src: &str) -> Result<Vec<Report>, Vec<Diagnostic>> {
    check_with(src, &explore::Options::default())
}

/// [`check`] with options: worker threads, progress reports, a stop signal.
/// The reports are the same whatever the number of workers.
pub fn check_with(src: &str, opts: &explore::Options) -> Result<Vec<Report>, Vec<Diagnostic>> {
    let load = opts.load.as_deref();
    let parsed = qedo_core::refine::parse(src, load.map(|load| load as _));
    if parsed.has_errors() {
        return Err(parsed.diagnostics);
    }
    check_model(src, &parsed.model, opts)
}

/// Checks the rules that an older version of a model has, as far as the model
/// at `src` does not have them as they were. They take the place of its own
/// rules. There are no reports if there is no rule to check.
pub fn check_older(
    src: &str,
    opts: &explore::Options,
    older: &Older,
) -> Result<(Vec<Report>, Asked), Mistakes> {
    let own = |list| Mistakes {
        in_older: false,
        list,
    };
    let load = opts.load.as_deref().map(|load| load as _);
    let load_older = Some(&*older.load as _);
    let whole = |src: &str, load| {
        let parsed = qedo_core::refine::parse(src, load);
        match parsed.has_errors() {
            true => Err(parsed.diagnostics),
            false => compile::compile(src, &parsed.model),
        }
    };
    whole(&older.text, load_older).map_err(|list| Mistakes {
        in_older: true,
        list,
    })?;
    // Also what is wrong with its own rules.
    whole(src, load).map_err(own)?;
    let old = (older.text.as_str(), load_older);
    let mut asked = qedo_core::older::compare((src, load), &older.path, old).map_err(own)?;
    if opts.made {
        // Nobody has seen the lines of the model.
        for premise in &mut asked.premises {
            if premise.now == Change::Added {
                premise.piece.place = None;
            }
        }
    }
    let fits = |r: &Rule| r.why_not.is_none();
    let open = (0..asked.rules.len()).filter(|i| fits(&asked.rules[*i]));
    for (i, why) in misfits(src, &asked, open.collect()) {
        asked.rules[i].why_not = Some(why);
    }
    let run = |pick: &dyn Fn(&Rule) -> bool, opts: &explore::Options| {
        check_model(src, &asked.model(|r| fits(r) && pick(r)), opts).map_err(own)
    };
    let monitors: Vec<&Rule> = asked.rules.iter().filter(|r| r.is_monitor()).collect();
    let mut reports = match asked.rules.iter().any(fits) {
        true => run(&|_| true, opts)?,
        false => vec![],
    };
    if monitors.iter().any(|m| fits(m)) && reports.iter().any(report::stopped) {
        // A monitor can have stopped the check of all the others.
        let opts = explore::Options {
            disk: None,
            ..opts.clone()
        };
        reports = match asked.rules.iter().any(|r| fits(r) && !r.is_monitor()) {
            true => run(&|r| !r.is_monitor(), &opts)?,
            false => vec![],
        };
        for monitor in monitors.into_iter().filter(|m| fits(m)) {
            reports.extend(run(&|r| std::ptr::eq(r, monitor), &opts)?);
        }
    }
    Ok((reports, asked))
}

/// The rules of `these` that do not fit the model, each with what is wrong.
fn misfits(src: &str, asked: &Asked, mut these: Vec<usize>) -> Vec<(usize, String)> {
    let mut found = vec![];
    // Most mistakes are in a rule itself, which one look at all of them finds.
    let model = only(asked, &these);
    let mistakes = compile::mistakes(src, &model);
    these.retain(|i| {
        let own = mistakes.iter().find(|m| asked.rules[*i].has(m.span));
        found.extend(own.map(|m| (*i, model.place(m.clone()).message)));
        own.is_none()
    });
    found.extend(misfits_apart(src, asked, &these));
    found
}

/// [`misfits`] for mistakes that can be in what a rule brings along, or that
/// only show without those of others.
fn misfits_apart(src: &str, asked: &Asked, these: &[usize]) -> Vec<(usize, String)> {
    let model = only(asked, these);
    let mistakes = compile::mistakes(src, &model);
    let Some(first) = mistakes.into_iter().next() else {
        return vec![];
    };
    if let [one] = these {
        return vec![(*one, model.place(first).message)];
    }
    let (some, others) = these.split_at(these.len() / 2);
    let mut found = misfits_apart(src, asked, some);
    found.extend(misfits_apart(src, asked, others));
    found
}

fn only(asked: &Asked, these: &[usize]) -> qedo_core::ast::Model {
    let picked: Vec<_> = these.iter().map(|i| &asked.rules[*i]).collect();
    asked.model(|rule| picked.iter().any(|r| std::ptr::eq(*r, rule)))
}

/// Mistakes in one of the two versions, placed in its text.
#[derive(Debug)]
pub struct Mistakes {
    pub in_older: bool,
    pub list: Vec<Diagnostic>,
}

/// An older version of a model.
pub struct Older {
    /// What results call it.
    pub path: String,
    pub text: String,
    /// Reads the modules that it uses.
    pub load: explore::LoadFn,
}

fn check_model(
    src: &str,
    model: &qedo_core::ast::Model,
    opts: &explore::Options,
) -> Result<Vec<Report>, Vec<Diagnostic>> {
    let models = compile::compile(src, model)?;
    check_compiled(src, model, opts, models)
}

/// Supply a solver for an optional proof without making the default library
/// checker start processes or do network I/O.
#[cfg(not(target_family = "wasm"))]
pub fn check_with_solver(
    src: &str,
    opts: &explore::Options,
    ask: qedo_induct::Ask,
) -> Result<Vec<Report>, Vec<Diagnostic>> {
    let parsed = qedo_core::refine::parse(src, opts.load.as_deref().map(|load| load as _));
    if parsed.has_errors() {
        return Err(parsed.diagnostics);
    }
    let mut models = compile::compile(src, &parsed.model)?;
    if engines::has_family(&models) {
        engines::conservation(src, &parsed.model, &mut models, ask);
    }
    check_compiled(src, &parsed.model, opts, models)
}

fn check_compiled(
    src: &str,
    model: &qedo_core::ast::Model,
    opts: &explore::Options,
    mut models: Vec<ir::Model>,
) -> Result<Vec<Report>, Vec<Diagnostic>> {
    if opts.made {
        for m in &mut models {
            std::sync::Arc::make_mut(&mut m.sources).made = true;
        }
    }
    let n = models.len();
    let folder = |d: &explore::DiskOptions, k: usize| match n {
        1 => d.dir.clone(),
        _ => d.dir.join(format!("model-{}", k + 1)),
    };
    #[cfg(unix)]
    let _claim = match &opts.disk {
        // Random runs keep nothing on disk.
        Some(d)
            if n > 1
                && models
                    .iter()
                    .any(|m| opts.engine.unwrap_or(m.settings.engine) != ir::Engine::Simulate) =>
        {
            if !d.resume {
                // If this fails, each model reports it.
                let _ = std::fs::create_dir_all(&d.dir);
            }
            let claim = disk::claim(&d.dir);
            if let Err(e) = &claim {
                if e.kind() == std::io::ErrorKind::ResourceBusy {
                    let why = format!("cannot keep states in {}: {e}", d.dir.display());
                    let refuse = |m| report::Report::failed(m, why.clone());
                    return Ok(models.into_iter().map(refuse).collect());
                }
            }
            if !d.resume {
                // This run may end before it reaches every model. Resuming it
                // must not find what an older run left for the others.
                (0..n).for_each(|k| disk::forget(&folder(d, k)));
            }
            claim.ok()
        }
        _ => None,
    };
    // Whether a model of this sweep continued from its checkpoint, which
    // shows that the directory belongs to the same source and settings.
    let mut resumed = false;
    let mut left = report::EFFORT;
    let mut reports: Vec<Report> = models
        .into_iter()
        .enumerate()
        .map(|(k, m)| match &opts.disk {
            // Each model of a sweep gets its own directory, and checkpoints
            // know the checker's version, the source and which model they
            // are for.
            Some(d) => {
                let mut d = d.clone();
                d.dir = folder(&d, k);
                let saved = d.dir.join(checkpoint::FILE).exists();
                // The earlier run ended before it reached this model.
                d.resume &= saved || !resumed;
                let version = env!("CARGO_PKG_VERSION");
                // With what `refines` stands for.
                let outline = qedo_core::outline(model);
                let id = format!("{}\0{version}\0{k}\0{src}\0{outline}", d.model);
                d.model = store::hash(id.as_bytes());
                let opts = explore::Options {
                    disk: Some(d),
                    ..opts.clone()
                };
                let report = report::run_with(m, &opts, &mut left);
                resumed |= saved && report.error.is_none();
                report
            }
            None => report::run_with(m, opts, &mut left),
        })
        .collect();
    // Some combinations of a sweep may have nothing to check, but not all.
    if reports.iter().all(|r| r.error.is_none() && r.states == 0) {
        for r in &mut reports {
            r.error = Some(report::no_start(&r.model));
        }
    }
    Ok(reports)
}
