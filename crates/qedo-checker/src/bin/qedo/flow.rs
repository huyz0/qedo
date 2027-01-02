//! `qedo prove --lower`: prove a method from compiler output.
//!
//! A translator prints the method as a language-neutral program. The one for
//! `.go` files is `$QEDO_LOWER_GO`, else `qedo-lower-go` on `PATH`, else
//! the one built into this command. Other extensions work the same way.
use super::{prove::solve, usage, Args, ExitCode};
use qedo_checker::conform::project::Project;
use qedo_flow::{program::Program, Meaning, Plan};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    env, fs,
    hash::{DefaultHasher, Hash, Hasher},
    io::Write,
    path::{Path, PathBuf},
    process::Command,
};

const GO: [(&str, &str); 3] = [
    (
        "main.go",
        include_str!("../../../../../tools/lower/go/main.go"),
    ),
    (
        "go.mod",
        include_str!("../../../../../tools/lower/go/go.mod"),
    ),
    (
        "go.sum",
        include_str!("../../../../../tools/lower/go/go.sum"),
    ),
];

const JVM: [(&str, &str); 1] = [(
    "Lower.java",
    include_str!("../../../../../tools/lower/jvm/Lower.java"),
)];

const TS: [(&str, &str); 2] = [
    (
        "lower.cjs",
        include_str!("../../../../../tools/lower/ts/lower.cjs"),
    ),
    (
        "native.cjs",
        include_str!("../../../../../tools/lower/ts/native.cjs"),
    ),
];

pub(super) fn output(cmd: &mut Command) -> Result<String, String> {
    let name = cmd.get_program().to_string_lossy().into_owned();
    let out = cmd.output().map_err(|e| format!("{name}: {e}"))?;
    if !out.status.success() {
        let errors = String::from_utf8_lossy(&out.stderr);
        return Err(format!("{name}: {}", errors.trim()));
    }
    String::from_utf8(out.stdout).map_err(|e| format!("{name}: {e}"))
}

/// Where programs that Qedo builds or downloads on first use are kept.
pub(super) fn cache() -> Result<PathBuf, String> {
    if let Some(dir) = env::var_os("QEDO_CACHE").filter(|dir| !dir.is_empty()) {
        return Ok(dir.into());
    }
    // A relative one would mean the current folder, where anybody may have put
    // a program.
    let folder = |name: &str| {
        let dir = env::var_os(name).map(PathBuf::from);
        dir.filter(|dir| dir.is_absolute())
    };
    let base = folder("XDG_CACHE_HOME")
        .or_else(|| folder("LOCALAPPDATA"))
        .or_else(|| folder("HOME").map(|home| home.join(".cache")))
        .ok_or("set QEDO_CACHE to a writable directory")?;
    Ok(base.join("qedo"))
}

/// Write the files of a built-in helper to a directory named after their content
/// and what else decides the result.
fn unpack(name: &str, files: &[(&str, &str)], with: &str) -> Result<PathBuf, String> {
    let mut hash = DefaultHasher::new();
    (files, with).hash(&mut hash);
    let dir = cache()?.join(format!("{name}-{:016x}", hash.finish()));
    fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for (file, text) in files {
        let path = dir.join(file);
        if fs::read_to_string(&path).is_ok_and(|old| old == *text) {
            continue;
        }
        // Another process may read the file at the same moment.
        let part = dir.join(format!("{file}-{}", std::process::id()));
        fs::write(&part, text)
            .and_then(|()| fs::rename(&part, &path))
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(dir)
}

/// Build a helper in its own directory unless that was done before. `build`
/// gets the place for the result, which appears there only once complete. It is
/// built anew when `with` changes.
fn install(
    language: &str,
    files: &[(&str, &str)],
    with: &str,
    build: impl Fn(&Path) -> Command,
) -> Result<PathBuf, String> {
    let dir = unpack(&language.to_lowercase(), files, with)?;
    let tool = dir.join("lower").with_extension(env::consts::EXE_EXTENSION);
    if !tool.exists() {
        eprintln!("building the {language} translator (first use)");
        let part = dir.join(format!("lower-{}", std::process::id()));
        output(build(&part).current_dir(&dir))?;
        if let Err(e) = fs::rename(&part, &tool) {
            // Another process may have finished first.
            let _ = fs::remove_dir_all(&part);
            if !tool.exists() {
                return Err(e.to_string());
            }
        }
    }
    Ok(tool)
}

/// The translator for the file `source`.
fn builtin(ext: &str, source: &Path) -> Result<Command, String> {
    match ext {
        // It reads the standard library, so the Go of the code builds it. The
        // go.mod there can ask for another one than that on the `PATH`.
        "go" => {
            let mut c = Command::new("go");
            c.args(["env", "GOVERSION", "GOROOT", "GOHOSTOS", "GOHOSTARCH"]);
            // Go looks above `PWD` for a go.mod, which can be a link to the folder.
            let folder = source.parent().unwrap_or(Path::new("."));
            c.current_dir(folder).env("PWD", folder);
            let answer = output(&mut c)?;
            let [_, root, os, arch] = answer.lines().collect::<Vec<_>>()[..] else {
                return Err(format!("go env: unexpected answer {answer:?}"));
            };
            // Not the version alone: with a GOROOT in the environment, that is the
            // one of the `go` on the `PATH`, and another one builds.
            install("Go", &GO, &answer, |to| {
                let mut c = Command::new(Path::new(root).join("bin/go"));
                c.args(["build", "-mod=readonly", "-o"]).arg(to).arg(".");
                // Settings for the user's code must not decide how this is built.
                // `auto` is this very Go, or a newer one if this is too old.
                c.env("GOROOT", root).env("GOTOOLCHAIN", "auto");
                c.env("GOOS", os).env("GOARCH", arch);
                c.env("GO111MODULE", "on").env("GOWORK", "off");
                c
            })
            .map(Command::new)
        }
        "java" | "kt" => {
            // The classes also run on an older Java than the one that compiles them.
            let release = ["--release", "17"];
            let classes = install("JVM", &JVM, &release.concat(), |to| {
                let mut c = Command::new("javac");
                c.args(release).arg("-d").arg(to).arg("Lower.java");
                c
            })?;
            let mut c = Command::new("java");
            c.arg("-cp").arg(classes).arg("Lower");
            Ok(c)
        }
        "ts" => {
            let mut c = Command::new("node");
            c.arg(unpack("ts", &TS, "")?.join("lower.cjs"));
            Ok(c)
        }
        _ => Err(format!(
            "no translator for .{ext} files: put qedo-lower-{ext} on PATH"
        )),
    }
}

/// The program for an extension. The translator for Rust is part of this one.
fn translator(ext: &str, source: &Path) -> Result<Option<Command>, String> {
    if let Some(tool) = env::var_os(format!("QEDO_LOWER_{}", ext.to_uppercase())) {
        return Ok(Some(Command::new(tool)));
    }
    let name = Path::new(&format!("qedo-lower-{ext}")).with_extension(env::consts::EXE_EXTENSION);
    let found = env::var_os("PATH")
        .iter()
        .flat_map(env::split_paths)
        .map(|dir| dir.join(&name))
        .find(|path| path.is_file());
    match found {
        Some(path) => Ok(Some(Command::new(path))),
        None if ext == "rs" => Ok(None),
        None => builtin(ext, source).map(Some),
    }
}

fn program(args: &Args, project: &Project, ty: &str, key: &str) -> Result<Program, String> {
    let json = match args.value("--flow") {
        Some(path) => {
            let mut file = PathBuf::from(path);
            if args.value("--action") == Some("@all") {
                file.push(format!("{key}.json"));
            }
            fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?
        }
        None => {
            let method = if key == "@init" {
                if project.language() != "go" {
                    return Err("automatic initialization requires Go".into());
                }
                "@init"
            } else {
                project.method(key)?
            };
            lower(project, ty, method)?
        }
    };
    let program = Program::parse(&json)?;
    if args.value("--action") == Some("@all") && args.value("--flow").is_some() {
        let method = if key == "@init" {
            "Init"
        } else {
            project.method(key)?
        };
        if program.functions[&program.entry].name != method {
            return Err(format!("expected flow entry for {method}"));
        }
    }
    if args.flag("--strict")
        && key != "@init"
        && !matches!(
            program.functions[&program.entry].result.as_str(),
            "bool" | "error" | "int"
        )
    {
        return Err("strict mode requires a checked result".into());
    }
    Ok(program)
}

fn fields(project: &Project) -> BTreeMap<String, String> {
    let mut fields = project.aliases().clone();
    if fields.is_empty() {
        let names = project
            .bindings
            .lines()
            .find_map(|line| line.strip_prefix("// @qedo.state "))
            .unwrap_or("");
        fields = names
            .split_whitespace()
            .map(|n| (n.to_owned(), n.to_owned()))
            .collect::<BTreeMap<_, _>>();
    }
    fields
}

fn plan(
    args: &Args,
    project: &Project,
    ty: &str,
    key: &str,
    calls: &mut Vec<(String, Program)>,
) -> Result<Plan, String> {
    let code = program(args, project, ty, key)?;
    let plan = qedo_flow::plan(&project.model, key, &fields(project), &code)?;
    if args.flag("--concurrent") {
        calls.push((key.into(), code));
    }
    Ok(plan)
}

/// The type to prove: the one given, or the one the model is bound to.
fn implementation<'a>(args: &'a Args, project: &'a Project) -> Option<&'a str> {
    args.value("--impl").or_else(|| {
        project
            .bindings
            .lines()
            .find_map(|line| line.strip_prefix("// @qedo.model "))
            .and_then(|line| line.split_whitespace().nth(1))
    })
}

pub(super) fn run(args: &Args) -> ExitCode {
    let ([path], Some(key)) = (args.files.as_slice(), args.value("--action")) else {
        return usage();
    };
    let solver = args.value("--solver").unwrap_or("z3");
    let ms = args.value("--timeout-ms").unwrap_or("5000").parse::<u32>();
    let clash = args.flag("--compiler")
        || args.value("--studio").is_some()
        || (args.flag("--lower") && args.value("--flow").is_some());
    let (Ok(ms @ 1..), "z3" | "cvc5", false) = (ms, solver, clash) else {
        return usage();
    };
    let err = ExitCode::from(2);
    if key == "@all" {
        if args.flag("--init")
            || ["--smt-out", "--model", "--impl"]
                .iter()
                .any(|k| args.value(k).is_some())
        {
            return usage();
        }
        let mut report = json!({"solver":solver,"strict":args.flag("--strict"),"scope":"sequential receiver-file methods"});
        let status = group(args, path, solver, ms, &mut report);
        if args.flag("--json") {
            report["status"] = json!(outcome(status));
            println!("{report}");
        } else if args.flag("--object") {
            println!("Object result: {}", outcome(status));
        }
        return status;
    }
    let project = if path.ends_with(".qed") {
        if args.value("--model").is_some() {
            return usage();
        }
        super::attach::project(path, args).map(|(p, _)| p)
    } else if args.value("--attach").is_some() {
        return usage();
    } else {
        super::project(path, args.value("--model"))
    };
    let Ok(project) = project else {
        return err;
    };
    let Some(ty) = implementation(args, &project) else {
        return usage();
    };
    let key = if args.flag("--init") { "@init" } else { key };
    verify(
        args,
        &plan(args, &project, ty, key, &mut vec![]),
        ty,
        key,
        &Solver::new(solver),
        ms,
        &mut Value::Null,
    )
}

macro_rules! line {
    ($args:expr,$($arg:tt)*)=>{{
        if !$args.flag("--json"){println!($($arg)*);}
    }}
}

struct Solver<'a> {
    name: &'a str,
    path: std::sync::OnceLock<Result<PathBuf, String>>,
}
impl<'a> Solver<'a> {
    fn new(name: &'a str) -> Self {
        Self {
            name,
            path: Default::default(),
        }
    }
}

fn verify(
    args: &Args,
    prepared: &Result<Plan, String>,
    ty: &str,
    key: &str,
    backend: &Solver<'_>,
    ms: u32,
    report: &mut Value,
) -> ExitCode {
    let solver = backend.name;
    *report = json!({"action":key,"assumptions":[],"violations":[]});
    macro_rules! diagnostic {
        ($($arg:tt)*)=>{{
            let message=format!($($arg)*);
            report["diagnostic"]=json!(message);
            if !args.flag("--json"){eprintln!("{message}")}
        }}
    }
    let err = ExitCode::from(2);
    let plan = match prepared {
        Ok(plan) => plan,
        Err(e) => {
            diagnostic!("UNSUPPORTED {ty} {key}: {e}");
            return err;
        }
    };
    if let Some(dir) = args.value("--smt-out") {
        if let Err(e) = export(Path::new(dir), plan) {
            diagnostic!("ERROR exporting to {dir}: {e}");
            return err;
        }
    }
    line!(args, "{ty} {key} from compiler output, using {solver}");
    report["assumptions"] = json!(plan.assumptions);
    report["atomic"] = json!(plan.atomic);
    report["checks"] = json!(plan.queries.len());
    let assumptions = || {
        for assumption in &plan.assumptions {
            line!(args, "  assumes {assumption}");
        }
    };
    let grouped = args.value("--action") == Some("@all");
    if grouped {
        assumptions();
    }
    let program = match backend.path.get_or_init(|| super::solver::find(solver)) {
        Ok(program) => program,
        Err(e) => {
            diagnostic!("ERROR {solver}: {e}");
            return err;
        }
    };
    for query in &plan.queries {
        let (answer, details) = match solve(solver, program, ms, &query.smt, &query.symbols) {
            Ok(x) => x,
            Err(e) => {
                diagnostic!("ERROR {solver}: {e}");
                return err;
            }
        };
        let place = match &query.site {
            Some((file, line)) => format!("\n  at {file}:{line}"),
            None => String::new(),
        };
        let label = &query.label;
        match (answer.as_str(), &query.meaning) {
            ("unsat", Meaning::Violation | Meaning::Unsupported(_)) => {}
            ("sat", Meaning::Witness) => {}
            ("unsat", Meaning::Witness) => {
                diagnostic!("UNSUPPORTED {ty} {key}: the model never allows this action");
                return err;
            }
            ("sat", Meaning::Unsupported(why)) => {
                diagnostic!("UNSUPPORTED {ty} {key}: {why}{place}");
                return err;
            }
            ("sat", Meaning::Violation) if query.inexact => {
                diagnostic!("UNKNOWN {label}: depends on a value the proof does not track{place}");
                return err;
            }
            ("sat", Meaning::Violation) => {
                report["counterexample"] =
                    json!({"query":label,"witness":details,"site":query.site});
                line!(args, "COUNTEREXAMPLE {label} {details}{place}");
                // get-value returns (symbol value) pairs, possibly across lines.
                for pair in details.split(['(', ')']) {
                    let mut words = pair.split_whitespace();
                    if let (Some(flag), Some("true")) = (words.next(), words.next()) {
                        if let Some((_, reason)) =
                            query.failures.iter().find(|(name, _)| name == flag)
                        {
                            if matches!(
                                label.as_str(),
                                "linearizability" | "deadlock" | "progress-bound"
                            ) {
                                report["counterexample"]["schedule"] = json!(reason);
                                line!(args, "  schedule {reason}");
                                break;
                            }
                            report["violations"]
                                .as_array_mut()
                                .unwrap()
                                .push(json!(reason));
                            line!(args, "  violated {reason}");
                        }
                    }
                }
                return ExitCode::FAILURE;
            }
            ("unknown", _) => {
                diagnostic!("UNKNOWN {label} {details}{place}");
                return err;
            }
            _ => {
                diagnostic!("ERROR {solver}: {answer} {details}");
                return err;
            }
        }
    }
    if args.flag("--strict") && !plan.assumptions.is_empty() {
        diagnostic!("INCOMPLETE {ty} {key} depends on assumptions");
        return err;
    }
    line!(args, "PROVED {ty} {key} ({} checks)", plan.queries.len());
    if args.flag("--concurrent") {
        return ExitCode::SUCCESS;
    }
    match &plan.atomic {
        Some(why) => {
            line!(args, "  calls of this method cannot interleave: {why}");
            line!(args, "  other code that writes these fields is not checked");
        }
        None => line!(
            args,
            "  one call at a time: concurrent calls may interleave"
        ),
    }
    if !grouped {
        assumptions();
    }
    ExitCode::SUCCESS
}

fn export(dir: &Path, plan: &Plan) -> std::io::Result<()> {
    fs::create_dir_all(dir)?;
    for query in &plan.queries {
        fs::File::create_new(dir.join(format!("{}.smt2", query.label)))?
            .write_all(query.smt.as_bytes())?;
    }
    Ok(())
}

fn outcome(status: ExitCode) -> &'static str {
    if status == ExitCode::SUCCESS {
        "proved"
    } else if status == ExitCode::FAILURE {
        "counterexample"
    } else {
        "inconclusive"
    }
}

fn group(args: &Args, path: &str, solver: &str, ms: u32, report: &mut Value) -> ExitCode {
    use qedo_checker::verification::{discover, Receiver, Task};
    let err = ExitCode::from(2);
    let Ok((text, m)) = super::model(path, None) else {
        report["diagnostic"] = json!("model loading failed");
        return err;
    };
    let whole = super::attach::whole(path, &text);
    let load = || -> Result<_, String> {
        let ast =
            super::attach::annotated(&text, args)?.ok_or("group proofs need native annotations")?;
        discover(Path::new(path), &text, &ast, &whole, &m)
    };
    let Receiver {
        methods: projects,
        ignored,
        host,
    } = match load() {
        Ok(p) => p,
        Err(e) => {
            report["diagnostic"] = json!(e);
            eprintln!("UNSUPPORTED @all: {e}");
            return err;
        }
    };
    let mut result = ExitCode::SUCCESS;
    let mut rows = vec![];
    let mut methods = vec![];
    let mut coverage = vec![];
    let mut bound = std::collections::BTreeSet::new();
    let mut calls = vec![];
    let mut passed = std::collections::BTreeSet::new();
    let mut proved = 0;
    let mut failed = 0;
    let mut incomplete = 0;
    let ty = host.as_str();
    let backend = Solver::new(solver);
    // Prepare translators serially because the first invocation may install one.
    let prepared = projects
        .iter()
        .map(|(key, p)| (key, plan(args, p, ty, key, &mut calls)))
        .collect::<Vec<_>>();
    let run = |(key, proof): &(&String, Result<Plan, String>)| {
        let mut row = Value::Null;
        let status = verify(args, proof, ty, key, &backend, ms, &mut row);
        (status, row)
    };
    let workers = if args.flag("--json") {
        match qedo_checker::verification::jobs(args.value("--jobs"))
            .and_then(qedo_checker::verification::Workers::new)
        {
            Ok(pool) => Some(pool),
            Err(e) => {
                report["diagnostic"] = json!(e);
                return err;
            }
        }
    } else {
        None
    };
    let results = match &workers {
        Some(pool) => pool.map(&prepared, run),
        None => prepared.iter().map(run).collect(),
    };
    for ((key, project), (status, mut row)) in projects.iter().zip(results) {
        let method = project
            .method(key)
            .expect("direct project includes its action");
        bound.insert(method);
        row["method"] = json!(method);
        row["status"] = json!(outcome(status));
        methods.push(row);
        let outcome = if status == ExitCode::SUCCESS {
            passed.insert(Task::Method(key.clone()));
            proved += 1;
            "proved"
        } else if status == ExitCode::FAILURE {
            failed += 1;
            "counterexample"
        } else {
            incomplete += 1;
            "inconclusive"
        };
        rows.push(format!("  {ty}.{method} -> {key}  {outcome}"));
        if status != ExitCode::SUCCESS && result != ExitCode::FAILURE {
            result = status;
        }
    }
    let project = &projects[0].1;
    report["language"] = json!(project.language());
    let strict = args.flag("--strict");
    let mut gap = !ignored.is_empty() || incomplete != 0;
    let with_init = strict || args.flag("--object");
    report["receiver"] = json!(ty);
    report["methods"] = json!(methods);
    report["ignored"] = json!(ignored);
    if with_init {
        let mut init = Value::Null;
        let status = verify(
            args,
            &plan(args, project, ty, "@init", &mut vec![]),
            ty,
            "@init",
            &backend,
            ms,
            &mut init,
        );
        init["status"] = json!(outcome(status));
        report["initialization"] = init;
        if status == ExitCode::FAILURE {
            result = status;
        }
        if status != ExitCode::SUCCESS {
            gap = true;
        }
    }
    line!(args, "Object proof for {ty}");
    for row in rows {
        line!(args, "{row}");
    }
    line!(
        args,
        "Bound actions: proved {proved}, counterexamples {failed}, inconclusive {incomplete}"
    );
    for name in ignored {
        line!(args, "  ignored by model: {name}");
    }
    match project.declared_methods(ty) {
        Ok(names) => {
            for name in names {
                if !bound.contains(name) {
                    match unbound_writes(args, project, ty, name) {
                        Ok(fields) if fields.is_empty() => {
                            coverage.push(json!({"method":name,"effect":"read-only"}));
                            line!(args, "  read-only on mapped state: {ty}.{name}")
                        }
                        Ok(fields) => {
                            coverage.push(json!({"method":name,"effect":"writer","fields":fields}));
                            gap = true;
                            line!(
                                args,
                                "  unbound writer: {ty}.{name} may write {}",
                                fields.join(", ")
                            )
                        }
                        Err(why) => {
                            gap = true;
                            coverage.push(json!({"method":name,"effect":"unknown","reason":why}));
                            line!(
                                args,
                                "  unchecked method: {ty}.{name} (unknown effects: {why})"
                            )
                        }
                    }
                }
            }
        }
        Err(e) => {
            gap = true;
            report["inventory_error"] = json!(e);
            line!(args, "  method inventory unavailable: {e}")
        }
    }
    report["unbound"] = json!(coverage);
    if args.flag("--concurrent") {
        let buffered = args.flag("--store-buffer");
        let steps = args
            .value("--progress-steps")
            .map(|n| n.parse::<usize>().expect("validated progress bound"));
        if let Some(limit) = steps {
            report["progress_steps"] = json!(limit);
            line!(
                args,
                "  both calls must return within {limit} scheduling steps"
            );
        }
        let scope = if buffered {
            "two overlapping bound calls, FIFO store buffers, receiver file only"
        } else if args.flag("--triples") {
            "two and three overlapping bound calls, sequential consistency, receiver file only"
        } else {
            "two overlapping bound calls, sequential consistency, receiver file only"
        };
        report["scope"] = json!(scope);
        line!(args, "  scope: {scope}");
        let mut pairs = vec![];
        let fields = fields(project);
        let mut triples = vec![];
        let graph = qedo_checker::verification::plan(
            projects.iter().map(|(k, _)| k.clone()),
            args.flag("--triples"),
        );
        let tasks = graph
            .into_iter()
            .filter(|task| matches!(task, Task::Pair(..) | Task::Triple(..)))
            .collect::<Vec<_>>();
        let programs = calls
            .iter()
            .map(|call| (&call.0, call))
            .collect::<BTreeMap<_, _>>();
        let check = |task: &Task| {
            let names = match task {
                Task::Pair(a, b) => vec![a.as_str(), b.as_str()],
                Task::Triple(a, b, c) => vec![a.as_str(), b.as_str(), c.as_str()],
                _ => unreachable!(),
            };
            let key = names.join(" + ");
            let mut evidence = json!({"calls":names});
            let prepared = if !task.prerequisites().is_subset(&passed) {
                Err("prerequisite method proof did not pass".into())
            } else {
                match task {
                    Task::Pair(a, b) => pair(
                        &project.model,
                        &fields,
                        programs[a],
                        programs[b],
                        &mut evidence,
                        buffered,
                        steps,
                    ),
                    Task::Triple(a, b, c) => qedo_flow::linear::triple(
                        &project.model,
                        &fields,
                        [a, b, c].map(|name| (name.as_str(), &programs[name].1)),
                    )
                    .map(|checked| {
                        evidence["schedules"] = json!(checked.count);
                        checked.plan
                    }),
                    _ => unreachable!(),
                }
            };
            let mut row = Value::Null;
            let status = verify(args, &prepared, ty, &key, &backend, ms, &mut row);
            row["status"] = json!(outcome(status));
            row["analysis"] = evidence;
            (status, row)
        };
        let histories = match &workers {
            Some(pool) => pool.map(&tasks, check),
            None => tasks.iter().map(check).collect(),
        };
        for (task, (status, row)) in tasks.iter().zip(histories) {
            if status == ExitCode::FAILURE {
                result = status;
            }
            if status == err {
                gap = true;
            }
            match task {
                Task::Pair(..) => pairs.push(row),
                Task::Triple(..) => triples.push(row),
                _ => unreachable!(),
            }
        }
        if args.flag("--triples") {
            report["triples"] = json!(triples);
        }
        report["pairs"] = json!(pairs);
    } else if with_init {
        line!(args, "  scope: sequential calls, receiver file only");
    }
    report["coverage_gap"] = json!(gap);
    if with_init {
        if gap && result == ExitCode::SUCCESS {
            if !args.flag("--json") {
                eprintln!("INCOMPLETE object coverage");
            }
            return err;
        }
    } else {
        line!(
            args,
            "  unchecked: initialization, writers outside this file and concurrent interleavings"
        );
    }
    result
}

fn lower(project: &Project, ty: &str, method: &str) -> Result<String, String> {
    let source = project.path.canonicalize().map_err(|e| e.to_string())?;
    match translator(project.language(), &source)? {
        Some(mut tool) => output(tool.arg(source).arg(ty).arg(method)),
        None => qedo_lower_rust::lower(&source, ty, method),
    }
}

fn unbound_writes(
    args: &Args,
    project: &Project,
    ty: &str,
    method: &str,
) -> Result<Vec<String>, String> {
    let json = match args.value("--flow") {
        Some(dir) => {
            let file = Path::new(dir).join(format!("unbound-{method}.json"));
            fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?
        }
        None => lower(project, ty, method)?,
    };
    let program = Program::parse(&json)?;
    if program.functions[&program.entry].name != method {
        return Err(format!("expected flow entry for {method}"));
    }
    qedo_flow::mapped_writes(&project.model, project.aliases(), &program)
        .map(|s| s.into_iter().collect())
}

fn pair(
    model: &str,
    fields: &BTreeMap<String, String>,
    left: &(String, Program),
    right: &(String, Program),
    evidence: &mut Value,
    buffered: bool,
    steps: Option<usize>,
) -> Result<Plan, String> {
    use qedo_flow::concurrency::{accesses, Atomicity};
    let a = accesses(model, fields, &left.1)?;
    let b = accesses(model, fields, &right.1)?;
    *evidence = json!({"calls":[left.0,right.0],"reads":[a.reads,b.reads],"writes":[a.writes,b.writes],
    "common_locks":a.protection(&b),"interference":[a.interference_from(&b),b.interference_from(&a)],
    "atomicity":match a.atomic_with(&b){
        Atomicity::Independent=>json!("independent"),
        Atomicity::Unverified=>json!("unverified"),
        Atomicity::Serialized(lock)=>json!({"lock":lock,"candidates":[a.first_accesses,b.first_accesses]})
    }});
    let build = if buffered {
        qedo_flow::linear::buffered_pair
    } else {
        qedo_flow::linear::pair
    };
    let a = (left.0.as_str(), &left.1);
    let b = (right.0.as_str(), &right.1);
    let checked = match steps {
        Some(limit) => qedo_flow::linear::progress(model, fields, a, b, limit)?,
        None => build(model, fields, a, b)?,
    };
    evidence["schedules"] = json!(checked.count);
    Ok(checked.plan)
}
