//! The solver for proofs. Z3 is the version that Qedo is tested with: the `z3`
//! on `PATH` if it is that one, else a download that is kept for later.
//! `QEDO_Z3` names another program.
use super::flow::{cache, output};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::Cursor,
    path::{Path, PathBuf},
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

/// The version, and the files of its official release. See `tools/z3/z3.py`.
const LIST: &str = include_str!("../../../z3.txt");

const RELEASES: &str = "https://github.com/Z3Prover/z3/releases/download";

/// A file of a release, for one system.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Package<'a> {
    file: &'a str,
    /// Its SHA-256 in hexadecimal digits.
    digest: &'a str,
}

/// The version in a list, and its package for a system.
fn tested<'a>(list: &'a str, system: &str) -> (&'a str, Option<Package<'a>>) {
    let mut version = "";
    let mut package = None;
    for line in list.lines() {
        match line.split_whitespace().collect::<Vec<_>>()[..] {
            ["version", name] => version = name,
            [name, file, digest] if name == system => package = Some(Package { file, digest }),
            _ => {}
        }
    }
    (version, package)
}

/// The version of a program, if it is Z3 and runs.
fn version(program: &Path) -> Option<String> {
    let text = output(Command::new(program).arg("--version")).ok()?;
    let version = text.strip_prefix("Z3 version ")?.split_whitespace().next();
    version.map(str::to_owned)
}

/// Ordinary checks may use an installed solver but never download one.
pub(super) fn local() -> PathBuf {
    if let Some(path) = env::var_os("QEDO_Z3").filter(|path| !path.is_empty()) {
        return path.into();
    }
    let system = format!("{}-{}", env::consts::OS, env::consts::ARCH);
    if let (Some(package), Ok(folder)) = (tested(LIST, &system).1, cache()) {
        let cached = folder
            .join(package.file.trim_end_matches(".whl"))
            .join("z3")
            .with_extension(env::consts::EXE_EXTENSION);
        if cached.is_file() {
            return cached;
        }
    }
    "z3".into()
}

/// The program to start for `z3` or `cvc5`.
pub(super) fn find(solver: &str) -> Result<PathBuf, String> {
    if solver != "z3" {
        return Ok(solver.into());
    }
    if let Some(own) = env::var_os("QEDO_Z3").filter(|own| !own.is_empty()) {
        let own = PathBuf::from(own);
        // Windows finds `z3.exe` also as `z3`.
        let mut long = own.clone().into_os_string();
        long.push(env::consts::EXE_SUFFIX);
        // A name alone is on `PATH`.
        if own.components().count() > 1 && !own.is_file() && !Path::new(&long).is_file() {
            return Err(format!("QEDO_Z3 names {}, which is no file", own.display()));
        }
        return Ok(own);
    }
    let system = format!("{}-{}", env::consts::OS, env::consts::ARCH);
    let (tested, package) = tested(LIST, &system);
    let own = version(Path::new(solver));
    if own.as_deref() == Some(tested) {
        return Ok(solver.into());
    }
    // With another one at hand, nobody should wait long for a connection.
    let patience = match own {
        Some(_) => ["--connect-timeout", "5", "--retry", "0"],
        None => ["--connect-timeout", "10", "--retry", "2"],
    };
    let program = match package {
        Some(package) => cache().and_then(|dir| install(&dir, tested, package, "curl", &patience)),
        None => Err(format!("it has no file for {system}")),
    };
    program.or_else(|why| match own {
        Some(own) => {
            note(&format!(
                "using Z3 {own} from PATH, because Z3 {tested} is not available: {why} \
                 (QEDO_Z3=z3 always uses the one from PATH)"
            ));
            Ok(solver.into())
        }
        None => Err(format!("Z3 {tested} is not available: {why}")),
    })
}

/// Says on one line what happens with the solver. It is no error.
fn note(text: &str) {
    eprintln!("{}", text.replace(['\r', '\n'], " "));
}

/// Whether a line of the command is one of [`note`].
pub(super) fn is_note(line: &str) -> bool {
    line.starts_with("downloading Z3 ") || line.starts_with("using Z3 ")
}

/// Marks a folder that is not complete yet.
const PART: &str = ".part-";

/// Longer than any download takes, in seconds.
const LONGEST: u64 = 3600;

/// How long to remember that a program does not run here, in seconds. The
/// system can get an update.
const REMEMBERED: u64 = 24 * 3600;

/// The seconds since a file or folder changed, if it is there.
fn age(path: &Path) -> Option<u64> {
    let changed = fs::metadata(path).and_then(|about| about.modified()).ok()?;
    // The clock of a shared drive can be ahead of this one.
    Some(changed.elapsed().unwrap_or_default().as_secs())
}

/// Downloads a package with `curl` into its own folder in `cache`, unless that
/// was done before.
fn install(
    cache: &Path,
    tested: &str,
    package: Package,
    curl: &str,
    patience: &[&str],
) -> Result<PathBuf, String> {
    // It has the number of the build, which can change alone, and the system,
    // because two of them can share a home.
    let name = package.file.trim_end_matches(".whl");
    let dir = cache.join(name);
    let program = |dir: &Path| dir.join("z3").with_extension(env::consts::EXE_EXTENSION);
    let works = |dir: &Path| version(&program(dir)).as_deref() == Some(tested);
    if works(&dir) {
        return Ok(program(&dir));
    }
    // Without this, each command would download it again, for nothing.
    let useless = cache.join(format!("{name}.does-not-run"));
    let does_not_run = || "the program does not run on this system".to_owned();
    if age(&useless).is_some_and(|age| (0..REMEMBERED).contains(&age)) {
        return Err(does_not_run());
    }
    note(&format!("downloading Z3 {tested} (first use)"));
    let error = |e| format!("{}: {e}", cache.display());
    fs::create_dir_all(cache).map_err(error)?;
    remove_old_parts(cache);
    // Another process may do the same at this moment, also one with the same
    // number in another container.
    let now = SystemTime::now().duration_since(UNIX_EPOCH);
    let now = now.unwrap_or_default().as_nanos();
    let part = cache.join(format!("{name}{PART}{}-{now}", std::process::id()));
    fs::create_dir(&part).map_err(error)?;
    let archive = part.join("download");
    let url = format!("{RELEASES}/z3-{tested}/{}", package.file);
    let placed = download(curl, patience, &url, &archive)
        .and_then(|()| fs::read(&archive).map_err(error))
        .and_then(|bytes| unpack(&bytes, package, &part))
        .and_then(|()| fs::remove_file(&archive).map_err(error))
        .and_then(|()| match works(&part) {
            true => Ok(()),
            false => {
                let _ = fs::write(&useless, "");
                Err(does_not_run())
            }
        })
        .and_then(|()| {
            // Another process may have placed a good one by now.
            if !works(&dir) {
                let _ = fs::remove_dir_all(&dir);
            }
            let moved = fs::rename(&part, &dir);
            moved.or_else(|e| works(&dir).then_some(()).ok_or(error(e)))
        });
    let _ = fs::remove_dir_all(&part);
    placed.map(|()| program(&dir))
}

/// Removes what downloads left that somebody stopped.
fn remove_old_parts(cache: &Path) {
    for entry in fs::read_dir(cache).into_iter().flatten().flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let ours = name.starts_with("z3_solver-") && name.contains(PART);
        let old = age(&entry.path()).is_some_and(|age| !(0..LONGEST).contains(&age));
        if ours && old {
            let _ = fs::remove_dir_all(entry.path());
        }
    }
}

fn download(curl: &str, patience: &[&str], url: &str, to: &Path) -> Result<(), String> {
    let mut curl = Command::new(curl);
    curl.args(["--fail", "--location", "--silent", "--show-error"])
        .args(["--proto", "=https"])
        .args(patience)
        // A connection that stands still ends too.
        .args(["--speed-limit", "1000", "--speed-time", "30"])
        .args(["--max-time", "900"])
        .arg("--output")
        .arg(to)
        .arg(url);
    output(&mut curl).map(drop)
}

/// Whether the program needs this file of a package. On Windows it needs the C++
/// runtime, which not every computer has.
fn needed(file: &str, windows: bool) -> bool {
    let (folder, name) = file.rsplit_once('/').unwrap_or(("", file));
    match windows {
        true if folder == "z3/lib" => name.ends_with(".dll") && name != "libz3.dll",
        true => folder.ends_with(".data/data/bin") && name == "z3.exe",
        false => folder.ends_with(".data/data/bin") && name == "z3",
    }
}

/// Puts what the program needs from a package, which must be the one from the
/// list, into a folder.
fn unpack(bytes: &[u8], package: Package, dir: &Path) -> Result<(), String> {
    let digest = Sha256::digest(bytes);
    let digest: String = digest.iter().map(|byte| format!("{byte:02x}")).collect();
    let Package { file, .. } = package;
    if digest != package.digest {
        return Err(format!("the download is not the {file} that Qedo knows"));
    }
    let error = |e: std::io::Error| format!("{file}: {e}");
    let archive = zip::ZipArchive::new(Cursor::new(bytes));
    let mut archive = archive.map_err(|e| error(e.into()))?;
    for at in 0..archive.len() {
        let mut entry = archive.by_index(at).map_err(|e| error(e.into()))?;
        let name = entry.name().map_err(|e| error(e.into()))?.into_owned();
        if !needed(&name, cfg!(windows)) {
            continue;
        }
        // Only the last part, so that nothing gets outside of the folder.
        let to = dir.join(name.rsplit('/').next().unwrap_or(&name));
        let mut new = fs::File::create(&to).map_err(error)?;
        std::io::copy(&mut entry, &mut new).map_err(error)?;
        // A crash must not leave an empty program.
        new.sync_all().map_err(error)?;
        drop(new);
        executable(&to).map_err(error)?;
    }
    Ok(())
}

#[cfg(unix)]
fn executable(file: &Path) -> std::io::Result<()> {
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(file, fs::Permissions::from_mode(0o755))
}

#[cfg(not(unix))]
fn executable(_: &Path) -> std::io::Result<()> {
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hash(bytes: &[u8]) -> String {
        let digest = Sha256::digest(bytes);
        digest.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn the_list_names_a_file_for_each_system() {
        let (version, _) = tested(LIST, "");
        assert_eq!(version.split('.').count(), 3);
        for system in ["linux", "macos", "windows"] {
            for machine in ["x86_64", "aarch64"] {
                let (_, package) = tested(LIST, &format!("{system}-{machine}"));
                let Package { file, digest } = package.unwrap();
                assert!(file.starts_with(&format!("z3_solver-{version}.")), "{file}");
                assert_eq!(digest.len(), 64);
            }
        }
        assert_eq!(tested(LIST, "linux-riscv64").1, None);
    }

    /// A package whose program is this script, with its hash.
    #[cfg(unix)]
    fn package(program: &str) -> (Vec<u8>, String) {
        use std::io::Write;
        let mut zip = zip::ZipWriter::new(Cursor::new(vec![]));
        let options = zip::write::SimpleFileOptions::default();
        for (name, text) in [("z3/lib/z3", "no"), ("z3-1.2.3.data/data/bin/z3", program)] {
            zip.start_file(name, options).unwrap();
            zip.write_all(text.as_bytes()).unwrap();
        }
        let bytes = zip.finish().unwrap().into_inner();
        let digest = hash(&bytes);
        (bytes, digest)
    }

    #[cfg(unix)]
    #[test]
    fn a_download_is_checked_and_kept() {
        let dir = env::temp_dir().join(format!("qedo-solver-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        // Copies the file next to it to the place after `--output`.
        let curl = dir.join("curl");
        let text = "#!/bin/sh\necho \"$@\" >> \"$0.log\"\n\
                    while [ \"$1\" != --output ]; do shift; done\ncp \"$0.answer\" \"$2\"\n";
        fs::write(&curl, text).unwrap();
        executable(&curl).unwrap();
        let answer = dir.join("curl.answer");
        let log = dir.join("curl.log");
        let cache = dir.join("cache");
        let get = |digest: &str| {
            let file = "z3_solver-1.2.3.0-py3-none-any.whl";
            let package = Package { file, digest };
            let patience = ["--retry", "7"];
            install(&cache, "1.2.3", package, curl.to_str().unwrap(), &patience)
        };
        let files = |dir: &Path| {
            let names = fs::read_dir(dir).unwrap().map(|e| e.unwrap().file_name());
            let mut names: Vec<_> = names.map(|name| name.into_string().unwrap()).collect();
            names.sort();
            names
        };
        // What stopped downloads left, long ago and just now, and other folders.
        let (left, fresh) = ("z3_solver-1.0.0.0.part-1-1", "z3_solver-1.0.0.0.part-2-2");
        let ahead = "z3_solver-1.0.0.0.part-3-3";
        let others = ["go.part-1", "z3_solver-1.0.0.0", fresh, ahead];
        for name in others.iter().chain([&left]) {
            fs::create_dir_all(cache.join(name)).unwrap();
            if *name == ahead {
                let folder = fs::File::open(cache.join(name)).unwrap();
                let soon = SystemTime::now() + std::time::Duration::from_secs(60);
                folder.set_modified(soon).unwrap();
            } else if *name != fresh {
                let folder = fs::File::open(cache.join(name)).unwrap();
                let age = std::time::Duration::from_secs(LONGEST + 60);
                folder.set_modified(SystemTime::now() - age).unwrap();
            }
        }

        let (bytes, digest) = package("#!/bin/sh\necho Z3 version 1.2.3 - 64 bit\n");
        fs::write(&answer, &bytes[1..]).unwrap();
        let why = "the download is not the z3_solver-1.2.3.0-py3-none-any.whl that Qedo knows";
        assert_eq!(get(&digest), Err(why.into()));
        assert_eq!(files(&cache), others);

        let (broken, other) = package("#!/bin/sh\nexit 1\n");
        fs::write(&answer, broken).unwrap();
        let why = "the program does not run on this system";
        assert_eq!(get(&other), Err(why.into()));
        // It is not worth another download before the next day.
        let asked = fs::read_to_string(&log).unwrap();
        assert_eq!(get(&other), Err(why.into()));
        assert_eq!(fs::read_to_string(&log).unwrap(), asked);
        let mark = "z3_solver-1.2.3.0-py3-none-any.does-not-run";
        assert_eq!(files(&cache), [&others[..], &[mark]].concat());
        for (hours, times) in [(23, 2), (25, 3)] {
            let file = fs::File::options().write(true).open(cache.join(mark));
            let age = std::time::Duration::from_secs(hours * 3600);
            file.unwrap().set_modified(SystemTime::now() - age).unwrap();
            assert_eq!(get(&other), Err(why.into()));
            let asked = fs::read_to_string(&log).unwrap();
            assert_eq!(asked.lines().count(), times, "{asked}");
        }
        fs::remove_file(cache.join(mark)).unwrap();

        fs::write(&answer, bytes).unwrap();
        let program = get(&digest).unwrap();
        assert_eq!(program, cache.join("z3_solver-1.2.3.0-py3-none-any/z3"));
        assert_eq!(version(&program).as_deref(), Some("1.2.3"));
        assert_eq!(files(&cache).len(), others.len() + 1);
        assert_eq!(files(program.parent().unwrap()), ["z3"]);
        let asked = fs::read_to_string(&log).unwrap();
        assert!(asked.contains(" --retry 7 "), "{asked}");
        let url = format!("{RELEASES}/z3-1.2.3/z3_solver-1.2.3.0-py3-none-any.whl\n");
        assert!(asked.ends_with(&url), "{asked}");

        // The second time there is nothing to download.
        assert_eq!(get("").unwrap(), program);
        assert_eq!(fs::read_to_string(&log).unwrap(), asked);
        // One that is broken, or has another version, is replaced.
        for text in ["", "#!/bin/sh\necho Z3 version 1.2.4\n"] {
            fs::write(&program, text).unwrap();
            assert_eq!(get(&digest).unwrap(), program);
            assert_eq!(version(&program).as_deref(), Some("1.2.3"));
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_package_that_is_no_archive() {
        let bytes = b"not a zip";
        let (file, digest) = ("file", &*hash(bytes));
        let text = unpack(bytes, Package { file, digest }, Path::new("none")).unwrap_err();
        assert!(text.starts_with("file: "), "{text}");
    }

    #[test]
    fn what_the_program_needs() {
        let program = "z3_solver-5.5.0.0.data/data/bin/z3";
        assert!(needed(program, false) && !needed(program, true));
        let program = format!("{program}.exe");
        assert!(needed(&program, true) && !needed(&program, false));
        // The packages for other systems have these files too.
        let runtime = "z3/lib/msvcp140.dll";
        assert!(needed(runtime, true) && !needed(runtime, false));
        for other in [
            "z3/lib/libz3.dll",
            "z3/lib/z3.py",
            "z3/z3.exe",
            "z3.exe",
            "z3/z3",
            "a.dll",
        ] {
            assert!(!needed(other, true) && !needed(other, false), "{other}");
        }
    }

    #[test]
    fn notes_are_not_errors() {
        assert!(is_note("downloading Z3 5.5.0 (first use)"));
        assert!(is_note("using Z3 4.8.12 from PATH, because"));
        assert!(!is_note("ERROR z3: using Z3 is"));
    }
}
