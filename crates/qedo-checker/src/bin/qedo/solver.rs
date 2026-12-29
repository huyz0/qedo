//! The solver for proofs. Z3 is the version that Qedo is tested with: the `z3`
//! on `PATH` if it is that one, else a download that is kept for later.
//! `QEDO_Z3` names another program.
use super::flow::{cache, output};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{Cursor, Read},
    path::{Path, PathBuf},
    process::Command,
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

/// The program to start for `z3` or `cvc5`.
pub(super) fn find(solver: &str) -> Result<PathBuf, String> {
    if solver != "z3" {
        return Ok(solver.into());
    }
    if let Some(own) = env::var_os("QEDO_Z3").filter(|own| !own.is_empty()) {
        return Ok(own.into());
    }
    let system = format!("{}-{}", env::consts::OS, env::consts::ARCH);
    let (tested, package) = tested(LIST, &system);
    let own = version(Path::new(solver));
    if own.as_deref() == Some(tested) {
        return Ok(solver.into());
    }
    let program = match package {
        Some(package) => cache().and_then(|dir| install(&dir, tested, package, "curl")),
        None => Err(format!("it has no file for {system}")),
    };
    program.or_else(|why| match own {
        Some(own) => {
            eprintln!("using Z3 {own} from PATH, because Z3 {tested} is not available: {why}");
            Ok(solver.into())
        }
        None => Err(format!("Z3 {tested} is not available: {why}")),
    })
}

/// Downloads a package with `curl` into its own folder in `cache`, unless that
/// was done before.
fn install(cache: &Path, tested: &str, package: Package, curl: &str) -> Result<PathBuf, String> {
    // The name also has the number of the build, which can change alone.
    let name = package.file.split("-py3").next().unwrap_or(tested);
    let dir = cache.join(name);
    let program = dir.join("z3").with_extension(env::consts::EXE_EXTENSION);
    if program.exists() {
        return Ok(program);
    }
    eprintln!("downloading Z3 {tested} (first use)");
    let error = |e| format!("{}: {e}", dir.display());
    fs::create_dir_all(&dir).map_err(error)?;
    // Another process may do the same at this moment.
    let part = |what: &str| dir.join(format!("{what}-{}", std::process::id()));
    let (archive, new) = (part("download"), part("z3"));
    let url = format!("{RELEASES}/z3-{tested}/{}", package.file);
    let placed = download(curl, &url, &archive)
        .and_then(|()| fs::read(&archive).map_err(error))
        .and_then(|bytes| unpack(&bytes, package, &program))
        .and_then(|bytes| {
            fs::write(&new, bytes).map_err(error)?;
            executable(&new).map_err(error)?;
            match version(&new) {
                Some(_) => Ok(()),
                None => Err("the program does not run on this system".into()),
            }
        })
        .and_then(|()| {
            let moved = fs::rename(&new, &program);
            // Windows refuses this when the other process was first.
            moved.or_else(|e| program.exists().then_some(()).ok_or(error(e)))
        });
    for file in [archive, new] {
        let _ = fs::remove_file(file);
    }
    placed.map(|()| program)
}

fn download(curl: &str, url: &str, to: &Path) -> Result<(), String> {
    let mut curl = Command::new(curl);
    curl.args(["--fail", "--location", "--silent", "--show-error"])
        .args(["--proto", "=https", "--retry", "2"])
        .args(["--connect-timeout", "10", "--max-time", "900"])
        .arg("--output")
        .arg(to)
        .arg(url);
    output(&mut curl).map(drop)
}

/// The program in a package, which must be the one from the list.
fn unpack(bytes: &[u8], package: Package, program: &Path) -> Result<Vec<u8>, String> {
    let digest = Sha256::digest(bytes);
    let digest: String = digest.iter().map(|byte| format!("{byte:02x}")).collect();
    let Package { file, .. } = package;
    if digest != package.digest {
        return Err(format!("the download is not the {file} that Qedo knows"));
    }
    let error = |e| format!("{file}: {e}");
    let mut archive = zip::ZipArchive::new(Cursor::new(bytes)).map_err(|e| error(e.to_string()))?;
    let name = program.file_name().unwrap_or_default().to_string_lossy();
    let end = format!(".data/data/bin/{name}");
    let place = archive
        .file_names()
        .position(|name| name.is_ok_and(|name| name.ends_with(&end)));
    let place = place.ok_or_else(|| error(format!("it has no {end}")))?;
    let mut entry = archive.by_index(place).map_err(|e| error(e.to_string()))?;
    let mut content = vec![];
    entry
        .read_to_end(&mut content)
        .map_err(|e| error(e.to_string()))?;
    Ok(content)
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
    use std::io::Write;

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
        let mut zip = zip::ZipWriter::new(Cursor::new(vec![]));
        let options = zip::write::SimpleFileOptions::default();
        for (name, text) in [("z3/lib/z3", "no"), ("z3-1.2.3.data/data/bin/z3", program)] {
            zip.start_file(name, options).unwrap();
            zip.write_all(text.as_bytes()).unwrap();
        }
        let bytes = zip.finish().unwrap().into_inner();
        let digest = Sha256::digest(&bytes);
        (bytes, digest.iter().map(|b| format!("{b:02x}")).collect())
    }

    #[cfg(unix)]
    #[test]
    fn a_download_is_checked_and_kept() {
        let dir = env::temp_dir().join(format!("qedo-solver-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let script = |name: &str, text: &str| {
            let path = dir.join(name);
            fs::write(&path, format!("#!/bin/sh\n{text}\n")).unwrap();
            executable(&path).unwrap();
            path.to_str().unwrap().to_owned()
        };
        // Copies the file next to it to the place after `--output`.
        let curl = script(
            "curl",
            "echo \"$@\" >> \"$0.log\"\nwhile [ \"$1\" != --output ]; do shift; done\n\
             cp \"$0.answer\" \"$2\"",
        );
        let answer = dir.join("curl.answer");
        let log = dir.join("curl.log");
        let cache = dir.join("cache");
        let get = |digest: &str| {
            let file = "z3_solver-1.2.3.0-py3-none-any.whl";
            install(&cache, "1.2.3", Package { file, digest }, &curl)
        };
        let files = || {
            fs::read_dir(cache.join("z3_solver-1.2.3.0"))
                .unwrap()
                .count()
        };

        let (bytes, digest) = package("#!/bin/sh\necho Z3 version 1.2.3 - 64 bit\n");
        fs::write(&answer, &bytes[1..]).unwrap();
        let why = "the download is not the z3_solver-1.2.3.0-py3-none-any.whl that Qedo knows";
        assert_eq!(get(&digest), Err(why.into()));
        assert_eq!(files(), 0);

        let (broken, other) = package("#!/bin/sh\nexit 1\n");
        fs::write(&answer, broken).unwrap();
        let why = "the program does not run on this system";
        assert_eq!(get(&other), Err(why.into()));
        assert_eq!(files(), 0);

        fs::write(&answer, bytes).unwrap();
        let program = get(&digest).unwrap();
        assert_eq!(program, cache.join("z3_solver-1.2.3.0/z3"));
        assert_eq!(version(&program).as_deref(), Some("1.2.3"));
        assert_eq!(files(), 1);
        let asked = fs::read_to_string(&log).unwrap();
        let url = format!("{RELEASES}/z3-1.2.3/z3_solver-1.2.3.0-py3-none-any.whl\n");
        assert!(asked.ends_with(&url), "{asked}");

        // The second time there is nothing to download.
        assert_eq!(get("").unwrap(), program);
        assert_eq!(fs::read_to_string(&log).unwrap(), asked);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_package_without_the_program() {
        let bytes = b"not a zip";
        let digest = Sha256::digest(bytes);
        let digest: String = digest.iter().map(|b| format!("{b:02x}")).collect();
        let (file, digest) = ("file", &*digest);
        let text = unpack(bytes, Package { file, digest }, Path::new("z3")).unwrap_err();
        assert!(text.starts_with("file: "), "{text}");
    }
}
