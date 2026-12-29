//! The Lean library that checks every certificate. Its definitions are part of
//! what a certificate means, so the program holds the sources. It only uses
//! modules compiled from them, and compiles them itself where there are none.
use super::*;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::{env, fs, io};

// Written by build.rs: every file with its path, and one hash of them all.
include!(concat!(env!("OUT_DIR"), "/sources.rs"));

/// Where Lake puts the compiled modules.
pub(crate) const MODULES: &str = ".lake/build/lib/lean";
/// The folder of a build has this name until it is complete.
const UNFINISHED: &str = "unfinished-";

pub(crate) struct Library {
    /// The folder of the Lean installation.
    pub(crate) lean: PathBuf,
    /// The folder with the sources and the compiled modules.
    pub(crate) root: PathBuf,
}

/// Find the library, once for the whole process. A failed build is not tried
/// again for the next batch.
pub(crate) fn get() -> Result<&'static Library> {
    static LIBRARY: OnceLock<Result<Library>> = OnceLock::new();
    let library = LIBRARY.get_or_init(find).as_ref();
    library.map_err(|e| anyhow::anyhow!("{e:#}"))
}

/// The folder this program was built in. It may be gone.
pub(crate) fn checkout() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn find() -> Result<Library> {
    let lean = installation()?;
    let variable = |name| env::var_os(name).map(PathBuf::from);
    let program = env::current_exe().unwrap_or_default();
    let (root, remedy) = choose(
        variable("PROBLEMA_ROOT"),
        uses_checkout(&lean, checkout(), &program).then(checkout),
        variable("XDG_CACHE_HOME"),
        env::home_dir(),
    )?;
    if !root.exists() {
        eprintln!(
            "Building the Lean library of Problema in {}. This happens once and takes some minutes.",
            root.display()
        );
        let build = |folder: &Path| {
            let built = lake(&lean, folder, &["build"], io::stderr().into())?;
            ensure!(built, "`lake build` failed");
            fits(&lean, folder)
        };
        fill(&root, build).with_context(|| format!("cannot build {}", root.display()))?;
    }
    fits(&lean, &root).map_err(|e| {
        let root = root.display();
        anyhow::anyhow!("cannot use the Lean library in {root}: {e:#}. {remedy}")
    })?;
    Ok(Library { lean, root })
}

/// The folder of the pinned Lean. Elan downloads it if it is missing, so this
/// has no time limit and shows what elan reports.
fn installation() -> Result<PathBuf> {
    let pinned = include_str!("../lean-toolchain").trim();
    let version = pinned.split(":v").last().unwrap();
    let advice = format!(
        "Problema needs Lean {version}. Install elan (https://github.com/leanprover/elan) and put it first in PATH"
    );
    let output = Command::new("lean")
        .arg("--print-prefix")
        .env("ELAN_TOOLCHAIN", pinned)
        .stderr(Stdio::inherit())
        .output()
        .with_context(|| format!("cannot start `lean`. {advice}"))?;
    ensure!(
        output.status.success(),
        "`lean --print-prefix` failed. {advice}"
    );
    let lean = PathBuf::from(std::str::from_utf8(&output.stdout)?.trim());
    let header = fs::read_to_string(lean.join("include/lean/version.h")).unwrap_or_default();
    ensure!(
        header.contains(&format!("LEAN_VERSION_STRING \"{version}\"")),
        "`lean` belongs to {}. {advice}",
        lean.display()
    );
    Ok(lean)
}

/// Whether to use the library in the checkout. A program that was installed
/// elsewhere goes on without it when it has changed. A program in the checkout
/// does not, so a forgotten `lake build` is noticed.
fn uses_checkout(lean: &Path, checkout: &Path, program: &Path) -> bool {
    checkout.join(MODULES).join("Problema.olean").exists()
        && (program.starts_with(checkout) || fits(lean, checkout).is_ok())
}

/// The folder to use, and what helps if its library does not fit.
fn choose(
    named: Option<PathBuf>,
    checkout: Option<&Path>,
    cache: Option<PathBuf>,
    home: Option<PathBuf>,
) -> Result<(PathBuf, &'static str)> {
    if let Some(root) = named {
        let root = root
            .canonicalize()
            .with_context(|| format!("cannot use PROBLEMA_ROOT={}", root.display()))?;
        let remedy =
            "PROBLEMA_ROOT has to name a checkout of the same version where `lake build` has run";
        return Ok((root, remedy));
    }
    if let Some(root) = checkout {
        let remedy = "Run `lake build` there and build this program again";
        return Ok((root.into(), remedy));
    }
    let system = if cfg!(target_os = "macos") {
        "Library/Caches"
    } else {
        ".cache"
    };
    let cache = [cache, home.map(|home| home.join(system))]
        .into_iter()
        .flatten()
        .find(|folder| folder.is_absolute())
        .context("no folder for the Lean library. Set HOME, XDG_CACHE_HOME or PROBLEMA_ROOT")?;
    let remedy = "Delete that folder and run the command again";
    Ok((cache.join("problema").join(HASH), remedy))
}

/// Check that a folder has the sources of this program and modules compiled
/// from them.
fn fits(lean: &Path, root: &Path) -> Result<()> {
    let mut state = DefaultHasher::new();
    HASH.hash(&mut state);
    for (file, source) in SOURCES {
        let found = fs::read(root.join(file)).with_context(|| format!("cannot read {file}"))?;
        ensure!(
            found == *source,
            "{file} differs from the one this program was built with"
        );
        let module = root.join(MODULES).join(file).with_extension("olean");
        let data = module.metadata().ok();
        data.map(|x| (x.len(), x.modified().ok())).hash(&mut state);
    }
    // Only Lake can tell whether the modules came from these sources. That
    // takes 0.1 s, so its answer is kept until a module changes.
    let state = state.finish().to_string();
    let answer = root.join(".lake/build/problema");
    if fs::read_to_string(&answer).is_ok_and(|x| x == state) {
        return Ok(());
    }
    ensure!(
        lake(lean, root, &["build", "--no-build"], Stdio::null())?,
        "its modules are missing or were compiled from other sources"
    );
    // Lake is asked every time about a folder that cannot be written.
    let _ = fs::write(answer, state);
    Ok(())
}

/// Run Lake in a folder and tell whether it succeeds.
fn lake(lean: &Path, root: &Path, args: &[&str], output: Stdio) -> Result<bool> {
    let lake = lean.join("bin/lake");
    let status = Command::new(&lake)
        .args(args)
        .current_dir(root)
        .stdout(output)
        .status()
        .with_context(|| format!("cannot start {}", lake.display()))?;
    Ok(status.success())
}

/// Build the library under another name and rename it when it is complete. So
/// no process ever sees a part of it, and an interrupted build is not used.
fn fill(root: &Path, build: impl FnOnce(&Path) -> Result<()>) -> Result<()> {
    let cache = root.parent().unwrap();
    fs::create_dir_all(cache)?;
    // One process builds and the others wait. The lock ends with its process.
    let lock = fs::File::create(cache.join("lock"))?;
    lock.lock()?;
    if root.exists() {
        return Ok(());
    }
    for entry in fs::read_dir(cache)? {
        let entry = entry?;
        if entry.file_name().to_string_lossy().starts_with(UNFINISHED) {
            let _ = fs::remove_dir_all(entry.path());
        }
    }
    let temp = tempfile::Builder::new()
        .prefix(UNFINISHED)
        .tempdir_in(cache)?;
    write(temp.path())?;
    build(temp.path())?;
    Ok(fs::rename(temp.path(), root)?)
}

fn write(root: &Path) -> Result<()> {
    for (file, source) in SOURCES {
        let path = root.join(file);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, source)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    fn refusal(root: &Path) -> String {
        format!("{:#}", fits(&get().unwrap().lean, root).unwrap_err())
    }

    #[test]
    fn folders_are_tried_in_order() -> Result<()> {
        let choice = |named: Option<&Path>, checkout, cache: Option<&Path>, home: Option<&Path>| {
            let [named, cache, home] = [named, cache, home].map(|x| x.map(PathBuf::from));
            choose(named, checkout, cache, home).map(|x| x.0)
        };
        let temp = tempfile::tempdir()?;
        let named = temp.path().canonicalize()?;
        let [checkout, cache, home] = ["/checkout", "/cache", "/home"].map(|x| Some(Path::new(x)));
        assert_eq!(choice(Some(&named), checkout, cache, home)?, named);
        assert_eq!(choice(None, checkout, cache, home)?, checkout.unwrap());
        let cached = |folder| Path::new(folder).join("problema").join(HASH);
        assert_eq!(choice(None, None, cache, home)?, cached("/cache"));
        let system = if cfg!(target_os = "macos") {
            "/home/Library/Caches"
        } else {
            "/home/.cache"
        };
        assert_eq!(choice(None, None, None, home)?, cached(system));
        // A relative path would mean another folder in every working directory.
        let relative = Some(Path::new("cache"));
        assert_eq!(choice(None, None, relative, home)?, cached(system));
        assert!(choice(None, None, relative, None).is_err());
        // A named folder is never passed over.
        let missing = named.join("missing");
        let error = choice(Some(&missing), checkout, cache, home).unwrap_err();
        assert!(error.to_string().contains(missing.to_str().unwrap()));
        Ok(())
    }

    #[test]
    fn an_installed_program_goes_on_without_a_changed_checkout() -> Result<()> {
        let library = get()?;
        let installed = Path::new("/bin/problema");
        assert!(uses_checkout(&library.lean, &library.root, installed));
        // This checkout has no library, and then one from other sources.
        let temp = tempfile::tempdir()?;
        let program = temp.path().join("target/debug/problema");
        assert!(!uses_checkout(&library.lean, temp.path(), &program));
        fs::create_dir_all(temp.path().join(MODULES))?;
        fs::write(temp.path().join(MODULES).join("Problema.olean"), "")?;
        assert!(uses_checkout(&library.lean, temp.path(), &program));
        assert!(!uses_checkout(&library.lean, temp.path(), installed));
        Ok(())
    }

    #[test]
    fn unbuilt_and_changed_sources_are_refused() -> Result<()> {
        let temp = tempfile::tempdir()?;
        write(temp.path())?;
        assert!(refusal(temp.path()).contains("modules are missing"));
        for file in ["Problema/Core.lean", "nanoda.json"] {
            let path = temp.path().join(file);
            let source = fs::read(&path)?;
            fs::write(&path, "changed")?;
            assert!(refusal(temp.path()).starts_with(&format!("{file} differs")));
            fs::remove_file(&path)?;
            assert!(refusal(temp.path()).starts_with(&format!("cannot read {file}")));
            fs::write(&path, source)?;
        }
        Ok(())
    }

    #[test]
    fn modules_from_other_sources_are_refused() -> Result<()> {
        let library = get()?;
        let temp = tempfile::tempdir()?;
        write(temp.path())?;
        // Links are followed, so this test never writes into the library in use.
        let copy = Command::new("cp")
            .arg("-RL")
            .args([library.root.join(".lake"), temp.path().join(".lake")])
            .status()?;
        ensure!(copy.success(), "cannot copy the library");
        fits(&library.lean, temp.path())?;
        // Replace a module by one with another source.
        for kind in ["olean", "trace"] {
            let module = |name| {
                let folder = temp.path().join(MODULES).join("Problema");
                folder.join(name).with_extension(kind)
            };
            fs::remove_file(module("Evidence"))?;
            fs::copy(module("Core"), module("Evidence"))?;
        }
        assert!(refusal(temp.path()).contains("compiled from other sources"));
        Ok(())
    }

    #[test]
    fn a_part_of_a_library_is_never_used() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let cache = temp.path().join("problema");
        let root = cache.join(HASH);
        assert!(fill(&root, |_| bail!("stopped")).is_err());
        assert!(!root.exists());
        // An interrupted build leaves its folder.
        fs::create_dir_all(cache.join(UNFINISHED.to_owned() + "1/.lake"))?;
        let builds = AtomicUsize::new(0);
        let build = |folder: &Path| {
            assert!(!root.exists() && folder.join("Problema/Core.lean").exists());
            builds.fetch_add(1, Ordering::Relaxed);
            std::thread::sleep(Duration::from_millis(50));
            Ok(fs::write(folder.join("complete"), "")?)
        };
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    fill(&root, build).unwrap();
                    assert!(root.join("complete").exists());
                });
            }
        });
        assert_eq!(builds.into_inner(), 1);
        // Only the library and the lock stay.
        assert_eq!(fs::read_dir(cache)?.count(), 2);
        Ok(())
    }
}
