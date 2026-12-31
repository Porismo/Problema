//! The Lean library that checks every certificate. Its definitions are part of
//! what a certificate means, so the program holds the sources. It only uses
//! modules compiled from them, and compiles them itself where there are none.
use super::*;
use sha2::{Digest, Sha256};
use std::borrow::Cow;
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, symlink};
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
    lean: PathBuf,
    /// Lean toolchain version and githash queried once per process.
    lean_meta: V,
    /// The folder with the sources and the compiled modules.
    root: PathBuf,
    /// Active embedded sources (zero-copy static slices when no extensions are registered).
    active: ActiveSources,
    /// The state of that folder when it was checked.
    state: String,
}

impl Library {
    /// Do some work with the folders of Lean and of the library. Somebody may
    /// change the library at any time. So the work only counts if the library is
    /// still as it was when it was checked.
    pub(crate) fn with<T>(&self, work: impl FnOnce(&Path, &Path, &V) -> Result<T>) -> Result<T> {
        let result = work(&self.lean, &self.root, &self.lean_meta);
        ensure!(
            state_sources(&self.root, &self.active).is_ok_and(|x| x == self.state),
            "the Lean library in {} changed during this run. Run the command again",
            self.root.display()
        );
        result
    }
}

static LIBRARY: OnceLock<Result<Library>> = OnceLock::new();

/// Whether the Lean library has already been resolved for this process.
pub(crate) fn is_initialized() -> bool {
    LIBRARY.get().is_some()
}

/// Find the library, once for the whole process. A failed build is not tried
/// again for the next batch.
pub(crate) fn get() -> Result<&'static Library> {
    let library = LIBRARY.get_or_init(find).as_ref();
    library.map_err(|e| anyhow::anyhow!("{e:#}"))
}

/// The folder this program was built in. It may be gone.
pub fn checkout() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

struct ActiveSources {
    hash: String,
    files: Vec<(Cow<'static, str>, Cow<'static, [u8]>)>,
    extended: bool,
}

fn active_sources() -> ActiveSources {
    let exts = registry::lean_extensions();
    if exts.is_empty() {
        return ActiveSources {
            hash: HASH.to_owned(),
            files: SOURCES
                .iter()
                .map(|&(k, v)| (Cow::Borrowed(k), Cow::Borrowed(v)))
                .collect(),
            extended: false,
        };
    }
    let mut map: Map<Cow<'static, str>, Cow<'static, [u8]>> = SOURCES
        .iter()
        .map(|&(k, v)| (Cow::Borrowed(k), Cow::Borrowed(v)))
        .collect();
    let mut extra_imports = vec![];
    let mut extra_topics = vec![];
    let mut extra_regs = vec![];
    for ext in exts {
        for &(path, bytes) in ext.sources {
            map.insert(Cow::Borrowed(path), Cow::Borrowed(bytes));
        }
        extra_imports.extend_from_slice(ext.imports);
        extra_topics.extend_from_slice(ext.topics);
        extra_regs.extend_from_slice(ext.registrations);
    }
    // Splice registered imports into Problema.lean and Problema/Runtime.lean,
    // topics into Meaning.lean, and registrations into Library.lean.
    for root_file in ["Problema.lean", "Problema/Runtime.lean"] {
        if let Some(root_bytes) = map.get_mut(root_file) {
            let mut s = String::from_utf8_lossy(root_bytes.as_ref()).into_owned();
            for imp in &extra_imports {
                s += &format!("import {imp}\n");
            }
            *root_bytes = Cow::Owned(s.into_bytes());
        }
    }
    if (!extra_imports.is_empty() || !extra_topics.is_empty())
        && let Some(m_bytes) = map.get_mut("Problema/Meaning.lean")
    {
        let mut s = String::from_utf8_lossy(m_bytes.as_ref()).into_owned();
        let mut imp_prefix = String::new();
        for imp in &extra_imports {
            imp_prefix += &format!("import {imp}\n");
        }
        s.insert_str(0, &imp_prefix);
        if !extra_topics.is_empty() {
            let mut defs = String::new();
            let mut dict_add = String::new();
            let mut words_add = String::new();
            for (tag, reading) in &extra_topics {
                defs += &format!("def {tag} : Topic := family w!\"{tag}\" {reading}\n");
                dict_add += &format!(", .{tag}");
                words_add += &format!(", w!\"{tag}\"");
            }
            s = s.replacen("end Topic", &format!("{defs}\nend Topic"), 1);
            if let Some(pos) = s.find("def dictionary : List Topic := [")
                && let Some(end) = s[pos..].find(']')
            {
                s.insert_str(pos + end, &dict_add);
            }
            if let Some(pos) = s.find("def Topic.words : List Nat := [")
                && let Some(end) = s[pos..].find(']')
            {
                s.insert_str(pos + end, &words_add);
            }
        }
        *m_bytes = Cow::Owned(s.into_bytes());
    }
    if !extra_regs.is_empty()
        && let Some(l_bytes) = map.get_mut("Problema/Library.lean")
    {
        let mut s = String::from_utf8_lossy(l_bytes.as_ref()).into_owned();
        let mut regs = String::new();
        let mut all_add = String::new();
        for (tag, reading, solver) in &extra_regs {
            regs += &format!("register {tag} := {reading} by {solver}\n");
            all_add += &format!(", {tag}");
        }
        s = s.replacen(
            "/-- Every family. -/",
            &format!("{regs}\n/-- Every family. -/"),
            1,
        );
        if let Some(pos) = s.find("noncomputable def all : List Family := [")
            && let Some(end) = s[pos..].find(']')
        {
            s.insert_str(pos + end, &all_add);
        }
        *l_bytes = Cow::Owned(s.into_bytes());
    }
    let mut hash = Sha256::new();
    for (name, bytes) in &map {
        hash.update((name.len() as u64).to_le_bytes());
        hash.update(name.as_bytes());
        hash.update((bytes.len() as u64).to_le_bytes());
        hash.update(bytes.as_ref());
    }
    let digest = hash.finalize();
    let hex: String = digest.iter().take(16).map(|b| format!("{b:02x}")).collect();
    ActiveSources {
        hash: hex,
        files: map.into_iter().collect(),
        extended: true,
    }
}

fn no_cache() -> bool {
    ["PROBLEMA_NO_CACHE", "NO_CACHE"].into_iter().any(|k| {
        env::var(k).is_ok_and(|v| {
            let v = v.trim();
            !v.is_empty() && v != "0" && !v.eq_ignore_ascii_case("false")
        })
    })
}

fn find() -> Result<Library> {
    let (lean, lean_meta) = installation()?;
    let active = active_sources();
    let variable = |name| env::var_os(name).map(PathBuf::from);
    let program = env::current_exe().unwrap_or_default();
    let checkout_ok = ALL_PACKS && !active.extended && uses_checkout(checkout(), &program);
    let (root, remedy) = choose_with_hash(
        variable("PROBLEMA_ROOT").filter(|_| !active.extended),
        checkout_ok.then(checkout),
        variable("XDG_CACHE_HOME"),
        env::home_dir(),
        &active.hash,
    )?;
    if !root.exists() {
        eprintln!(
            "Building the Lean library of Problema in {}. This happens once and takes some minutes.",
            root.display()
        );
        let build = |folder: &Path| {
            let built = lake(&lean, folder, &["build"], io::stderr().into())?;
            ensure!(built, "`lake build` failed");
            fits_sources(&lean, folder, &active).map(drop)
        };
        fill_sources(&root, &active, build)
            .with_context(|| format!("cannot build {}", root.display()))?;
    }
    let state = fits_sources(&lean, &root, &active).map_err(|e| {
        let root = root.display();
        anyhow::anyhow!("cannot use the Lean library in {root}: {e:#}. {remedy}")
    })?;
    Ok(Library {
        lean,
        lean_meta,
        root,
        active,
        state,
    })
}

/// The folder and metadata (`version`, `githash`) of the pinned Lean.
/// Elan downloads it if it is missing, so this has no time limit and shows what elan reports.
fn installation() -> Result<(PathBuf, V)> {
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
    let hash_out = Command::new(lean.join("bin/lean"))
        .arg("--githash")
        .output()
        .with_context(|| format!("cannot query `lean --githash` in {}", lean.display()))?;
    ensure!(
        hash_out.status.success(),
        "`lean --githash` failed in {}",
        lean.display()
    );
    let githash = std::str::from_utf8(&hash_out.stdout)?.trim().to_owned();
    let lean_meta = j!({"githash": githash, "version": version});
    Ok((lean, lean_meta))
}

/// Whether to use the library in the checkout. Only a program inside does. An
/// installed program must not depend on what happens there.
fn uses_checkout(checkout: &Path, program: &Path) -> bool {
    // The program may have been started through a link.
    let paths = checkout
        .canonicalize()
        .ok()
        .zip(program.canonicalize().ok());
    paths.is_some_and(|(checkout, program)| program.starts_with(checkout))
        && checkout.join(MODULES).join("Problema.olean").exists()
}

/// The folder to use, and what helps if its library does not fit.
#[cfg(test)]
fn choose(
    named: Option<PathBuf>,
    checkout: Option<&Path>,
    cache: Option<PathBuf>,
    home: Option<PathBuf>,
) -> Result<(PathBuf, &'static str)> {
    choose_with_hash(named, checkout, cache, home, HASH)
}

fn choose_with_hash(
    named: Option<PathBuf>,
    checkout: Option<&Path>,
    cache: Option<PathBuf>,
    home: Option<PathBuf>,
    hash: &str,
) -> Result<(PathBuf, &'static str)> {
    if let Some(root) = named {
        let root = root
            .canonicalize()
            .with_context(|| format!("cannot use PROBLEMA_ROOT={}", root.display()))?;
        let remedy = "PROBLEMA_ROOT has to name a checkout of the same version. Delete `.lake/build` there and run `LAKE_ARTIFACT_CACHE=false lake build`";
        return Ok((root, remedy));
    }
    if let Some(root) = checkout {
        let remedy = "Delete `.lake/build` there, run `LAKE_ARTIFACT_CACHE=false lake build` and build this program again";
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
    Ok((cache.join("problema").join(hash), remedy))
}

/// Check that a folder has the sources of this program and modules compiled
/// from them. Return its state.
#[cfg(test)]
fn fits(lean: &Path, root: &Path) -> Result<String> {
    fits_sources(lean, root, &active_sources())
}

fn fits_sources(lean: &Path, root: &Path, active: &ActiveSources) -> Result<String> {
    let state = state_sources(root, active)?;
    // Lake needs 0.3 s, so its answer is kept until a module changes (bypassed when NO_CACHE is set).
    let answer = root.join(".lake/build/problema");
    let bypass = no_cache();
    if bypass || !fs::read_to_string(&answer).is_ok_and(|x| x == state) {
        compiled_sources(lean, root, active)?;
        ensure!(
            state_sources(root, active)? == state,
            "it changed during this check"
        );
        // Lake is asked every time about a folder that cannot be written.
        if !bypass {
            let _ = fs::write(answer, &state);
        }
    }
    Ok(state)
}

/// Compare the sources in a folder with those of this program. The result is
/// another one after any change to a module.
fn state_sources(root: &Path, active: &ActiveSources) -> Result<String> {
    let mut state = Sha256::new();
    state.update(active.hash.as_bytes());
    let mut buf = Vec::with_capacity(64 * 1024);
    for (file, source) in &active.files {
        let path = root.join(file.as_ref());
        let expected = source.as_ref();
        buf.clear();
        fs::File::open(&path)
            .and_then(|mut f| f.read_to_end(&mut buf))
            .with_context(|| format!("cannot read {file}"))?;
        ensure!(
            buf.as_slice() == expected,
            "{file} differs from the one this program was built with"
        );
        let module = root
            .join(MODULES)
            .join(file.as_ref())
            .with_extension("olean");
        if let Ok(x) = module.metadata() {
            state.update([1u8]);
            state.update(x.len().to_le_bytes());
            if let Ok(m) = x.modified().and_then(|t| {
                t.duration_since(std::time::UNIX_EPOCH)
                    .map_err(io::Error::other)
            }) {
                state.update(m.as_secs().to_le_bytes());
                state.update(m.subsec_nanos().to_le_bytes());
            }
            // A program can set the time of the last change, but not `ctime` or `ino`.
            #[cfg(unix)]
            {
                state.update(x.dev().to_le_bytes());
                state.update(x.ino().to_le_bytes());
                state.update(x.ctime().to_le_bytes());
                state.update(x.ctime_nsec().to_le_bytes());
            }
        } else {
            state.update([0u8]);
        }
    }
    let digest = state.finalize();
    Ok(digest.iter().map(|b| format!("{b:02x}")).collect())
}

fn compiled_sources(lean: &Path, root: &Path, active: &ActiveSources) -> Result<()> {
    let temp = linked_sources(root, active)?;
    ensure!(
        lake(lean, temp.path(), &["build", "--no-build"], Stdio::null())?,
        "its modules are missing or were compiled from other sources"
    );
    // Lake compares only what the modules were compiled from. Each trace also
    // has the hash of the module that Lean made then.
    for (file, _) in active.files.iter().filter(|(k, _)| k.ends_with(".lean")) {
        let module = temp.path().join(MODULES).join(file.as_ref());
        let Ok(hash) = fs::read_to_string(module.with_extension("olean.hash")) else {
            // Lake does not look at a new file that nothing imports.
            continue;
        };
        let trace: V = serde_json::from_slice(&fs::read(module.with_extension("trace"))?)?;
        ensure!(
            trace["outputs"]["o"][0] == format!("{hash}.olean"),
            "its module for {file} is not the one that Lake compiled"
        );
    }
    Ok(())
}

#[cfg(test)]
fn linked(root: &Path) -> Result<tempfile::TempDir> {
    linked_sources(root, &active_sources())
}

fn linked_sources(root: &Path, active: &ActiveSources) -> Result<tempfile::TempDir> {
    let temp = tempfile::tempdir()?;
    write_sources(temp.path(), active)?;
    for (file, _) in active.files.iter().filter(|(k, _)| k.ends_with(".lean")) {
        // Lake wants to see all of these.
        for (folder, kind) in [
            (MODULES, "olean"),
            (MODULES, "ilean"),
            (MODULES, "trace"),
            (".lake/build/ir", "c"),
        ] {
            let part = Path::new(folder).join(file.as_ref()).with_extension(kind);
            let link = temp.path().join(&part);
            fs::create_dir_all(link.parent().unwrap())?;
            #[cfg(unix)]
            symlink(root.join(&part), link)?;
            #[cfg(not(unix))]
            fs::copy(root.join(&part), link)?;
        }
    }
    Ok(temp)
}

/// Run Lake in a folder and tell whether it succeeds. These settings of a user
/// would bring in modules from Lake's own cache or from another Lean.
fn lake(lean: &Path, root: &Path, args: &[&str], output: Stdio) -> Result<bool> {
    let lake = lean.join("bin/lake");
    let status = Command::new(&lake)
        .args(args)
        .current_dir(root)
        .env("LAKE_ARTIFACT_CACHE", "false")
        .env_remove("LAKE_OVERRIDE_LEAN")
        .env_remove("LEAN_GITHASH")
        .stdout(output)
        .status()
        .with_context(|| format!("cannot start {}", lake.display()))?;
    Ok(status.success())
}

/// Build the library under another name and rename it when it is complete. So
/// no process ever sees a part of it, and an interrupted build is not used.
#[cfg(test)]
fn fill(root: &Path, build: impl FnOnce(&Path) -> Result<()>) -> Result<()> {
    fill_sources(root, &active_sources(), build)
}

fn fill_sources(
    root: &Path,
    active: &ActiveSources,
    build: impl FnOnce(&Path) -> Result<()>,
) -> Result<()> {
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
    write_sources(temp.path(), active)?;
    build(temp.path())?;
    Ok(fs::rename(temp.path(), root)?)
}

#[cfg(test)]
fn write(root: &Path) -> Result<()> {
    write_sources(root, &active_sources())
}

fn write_sources(root: &Path, active: &ActiveSources) -> Result<()> {
    for (file, source) in &active.files {
        let path = root.join(file.as_ref());
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, source.as_ref())?;
    }
    Ok(())
}

#[cfg(test)]
#[allow(dead_code)]
#[path = "../build.rs"]
mod build;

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
    fn only_a_program_inside_uses_the_checkout() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let [checkout, bin] = ["checkout", "bin"].map(|x| temp.path().join(x));
        let modules = checkout.join(MODULES);
        for folder in [&modules, &bin] {
            fs::create_dir_all(folder)?;
        }
        let [inside, installed, link] = [
            checkout.join("problema"),
            bin.join("problema"),
            bin.join("link"),
        ];
        fs::write(&inside, "")?;
        fs::write(&installed, "")?;
        symlink(&inside, &link)?;
        assert!(!uses_checkout(&checkout, &inside));
        fs::write(modules.join("Problema.olean"), "")?;
        assert!(uses_checkout(&checkout, &inside));
        assert!(uses_checkout(&checkout, &link));
        assert!(!uses_checkout(&checkout, &installed));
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
        // With links, this test never writes into the library in use.
        let temp = linked(&library.root)?;
        let folder = temp.path().join(MODULES);
        // Lake prefers this file to `lakefile.toml`, and it has nothing to compile.
        let lakefile = "import Lake\nopen Lake DSL\npackage problema\n";
        fs::write(temp.path().join("lakefile.lean"), lakefile)?;
        fits(&library.lean, temp.path())?;
        let replace = |files: &[(&str, &[u8])]| -> Result<()> {
            let _ = fs::remove_file(temp.path().join(".lake/build/problema"));
            let links = files.iter().map(|x| fs::read_link(folder.join(x.0)));
            let links = links.collect::<io::Result<Vec<_>>>()?;
            for (file, content) in files {
                fs::remove_file(folder.join(file))?;
                fs::write(folder.join(file), content)?;
            }
            let message = refusal(temp.path());
            assert!(message.contains("its module"), "{message}");
            for ((file, _), link) in files.iter().zip(links) {
                fs::remove_file(folder.join(file))?;
                symlink(link, folder.join(file))?;
            }
            Ok(())
        };
        let module = fs::read(folder.join("Problema/Core.olean"))?;
        let trace = fs::read(folder.join("Problema/Core.trace"))?;
        // Compiled from another source, as after a forgotten `lake build`.
        replace(&[
            ("Problema/Family.olean", &module),
            ("Problema/Family.trace", &trace),
        ])?;
        // Another module or a part of one. Nothing imports `Problema`.
        replace(&[("Problema/Family.olean", &module)])?;
        replace(&[("Problema.olean", &module)])?;
        replace(&[("Problema/Core.olean", &module[..module.len() / 2])])?;
        // After `lake build --rehash`, other modules rely on the wrong one. Only
        // the hash in its own trace still differs.
        let trace = fs::read_to_string(folder.join("Problema/Family.trace"))?;
        let trace = trace.replace(".olean\"", "0.olean\"");
        replace(&[("Problema/Family.trace", trace.as_bytes())])?;
        fits(&library.lean, temp.path()).map(drop)
    }

    #[test]
    fn work_with_a_library_that_changes_does_not_count() -> Result<()> {
        let library = get()?;
        let temp = linked(&library.root)?;
        let module = temp.path().join(MODULES).join("Problema/Family.olean");
        let source = fs::read_link(&module)?;
        fs::remove_file(&module)?;
        fs::copy(source, &module)?;
        let library = Library {
            lean: library.lean.clone(),
            lean_meta: library.lean_meta.clone(),
            root: temp.path().into(),
            active: active_sources(),
            state: fits(&library.lean, temp.path())?,
        };
        library.with(|_, _, _| Ok(()))?;
        // This leaves the length and the time of the last change as they were.
        let change = || -> Result<()> {
            let file = fs::File::open(&module)?;
            Ok(file.set_modified(file.metadata()?.modified()?)?)
        };
        let refused = |result: Result<()>| {
            let message = result.unwrap_err().to_string();
            assert!(message.contains("changed during this run"), "{message}");
        };
        refused(library.with(|_, _, _| change()));
        // It also explains why the work has failed.
        refused(library.with(|_, _, _| bail!("lean failed")));
        Ok(())
    }

    #[test]
    fn a_library_that_changes_during_the_check_is_refused() -> Result<()> {
        let library = get()?;
        let temp = linked(&library.root)?;
        let module = temp.path().join(MODULES).join("Problema/Family.olean");
        // This Lake puts a copy in place of a module before it looks. A shell
        // writes it, because no thread here may have an open program.
        let lean = tempfile::tempdir()?;
        let script = r#"#!/bin/sh
            cp "$MODULE" "$MODULE.copy" && mv "$MODULE.copy" "$MODULE"
            exec "$LAKE" "$@""#;
        let script = script
            .replace("$MODULE", module.to_str().unwrap())
            .replace("$LAKE", library.lean.join("bin/lake").to_str().unwrap());
        let write =
            r#"mkdir "$0/bin" && printf "%s" "$1" > "$0/bin/lake" && chmod +x "$0/bin/lake""#;
        let shell = Command::new("sh")
            .args(["-c", write])
            .args([lean.path().as_os_str(), script.as_ref()])
            .status()?;
        assert!(shell.success());
        let message = fits(lean.path(), temp.path()).unwrap_err().to_string();
        assert!(message.contains("changed during this check"), "{message}");
        // Nothing was recorded, and the same library fits when it stays the same.
        assert!(!temp.path().join(".lake/build/problema").exists());
        fits(&library.lean, temp.path()).map(drop)
    }

    #[test]
    fn hidden_files_are_no_sources() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let source = temp.path().join("Core.lean");
        fs::write(&source, "")?;
        // With such a link, Emacs shows that it has the file open.
        symlink("user@host", temp.path().join(".#Core.lean"))?;
        let mut files = vec![];
        build::modules(temp.path(), &mut files);
        assert_eq!(files, [source]);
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
