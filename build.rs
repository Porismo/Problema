//! Put the sources of the Lean library into the program, for src/library.rs.
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::{env, fs};

/// Collect the Lean files in a folder. The tests in src/library.rs use this too.
pub fn modules(folder: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(folder).unwrap() {
        let entry = entry.unwrap();
        // An editor may keep a hidden file beside the one that is open.
        if entry.file_name().as_encoded_bytes().starts_with(b".") {
            continue;
        }
        let path = entry.path();
        if path.is_dir() {
            modules(&path, files);
        } else if path.extension().is_some_and(|x| x == "lean") {
            files.push(path);
        }
    }
}

fn main() {
    let root = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let mut files = vec![];
    for name in [
        "Problema",
        "Problema.lean",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
        "nanoda.json",
    ] {
        let path = root.join(name);
        // With full paths, Cargo also notices that a checkout has moved.
        println!("cargo::rerun-if-changed={}", path.display());
        if path.is_dir() {
            modules(&path, &mut files);
        } else {
            files.push(path);
        }
    }
    files.sort();
    // The hash only names a folder. The program compares the files themselves.
    let mut hash = DefaultHasher::new();
    let mut list = String::new();
    for file in &files {
        let name = file.strip_prefix(&root).unwrap().to_str().unwrap();
        (name, fs::read(file).unwrap()).hash(&mut hash);
        list += &format!("({name:?}, include_bytes!({file:?})),\n");
    }
    let code = format!(
        "const HASH: &str = \"{:016x}\";\nstatic SOURCES: &[(&str, &[u8])] = &[\n{list}];\n",
        hash.finish()
    );
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(out.join("sources.rs"), code).unwrap();
}
