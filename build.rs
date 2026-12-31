//! Put the sources of the Lean library into the program, for src/library.rs.
use sha2::{Digest, Sha256};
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
    // Deterministic SHA-256 hash names the cache folder across Rust versions.
    let mut hash = Sha256::new();
    let mut list = String::new();
    for file in &files {
        let name = file.strip_prefix(&root).unwrap().to_str().unwrap();
        let bytes = fs::read(file).unwrap();
        hash.update((name.len() as u64).to_le_bytes());
        hash.update(name.as_bytes());
        hash.update((bytes.len() as u64).to_le_bytes());
        hash.update(&bytes);
        list += &format!("({name:?}, include_bytes!({file:?})),\n");
    }
    let digest = hash.finalize();
    let hex: String = digest.iter().take(16).map(|b| format!("{b:02x}")).collect();
    let code = format!(
        "const HASH: &str = \"{hex}\";\nstatic SOURCES: &[(&str, &[u8])] = &[\n{list}];\n"
    );
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(out.join("sources.rs"), code).unwrap();
}
