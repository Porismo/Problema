#![cfg(all(feature = "cli", feature = "full"))]
//! These tests need the library that `lake build` puts into the checkout.
use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;

#[test]
fn a_certificate_is_checked_in_any_folder_and_with_any_settings() {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR"));
    let temp = tempfile::tempdir().unwrap();
    // The same library, but Lake has to check it again.
    let library = temp.path().join("library");
    fs::create_dir_all(library.join(".lake/build/lib/lean")).unwrap();
    for name in [
        "Problema",
        "Problema.lean",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
        "nanoda.json",
        ".lake/build/ir",
        ".lake/build/lib/lean/Problema",
        ".lake/build/lib/lean/Problema.olean",
        ".lake/build/lib/lean/Problema.ilean",
        ".lake/build/lib/lean/Problema.trace",
    ] {
        symlink(checkout.join(name), library.join(name)).unwrap();
    }
    // Lean must not look for its own modules here.
    fs::create_dir(library.join(".lake/build/lib/lean/Init")).unwrap();
    let cache = temp.path().join("cache");
    let output = Command::new(env!("CARGO_BIN_EXE_problema"))
        .current_dir(temp.path())
        .env("PROBLEMA_ROOT", "library")
        // With these settings, Lake would fill its cache and use another Lean.
        .env("LAKE_ARTIFACT_CACHE", "true")
        .env("LAKE_CACHE_DIR", &cache)
        .env("LAKE_OVERRIDE_LEAN", "true")
        .env("LEAN_SYSROOT", temp.path())
        .env("LEAN_GITHASH", "another")
        .arg("verify")
        .arg(checkout.join("examples/roots.json"))
        .arg(checkout.join("tests/roots-proof.json"))
        .output()
        .unwrap();
    let message = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{message}");
    assert!(!cache.exists());
}
