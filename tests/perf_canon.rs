//! Fast, deterministic, zero-flake Porismo/Perf-Canon compliance gate.
//!
//! Enforces single-canon wiring in AGENTS.md (zero competing local canon copies),
//! `#![forbid(unsafe_code)]`, zero explicit SIMD intrinsics, and gold-standard
//! `[profile.release]` codegen. Never gates CI on noisy wall-clock timers.
use std::{fs, path::Path};

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn walk_rs(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    for entry in fs::read_dir(dir).expect("read directory") {
        let path = entry.unwrap().path();
        if path.is_dir() {
            walk_rs(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

#[test]
fn performance_canon_wiring_and_no_competing_local_copy() {
    for competing in [
        "docs/performance-doctrine.md",
        "docs/performance-rubric.md",
        "docs/performance-canon.md",
    ] {
        assert!(
            !root().join(competing).exists(),
            "competing local canon file `{competing}` must not exist; reference https://github.com/Porismo/Perf-Canon in AGENTS.md"
        );
    }
    let agents = fs::read_to_string(root().join("AGENTS.md")).expect("AGENTS.md");
    for required in [
        "https://github.com/Porismo/Perf-Canon",
        "Strict-Exact",
        "Safe-Rust Exact-BigInt",
        "Single-Threaded Core",
        "Dual-Kernel Formal",
    ] {
        assert!(agents.contains(required), "AGENTS.md missing `{required}`");
    }
    for doc in ["AGENTS.md", "docs/README.md", "CONTRIBUTING.md"] {
        let text = fs::read_to_string(root().join(doc)).expect(doc);
        assert!(
            text.contains("https://github.com/Porismo/Perf-Canon"),
            "{doc} must link https://github.com/Porismo/Perf-Canon"
        );
    }
}

#[test]
fn forbid_unsafe_code_and_zero_simd_in_src() {
    for entry in ["src/lib.rs", "src/main.rs"] {
        let text = fs::read_to_string(root().join(entry)).expect(entry);
        assert!(
            text.contains("#![forbid(unsafe_code)]"),
            "{entry} must declare #![forbid(unsafe_code)]"
        );
    }
    let mut files = Vec::new();
    walk_rs(&root().join("src"), &mut files);
    assert!(!files.is_empty());
    for path in files {
        let text = fs::read_to_string(&path).unwrap();
        for (line_no, raw) in text.lines().enumerate() {
            let line = raw.trim();
            if line.starts_with("//") || line.contains("forbid(unsafe_code)") {
                continue;
            }
            for banned in [
                "unsafe {",
                "unsafe fn ",
                "unsafe impl ",
                "unsafe trait ",
                "std::arch",
                "core::arch",
                "target_feature",
            ] {
                assert!(
                    !line.contains(banned),
                    "forbidden `{banned}` in {}:{}",
                    path.display(),
                    line_no + 1
                );
            }
        }
    }
}

#[test]
fn gold_standard_release_profile_configured() {
    let cargo = fs::read_to_string(root().join("Cargo.toml")).expect("Cargo.toml");
    let section = cargo
        .split("[profile.release]")
        .nth(1)
        .expect("Cargo.toml must define [profile.release]");
    let body = section.split("\n[").next().unwrap_or(section);
    assert!(
        body.contains("lto = \"fat\""),
        "[profile.release] must set lto = \"fat\""
    );
    assert!(
        body.contains("codegen-units = 1"),
        "[profile.release] must set codegen-units = 1"
    );
    assert!(
        body.contains("strip = \"symbols\""),
        "[profile.release] must set strip = \"symbols\""
    );
}
