//! Fast, deterministic, zero-flake Porismo/Perf-Canon compliance gate.
//!
//! Enforces single-canon wiring in AGENTS.md (zero competing local canon copies),
//! `#![forbid(unsafe_code)]`, zero explicit SIMD intrinsics/crates, gold-standard
//! `[profile.release]` codegen, Lean 4 soundness & kernel-evaluation discipline,
//! Nanoda axiom policy, and Kani harness retention. Never gates CI on noisy
//! wall-clock timers.
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn walk_ext(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    if !dir.exists() {
        return;
    }
    for entry in fs::read_dir(dir).expect("read directory") {
        let path = entry.unwrap().path();
        if path.is_dir() {
            walk_ext(&path, ext, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some(ext) {
            out.push(path);
        }
    }
}

/// Strip Lean `--` line comments, nested `/- ... -/` block comments, and `"..."` string literals.
fn strip_lean_comments_and_strings(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut block_depth = 0usize;
    let mut in_string = false;
    while i < bytes.len() {
        if in_string {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_string = false;
            } else if bytes[i] == b'\n' {
                out.push('\n');
            }
            i += 1;
            continue;
        }
        if block_depth > 0 {
            if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if bytes[i] == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
        } else if bytes[i] == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if bytes[i] == b'"' {
            in_string = true;
            out.push(' ');
            i += 1;
        } else {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn contains_word(line: &str, word: &str) -> bool {
    let bytes = line.as_bytes();
    let wb = word.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut start = 0;
    while let Some(pos) = line[start..].find(word) {
        let abs = start + pos;
        let left_ok = abs == 0 || !is_ident(bytes[abs - 1]);
        let right = abs + wb.len();
        let right_ok = right == bytes.len() || !is_ident(bytes[right]);
        if left_ok && right_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

#[test]
fn performance_canon_wiring_and_no_competing_local_copy() {
    let mut docs = Vec::new();
    walk_ext(&root().join("docs"), "md", &mut docs);
    for entry in fs::read_dir(root()).expect("read repo root") {
        let path = entry.unwrap().path();
        if path.is_file() && path.extension().and_then(|e| e.to_str()) == Some("md") {
            docs.push(path);
        }
    }
    for path in docs {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("")
            .to_ascii_lowercase();
        for forbidden in [
            "doctrine",
            "rubric",
            "perf-canon",
            "perf_canon",
            "performance-canon",
            "performance_canon",
        ] {
            assert!(
                !name.contains(forbidden),
                "competing local canon file `{}` must not exist; reference https://github.com/Porismo/Perf-Canon in AGENTS.md",
                path.display()
            );
        }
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
fn forbid_unsafe_code_zero_simd_and_minimal_closure_in_rust() {
    for entry in ["src/lib.rs", "src/main.rs"] {
        let text = fs::read_to_string(root().join(entry)).expect(entry);
        assert!(
            text.contains("#![forbid(unsafe_code)]"),
            "{entry} must declare #![forbid(unsafe_code)]"
        );
    }
    let mut files = vec![root().join("build.rs")];
    walk_ext(&root().join("src"), "rs", &mut files);
    assert!(files.len() > 1);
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
    let cargo = fs::read_to_string(root().join("Cargo.toml")).expect("Cargo.toml");
    let deps = cargo
        .split("[dependencies]")
        .nth(1)
        .expect("[dependencies] section")
        .split("\n[")
        .next()
        .unwrap();
    for banned_crate in [
        "wide",
        "packed_simd",
        "simdeez",
        "pulp",
        "safe_arch",
        "multiversion",
    ] {
        assert!(
            !deps
                .lines()
                .any(|l| l.trim_start().starts_with(&format!("{banned_crate} "))
                    || l.trim_start().starts_with(&format!("{banned_crate}="))),
            "banned SIMD crate `{banned_crate}` in Cargo.toml"
        );
    }
    assert!(
        cargo.contains("cli = [\"dep:clap\"]"),
        "clap must stay gated behind optional `cli` feature"
    );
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

#[test]
fn lean_soundness_and_kernel_discipline() {
    let mut lean_files = vec![root().join("Problema.lean")];
    walk_ext(&root().join("Problema"), "lean", &mut lean_files);
    walk_ext(&root().join("examples"), "lean", &mut lean_files);
    walk_ext(&root().join("tests"), "lean", &mut lean_files);
    assert!(lean_files.len() > 100);

    // Proof-only non-structural termination_by allowlist (zero kernel-evaluated defs).
    let allowed_non_structural: BTreeSet<&str> = [
        "Problema/Unions.lean",
        "Problema/TrigIdentity.lean",
        "Problema/Agree.lean",
    ]
    .into_iter()
    .collect();

    for path in lean_files {
        let rel = path
            .strip_prefix(root())
            .unwrap()
            .to_str()
            .unwrap()
            .replace('\\', "/");
        let in_lib = rel == "Problema.lean" || rel.starts_with("Problema/");
        let raw = fs::read_to_string(&path).unwrap();
        let stripped = strip_lean_comments_and_strings(&raw);
        for (idx, line) in stripped.lines().enumerate() {
            let line_no = idx + 1;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            for banned in [
                "sorry",
                "native_decide",
                "unsafe",
                "implemented_by",
                "opaque",
                "linarith",
                "interval_cases",
            ] {
                assert!(
                    !contains_word(trimmed, banned),
                    "forbidden Lean token `{banned}` in {rel}:{line_no}: {trimmed}"
                );
            }
            assert!(
                !trimmed.contains("@[extern"),
                "forbidden `@[extern` in {rel}:{line_no}"
            );
            assert!(
                !trimmed.starts_with("axiom ") && !trimmed.contains(" axiom "),
                "forbidden custom `axiom` declaration in {rel}:{line_no}"
            );
            if contains_word(trimmed, "admit") {
                assert!(
                    trimmed.contains(".admit"),
                    "forbidden `admit` tactic in {rel}:{line_no}: {trimmed}"
                );
            }
            if contains_word(trimmed, "partial") {
                assert!(
                    rel == "Problema/Posed.lean" && trimmed.contains("private partial def words"),
                    "unexpected `partial` declaration in {rel}:{line_no}: {trimmed}"
                );
            }
            if in_lib {
                assert!(
                    !trimmed.contains("maxHeartbeats") && !trimmed.contains("maxRecDepth"),
                    "library file {rel}:{line_no} must not inflate kernel budgets"
                );
                if trimmed.starts_with("termination_by ")
                    && !trimmed.starts_with("termination_by structural ")
                {
                    assert!(
                        allowed_non_structural.contains(rel.as_str()),
                        "unexpected non-structural `termination_by` in {rel}:{line_no}: {trimmed}"
                    );
                }
            }
        }
    }
}

#[test]
fn dual_kernel_nanoda_and_kani_policy() {
    let policy: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(root().join("nanoda.json")).expect("nanoda.json"))
            .expect("valid nanoda.json");
    assert_eq!(policy["unpermitted_axiom_hard_error"], true);
    assert_eq!(policy["nat_extension"], true);
    assert_eq!(policy["string_extension"], true);
    let permitted: BTreeSet<&str> = policy["permitted_axioms"]
        .as_array()
        .expect("permitted_axioms array")
        .iter()
        .map(|v| v.as_str().expect("string axiom"))
        .collect();
    assert_eq!(
        permitted,
        BTreeSet::from(["Quot.sound", "Classical.choice", "propext"])
    );

    let limits = fs::read_to_string(root().join("src/limits.rs")).expect("src/limits.rs");
    let harness_count = limits.matches("#[kani::proof]").count();
    assert!(
        harness_count >= 9,
        "expected at least 9 #[kani::proof] harnesses in src/limits.rs, found {harness_count}"
    );
    let ci = fs::read_to_string(root().join(".github/workflows/check.yml")).expect("check.yml");
    assert!(
        ci.contains("--version 0.68.0 kani-verifier") && ci.contains("kani src/limits.rs"),
        "CI must pin kani-verifier 0.68.0 and verify src/limits.rs"
    );
}
