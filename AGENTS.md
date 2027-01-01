# AGENTS.md

Mandatory instructions for AI coding agents and automated contributors working in `Porismo/Problema`.

## Project Overview & Trust Boundary

Problema is a parametric mathematical problem language and independent certification engine (`#![forbid(unsafe_code)]`) backed by **Lean 4.37.1** and **Nanoda** (`leanexport` + `nanoda_bin`).

- **Hard soundness invariant (never violate):**
  - Keep `#![forbid(unsafe_code)]` in `src/lib.rs` and `src/main.rs`.
  - Every certified proof must replay through Lean 4.37.1 and Nanoda allowing strictly `Quot.sound`, `Classical.choice`, and `propext` (zero `sorry`, zero custom `axiom`, zero `native_decide`).
  - Keep `build.rs` feature-gated minimal Lean module closure intact so `--no-default-features` builds only the generic core without domain packs or `clap`.

## Performance Canon

This repository is governed by the single **Porismo Performance Canon** at <https://github.com/Porismo/Perf-Canon>. Every agent MUST read and follow <https://github.com/Porismo/Perf-Canon> before designing, modifying, or reviewing any solver, compiler, Lean module, or verification path. Do not copy, paraphrase, or maintain competing local performance doctrines, rubrics, or law lists in this repository.

**Declared Substrate & Domain Profiles:**

- **Exactness & Search:** `Strict-Exact` (zero approximate answers; every answer carries kernel-checked Fidelity/Stated, Coverage, and Coherence + Validity or formal Refutation).
- **Substrate & Safety:** `Safe-Rust Exact-BigInt` (`#![forbid(unsafe_code)]`, zero explicit SIMD intrinsics, `num-bigint`/`num-integer`, gold-standard `[profile.release]` with `lto = "fat"`, `codegen-units = 1`, `strip = "symbols"`, plus feature-gated Lean 4 modules compiled minimally via `build.rs`; set `PROBLEMA_NO_CACHE=1` or `NO_CACHE=1` to bypass cached `.lake` builds for cold-cache measurement).
- **Concurrency & Cadence:** `Single-Threaded Core` (deterministic execution; each proof subprocess retains its bounded timeout in `src/replay.rs`).
- **Verification:** `Dual-Kernel Formal` (Lean 4.37.1 + Nanoda allowing only `propext`, `Classical.choice`, and `Quot.sound`, plus Kani `0.68.0` verification of `src/limits.rs`).

## Required Checks Before Pushing

```sh
cargo fmt --all --check
cargo test --locked --no-default-features --test perf_canon
for switches in "" cli algebra analysis geometry topology probability combinatorics templates math math,cli full,cli; do
  cargo clippy --locked --all-targets --no-default-features --features "$switches" -- -D warnings
done
cargo test --locked --all-features -- --test-threads=4
cargo package --locked --no-verify
```

When Lean 4.37.1 is on `PATH`, also run `lake build` and `lake env leanchecker -v Problema`. For changes to `src/limits.rs`, verify with `kani src/limits.rs --output-format terse` (`kani-verifier 0.68.0`).

## Repository & Git Rules

- Use [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) pull request titles and update [`CHANGELOG.md`](CHANGELOG.md) for user-visible changes.
- Enforce deterministic, zero-flake Canon invariants in [`tests/perf_canon.rs`](tests/perf_canon.rs) (never flaky wall-clock merge blocks).
- Branch `main` is protected by `Protect Main` requiring an approving review from someone other than the last pusher; never attempt to bypass branch protections.
