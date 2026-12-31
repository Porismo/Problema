# Problema

Problema is a parametric mathematical problem language and independent certification engine backed by **Lean 4** and **Nanoda**, for developers and mathematicians who need verified completeness—not unverified solver output.

## Why Problema?

A solver can return a root of $x^2 = 9$. If you ask for **every** root, you also need proof that none is missing. If you ask for **the unique** root, the question itself makes a false promise.

Problema certifies three obligations separately through Lean 4.37.1 and independent external kernel replay (`leanexport` + `nanoda_bin`, allowing only `Quot.sound`, `Classical.choice`, and `propext`):

1. **Fidelity & Stated:** Lean parses and checks both the compact JSON question and its controlled-English wording, proving the compiled Lean model matches the independent reference semantics.
2. **Coverage:** Either an inhabited witness or a kernel-checked proof of emptiness.
3. **Coherence + Validity (or Refutation):** Proves the asked quantity is well-defined and the answer satisfies it, or proves a formal refutation (exit code `2`).

**Scope & honesty.** Problema operates over exact integers, rationals ($\mathbb{Q}$), polynomials, algebraic/finite rings, finite sets/relations, piecewise-rational functions, and formal power series—not free-form prose or general real/complex analysis. See the [coverage register](docs/coverage.md) (and the archived benchmark & blind DeepMind Mathematics evaluation in [Porismo/Problema-research](https://github.com/Porismo/Problema-research/tree/main/benchmarks)).

## Architecture & Cargo Features

`problema` is designed as a modular Rust crate with a minimal generic core and opt-in domain packs. `build.rs` embeds and compiles **only** the Lean 4 modules reachable from the enabled Cargo features:

| Feature | Default | Contents |
| --- | :---: | --- |
| *(none: `default-features = false`)* | — | Generic core engine: wire/JSON hardening, Lean + Nanoda replay, SHA-256 library cache, controlled-English fidelity, parameterized families, exact rationals (`values`), General language, typed [`Error`](src/error.rs), and open [`registry`](src/registry.rs) for custom domain extensions (~48% smaller Lean build, zero `clap` dependency) |
| `cli` | yes | `clap` dependency and `problema` CLI binary (supports `-` for stdin) |
| `math` | yes | All six reusable math packs below |
| `algebra` | via `math` | Linear systems, field systems, subspaces, spectra, matrices, polynomials, ring polynomials, factorization, roots, polynomial systems, radicals, finite groups/rings/fields, symmetry, trig identities, divisibility, conics |
| `analysis` | via `math` | Limits, continuity, derivatives, integrals, series convergence, ODE/PDE/evolution power series, sign charts, piecewise-linear functions, summations, recurrences, generating functions, integer regions/projections |
| `geometry` | via `math` | 2D/3D rational coordinate, plane, triangle, rotation, and solid geometry |
| `topology` | via `math` | Compactness, finite topologies, connected components, homeomorphisms, finite measures |
| `probability` | via `math` | Finite probabilities, moments, regression, estimation, inference, distributions |
| `combinatorics` | via `math` | Counting sieves, finite-domain quantified logic, set/relation reformulation synthesis |
| `templates` / `full` | no | Opt-in graph walks, reserve processes (energy games), inductive rules, and Horn theories (`full` = `math` + `templates`) |

Companion ecosystem packages live in their own repositories:
- **Nietslov manifest bridge (`problema-manifest`):** [Porismo/Nietslov](https://github.com/Porismo/Nietslov/tree/main/crates/problema-manifest)
- **Coverage standard, DeepMind blind benchmark & research archives:** [Porismo/Problema-research](https://github.com/Porismo/Problema-research)

## Library Usage

Add `problema` to your `Cargo.toml`—either the minimal generic core or with specific domain packs:

```toml
# Generic core + General language only (no CLI, no extra math packs)
problema = { version = "0.1", default-features = false }

# Core + selected math packs
problema = { version = "0.1", default-features = false, features = ["algebra", "analysis"] }
```

```rust,no_run
use problema::{Check, generate, parse_json, verify};

let problem = parse_json(r#"{"where": ["square", 9], "ask": "all"}"#)?;
let outcome = generate(&problem, true)?;
let checked = verify(&problem, &outcome.certificate, Check::default())?;
assert!(!checked.refuted());
```

Archived certificates remain verifiable across Lean patch upgrades by default (`provenance.axioms` is always checked strictly, while `provenance.lean` is advisory unless `Check { strict_provenance: true, .. }` or `--strict-provenance` is set).

Downstream crates can also plug in custom finite rational families and Lean theories via [`problema::registry::register_family`] and [`problema::registry::register_lean_extension`].

## CLI Install & Quickstart

Prerequisites: a C linker, [rustup](https://rustup.rs/) (Rust 1.89+), and [elan](https://github.com/leanprover/elan#installation) with Lean `4.37.1` first on `PATH`.

```sh
cargo install problema
# or from source:
cargo install --locked --path .
```

Generate a certificate for both roots of $x^2 = 9$, then verify it independently:

```sh
problema generate examples/roots.json > roots-proof.json
problema verify examples/roots.json roots-proof.json
```

```text
VERIFIED fidelity / VERIFIED coverage inhabited / VERIFIED coherence + validity
```

Testing an incomplete submission (`["set", 3]`) proves the refutation with exit code `2`:

```console
$ problema verify examples/roots.json examples/missing.json
VERIFIED fidelity / VERIFIED coverage inhabited / VERIFIED coherence / REFUTED validity
```

| To | Run |
| --- | --- |
| Read the controlled English wording | `problema language examples/roots.json` |
| Check whether givens are satisfiable | `problema cover examples/roots.json` |
| Certify every problem in a parameter grid | `problema family examples/split.json` |
| Prove a family for all integer parameters | `problema family examples/split.json --symbolic` |
| Synthesize a certified problem from a counting formula | `problema synthesize examples/reformulation/product.json` |
| Find a distinguishing assignment between two readings | `problema compare examples/sum.json examples/diagonal.json` |

Every file argument also accepts `-` to read from standard input.

**Full documentation:** [Guide](docs/guide.md) · [Reference](docs/reference.md) · [All pages](docs/README.md)

## Contributing & License

See [CONTRIBUTING.md](CONTRIBUTING.md) and [CHANGELOG.md](CHANGELOG.md).

[MIT License](LICENSE) © 2026 Mikko Kotila.

## Citation

Kotila, M. (2026). Problema (Version 0.1.0) [Computer software]. https://github.com/Porismo/Problema

```bibtex
@software{Kotila_Problema_2026,
  author = {Kotila, Mikko},
  license = {MIT},
  month = dec,
  title = {{Problema}},
  url = {https://github.com/Porismo/Problema},
  version = {0.1.0},
  year = {2026}
}
```
