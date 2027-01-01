# Problema changelog

What changed, newest first. Dates are those of the merge.

[README](README.md) · [Documentation](docs/README.md) · [Contributing](CONTRIBUTING.md)

## Unreleased

### 2026-12-31

- **Comprehensively applied [Porismo/Perf-Canon](https://github.com/Porismo/Perf-Canon) across Rust, Lean 4, and dual-kernel replay.**
  - **Streaming dual-kernel replay & minimal Lean closure:** Replaced `Lean.Elab.Command`/`Lean.Util.CollectAxioms` with a single-pass `lean` + zero-disk streaming `leanexport | ExportParser | nanoda_bin` pipeline (compact 8-byte/node export scanner), split `Problema/StatedCore.lean` and `Problema/Runtime.lean` to exclude dead-weight meta-proof modules from runtime verification, trimmed per-batch Lean imports by problem kind, removed duplicate `Kernel.isDefEq` work in `set_rfl`, cached `library::lean_meta` and active source hashes with `PROBLEMA_NO_CACHE`/`NO_CACHE` bypass, and batched `diagnostics::audit` into one Lean/Nanoda pass.
  - **Lean 4 kernel & tactic efficiency:** Eliminated all `WellFounded.fix` definitions in `Text`, `Print`, `Recurrence`, `Matrix`, `Radical`, and `Power` via structural `Nat.log2 + 1` fuel; replaced `O(2^n)` `Seek.once` with an `O(n^2)` accumulator; added `Logic.skipTally`, 6k±1 wheel factorization in `Exact`, hoisted zipper Lagrange interpolation + Gauss's Lemma integrality filter in `Numbers`, and eliminated double checks in `ReadingAlgebra` and `StatedCore`.
  - **Exact arithmetic, BDD, general search, and all 7 domain packs:** Added fast paths and Bareiss exact Gauss-Jordan in `fractions`, `u64` fast paths + 3-base deterministic Miller-Rabin + binary exponentiation in `exact`, compiled stack VMs in `generate::finite`, `O(N)` rank canonicalization in `verify::named`, bit-packed `u64` BDD tables and `u128` bitmask/hash-consed dead-gate compaction in `logic`, count-before-alloc + 64-bit modular root pre-screening + lazy subset streaming + trial-budget deduction in `general`, and algorithmic/allocation upgrades across all 7 domain packs (`algebra`, `analysis`, `combinatorics`, `geometry`, `probability`, `topology`, `templates`) including $O(\sqrt{n})$ Pólya–Burnside symmetry, $O(d^2 + \log n)$ closed-form geometric summation, loopless Gray-code region counting, 1-WL + early-exit homeomorphism search, and zero-JSON typed evaluators.
  - **Hardened Perf-Canon CI gates:** Expanded [`tests/perf_canon.rs`](tests/perf_canon.rs) to enforce anti-heresy doc checks, `#![forbid(unsafe_code)]`/zero-SIMD/`clap` feature-gating across `src/`, `build.rs`, and `Cargo.toml`, release LTO/strip flags, comment-stripped Lean 4 soundness (`sorry`/`axiom`/`native_decide`) across all `Problema/*.lean`, and `nanoda.json`/Kani `0.68.0` policy, wired into `.github/workflows/check.yml`.
- **Adopted [Porismo/Perf-Canon](https://github.com/Porismo/Perf-Canon):** Added root [`AGENTS.md`](AGENTS.md) referencing the single Porismo Performance Canon with Problema's declared profiles, configured gold-standard `[profile.release]` (`lto = "fat"`, `codegen-units = 1`, `strip = "symbols"`), and added deterministic anti-heresy & safety checks in `tests/perf_canon.rs`.
- **Modular crates.io architecture and open extension registry.**
  - Split the Lean 4 library cleanly (`Problema/Rationals.lean`, `Problema/MeaningCore.lean`,
    `Problema/MeaningRatio.lean`, `Problema/MeaningSets.lean`, `Problema/StandardChance.lean`,
    and per-pack `Reading*.lean` modules) and made `build.rs` compute the minimal transitive
    Lean module closure for enabled Cargo features (`--no-default-features` cuts the Lean
    build from 287 to 149 jobs).
  - Organized the domain families into feature-gated packs (`algebra`, `analysis`, `geometry`,
    `topology`, `probability`, `combinatorics`, opt-in `templates`) under `src/packs/`, gated
    `clap` and the binary behind `cli`, added a typed [`Error`](src/error.rs)/`ErrorKind`
    surface and open [`registry`](src/registry.rs) (`register_family`, `register_lean_extension`),
    and enabled crates.io packaging metadata with an explicit `include` allowlist.
  - Moved the Nietslov v1 manifest exporter (`src/manifest/*`, `tests/manifest.rs`,
    `examples/nietslov.rs`) into `Porismo/Nietslov` (`crates/problema-manifest`).
  - Moved the coverage standard, blind DeepMind benchmark harness, solver-route timing
    benchmark, and standalone demo Lean proofs (`Examples.lean`, `Progress.lean`,
    `Hardness.lean`, `Impossibility.lean`) into `Porismo/Problema-research` (`benchmarks/`).
- **Correctness, spec parity, and certificate longevity fixes.**
  - Aligned the General-language Rust `Reader` with `Problema/General.lean`: deferred literal
    division/modulo by 0, closed family calls with 0 or multiple results, and duplicate literal
    domain elements to Lean's partial/deduplicating semantics so parameterized templates work
    cleanly at boundary values; short-circuited `0^(-k)` to `none` before exponent size bounds.
  - Enforced duplicate-answer rejection consistently across scalar (`["set", ...]`), finite
    (blocked and non-blocked), and General `verify`.
  - Isolated `general::advised` solver search to solving entry points (`generate`), keeping
    read-only commands (`language`, `verify`, `audit`, `compare`) search-free on error paths.
  - Made `provenance.lean` advisory by default in `verify` (while always checking
    `provenance.axioms` strictly and failing fast on malformed provenance) so archived
    certificates survive Lean patch upgrades; added `Check::strict_provenance` /
    `--strict-provenance` for exact version pinning.
  - Included submitted `given` certificate targets in Nanoda external replay and `#print axioms`.
  - Hardened `wire::external` integer validation, replaced `DefaultHasher` with deterministic
    SHA-256 in `build.rs` and `src/library.rs`, added `-` stdin support in the CLI.
- The [questions that nobody here wrote](https://github.com/Porismo/Problema-research/tree/main/benchmarks/standard/outside) are now a blind
  test: 1,420 new questions, drawn after the program and the translator were finished.
  Problema can state 1,348 of them and certifies 1,305. The earlier questions, whose
  gaps had guided the work, gave 1,355 and 1,298, so the difference is within chance. No
  answer differs from the published one. The same holds for another 7,100 questions, for
  which only the search ran, without Lean and Nanoda.

### 2026-12-30

- Finite sets and relations are values in
  [the general language](docs/guide.md#sets-and-relations). A set can be the value of
  an unknown, stand in a rule, a cost or a claim, come from a question about other
  unknowns, and be the answer. Until now this language could only use the answers to
  questions in the form with `"sets"`, which stays as it is.
  - The domain `{"subset": [axis, …]}` has all sets of tuples with one value from each
    axis, and `{"in": S}` has the members of a set. The new expressions are `set`,
    `in`, `size`, `subset`, `union`, `intersection` and `difference`. A set can also
    be collected from the solutions of an inner question.
  - Sets with the same members are one value (`Collects.unique`). The definitions of
    the operators contain no algorithm, and `Members.operators_right` proves that the
    algorithms of the library calculate what they say.
  - If the form with `"sets"` refuses a question that the general language can
    answer, the message shows how.
  - The search for the answer to a general question may visit 131,072 values instead
    of 65,536.
  - Questions without sets cost the two kernels about as much as before. Some older
    proofs no longer need large parts of Lean's own library, which every certificate
    carried.
  - Lean compares values faster. A question with a list of 1,000 values ran into the
    time limit. Now the two kernels take 19 seconds for it together.
- Finite questions with a table of ten to twelve columns are certified also if they
  have fewer than ten names. Until now Lean refused the proof.
- If a question in the general language is not written right, the message shows how to
  write it.

- A question in the general language can use
  [the answer to any question of the dictionary](docs/guide.md#the-answer-to-any-question):
  `["answer", {question}]` is a value, also if the other question is about logic,
  sets, systems of integers or one family of the dictionary. Several answers can so be
  combined in one certificate, which until now took a step outside Lean that nobody
  proved.
  - The certificate holds the certificates of the other questions under `given`.
    Lean checks them all, and `General.Fact` says why an answer may be used.
  - `"$n"` in the other question stands for a name of the question around it. So
    one expression can take the answers for many values, up to 32 questions in all.
- The [questions that nobody here wrote](standard/outside/README.md) are asked
  again, now each as one question. Problema can state 1,355 of the 1,420 and
  certifies 1,298, each with one certificate. Before, it stated 1,208 and certified
  1,172, and a script joined the answers to 314 of these in a step that nobody
  proved. No answer differs from the published one.
- The search goes through a long range only as far as it has to. So
  `["exists", {"d": {"range": [2, 17568538]}}, …]` is quickly true if a small number
  will do. Until now such a range was refused at once.
- A range can have any length if other conditions limit the name: from 0 to 10^12,
  only 12 has the square 144, and 67 is the least divisor of 17568539 from 2 on. Such
  a range is searched like `"integer"` with two conditions if this is shorter.
  - An equation between polynomials gives a rational name its values. So
    $6x^2-5x+1=0$ has the solutions 1/2 and 1/3.
  - A name that stands for an expression passes its limits on. If $s=x+y$, then a
    limit for $s$ is one for $x+y$.
  - If a family cannot read its arguments in a row, the conditions on all other names
    can still leave this row out, in whatever order the names come.
  - `min` and `max` go to a far optimum in jumps, so they find more of them.
- Lean reads the JSON answer of a question in the general language too. The theorem
  `answered` in its certificate quotes the text and proves that it is the answer that
  the other theorems are about.
- The commands `compress`, `orbits` and `relate` are gone, with the library modules
  `problema::compression`, `problema::orbits` and `problema::relate`. Ordinary
  questions now do their work, so their results can stand in other questions too.
  - [`walks`](docs/guide.md#weighted-walks) replaces `compress`. Costs can now be
    any rational numbers.
  - [`runs`](docs/guide.md#processes-with-a-reserve) replaces `orbits`. It gives the
    least reserve for an endless run, where `orbits` gave one that is enough. It does
    not show the circuit that repeats, and it refuses some large processes that
    `orbits` could decide.
  - If every run ends, a question can
    [bound the length of all runs](docs/guide.md#bound-the-length-of-a-run).
    `Runs.length_walks` proves that the bound holds for all processes.
  - Questions about two values of a parameter [compare results](docs/guide.md#compare-results).
    For questions of the form `sets`, take [their answers](docs/guide.md#the-answer-to-any-question).
    Infinite counts need the family `projections`.
  - The Lean modules `Compression`, `Orbit`, `Ranking` and `Relation` are gone.
    [Problema-research](https://github.com/Porismo/Problema-research) still has the
    three commands. Check old reports there. Only a report of `relate` about a design
    that was made with the version of 2026-12-29 has to be made again.
- A new family, [`runs`](docs/guide.md#processes-with-a-reserve), decides whether a
  process with a reserve can run forever, and from which reserve. A process is a
  list of steps between nodes. Each step takes from the reserve and then adds to it.
  - The definition speaks about infinite runs, and `Runs.exact` proves that the
    calculation finds the defined result for all steps and queries.
  - The results can stand in any question. [One example](examples/general/reserve.json)
    finds the greatest load with which a process can run forever.
- [Walks in a graph](docs/guide.md#weighted-walks) are a new family, `walks`. Every
  move has a rational cost. Ask for the number of walks with a given number of
  moves, the least and the greatest cost, the first walk with such a cost, the cost
  of a numbered walk or one of its moves.
  - The results can stand in any question. [An example](examples/general/routing.json)
    asks for all 64 moves of walk number 10,000,000,000,000,000,000.
  - `Walks.exact` proves for every finite graph that the calculation agrees with the
    list of all walks, which it never makes.
- Edition 24 of the [coverage standard](docs/coverage.md) lists both as new families.
  It adds 164 checks and preserves all 4,596 earlier results.
- `family` starts a new Lean run when the expected work of a run gets too large, as
  the coverage standard does. Until now it counted only questions and their size.
- `generate`, `verify`, `language`, `cover`, `compare` and `family` read the
  [general language](docs/specification.md#the-general-language) wherever they read
  `domains`. The guide has [an introduction with
  examples](docs/guide.md#the-general-language).
  - A name can range over all integers or all rational numbers if the rule limits
    it, in an inner question too. `x*x + y*y = 25` has 12 solutions. `min`, `max` and
    `prove` need limits only for solutions that are better than the answer or make
    the claim fail. Without limits the question is refused, and the message names
    the unknown.
  - If a family cannot read its arguments for some values, these do not count as
    values without results. The rule has to leave them out, or the question is
    refused.
  - A question that the earlier reading can state is certified as before. Some
    questions that it refused are now answered, such as a count over more than 4,096
    rows.
  - If a short form is too narrow for a question, as with a `cost` for a family, the
    message shows the question to ask instead.
  - `mod` in the general language refuses only a zero as its divisor. The earlier
    reading needs a positive number.
  - `cover` checks each `if` in a domain and in an inner question, too.
- An answer that is too long for a certificate is refused at once, not after its
  proof.

### 2026-12-29

- `family --symbolic` proves its wording too. For each question, the theorem `stated`
  quotes the JSON and English texts and proves that they mean what the rest of the
  proof is about, for every value of the parameters. In a design it quotes the
  generated question, and `seeded` the one from which the design starts. Until now
  only Rust had read these texts, and the command said `UNPROVED wording`. Reports
  have the new theorems, so make those that you replay with `--check` again. A few
  templates close to the limits of 64 KiB and 90 seconds no longer fit, above all if
  a parameter has a name with letters beyond ASCII.
- The Lean library has one [general language](docs/specification.md#the-general-language)
  for questions with named unknowns. Domains, rules, costs and claims are
  expressions with exact numbers, truth values and labels. A question about other
  unknowns and the result of any of the 55 mathematical families are values too. A
  cost can be a list of numbers, and an expression can have no value, as in a
  division by zero.
  - A question has a meaning only if it is well-formed: its parts have the right
    kind, its names do not depend on each other in a circle, and every family can
    read its arguments. The English text states the rules about missing values.
    A question can also have no names, but a question inside another needs one.
  - The theorems in `Kinds.lean` prove that the check of the kinds is right: no
    expression has a value of another kind, and equal numbers are one value.
  - `General.check` settles such a question in one calculation in the kernel, and
    `General.check_correct` proves that its verdict is true.
  - `General.whole` is one meaning for every question, general or not. `Posed` says
    in a certificate that both of its texts have this meaning.
  - `Agree.agreement` proves that the general language and the earlier reading of
    named unknowns never disagree: they have the same solutions and the same correct
    answers.
  - The earlier reading refuses `["mod", a, b]` unless `b` is a positive number, and
    `rotations` with equal or opposite rates in its first equation, as the commands
    always did.
  - Lean adjoins a root of every irreducible monic polynomial with integer
    coefficients (`rationalRoot_iff`). Until now its search for a proof was limited,
    so it refused some of them, such as $x^4+10001$.
  - Lean refuses the arguments that the commands refuse too: residues modulo 1, the
    power 0 in `reciprocal` and `telescope`, a `bound` in `projections` that no
    quantifier binds, a list of the wrong length, a coordinate, outcome or predictor
    that does not exist, a root of multiplicity 0, a division in a ring that is no
    field, a functional identity over an infinite ring, and an `evolution` system
    that names something twice, uses other characters than letters and digits in a
    name or needs a derivative of the order that it defines.
    Only the limits on sizes belong to the commands alone. They include the smallest
    sizes, such as one equation or two axes.
- `problema` works without the checkout it was built in, and
  [`cargo install`](README.md#install) is enough to install it. Until now it
  stopped working when the checkout was moved or deleted.
  - The program holds the sources of its [Lean library](docs/guide.md#run). An
    installed program builds the library in your cache folder for its first
    certificate. That takes some minutes, once for each version of the library.
    A program inside a checkout uses what `lake build` has put there.
    `PROBLEMA_ROOT` can name a built checkout to use instead.
  - A library is refused if Lake says that it was compiled from other sources, and
    a result does not count if the library changes during the run. After a change to
    a Lean file, both `lake build` and `cargo build` have to run. Until now a
    forgotten `lake build` went unnoticed.
  - After moving a checkout, `cargo clean -p problema` is no longer needed.
- A cost can have any type with a total order, such as the rational numbers. Until
  now it had to be an integer. Questions about exact results are now minimized
  and maximized by the numbers themselves. A maximum needs no negation, and
  `Ask.greatest_iff` proves that no other solution costs more. The `cost` that a
  JSON question states is still an integer.
  - JSON certificates stay valid. An emitted `.lean` file has to be emitted again
    if it minimizes or maximizes an exact result, a ratio, or a design with
    Boolean values, sets or encoded domains.
  - For Lean users: `Spec`, `Engine` and `Products.Input` name the type of the
    cost, as in `Spec Rat Rat`. `Products.composable` and `Products.complete` take
    it as a second argument. The detour through ranks and floors is gone, with
    `Fraction.rank`, `Fraction.order`, `Fraction.minimum`, `Fraction.maximum`,
    `Ratio.Space.cost`, `Ratio.Space.min_exact` and `Ratio.Space.max_exact`.
- The coverage standard is no longer in the default build. `problema measure` and
  the library module `problema::standard`, with `run` and `Mode`, need the
  [switch `measure`](docs/reference.md#build-switches), as in
  `cargo run --locked --features measure -- measure --check`. The exporter has a
  switch too, `manifest`, which is on by default.
  `cargo build --locked --no-default-features` builds the core without either.

### 2026-12-28

- The Collatz research now has its own repository,
  [Problema-research](https://github.com/Porismo/Problema-research). It is a full
  copy of Problema before this change, so all of the following still runs there.
  - The commands `collatz`, `dependencies` and `history` are gone, with the
    library modules `problema::collatz`, `problema::dependencies` and
    `problema::history`.
  - `orbits` takes only counter systems (`states`, `start` and `edges`). It
    refuses requests for repeating patterns (`mul` and `add`) and for late first
    descents (`odd_steps`).
  - `relate` takes only designs on a `family`. It refuses pairs of histories
    (`collatz`).
  - `compress` takes only weighted machines (`states`). It refuses counts of
    Collatz continuations (`dependencies`).
  - 19 Lean modules are gone: `Block`, `Collatz`, `Completion`, `Delayed`,
    `Dependency`, `Exclusion`, `Filters`, `Fork`, `Generalize`, `History`,
    `Links`, `Packed`, `Pages`, `PowerWindow`, `Precision`, `Prefix`, `Profile`,
    `Transport` and `Window`. `Orbit` keeps the contract for counter systems. A
    Lean project that imports the rest can require Problema-research instead.
  - In a checkout you already have, run `lake clean && lake build`. After
    `lake build` alone, the old build still lets you import the removed modules.

### 2026-12-25

- Lean now reads the wording itself. Every certificate that checks fidelity
  proves [`Stated`](docs/specification.md#reading-of-the-texts): Lean's
  readers find the same question in the JSON problem and in its English
  statement, and a Lean dictionary of all published question classes says that
  it means the reference specification. A forged number, operator, opening
  line or JSON object fails in Lean. This includes the families that edition
  23 adds or widens. Every opening line is ASCII, so the kernel compares
  letters with a fast writer; only a text with letters beyond ASCII, such as a
  name in another script, makes it run both readers, which is slower. Rust only
  prints the two texts. The symbolic family proof and the answer text are not
  read yet; `family --symbolic` says `UNPROVED wording`. Inputs with `-0` are
  refused, since Lean writes zero as `0`.

- Coverage weighs each check by its cost. A check over a ring with an adjoined
  root of degree $d$ counts as $d(d-1)$ ordinary checks, and one Lean run holds
  checks worth at most 96. The 24 cyclotomic checks now run as three runs of 8,
  each well inside the time limit of one process.

- Finite questions with ten, eleven or twelve variables now certify the
  assignments they name. The guide promised twelve, but Lean's limit on
  nested instances stopped every such proof above nine.

- Tried Problema on [questions that nobody here wrote](standard/outside/README.md),
  1,420 of them from DeepMind's Mathematics Dataset. It can state 1,208 and
  certifies an answer to 1,172, joining several certificates for 314 of them in
  a last step that is not proved. No answer differs from the published one, and
  one question is proved to have no single answer. The largest gaps are primes,
  questions inside questions, and roots and factors of polynomials.

- Edition 23 widens five families and adds 429 checks while preserving all
  4,167 earlier results. [Linear systems](docs/guide.md#linear-systems-over-finite-and-number-fields)
  now work over every finite field and number field, and
  [polynomial identities](docs/guide.md#polynomial-identities-over-rings) over
  the integers, the integers modulo $n$, those fields and towers of monic
  extensions, including identities as functions on finite rings. Lean proves
  matrix determinants and inverses of every order,
  [proportions in several unknowns](docs/guide.md#several-unknowns) and
  [least squares with several predictors](docs/guide.md#several-predictors).
  The register now lists four gaps it had missed: matrices over other
  fields, proportions with unknowns on both sides, fits without an intercept
  or by other criteria, and primality tests and prime factorizations. 14 of
  the 66 families remain proved for their whole target.

- Added [systems of differential equations](docs/guide.md#systems-of-differential-equations):
  polynomial right sides of any order, with any number of unknowns and space
  variables, nonlinear ones included. Lean proves that the solution exists as a
  power series, is unique and has the reported derivatives. Edition 22 adds 98
  checks, including the Lorenz, heat, wave and Korteweg–de Vries equations, and
  preserves all 4,069 earlier results.

- The coverage register now separates [how much of a target is proved](docs/coverage.md#targets-and-proofs)
  from how strong the evidence is. Of the 66 families, 14 are proved for the
  whole target and 52 for a part of it. Each part lists its missing pieces and,
  where one exists, the limit that no procedure can pass. The earlier headline
  counted all 66 as complete.

- CI now checks [compatibility with Nietslov](docs/guide.md#manifest). A pinned
  build reads all 4,069 published questions and solves 2,836. Each solution is
  verified, decoded and compared with the certified answer. The earlier check
  only compiled the questions, and was skipped unless a variable named a
  local build.

- Decoded listings now use the certified form. Neighbouring intervals are
  merged, and equations list their points.

- CI checks each pull request once, on its merge result. Coverage batches
  share proof replays, and each version of the Kani rules is verified once.

### 2026-12-24

- The project now lives at [github.com/Porismo/Problema](https://github.com/Porismo/Problema). GitHub redirects the old address.
- The README, the documentation and this changelog follow the structure shared by every Porismo project.

### 2026-12-22

- Added [history generalization](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#generalize-a-verified-history).
  Widen matched families, certify minimum observation precision, transport
  witnesses and design arbitrarily long finite chains of reductions.

- Added [proof progress](docs/guide.md#how-much-closer-is-a-solution) with
  certified remaining cost, sharp comparisons across undisclosed
  continuations and a worst-case ranking of proposed discoveries.

- Added [two-sided history design](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#design-two-histories-together).
  Generate inverse families with exact step budgets, certified exclusions,
  composable residuals and recursive reductions. Power families include
  direct parameter formulas and bounded counts.

- Added [history design](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#design-a-history) with exact inverse
  parameter classes, nested repetition, and infinite families of positive
  starts that join a prescribed Collatz trajectory.

- Added [matched problem designs](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#design-matched-problems)
  with controlled parameter changes, exact outcome comparisons, boundary
  and transfer certificates, and
  [pairs of infinite Collatz families](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#design-a-common-history-with-two-first-descent-times).

### 2026-12-21

- Added [inductive orbit certificates](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#inductive-proofs-for-repeated-processes)
  for counter systems,
  [exact repetition limits](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#which-patterns-can-repeat-forever),
  infinite paths and
  [families of arbitrarily late first descents](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#construct-a-family-with-a-late-first-descent).

- Added [certified compression](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#compressing-a-search) for
  weighted paths and
  [Collatz continuations](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#counting-collatz-continuations).
  It preserves multiplicities, verifies price extrema and recovers original
  paths by rank.

- Added [ranked dependencies](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#discovering-dependencies) with
  automatic affine lemma discovery, certified follow-up problems,
  composition and optional exhaustive exclusion of alternatives.

- Added [Collatz descent](https://github.com/Porismo/Problema-research/blob/main/docs/guide.md#collatz-descent) with exact first
  descents on residue classes, follow-up problems and a uniform bound
  on the fraction of starts still unresolved at a given horizon.

- Added [manifest series](docs/guide.md#stream-a-series-of-problems) for a
  requested number of parameter values and a reproducible comparison of
  native Nietslov replay with independently certified Problema answers.

- Extended [manifest export](docs/guide.md#manifest) to every family in edition 21.
  Registering a finite rational family now requires its translation at build
  time. The compiler check follows the full benchmark register.

- Added seven [composable families](standard/README.md#typed-proofs) for
  ordinary and partial differential equations, continuity, compactness,
  measure, induction and conjecture discovery. Edition 21 adds 421 checks and preserves all 3,648 earlier results.

- Added ten [composable families](standard/README.md#typed-proofs) for
  triangle measurements, trigonometric identities and equations,
  limits, differentiation, integration, convergence, groups, rings
  and fields. Edition 20 adds 607 checks and preserves all 3,041 earlier results.

- Added ten [composable families](standard/README.md#typed-proofs) for
  integer regions, projections, divisibility, nonlinear systems, rational
  equations, triangular systems, plane geometry, radicals, inequalities
  and piecewise equations. Edition 19 adds 623 checks and preserves all 2,418 earlier results.

- Added ten [composable families](standard/README.md#typed-proofs) for
  linear systems, subspaces, spectra, polynomial factors and roots,
  symmetry, connectedness, homeomorphisms, first-order logic and
  solid geometry. Edition 18 adds 585 checks and preserves all
  1,833 earlier results.

### 2026-12-20

- Added [manifest export](docs/guide.md#manifest) for concrete questions, family
  grids and problems constructed from counting formulas. The exporter uses
  native Nietslov v1 goals and decodes verified answers with `--answer`.

- Added [estimators and sampling distributions](docs/guide.md#estimators-and-sampling-distributions)
  for all eight questions. Edition 16 retains all 1,144 earlier results and
  adds 69 checks, including a sample mean over 32 independent binary draws.

- Added ten [composable families](standard/README.md#typed-proofs) across
  statistical inference, sums, coordinate geometry, matrices, polynomial
  identities, recurrences, inclusion-exclusion, generating functions,
  distributions and finite topology. Edition 17 adds 620 checks and
  preserves all 1,213 earlier results.

- Added [weighted linear regression](docs/guide.md#weighted-linear-regression)
  for all eight questions. Only results shared by every minimizing line
  are eligible. Edition 15 adds 90 checks and retains all 1,054 prior results.

- Added [population moments](docs/guide.md#population-moments) on finite weighted
  spaces across all eight questions. Edition 14 adds 85 checks and retains
  all 969 previous results. Coverage replay now uses two parallel workers.

- Added [finite probability events](docs/guide.md#finite-probability-events),
  including conditioning and independence across all eight questions.
  Edition 13 adds 78 checks and retains all 891 previous results.

- Added [ratios, proportions and rates](docs/guide.md#ratios-proportions-and-rates)
  over one rational unknown, including identities with excluded points.
  Edition 12 adds 91 checks and retains all 800 previous results.

- Added [exact rational arithmetic](docs/guide.md#exact-rational-values) across all
  eight questions. Edition 11 adds 77 checks and retains all 723 earlier results.

- Added [integer unions and exclusions](docs/guide.md#integer-unions-and-exclusions)
  for all eight questions. Edition 10 adds 78 checks and retains all 645 prior results.

- Added [exact signed integer powers](docs/guide.md#exact-integer-powers), including
  reciprocal equations. Edition 9 adds 101 checks.

- Added [general integer quadratics](docs/guide.md#integer-quadratics) across all eight
  questions, including linear and constant cases. Edition 8 adds 87 checks.

- Extended [automatic reformulation](examples/reformulation/README.md) to all eight
  question types. Added arithmetic proofs and blocked listings for the five
  remaining edition-seven probes. All 457 checks now form a regression baseline.

### 2026-12-19

- Added [certified counting reformulations](examples/reformulation/README.md),
  inverse generation and comparison against decision diagrams.
- Added integer flows, cuts and bipartite matchings. [#16](https://github.com/Porismo/Problema/pull/16)
- Added reachability, connectivity, acyclicity, trees and simple paths to the
  graph language. [#14](https://github.com/Porismo/Problema/pull/14)
- Added permutations, repeated symbols, graph colorings and total functions.
  [#13](https://github.com/Porismo/Problema/pull/13) · [#12](https://github.com/Porismo/Problema/pull/12)
- Added finite sets, relations and propositional logic with decision diagrams.
  [#11](https://github.com/Porismo/Problema/pull/11) · [#10](https://github.com/Porismo/Problema/pull/10)
- Moved the engine and command line to Rust. [#9](https://github.com/Porismo/Problema/pull/9)
- Introduced the [coverage register](docs/coverage.md) and proofs of completeness
  and composition. [#8](https://github.com/Porismo/Problema/pull/8) · [#7](https://github.com/Porismo/Problema/pull/7)
- Added reversible integer reductions and proofs over parameterized families.
  [#6](https://github.com/Porismo/Problema/pull/6) · [#5](https://github.com/Porismo/Problema/pull/5)
- Added statement fidelity, finite domains and theorem-level axiom reports.
  [#4](https://github.com/Porismo/Problema/pull/4) · [#3](https://github.com/Porismo/Problema/pull/3) · [#2](https://github.com/Porismo/Problema/pull/2)
- Introduced mathematical problem generation and independent certificate checking.
  [#1](https://github.com/Porismo/Problema/pull/1)
