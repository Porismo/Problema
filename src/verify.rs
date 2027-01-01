//! Construct all Lean goals from a validated public input and a closed proof grammar.
use super::*;
use model::{Kind, Model};
mod named;
mod scalar;
pub(crate) use scalar::power_replay;

/// Only `All` checks the complete release contract. `Coverage` includes fidelity.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Judgment {
    #[default]
    All,
    Fidelity,
    Coverage,
    Coherence,
    Validity,
}
use Judgment::*;
impl std::str::FromStr for Judgment {
    type Err = anyhow::Error;
    fn from_str(s: &str) -> Result<Self> {
        Ok(match s {
            "all" | "both" => All,
            "fidelity" => Fidelity,
            "coverage" => Coverage,
            "coherence" => Coherence,
            "validity" => Validity,
            _ => bail!("unknown verification mode"),
        })
    }
}
/// Verification options. An emission path must be new. Strict coverage requires
/// a witness and is available with `All` or `Coverage`. By default, `provenance.lean`
/// is advisory so archived certificates remain verifiable across Lean upgrades while
/// `provenance.axioms` is always checked strictly; set `strict_provenance` to require
/// an exact Lean version/githash match.
#[derive(Default, Clone, Copy)]
pub struct Check<'a> {
    pub only: Judgment,
    pub require_coverage: bool,
    pub strict_provenance: bool,
    pub emit: Option<&'a Path>,
}
/// A completed verification. A success may certify a refutation. Only the
/// judgments listed in `certificate["provenance"]["axioms"]` were checked.
#[derive(Debug)]
pub struct Outcome {
    pub certificate: V,
    pub status: String,
}
impl Outcome {
    pub fn refuted(&self) -> bool {
        self.status.contains("REFUTED")
    }
}

#[derive(Default)]
pub struct Proofs {
    pub coherence: String,
    pub answer: String,
    pub validity: String,
    /// That the JSON text of the answer says this answer, if Lean reads it.
    pub answered: Option<String>,
}
pub fn common_answer(q: &str, a: &V) -> Result<String> {
    Ok(match q {
        "classify"
            if matches!(
                a.as_str(),
                Some("empty" | "singleton" | "boundedMany" | "unbounded")
            ) =>
        {
            format!("Ask.Shape.{}", string(a)?)
        }
        "count" if a == "infinite" => "(none : Option Nat)".into(),
        "count" => {
            let n = int(a)?;
            ensure!(!n.is_negative() && n.bits() <= 512, "invalid count");
            format!("(some {n} : Option Nat)")
        }
        "prove" | "prove-le" if a == true => "()".into(),
        _ => bail!("wrong answer type"),
    })
}
fn coverage(p: &V, m: &Model, obs: &V, only: Judgment) -> Result<(String, String)> {
    let witness = match string(&obs["status"])? {
        "inhabited" => {
            fields(obs, &["status", "witness"])?;
            Some(m.witness(&obs["witness"])?)
        }
        "empty" => {
            fields(obs, &["status"])?;
            None
        }
        _ => bail!("invalid coverage"),
    };
    let goal = match &witness {
        Some(w) => format!("Coverage reference.feasible (some {w})"),
        None => "Coverage reference.feasible none".into(),
    };
    let e = &p["where"];
    let proof = match (&witness, m.kind) {
        (_, Kind::General) => general::coverage(only).into(),
        (Some(w), Kind::Scalar) if e[0] == "power" => scalar::power_member(e, w)?,
        (Some(w), Kind::Ratio) => ratios::member(e, w),
        (Some(w), Kind::Rational) => {
            format!("by rw [faithful.agree]; exact solutions.member {w} (by decide +kernel)")
        }
        (Some(_), Kind::Logic) => "rfl".into(),
        (Some(_), _) => "by dsimp only [Coverage, Meaning.feasible, reference] <;> decide".into(),
        (None, Kind::Logic) => "by rw [faithful.agree]; exact Logic.empty tally".into(),
        (None, Kind::System) => "(changeOfVars.one region.choose).no rfl".into(),
        (None, Kind::Finite) => "solutions.empty rfl".into(),
        (None, Kind::Ratio) => "by change ¬ ∃ x, expr.holds x; rw [expr.exact]; exact region.choose.no (by decide +kernel)".into(),
        (None, Kind::Rational) => {
            "by rw [faithful.agree]; exact solutions.empty (by decide +kernel)".into()
        }
        (None, Kind::Scalar) => scalar::empty(e)?,
    };
    Ok((goal, proof))
}
pub fn fidelity_proof(m: &Model, p: &V) -> &'static str {
    if let Some(f) = fragments::form(&p["where"])
        && m.kind == Kind::Rational
    {
        f.fidelity
    } else if m.sets.is_some() {
        "⟨rfl, by set_rfl, by set_rfl, rfl⟩"
    } else {
        "⟨rfl, rfl, rfl, rfl⟩"
    }
}
/// Join a theorem with what Lean has read from the texts.
fn joint(read: &[(&str, String)], goal: &str, proof: &str) -> (String, String) {
    let goals = read.iter().map(|(_, g)| g.as_str()).chain([goal]);
    let proofs = read.iter().map(|(name, _)| *name).chain([proof]);
    (
        goals.collect::<Vec<_>>().join(" ∧ "),
        format!("⟨{}⟩", proofs.collect::<Vec<_>>().join(", ")),
    )
}
pub struct Case {
    pub code: String,
    pub targets: Vec<String>,
    pub extra_targets: Vec<String>,
    pub imports: Vec<&'static str>,
    pub status: String,
    pub bundle: V,
}

fn case_imports(p: &V, m: &Model, has_given: bool) -> Vec<&'static str> {
    if !registry::lean_extensions().is_empty() {
        return vec!["Problema.Runtime"];
    }
    match m.kind {
        Kind::Scalar => vec![
            "Problema.StatedCore",
            "Problema.Quadratic",
            "Problema.Power",
            "Problema.Unions",
            "Problema.Arithmetic",
        ],
        Kind::Finite => vec![
            "Problema.StatedCore",
            "Problema.Family",
            "Problema.Arithmetic",
        ],
        Kind::System => vec![
            "Problema.StatedCore",
            "Problema.Reduction",
            "Problema.Arithmetic",
        ],
        Kind::Logic if m.sets.is_none() => vec![
            "Problema.StatedCore",
            "Problema.MeaningSets",
            "Problema.Family",
            "Problema.Arithmetic",
            "Problema.Encoding",
        ],
        Kind::Logic => vec![
            "Problema.StatedCore",
            "Problema.MeaningSets",
            "Problema.SetProof",
            "Problema.Arithmetic",
            "Problema.Family",
            "Problema.Encoding",
            "Problema.Reduction",
            "Problema.Reformulation",
            "Problema.Residual",
            "Problema.Prices",
            "Problema.MatchingCount",
            "Problema.DagCount",
            "Problema.WordCount",
        ],
        Kind::Ratio => vec![
            "Problema.StatedCore",
            "Problema.MeaningRatio",
            "Problema.Family",
            "Problema.Arithmetic",
        ],
        Kind::Rational => {
            if p["where"][0] == "values" {
                vec![
                    "Problema.StatedCore",
                    "Problema.Family",
                    "Problema.Rationals",
                    "Problema.Arithmetic",
                ]
            } else {
                vec!["Problema.Stated", "Problema.Family", "Problema.Arithmetic"]
            }
        }
        Kind::General if has_given => vec!["Problema.Runtime"],
        Kind::General => vec!["Problema.Posed", "Problema.Answers", "Problema.StatedCore"],
    }
}

pub fn prepare(p: &V, b: V, only: Judgment, i: usize) -> Result<Case> {
    external(p)?;
    prepare_model(p, Model::new(p, false)?, b, only, i)
}

// The model is compiled from p before search and only borrowed by the proposer.
pub fn prepare_model(p: &V, mut m: Model, mut b: V, only: Judgment, i: usize) -> Result<Case> {
    external(&b)?;
    if let Some(f) = fragments::form(&p["where"]) {
        m.defs.insert_str(0, f.options);
    }
    let negative = has(&b, "refutation");
    let counter = has(&b, "counterexample");
    let standalone = matches!(only, Fidelity | Coverage)
        && obj(&b)?.keys().all(|k| {
            matches!(
                k.as_str(),
                "problem" | "fidelity" | "provenance" | "coverage" | "given"
            )
        });
    let mut keys = vec!["problem"];
    if !standalone {
        if negative {
            ensure!(only != Validity, "no solution in a refutation");
            keys.push("refutation");
        } else {
            keys.extend([
                "coherence",
                "answer",
                if counter {
                    "counterexample"
                } else {
                    "validity"
                },
            ]);
        }
        if m.kind == Kind::Scalar {
            keys.push("normal");
        }
    }
    for k in ["fidelity", "provenance", "coverage", "given"] {
        if has(&b, k) && (k != "given" || m.kind == Kind::General) {
            keys.push(k);
        }
    }
    fields(&b, &keys)?;
    ensure!(
        &b["problem"] == p,
        "certificate bound to a different problem"
    );
    if has(&b, "fidelity") {
        string(&b["fidelity"])?;
    }
    let extra_targets = if m.kind == Kind::General {
        let prefix = format!("Case{i}");
        general::define(p, &mut b, &mut m, only)?
            .into_iter()
            .map(|t| format!("{prefix}.{t}"))
            .collect()
    } else {
        vec![]
    };
    if matches!(only, All | Coverage) && !has(&b, "coverage") {
        b["coverage"] = generate::support(p, &m)?;
    }
    let arithmetic = if only == Fidelity {
        None
    } else {
        arithmetic::plan(p, &m)?
    };
    let checked = arithmetic.is_some() && (only != Coverage || b["coverage"]["status"] == "empty");
    let proofs = if let Some(plan) = arithmetic {
        let a = common_answer("count", &plan.answer)?;
        if checked {
            m.defs += &format!(
                "theorem counted : (Ask.count feasible).valid {a} := {}\n",
                plan.proof
            );
        }
        let mut ps = Proofs::default();
        if only != Coverage {
            ensure!(!negative && !counter, "invalid count certificate");
            if only != Validity {
                ensure!(
                    b["coherence"] == j!(["total"]),
                    "invalid arithmetic coherence"
                );
                ps.coherence = "True.intro".into();
            }
            if only != Coherence {
                ensure!(b["validity"] == plan.rule, "invalid arithmetic reduction");
                ps.answer = common_answer("count", &b["answer"])?;
                ps.validity = "counted".into();
            }
        }
        ps
    } else {
        match (only, m.kind) {
            (Fidelity, _) => Proofs::default(),
            (_, Kind::Logic) => logic::proofs(p, &b, &mut m, only)?,
            (Coverage, kind) => {
                if kind == Kind::System && b["coverage"]["status"] == "empty" {
                    systems::reduce(p, &mut m)?;
                }
                Proofs::default()
            }
            (_, Kind::General) => general::proofs(p, &b, &mut m, only)?,
            (_, Kind::Scalar) => scalar::proofs(p, &b, only)?,
            (_, Kind::Ratio) => ratios::proofs(p, &b, only)?,
            (_, Kind::Finite | Kind::Rational) => named::finite(p, &b, &m, only)?,
            (_, Kind::System) => named::system(p, &b, &mut m, only)?,
        }
    };
    let stmt = &m.stmt;
    let prefix = format!("Case{i}");
    let mut targets = vec![];
    if checked
        || (!matches!(only, Fidelity | Coverage)
            && m.kind == Kind::Logic
            && b.get("refutation").unwrap_or(&b["validity"])[0] == "reformulate")
    {
        targets.push(format!("{prefix}.counted"));
    }
    let mut proofs_code = vec![];
    // What Lean has read from the texts.
    let mut read: Vec<(&str, String)> = vec![];
    let mut unread = false;
    let mut add = |name: &str, goal: String, proof: &str| {
        targets.push(format!("{prefix}.{name}"));
        proofs_code.push(format!("theorem {name} : {goal} := {proof}\n"));
    };
    if matches!(only, Fidelity | Coverage | All) {
        if !has(&b, "fidelity") {
            b["fidelity"] = j!(language::statement(p, &m)?);
        }
        // Decode independently. Equality with the validated public input
        // makes a second compilation of this same question redundant.
        let text = string(&b["fidelity"])?;
        if m.kind == Kind::General {
            general::check(p, text)?;
        } else {
            let reading = language::decode_checked(text, false, Some(p))?;
            m.defs += &reference::meaning(&reading)?;
        }
        add(
            "faithful",
            format!("Faithful reference compiled {stmt}"),
            fidelity_proof(&m, p),
        );
        // Lean reads the very texts shown to the reader: the problem as
        // compact JSON and the statement in the certificate.
        if m.kind == Kind::General {
            let goal = general::stated(p, string(&b["fidelity"])?);
            add("stated", goal.clone(), "by posed known");
            read.push(("stated", goal));
        } else if let Some(topic) = reference::topic(p) {
            let goal = format!(
                "Stated Topic.{topic} {} {} reference",
                reference::literal(&p.to_string()),
                reference::literal(string(&b["fidelity"])?)
            );
            add("stated", goal.clone(), "by stated");
            read.push(("stated", goal));
        } else {
            unread = true;
        }
    }
    let mut support = String::new();
    let mut label = String::new();
    if matches!(only, Coverage | All) {
        let (goal, mut cert) = coverage(p, &m, &b["coverage"], only)?;
        if checked && b["coverage"]["status"] == "empty" {
            cert = "by rw [faithful.agree]; exact Arithmetic.zero counted".into();
        }
        support = goal;
        add("coverage", support.clone(), &cert);
        label = string(&b["coverage"]["status"])?.to_owned();
        if label == "empty" && matches!(p["ask"].as_str(), Some("prove" | "prove-le")) {
            label += " (vacuous)";
        }
    }
    let mut status = if only == Coverage {
        format!("VERIFIED fidelity / VERIFIED coverage {label}")
    } else if only == Fidelity {
        "VERIFIED fidelity".into()
    } else if negative {
        add("refuted", format!("¬ {stmt}.coherent"), &proofs.coherence);
        if !read.is_empty() {
            let goal = format!("Faithful reference compiled {stmt} ∧ ¬ {stmt}.coherent");
            let (goal, proof) = joint(&read, &goal, "faithful, refuted");
            add("refused", goal, &proof);
        }
        "REFUTED coherence".into()
    } else {
        let a = &proofs.answer;
        if only != Validity {
            add("coherent", format!("{stmt}.coherent"), &proofs.coherence);
        }
        if only != Coherence {
            if let Some(goal) = &proofs.answered {
                add("answered", goal.clone(), "by answered");
                read.push(("answered", goal.clone()));
            }
            if counter {
                add("incorrect", format!("¬ {stmt}.valid {a}"), &proofs.validity);
                if !read.is_empty() {
                    let goal = format!("Faithful reference compiled {stmt} ∧ ¬ {stmt}.valid {a}");
                    let (goal, proof) = joint(&read, &goal, "faithful, incorrect");
                    add("rebutted", goal, &proof);
                }
            } else {
                add("correct", format!("{stmt}.valid {a}"), &proofs.validity);
            }
        }
        if only == All && !counter {
            let goal = format!("Released reference compiled {stmt} {a} ∧ {support}");
            let proof = "⟨faithful, coherent, correct⟩, coverage";
            let (goal, proof) = joint(&read, &goal, proof);
            add("released", goal, &proof);
        }
        match (only, counter) {
            (Coherence, _) => "VERIFIED coherence",
            (Validity, true) => "REFUTED validity",
            (Validity, false) => "VERIFIED validity",
            (_, true) => "VERIFIED coherence / REFUTED validity",
            _ => "VERIFIED coherence + validity",
        }
        .into()
    };
    if only == All {
        status = format!("VERIFIED fidelity / VERIFIED coverage {label} / {status}");
    }
    if unread {
        status += " / UNPROVED wording: Lean has no reading for this family";
    }
    let imports = case_imports(p, &m, !extra_targets.is_empty() || has(&b, "given"));
    let code = format!(
        "namespace {prefix}\n{}{}\nend {prefix}\n",
        m.defs,
        proofs_code.join("\n")
    );
    Ok(Case {
        code,
        targets,
        extra_targets,
        imports,
        status,
        bundle: b,
    })
}

pub fn batch(pairs: Vec<(V, V)>, options: Check<'_>) -> Result<Vec<Outcome>> {
    let mut cases = collect(
        pairs
            .into_iter()
            .enumerate()
            .map(|(i, (p, b))| prepare(&p, b, options.only, i)),
    )?;
    release(&mut cases, options)
}

/// Zero-allocation byte-limit check for JSON values (`Law 11`).
pub fn fits_limit(v: &V, limit: usize) -> Result<bool> {
    struct CountingWriter {
        count: usize,
        limit: usize,
    }
    impl std::io::Write for CountingWriter {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            self.count = self.count.saturating_add(buf.len());
            if self.count > self.limit {
                Err(std::io::Error::new(
                    std::io::ErrorKind::WriteZero,
                    "size limit exceeded",
                ))
            } else {
                Ok(buf.len())
            }
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut w = CountingWriter { count: 0, limit };
    match serde_json::to_writer(&mut w, v) {
        Ok(()) => Ok(true),
        Err(e) if e.is_io() && w.count > limit => Ok(false),
        Err(e) => Err(e.into()),
    }
}

pub fn fits(b: &V) -> Result<()> {
    ensure!(fits_limit(b, limits::BYTES)?, "certificate too large");
    Ok(())
}

pub fn release(cases: &mut [Case], options: Check<'_>) -> Result<Vec<Outcome>> {
    ensure!(
        !options.require_coverage || matches!(options.only, All | Coverage),
        "coverage check required"
    );
    let mut imports: Vec<&str> = Vec::new();
    for case in cases.iter() {
        for &imp in &case.imports {
            if !imports.contains(&imp) {
                imports.push(imp);
            }
        }
    }
    let mut source = if imports.is_empty() {
        replay::HEADER.to_owned()
    } else {
        replay::header_for(&imports)
    };
    let mut names = vec![];
    for case in cases.iter() {
        fits(&case.bundle)?;
        if let Some(claimed) = case.bundle.get("provenance") {
            fields(claimed, &["lean", "axioms"])?;
            ensure!(claimed["axioms"].is_object(), "invalid provenance");
        }
        source += &case.code;
        names.extend_from_slice(&case.targets);
        names.extend_from_slice(&case.extra_targets);
    }
    let report = replay::check(&source, &names)?;
    for case in cases.iter_mut() {
        let b = &mut case.bundle;
        let mut deps = j!({});
        for name in &case.targets {
            deps[name.rsplit('.').next().unwrap()] = report["axioms"][name].clone();
        }
        let actual = j!({"lean":report["lean"],"axioms":deps});
        if let Some(claimed) = b.get("provenance") {
            let mut claimed_axioms = claimed["axioms"].clone();
            if options.only != All {
                claimed_axioms
                    .as_object_mut()
                    .context("invalid provenance")?
                    .retain(|k, _| has(&deps, k));
            }
            ensure!(
                claimed_axioms == actual["axioms"],
                "provenance does not match the checked proof"
            );
            if options.strict_provenance {
                ensure!(
                    claimed["lean"] == actual["lean"],
                    "provenance Lean version does not match the checked proof"
                );
            }
        }
        ensure!(
            !options.require_coverage || b["coverage"]["status"] == "inhabited",
            "coverage required but no feasible assignment exists"
        );
        b["provenance"] = actual;
        fits(b)?;
    }
    replay::emit(options.emit, source, &names)?;
    // Keep the prepared cases intact on failure for isolated replay.
    Ok(cases
        .iter_mut()
        .map(|case| Outcome {
            certificate: case.bundle.take(),
            status: std::mem::take(&mut case.status),
        })
        .collect())
}

/// Check an untrusted submission against an independently supplied problem.
/// Missing evidence, a failed proof or a tool failure returns an error.
pub fn verify(p: &V, bundle: &V, options: Check<'_>) -> Result<Outcome> {
    let case = prepare(p, bundle.clone(), options.only, 0)?;
    Ok(release(&mut [case], options)?.remove(0))
}
/// Search for an answer or refutation and check the full release contract.
/// Set `require_coverage` to reject even certified empty solution spaces.
pub fn generate(p: &V, require_coverage: bool) -> Result<Outcome> {
    external(p)?;
    let m = general::advised(p, Model::new(p, false))?;
    let proposal = generate::candidate(p, &m)?;
    let case = prepare_model(p, m, proposal, All, 0)?;
    Ok(release(
        &mut [case],
        Check {
            require_coverage,
            ..Check::default()
        },
    )?
    .remove(0))
}
