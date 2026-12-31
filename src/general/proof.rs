//! The Lean text of a certificate. One theorem runs the whole check, and the
//! usual theorems follow from it.
use super::*;
use verify::{Judgment, Proofs};

pub(super) fn atom(v: &Atom) -> String {
    let tuple = |parts: &[Atom]| {
        let parts: Vec<_> = parts.iter().map(atom).collect();
        format!("[{}]", parts.join(", "))
    };
    match v {
        Atom::Number(Fraction(n, d)) if d.is_one() => format!(".int ({n})"),
        Atom::Number(Fraction(n, d)) => format!(".ratio (mkRat ({n}) {d})"),
        Atom::Truth(b) => format!(".bit {b}"),
        Atom::Label(s) => format!(".word w!{}", reference::literal(s)),
        Atom::Tuple(parts) => format!(".tuple {}", tuple(parts)),
        Atom::Set(members) => {
            let members: Vec<_> = members.iter().map(|m| tuple(m)).collect();
            format!(".set [{}]", members.join(", "))
        }
    }
}

/// A solution with its names in dictionary order. It can name them in any order.
fn tidy(q: &Question, x: &V) -> Result<V> {
    let names: Vec<_> = q.names.keys().map(String::as_str).collect();
    fields(x, &names)?;
    let row = names.iter().map(|n| (n.to_string(), x[n].clone()));
    Ok(V::Object(row.collect()))
}

/// A row with every name, in dictionary order.
pub(crate) fn row(q: &Question, row: &V) -> Result<String> {
    fields(row, &q.names.keys().map(String::as_str).collect::<Vec<_>>())?;
    let xs = q
        .names
        .keys()
        .map(|n| Ok((n.clone(), Atom::read(&row[n])?)));
    Ok(format!("({} : General.Env)", cells(&collect(xs)?)))
}

pub(super) fn cells(row: &[(String, Atom)]) -> String {
    let cell = |(n, v): &(String, Atom)| format!("(w!{}, {})", reference::literal(n), atom(v));
    format!("[{}]", row.iter().map(cell).collect::<Vec<_>>().join(", "))
}

pub(crate) fn stated(p: &V, text: &str) -> String {
    format!(
        "General.Posed {} {} reference",
        reference::literal(&p.to_string()),
        reference::literal(text)
    )
}

/// Write the question into the model. The library lists only the families that
/// it uses, the answers that it needs and the names that are turned. The samples
/// show that families and answers can be read.
pub(crate) fn define(p: &V, b: &mut V, m: &mut Model, only: Judgment) -> Result<Vec<String>> {
    let q = m.general.as_ref().context("expected a general question")?;
    let answers = q.open.iter().any(|(e, _)| given::asked(e).is_some());
    ensure!(
        answers || !has(b, "given"),
        "this question needs no answers"
    );
    let given = b.get("given").cloned();
    let submit = |q: &Question| match &given {
        Some(given) => q.given.submit(given),
        None => Ok(()),
    };
    submit(q)?;
    let samples = search::samples(p, q)?;
    // The facts for a missing coverage are among those that Lean needs.
    if matches!(only, Judgment::All | Judgment::Coverage) && !has(b, "coverage") {
        b["coverage"] = generate::support(p, m)?;
    }
    let q = if only == Judgment::Fidelity {
        q
    } else {
        q.chosen(p)
    };
    submit(q)?;
    if answers && only != Judgment::Fidelity {
        search::explore(p, q, b)?;
    }
    let (code, facts, extra_targets, given) = q.given.code()?;
    if answers && only != Judgment::Fidelity {
        b["given"] = given;
    }
    // Lean reads the text of the answer. Its names have to be in dictionary
    // order, and a list in the order of the search.
    match p["ask"].as_str() {
        _ if !has(b, "answer") => (),
        Some("one" | "unique" | "min" | "max") => b["answer"] = tidy(q, &b["answer"])?,
        Some("all") => {
            let xs = collect(array(&b["answer"])?.iter().map(|x| tidy(q, x)))?;
            b["answer"] = V::Array(search::arrange(q, xs)?);
        }
        _ => (),
    }
    let families: Vec<_> = q
        .families
        .iter()
        .map(|w| format!("General.Solver.{w}"))
        .collect();
    let turned = q.turned.iter().map(|(name, domain)| {
        let text = format!("{{{}:{domain}}}", j!(name));
        format!("fields% {}", reference::literal(&text))
    });
    let turned: Vec<_> = turned.collect();
    m.defs = format!(
        "{code}set_option maxRecDepth 32768\nset_option maxHeartbeats 1500000\ndef question : Statement := question% {}\nnoncomputable def library : General.Tools := ⟨[{}], [{}], [{}]⟩\ndef samples : List General.Env := [{}]\ntheorem known : General.known library samples question = true := by decide +kernel\nnoncomputable def reference := General.sense known\nnoncomputable def compiled := reference\n",
        reference::literal(&p.to_string()),
        families.join(", "),
        facts.join(", "),
        turned.join(", "),
        samples.join(", ")
    );
    Ok(extra_targets)
}

/// The witness of the coverage and the proof that it is right.
pub(crate) fn coverage(only: Judgment) -> &'static str {
    if only == Judgment::Coverage {
        "General.covered none (hints := []) (by decide +kernel)"
    } else {
        "General.covered _ (General.part checked _)"
    }
}

/// Check the names of the proof rules, then ask Lean to settle the question.
/// Lean tests every row that the rules mention.
pub(crate) fn proofs(p: &V, b: &V, m: &mut Model, only: Judgment) -> Result<Proofs> {
    use Judgment::*;
    let q = m.general.as_ref().context("expected a general question")?;
    let ask = string(&p["ask"])?;
    let row = |x: &V| row(q, x);
    let (mut hints, mut answer) = (vec![], None);
    let mut empty = false;
    let negative = has(b, "refutation");
    let counter = b.get("counterexample");
    if negative {
        match (ask, op(&b["refutation"])?) {
            ("one" | "unique" | "min" | "max", ("empty", [])) => empty = true,
            ("unique", ("two", [x, y])) => hints = vec![row(x)?, row(y)?],
            ("prove", ("counterexample", [x])) => hints = vec![row(x)?],
            _ => bail!("invalid refutation"),
        }
    } else {
        if only != Validity {
            match (ask, op(&b["coherence"])?) {
                ("count" | "all" | "classify", ("total", []))
                | ("unique", ("unique", []))
                | ("prove", ("universal", [])) => (),
                ("one", ("exists", [x])) => hints = vec![row(x)?],
                ("min" | "max", ("optimum", [x])) => answer = Some(row(x)?),
                _ => bail!("invalid coherence rule"),
            }
        }
        if only != Coherence {
            ensure!(
                counter.is_none() || ask == "all",
                "only set comparisons take a counterexample"
            );
            let found = solution(p, q, b)?;
            ensure!(
                answer.is_none_or(|x| x == found),
                "the optimum has to be the answer"
            );
            answer = Some(found);
            if let Some(x) = counter {
                hints = vec![row(x)?];
            }
            if let Ok(("two", [x, y])) = op(&b["validity"]) {
                hints = vec![row(x)?, row(y)?];
            }
        }
    }
    let mut proofs = Proofs::default();
    let given = if let Some(a) = answer {
        m.defs += &format!("def answer : General.Answer question.request := {a}\n");
        proofs.answer = "answer.means".into();
        if only != Coherence {
            let text = reference::literal(&b["answer"].to_string());
            proofs.answered = Some(format!("General.Answered {text} answer"));
        }
        "(some answer)"
    } else {
        "none"
    };
    let hints = hints.join(", ");
    let check = |w: &str| format!("General.check library samples question {w} {given} [{hints}]");
    let (statement, proof) = match only {
        // That there is no solution is a claim about the coverage, too.
        _ if only == All || empty => {
            let w = match b["coverage"].get("witness") {
                Some(x) if only == All => {
                    ensure!(!empty, "there is a solution, so \"empty\" is no reason");
                    format!("(some {})", row(x)?)
                }
                _ => "none".into(),
            };
            let (coherent, valid) = match (negative, counter) {
                (true, _) => ("false", "none"),
                (_, Some(_)) => ("true", "some false"),
                _ => ("true", "some true"),
            };
            (
                format!("{} = some ⟨some true, some {coherent}, {valid}⟩", check(&w)),
                "(General.part checked _)",
            )
        }
        Coherence | Validity => {
            let (part, value) = match (only, counter) {
                (Coherence, _) => ("coherent", !negative),
                _ => ("valid", counter.is_none()),
            };
            (
                format!(
                    "({}).bind General.Verdict.{part} = some {value}",
                    check("none")
                ),
                "checked",
            )
        }
        All | Fidelity | Coverage => unreachable!(),
    };
    m.defs += &format!("theorem checked : {statement} := by decide +kernel\n");
    let rule = if negative { "refuted" } else { "coherent" };
    proofs.coherence = format!("General.{rule} _ {proof}");
    let rule = if counter.is_some() {
        "incorrect"
    } else {
        "correct"
    };
    proofs.validity = format!("General.{rule} {proof}");
    Ok(proofs)
}

fn solution(p: &V, q: &Question, b: &V) -> Result<String> {
    let wrong = has(b, "counterexample");
    let a = &b["answer"];
    Ok(match (string(&p["ask"])?, op(&b["validity"])) {
        ("one" | "unique", Ok(("member", []))) | ("min" | "max", Ok(("optimal", []))) => row(q, a)?,
        ("count", Ok(("count", []))) => {
            let n = a.as_u64().context("expected a finite count")?;
            format!("(some {n} : Option Nat)")
        }
        ("prove", Ok(("universal", []))) if a == true => "()".into(),
        ("classify", Ok(("empty", []))) if a == "empty" => "Ask.Shape.empty".into(),
        ("classify", Ok(("unique", []))) if a == "singleton" => "Ask.Shape.singleton".into(),
        ("classify", Ok(("two", [_, _]))) if a == "boundedMany" => "Ask.Shape.boundedMany".into(),
        // `define` has put the list into the order of the search.
        ("all", rule) => {
            ensure!(
                wrong
                    || matches!(rule, Ok(("extensional", [])))
                    || b["validity"] == j!(["blocks", limits::LIST]),
                "expected an extensional proof"
            );
            let xs = array(a)?;
            ensure!(xs.len() <= limits::STATES, "too many answers");
            let xs = collect(xs.iter().map(|x| row(q, x)))?;
            format!("([{}] : List General.Env)", xs.join(", "))
        }
        _ => bail!("invalid validity rule"),
    })
}
