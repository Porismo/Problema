//! One row at which two questions differ, with a proof.
use super::*;
use search::{Sight, rows, sight};
use verify::Judgment;

fn seen(s: &Sight, key: &str) -> V {
    match key {
        "scope" => j!(s.scope),
        "rule" => j!(s.rule),
        "claim" => j!(s.claim),
        _ => match s.cost.as_deref() {
            Some([x]) => x.json(),
            xs => V::Array(xs.unwrap_or_default().iter().map(Atom::json).collect()),
        },
    }
}

/// The first field in which two views of a row differ. The costs and claims of
/// a row that is no solution do not matter.
fn field(a: &Sight, b: &Sight) -> Option<&'static str> {
    let solution = a.scope && a.rule && b.scope && b.rule;
    if a.scope != b.scope {
        Some("scope")
    } else if a.scope && a.rule != b.rule {
        Some("rule")
    } else if solution && a.cost != b.cost {
        Some("cost")
    } else if solution && a.claim != b.claim {
        Some("claim")
    } else {
        None
    }
}

fn costs(s: &Sight) -> String {
    let xs = s.cost.iter().flatten().map(|x| match x {
        Atom::Number(Fraction(n, d)) => format!("mkRat ({n}) {d}"),
        _ => "0".into(),
    });
    format!("[{}]", xs.collect::<Vec<_>>().join(", "))
}

/// The statements about one question, each with its proof.
fn goals(s: &Sight, key: &str, i: usize) -> Vec<(String, String)> {
    let name = format!("Case{i}.reference");
    let truth = |yes: bool, goal: &str, part: &str| {
        if yes {
            (
                format!("{name}.{goal} point"),
                format!("seen{i}.{part}.mpr rfl"),
            )
        } else {
            (
                format!("¬ {name}.{goal} point"),
                format!("(fun h => nomatch seen{i}.{part}.mp h)"),
            )
        }
    };
    let feasible = (
        format!("{name}.feasible point"),
        format!("seen{i}.feasible rfl rfl"),
    );
    match key {
        "scope" => vec![truth(s.scope, "inScope", "1")],
        "rule" => vec![truth(s.scope, "inScope", "1"), truth(s.rule, "rule", "2.1")],
        "claim" => vec![feasible, truth(s.claim, "question.asserts", "2.2.2")],
        _ => vec![
            feasible,
            (
                format!("{name}.question.costs point ({} : List Rat)", costs(s)),
                format!("seen{i}.2.2.1 _ rfl"),
            ),
        ],
    }
}

pub(crate) fn compare(left: &V, right: &V, emit: Option<&Path>) -> Result<V> {
    // Limits for the ranges can lead to other rows.
    let found = differ(left, right, false, emit);
    found.or_else(|e| differ(left, right, true, emit).map_err(|_| e))
}

/// Look for a row that shows a difference, with all ranges turned if `wide` is
/// true.
fn differ(left: &V, right: &V, wide: bool, emit: Option<&Path>) -> Result<V> {
    let read = |p: &V| match Question::new(p)? {
        q if wide => Question::with(p, q.turned.union(&q.ranges).cloned().collect()),
        q => Ok(q),
    };
    let (l, r) = (read(left)?, read(right)?);
    ensure!(
        left["ask"] == right["ask"] && l.names.keys().eq(r.names.keys()),
        "incompatible questions"
    );
    let ranges = !l.ranges.is_empty() || !r.ranges.is_empty();
    ensure!(ranges || !wide, "there are no ranges");
    let mut open = None;
    for rule in [true, false] {
        for x in rows(left, &l, rule)?.iter().chain(&rows(right, &r, rule)?) {
            // Nothing can be said about a row that is not settled.
            let views = match sight(&l, x).and_then(|a| Ok([a, sight(&r, x)?])) {
                Ok(views) => views,
                Err(e) => {
                    open.get_or_insert(e);
                    continue;
                }
            };
            let Some(key) = field(&views[0], &views[1]) else {
                continue;
            };
            let mut source = replay::HEADER.to_owned();
            let mut targets = vec![];
            // Only the answers for this row are needed.
            l.given.forget();
            r.given.forget();
            sight(&l, x)?;
            sight(&r, x)?;
            let text = row(&l, x)?;
            for (i, (p, q)) in [(left, l), (right, r)].into_iter().enumerate() {
                let bundle = j!({"problem":p});
                let case = verify::prepare_model(p, whole(q), bundle, Judgment::Fidelity, i)?;
                source += &case.code;
                targets.extend(case.targets);
            }
            source += &format!("def point : General.Env := {text}\n");
            let mut all = vec![];
            if key == "cost" {
                all.push((
                    format!("({} : List Rat) ≠ {}", costs(&views[0]), costs(&views[1])),
                    "by decide +kernel".into(),
                ));
            }
            let mut views_code = String::new();
            for (i, s) in views.iter().enumerate() {
                let cost = match s.cost {
                    Some(_) => format!("some {}", costs(s)),
                    None => "none".into(),
                };
                views_code += &format!(
                    "  have seen{i} := General.sight_correct Case{i}.known (x := point) (s := ⟨{}, {}, {cost}, {}⟩) (by decide +kernel)\n",
                    s.scope, s.rule, s.claim
                );
                all.extend(goals(s, key, i));
            }
            let (goals, proofs): (Vec<_>, Vec<_>) = all.into_iter().unzip();
            source += &format!(
                "theorem difference : {} :=\n{views_code}  ⟨{}⟩\n",
                goals.join(" ∧ "),
                proofs.join(", ")
            );
            targets.push("difference".to_owned());
            let report = replay::check(&source, &targets)?;
            if let Some(path) = emit {
                write_new(path, &source)?;
            }
            return Ok(j!({
                "field": key,
                "assignment": x,
                "left": seen(&views[0], key),
                "right": seen(&views[1], key),
                "provenance": report,
            }));
        }
    }
    let none = "no distinguishing assignment found";
    Err(open.map_or_else(|| anyhow::anyhow!(none), |e| e.context(none)))
}
