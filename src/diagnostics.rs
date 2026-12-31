//! Evidence of reachability and differences between two readings.
use super::*;
use generate::{evaluate, scalar_region};
use model::{Kind, Model};

/// The name of a condition and what has to be true if a row comes to it.
type Branch = (String, Vec<V>);

/// Collect both sides of every condition in an expression.
fn branches(expr: &V, path: &str, guards: &mut Vec<V>, out: &mut Vec<Branch>) -> Result<()> {
    if !expr.is_array() {
        return Ok(());
    }
    let (op, args) = op(expr)?;
    if fractions::known(op) || op == "answer" {
        // The arguments of a family have no conditions, and those of another
        // question are checked with that question.
        return Ok(());
    }
    if let [domains, rest @ ..] = args
        && domains.is_object()
    {
        // A solution of the inner question has to come to its conditions.
        let mut inner = vec![];
        choices(domains, &format!("{path}/1"), &mut inner)?;
        for (i, part) in rest.iter().enumerate() {
            branches(part, &format!("{path}/{}", i + 2), &mut vec![], &mut inner)?;
        }
        for (name, own) in inner {
            let mut rule = vec![j!("and"), rest[0].clone()];
            rule.extend(own);
            guards.push(j!(["exists", domains, rule]));
            out.push((name, guards.clone()));
            guards.pop();
        }
        return Ok(());
    }
    match op {
        "table" => {
            for (i, col) in array(&args[0])?.iter().enumerate() {
                branches(col, &format!("{path}/1/{i}"), guards, out)?;
            }
        }
        "if" | "implies" | "when" => {
            let test = &args[0];
            branches(test, &format!("{path}/1"), guards, out)?;
            for (i, yes) in [(1, true), (2, false)] {
                guards.push(if yes { test.clone() } else { j!(["not", test]) });
                out.push((format!("{path}/1={yes}"), guards.clone()));
                if let Some(body) = args.get(i) {
                    branches(body, &format!("{path}/{}", i + 1), guards, out)?;
                }
                guards.pop();
            }
        }
        _ => {
            for (i, arg) in args.iter().enumerate() {
                branches(arg, &format!("{path}/{}", i + 1), guards, out)?;
            }
        }
    }
    Ok(())
}

/// Collect the conditions in the domains of some names.
fn choices(domains: &V, path: &str, out: &mut Vec<Branch>) -> Result<()> {
    for (name, d) in obj(domains)? {
        values(d, &format!("{path}/{name}"), out)?;
    }
    Ok(())
}

/// Collect the conditions in one domain.
fn values(d: &V, path: &str, out: &mut Vec<Branch>) -> Result<()> {
    if let Some(e) = d.get("in") {
        return branches(e, &format!("{path}/in"), &mut vec![], out);
    }
    if let Some(axes) = d.get("subset") {
        for (i, axis) in array(axes)?.iter().enumerate() {
            values(axis, &format!("{path}/subset/{i}"), out)?;
        }
        return Ok(());
    }
    let (list, path) = match d.get("range") {
        Some(ends) => (ends, format!("{path}/range")),
        None => (d, path.to_owned()),
    };
    for (i, e) in list.as_array().into_iter().flatten().enumerate() {
        branches(e, &format!("{path}/{i}"), &mut vec![], out)?;
    }
    Ok(())
}

/// Check feasibility and every guarded branch, plus optional named conditions.
pub fn audit(p: &V, probes: Option<&V>, require_all: bool, emit: Option<&Path>) -> Result<V> {
    external(p)?;
    let m = Model::new(p, false)?;
    let mut cases = vec![("feasible".to_owned(), vec![])];
    if !matches!(m.kind, Kind::Scalar | Kind::Rational | Kind::Ratio) {
        if m.kind == Kind::General {
            choices(&p["domains"], "/domains", &mut cases)?;
        }
        for k in ["where", "claim", "cost"] {
            branches(&p[k], &format!("/{k}"), &mut vec![], &mut cases)?;
        }
    }
    if let Some(probes) = probes {
        external(probes)?;
        for (name, e) in obj(probes)? {
            ensure!(
                !matches!(m.kind, Kind::Scalar | Kind::Rational | Kind::Ratio),
                "probes require named variables"
            );
            variable(name)?;
            cases.push((format!("probe/{name}"), vec![e.clone()]));
        }
    }
    ensure!(cases.len() <= 65, "at most 64 branch outcomes and probes");
    let check_opts = Check {
        only: Judgment::Coverage,
        require_coverage: require_all,
        emit,
        ..Check::default()
    };
    let mut results = Vec::with_capacity(cases.len());
    if emit.is_some() {
        let mut pairs = Vec::with_capacity(cases.len());
        for (_, guards) in &cases {
            let mut q = p.clone();
            if !guards.is_empty() {
                let mut args = vec![j!("and"), p["where"].clone()];
                args.extend_from_slice(guards);
                q["where"] = V::Array(args);
            }
            pairs.push((q.clone(), j!({"problem":q})));
        }
        results = verify::batch(pairs, check_opts)?;
    } else {
        let (mut work, mut spent) = (0, 0);
        let mut chunk = vec![];
        for (_, guards) in &cases {
            let mut q = p.clone();
            if !guards.is_empty() {
                let mut args = vec![j!("and"), p["where"].clone()];
                args.extend_from_slice(guards);
                q["where"] = V::Array(args);
            }
            let model = Model::new(&q, false)?;
            let (size, cost) = (model.size(), fragments::cost(&q));
            if !chunk.is_empty()
                && (limits::flush(chunk.len(), work, size) || spent + cost > fragments::RUN)
            {
                results.extend(verify::release(&mut chunk, check_opts)?);
                chunk.clear();
                (work, spent) = (0, 0);
            }
            let idx = chunk.len();
            chunk.push(verify::prepare_model(
                &q,
                model,
                j!({"problem":q}),
                Judgment::Coverage,
                idx,
            )?);
            work += size;
            spent += cost;
        }
        if !chunk.is_empty() {
            results.extend(verify::release(&mut chunk, check_opts)?);
        }
    }
    Ok(V::Object(
        cases
            .into_iter()
            .zip(results)
            .map(|((name, _), o)| (name, o.certificate))
            .collect(),
    ))
}

fn adjacent(cuts: Set<Z>) -> Set<Z> {
    cuts.into_iter().flat_map(|x| [&x - 1, &x + 1, x]).collect()
}
fn candidates(a: &V, b: &V, left: &Model, right: &Model) -> Result<Vec<V>> {
    ensure!(
        left.kind == right.kind && a["ask"] == b["ask"] && left.vars == right.vars,
        "incompatible questions"
    );
    let mut rows = vec![];
    match left.kind {
        Kind::General => unreachable!(),
        Kind::Logic => return logic::distinguish(a, b),
        Kind::Ratio => return ratios::candidates(a, b),
        Kind::Rational => {
            for p in [a, b] {
                rows.extend(
                    fractions::values(&p["where"])?
                        .iter()
                        .map(fractions::Fraction::pair),
                );
            }
        }
        Kind::Finite => {
            rows = cartesian(&left.axes);
            rows.extend(cartesian(&right.axes));
        }
        Kind::System => {
            for p in [a, b] {
                let line = linear::Line::eliminate(p)?;
                let interval = line.interval()?;
                let mut cuts = Set::from([Z::zero()]);
                cuts.extend(interval.lo.clone());
                cuts.extend(interval.hi.clone());
                if has(p, "claim") {
                    for form in linear::bounds(&p["claim"])? {
                        let (slope, offset) = line.restrict(&form)?;
                        if !slope.is_zero() {
                            cuts.insert(linear::constant(&offset)?.div_floor(&slope));
                        }
                    }
                }
                for k in adjacent(cuts) {
                    if interval.contains(&k) {
                        rows.push(line.point(&k)?);
                    }
                }
            }
        }
        Kind::Scalar => {
            let mut cuts = Set::from([Z::zero()]);
            for p in [a, b] {
                let e = &p["where"];
                let pieces = if unions::active(e) {
                    unions::runs(e)?
                } else {
                    vec![scalar_region(e)?.1]
                };
                for r in pieces {
                    cuts.extend(r.lo);
                    cuts.extend(r.hi);
                }
                if has(p, "bound") {
                    cuts.insert(int(&p["bound"])?);
                }
            }
            let mut xs: Vec<_> = adjacent(cuts).into_iter().collect();
            xs.sort_by_key(|x| x.abs());
            rows = xs.into_iter().map(|x| j!({"x":value(x)})).collect();
        }
    }
    Ok(rows)
}
/// Precomputed per-side observer state so `compare` never re-solves ratios,
/// rational families, scalar unions, or set circuits on every candidate row (Law 6).
struct Observer<'a> {
    p: &'a V,
    m: &'a Model,
    ratio_space: Option<ratios::Space>,
    rational_set: Option<Set<fractions::Fraction>>,
    rational_bound: Option<Option<fractions::Fraction>>,
    scalar_runs: Option<Vec<linear::Interval>>,
    scalar_band: Option<linear::Interval>,
    scalar_bound: Option<Z>,
    sets_program: Option<logic::Program>,
    sets_weights: Option<Vec<Z>>,
    logic_weights: Option<Vec<Z>>,
}

impl<'a> Observer<'a> {
    fn new(p: &'a V, m: &'a Model) -> Result<Self> {
        let e = &p["where"];
        let ratio_space = (m.kind == Kind::Ratio)
            .then(|| ratios::solve(e))
            .transpose()?;
        let rational_set = (m.kind == Kind::Rational)
            .then(|| -> Result<_> {
                Ok(m.rational
                    .as_ref()
                    .unwrap()
                    .values()?
                    .iter()
                    .cloned()
                    .collect())
            })
            .transpose()?;
        let rational_bound = (matches!(m.kind, Kind::Rational | Kind::Ratio) && has(p, "bound"))
            .then(|| fractions::eval(&p["bound"]))
            .transpose()?;
        let scalar_runs = (m.kind == Kind::Scalar && unions::active(e))
            .then(|| unions::runs(e))
            .transpose()?;
        let scalar_band = (m.kind == Kind::Scalar
            && !unions::active(e)
            && !matches!(e[0].as_str(), Some("power" | "quadratic" | "square")))
        .then(|| generate::band(e))
        .transpose()?;
        let scalar_bound = (m.kind == Kind::Scalar && has(p, "bound"))
            .then(|| int(&p["bound"]))
            .transpose()?;
        let sets_program = m.sets.as_ref().map(|s| s.program(p)).transpose()?;
        let sets_weights = if let Some(s) = &m.sets
            && has(p, "cost")
        {
            Some(collect(s.weights(p)?.iter().map(int))?)
        } else {
            None
        };
        let logic_weights = (m.kind == Kind::Logic && m.sets.is_none() && has(p, "cost"))
            .then(|| -> Result<_> { collect(logic::weights(p)?.iter().map(int)) })
            .transpose()?;
        Ok(Self {
            p,
            m,
            ratio_space,
            rational_set,
            rational_bound,
            scalar_runs,
            scalar_band,
            scalar_bound,
            sets_program,
            sets_weights,
            logic_weights,
        })
    }

    fn observe(&self, row: &V) -> Result<V> {
        let (p, m) = (self.p, self.m);
        let e = &p["where"];
        if let (Some(sets), Some(program)) = (&m.sets, &self.sets_program) {
            return sets.observe_compiled(program, self.sets_weights.as_deref(), row);
        }
        if matches!(m.kind, Kind::Rational | Kind::Ratio) {
            let x = fractions::Fraction::read(row)?;
            let hit = if let Some(space) = &self.ratio_space {
                space.contains(&x)
            } else {
                self.rational_set.as_ref().unwrap().contains(&x)
            };
            let mut result = j!({"rule":hit});
            if hit && let Some(bound) = &self.rational_bound {
                result["claim"] = j!(bound.as_ref().is_some_and(|b| x <= *b));
            }
            return Ok(result);
        }
        if m.kind == Kind::Scalar {
            let x = int(&row["x"])?;
            let hit = if let Some(runs) = &self.scalar_runs {
                runs.iter().any(|r| r.contains(&x))
            } else if e[0] == "power" {
                generate::power_hit(e, &x)?
            } else if e[0] == "quadratic" {
                (int(&e[1])? * &x * &x + int(&e[2])? * &x + int(&e[3])?).is_zero()
            } else if e[0] == "square" {
                &x * &x == int(&e[1])?
            } else {
                self.scalar_band.as_ref().unwrap().contains(&x)
            };
            let mut result = j!({"rule":hit});
            if hit && let Some(bound) = &self.scalar_bound {
                result["claim"] = j!(x <= *bound);
            }
            return Ok(result);
        }
        if m.kind != Kind::Logic
            && m.axes.iter().any(|(x, vs)| {
                let d = &p["domains"][x];
                if let Some(range) = d.get("range") {
                    return !int(&row[x]).is_ok_and(|v| {
                        int(&range[0]).is_ok_and(|lo| lo <= v)
                            && int(&range[1]).is_ok_and(|hi| v <= hi)
                    });
                }
                !vs.contains(&row[x])
            })
        {
            return Ok(j!({"scope":false}));
        }
        let mut result = j!({"scope":true,"rule":evaluate(e,row)?});
        if result["rule"] == true {
            for k in ["cost", "claim"] {
                if has(p, k) {
                    result[k] = if m.kind == Kind::Logic && k == "cost" {
                        let mut sum = Z::zero();
                        for (w, (name, _)) in
                            self.logic_weights.as_ref().unwrap().iter().zip(&m.axes)
                        {
                            if row[name] == true {
                                sum += w;
                            }
                        }
                        value(sum)
                    } else {
                        evaluate(&p[k], row)?
                    };
                }
            }
        }
        Ok(result)
    }
}

/// A successful comparison certifies a difference. Exhausting the probes
/// without a witness is inconclusive.
pub fn compare(left: &V, right: &V, emit: Option<&Path>) -> Result<V> {
    external(left)?;
    external(right)?;
    let (l, r) = (Model::new(left, false)?, Model::new(right, false)?);
    if l.kind == Kind::General || r.kind == Kind::General {
        return general::compare(left, right, emit);
    }
    let (obs_l, obs_r) = (Observer::new(left, &l)?, Observer::new(right, &r)?);
    for row in candidates(left, right, &l, &r)? {
        let (x, y) = (obs_l.observe(&row)?, obs_r.observe(&row)?);
        for key in ["scope", "rule", "cost", "claim"] {
            if x[key] != y[key] {
                let mut source = replay::HEADER.to_owned();
                let mut targets = vec![];
                for (i, p) in [left, right].into_iter().enumerate() {
                    let case = verify::prepare(p, j!({"problem":p}), Judgment::Fidelity, i)?;
                    source += &case.code;
                    targets.extend(case.targets);
                }
                let a = &x[key];
                let b = &y[key];
                let point = if matches!(l.kind, Kind::Logic | Kind::Rational | Kind::Ratio) {
                    l.witness(&row)?
                } else {
                    reference::tuple(&collect(
                        sorted(&row)?.into_iter().map(|k| reference::atom(&row[k])),
                    )?)
                };
                let mut goals = vec![];
                let mut unfold = vec!["Case0.reference", "Case1.reference"];
                let mut reductions = String::new();
                if key == "cost" {
                    goals.push(format!("{} ≠ {}", reference::atom(a)?, reference::atom(b)?));
                    unfold.push("Question.costs");
                }
                if matches!(key, "claim" | "cost") {
                    unfold.push("Meaning.feasible");
                }
                if key == "claim" {
                    unfold.push("Question.asserts");
                }
                if key == "scope" || (key == "rule" && l.kind == Kind::Finite) {
                    unfold.push("Meaning.inScope");
                }
                for (i, val) in [a, b].into_iter().enumerate() {
                    let name = format!("Case{i}.reference");
                    let e = &[left, right][i]["where"];
                    if e[0] == "power" {
                        // Replace the exact predicate before evaluating the distinguishing
                        // assignment, which need not be a small base.
                        let field = if key == "claim" { "feasible" } else { "rule" };
                        reductions += &format!(
                            "have h{i} : {name}.{field} = _ := {}\n  rw [h{i}]\n  ",
                            verify::power_replay(e)?
                        );
                    }
                    if matches!(key, "claim" | "cost") {
                        goals.push(format!("{name}.feasible {point}"));
                    }
                    let field = match key {
                        "cost" => {
                            goals.push(format!(
                                "{name}.question.costs {point} {}",
                                reference::atom(val)?
                            ));
                            continue;
                        }
                        "scope" => "inScope",
                        "claim" => "question.asserts",
                        _ => {
                            if l.kind == Kind::Finite {
                                goals.push(format!("{name}.inScope {point}"));
                            }
                            "rule"
                        }
                    };
                    let sign = if val.as_bool().context("expected Boolean difference")? {
                        ""
                    } else {
                        "¬ "
                    };
                    goals.push(format!("{sign}({name}.{field} {point})"));
                }
                if !reductions.is_empty() {
                    unfold.push("Power.reduced");
                }
                // Rewrite to the verified evaluator before checking a witness.
                let mut simplify = "dsimp";
                for e in [&left["where"], &right["where"]] {
                    let observed = ratios::several(e).then_some("Proportion.Problem.holds_iff");
                    let lemma = fragments::form(e).and_then(|f| f.exact).or(observed);
                    if let Some(exact) = lemma
                        && !unfold.contains(&exact)
                    {
                        unfold.push(exact);
                        simplify = "simp";
                    }
                }
                let decide = if matches!(l.kind, Kind::Rational | Kind::Ratio) {
                    "decide +kernel"
                } else {
                    "decide"
                };
                source += &format!(
                    "theorem difference : {} := by\n  {reductions}{simplify} only [{}] <;> {decide}\n",
                    goals.join(" ∧ "),
                    unfold.join(", ")
                );
                targets.push("difference".to_owned());
                let report = replay::check(&source, &targets)?;
                if let Some(path) = emit {
                    write_new(path, &source)?;
                }
                return Ok(
                    j!({"field":key,"assignment":row,"left":a,"right":b,"provenance":report}),
                );
            }
        }
    }
    bail!("no distinguishing assignment found")
}
