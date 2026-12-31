//! Invert the small counting language to synthesize certified combinatorial
//! problems from counting formulas. Every released solution goes through the
//! same public verifier as an ordinary submission.
use super::*;
use logic::sets::reform;

fn dimension(x: &V) -> Result<usize> {
    x.as_u64()
        .filter(|v| *v <= 128)
        .map(|v| v as usize)
        .context("expected a dimension from 0 to 128")
}

fn parts(formula: &V) -> Result<&[V]> {
    if let ("product", [items]) = op(formula)? {
        let factors = array(items)?;
        ensure!(
            (2..=32).contains(&factors.len()),
            "expected 2 to 32 factors"
        );
        Ok(factors)
    } else {
        Ok(std::slice::from_ref(formula))
    }
}

// Validate dimensions before constructing any ranges. Reserve all mandatory
// cells first, so an optional change of coordinates cannot crowd out a factor.
fn dimensions(f: &V) -> Result<(usize, usize)> {
    Ok(match op(f)? {
        ("choose", [n, k]) => {
            let n = dimension(n)?;
            ensure!(dimension(k)? <= n, "impossible subset size");
            (n, 1)
        }
        ("interleave", [v]) => {
            let qs = array(v)?;
            ensure!((1..=128).contains(&qs.len()), "expected 1 to 128 quotas");
            let n = collect(qs.iter().map(dimension))?.iter().sum::<usize>();
            ensure!(n <= 128, "too many positions");
            (n, qs.len())
        }
        ("matching", [m, n]) => (dimension(m)?, dimension(n)?),
        ("acyclic", [m]) => {
            let m = dimension(m)?;
            (m, m)
        }
        _ => bail!("unknown counting formula"),
    })
}

/// Construct the canonical counting problem for a counting formula.
pub fn design(formula: &V) -> Result<V> {
    external(formula)?;
    let factors = parts(formula)?;
    let dims = collect(factors.iter().map(dimensions))?;
    let used = dims.iter().map(|(m, n)| m * n).sum::<usize>();
    ensure!(used <= 128, "at most 128 membership bits");
    let mut spare = 128 - used;
    // The forward planner tries compact and direct word representations.
    // Keep an explicitly requested two-symbol interleaving on the direct route.
    let expand = !factors
        .iter()
        .any(|f| f[0] == "interleave" && f[1].as_array().is_some_and(|qs| qs.len() == 2));
    let required = factors.len()
        + factors
            .iter()
            .filter(|f| f[0] == "matching" || f[0] == "interleave")
            .count();
    ensure!(required <= 32, "too many set declarations");
    let mut extra_axes = 32 - required;
    let mut axes = j!({});
    let mut vars = vec![];
    let mut tests = vec![];
    for (i, (f, (m, n))) in factors.iter().zip(dims).enumerate() {
        let x = format!("x{i}");
        let a = format!("U{i}");
        let b = format!("V{i}");
        axes[&a] = j!((0..m).collect::<Vec<_>>());
        let var = j!(["var", x]);
        let (op, args) = op(f)?;
        let test = match op {
            "choose" if expand && m <= spare && extra_axes > 0 => {
                extra_axes -= 1;
                let k = dimension(&args[1])?;
                spare -= m;
                axes[&b] = j!(["A", "B"]);
                vars.push(j!([x, a, b]));
                j!(["arrange", var, k, m - k])
            }
            "choose" => {
                vars.push(j!([x, a]));
                j!(["exactly", var, args[1]])
            }
            "interleave" => {
                axes[&b] = j!((0..n).collect::<Vec<_>>());
                vars.push(j!([x, a, b]));
                let qs = array(&args[0])?;
                if qs.iter().all(|q| q == 1) {
                    j!(["permutation", var])
                } else {
                    V::Array(
                        [j!("arrange"), var]
                            .into_iter()
                            .chain(qs.iter().cloned())
                            .collect(),
                    )
                }
            }
            "matching" | "acyclic" => {
                let cap = if op == "matching" {
                    axes[&b] = j!((0..n).collect::<Vec<_>>());
                    vars.push(j!([x, a, b]));
                    1
                } else {
                    vars.push(j!([x, a, a]));
                    m.saturating_sub(1)
                };
                if m == 0 {
                    j!([op, var])
                } else {
                    j!(["and", [op, var], ["atmost", ["row", var, 0], cap]])
                }
            }
            _ => unreachable!(),
        };
        tests.push(test);
    }
    let test = if tests.len() == 1 {
        tests.pop().unwrap()
    } else {
        tests.insert(0, j!("and"));
        V::Array(tests)
    };
    Ok(j!({"sets":{"universes":axes,"variables":vars},"where":test,"ask":"count"}))
}

/// Create a problem by reversing a certified arithmetic plan. A formula is
/// accepted only when the forward planner recovers it from the generated input.
pub fn synthesize(formula: &V) -> Result<Outcome> {
    let p = design(formula)?;
    model::Model::new(&p, false)?;
    let plan = reform::candidates(&p)?
        .into_iter()
        .find(|c| &c.formula == formula)
        .context("no round trip for this design")?;
    verify(&p, &plan.bundle(&p), Check::default())
}

#[cfg(test)]
mod tests;
