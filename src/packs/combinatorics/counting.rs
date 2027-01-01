//! Ordered words and injections by the number of groups hit. Rust uses
//! binomial inversion on subsets. Lean checks a recursive exclusion sieve.
use super::*;
use fractions::Fraction;

pub const WORDING: &str = "Choose $x from distinct defined counts of ordered words on the letters from zero up to the alphabet size, excluding the upper endpoint. Injections forbid repeated letters. Each query gives the length and the exact number of listed groups met by at least one letter. Sizes, labels and hit counts must be nonnegative integers.";
pub const OPERATORS: &[&str] = &["counting", "groups", "labels", "words", "injections"];

pub fn query(q: &V) -> Result<(&str, u32, &V)> {
    let (mode @ ("words" | "injections"), [k, hits]) = op(q)? else {
        bail!("expected words or injections with a length and a hit count")
    };
    let length = k
        .as_u64()
        .filter(|&n| n <= 64)
        .context("expected a fixed length from 0 to 64")?;
    Ok((mode, length as u32, hits))
}

pub fn raw(e: &V) -> Result<String> {
    let ("counting", [alphabet, groups, qs @ ..]) = op(e)? else {
        bail!("expected an alphabet size and groups")
    };
    let ("groups", gs) = op(groups)? else {
        bail!("expected groups of labels")
    };
    ensure!(
        gs.len() <= 7 && qs.len() <= 32,
        "at most 7 groups and 32 counting queries"
    );
    let mut nodes = 0;
    let mut term =
        |v| -> Result<String> { Ok(format!("{}.eval", fractions::term(v, 1, &mut nodes)?)) };
    let size = term(alphabet)?;
    let mut labels = 0;
    let columns = collect(gs.iter().map(|g| {
        let ("labels", xs) = op(g)? else {
            bail!("expected a list of labels")
        };
        labels += xs.len();
        ensure!(labels <= 32, "at most 32 labels in total");
        Ok(format!(
            "[{}]",
            collect(xs.iter().map(&mut term))?.join(", ")
        ))
    }))?;
    let mut work = 0;
    let queries = collect(qs.iter().map(|q| {
        let (mode, k, t) = query(q)?;
        work += (1 + labels + k as usize) * 3usize.pow(gs.len() as u32);
        ensure!(work <= 65536, "counting sieve too large");
        Ok(format!("⟨.{mode}, {k}, {}⟩", term(t)?))
    }))?;
    Ok(format!(
        "(Counting.solve {size} [{}] [{}])",
        columns.join(", "),
        queries.join(", ")
    ))
}

pub fn reading(e: &V) -> Result<String> {
    let ("counting", [m, sets, qs @ ..]) = op(e)? else {
        bail!("invalid counting input")
    };
    let ("groups", gs) = op(sets)? else {
        bail!("expected groups")
    };
    let columns = collect(gs.iter().map(|g| reference::column(g, "labels")))?;
    let queries = collect(qs.iter().map(|q| {
        let (mode, [n, t]) = op(q)? else {
            bail!("expected a length and hit count")
        };
        let kind = match mode {
            "words" => "Counting.Mode.words",
            "injections" => "Counting.Mode.injections",
            _ => bail!("invalid counting query"),
        };
        let k = n.as_u64().filter(|&v| v <= 64).context("invalid length")?;
        Ok(format!(
            "(Counting.Query.mk {kind} {k} {})",
            reference::fraction(t)?
        ))
    }))?;
    Ok(format!(
        "(Counting.reading {} [{}] [{}])",
        reference::fraction(m)?,
        columns.join(", "),
        queries.join(", ")
    ))
}

pub fn natural(v: &V) -> Result<Option<Z>> {
    Ok(
        fractions::eval(v)?
            .and_then(|Fraction(n, d)| (d.is_one() && !n.is_negative()).then_some(n)),
    )
}

// Precompute |union of groups in mask| once for all 2^G subsets (G <= 7) using
// dense bitmasks instead of allocating a BTreeSet per subset per query.
fn union_sizes(m: &Z, groups: &[Vec<Z>]) -> Vec<usize> {
    let g = groups.len();
    let mut labels: Map<&Z, usize> = Map::new();
    let mut per_group: Vec<Vec<usize>> = Vec::with_capacity(g);
    for group in groups {
        let mut ids = Vec::new();
        for x in group {
            if x < m {
                let next = labels.len();
                let id = *labels.entry(x).or_insert(next);
                ids.push(id);
            }
        }
        per_group.push(ids);
    }
    let total_labels = labels.len();
    let masks = 1usize << g;
    if total_labels <= 128 {
        let mut g_masks = vec![0u128; g];
        for (i, ids) in per_group.iter().enumerate() {
            let mut bits = 0u128;
            for &id in ids {
                bits |= 1u128 << id;
            }
            g_masks[i] = bits;
        }
        let mut unions = vec![0u128; masks];
        let mut sizes = vec![0usize; masks];
        for mask in 1..masks {
            let low = mask.trailing_zeros() as usize;
            let u = unions[mask & (mask - 1)] | g_masks[low];
            unions[mask] = u;
            sizes[mask] = u.count_ones() as usize;
        }
        sizes
    } else {
        let words = total_labels.div_ceil(64);
        let mut g_masks = vec![vec![0u64; words]; g];
        for (i, ids) in per_group.iter().enumerate() {
            for &id in ids {
                g_masks[i][id / 64] |= 1u64 << (id % 64);
            }
        }
        let mut unions = vec![vec![0u64; words]; masks];
        let mut sizes = vec![0usize; masks];
        for mask in 1..masks {
            let low = mask.trailing_zeros() as usize;
            let prev = mask & (mask - 1);
            let mut count = 0usize;
            for w in 0..words {
                let v = unions[prev][w] | g_masks[low][w];
                unions[mask][w] = v;
                count += v.count_ones() as usize;
            }
            sizes[mask] = count;
        }
        sizes
    }
}

// An object missing r groups contributes C(r,h) times to the intersections
// of h miss events. Invert that triangular system at the requested r.
fn count_with_sizes(m: &Z, g: usize, excluded_sizes: &[usize], mode: &str, k: u32, hits: &Z) -> Z {
    let Some(missed) = (Z::from(g) - hits).to_u32() else {
        return Z::zero();
    };
    let mut binom = vec![0i64; g + 1];
    for (h, slot) in binom.iter_mut().enumerate().skip(missed as usize) {
        let h_u = h as u32;
        let coeff = (1..=missed).fold(1i64, |a, j| a * i64::from(h_u + 1 - j) / i64::from(j));
        *slot = if (h_u - missed).is_multiple_of(2) {
            coeff
        } else {
            -coeff
        };
    }
    // Group masks by excluded size so n^k / falling factorial is evaluated once per size.
    let mut buckets: Map<usize, i64> = Map::new();
    for (mask, &excl) in excluded_sizes.iter().enumerate() {
        let h = mask.count_ones() as usize;
        if h >= missed as usize {
            *buckets.entry(excl).or_default() += binom[h];
        }
    }
    let mut result = Z::zero();
    for (excl, coeff) in buckets {
        if coeff == 0 {
            continue;
        }
        let n = m - excl;
        let total = if mode == "words" {
            n.pow(k)
        } else if n < Z::from(k) {
            Z::zero()
        } else {
            (0..k).map(|i| &n - i).product()
        };
        result += total * coeff;
    }
    result
}

#[cfg(test)]
fn count(m: &Z, groups: &[Vec<Z>], mode: &str, k: u32, hits: &Z) -> Z {
    let sizes = union_sizes(m, groups);
    count_with_sizes(m, groups.len(), &sizes, mode, k, hits)
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("counting", [alphabet, groups, qs @ ..]) = op(e)? else {
        bail!("invalid counting input")
    };
    let ("groups", gs) = op(groups)? else {
        bail!("expected groups")
    };
    ensure!(gs.len() <= 7, "too many groups");
    let Some(m) = natural(alphabet)? else {
        return Ok(vec![]);
    };
    let mut labels = Vec::new();
    for g in gs {
        let ("labels", xs) = op(g)? else {
            bail!("expected labels")
        };
        let Some(row) = collect(xs.iter().map(natural))?
            .into_iter()
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(vec![]);
        };
        labels.push(row);
    }
    let sizes = union_sizes(&m, &labels);
    collect(qs.iter().map(|q| {
        let (mode, k, t) = query(q)?;
        let Some(hits) = natural(t)? else {
            return Ok(None);
        };
        let value = count_with_sizes(&m, labels.len(), &sizes, mode, k, &hits);
        ensure!(value.bits() <= 8192, "count too large");
        Ok(Some(Fraction(value, Z::one())))
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::{certify, example, reject_lean};

    #[test]
    fn inversion_matches_all_pairs_of_groups() {
        // Decode every word in base m. Either group may overlap, repeat,
        // be empty or mention a label outside the alphabet.
        for m in 0..=4usize {
            for k in 0..=4u32 {
                for a in 0..8 {
                    for b in 0..8 {
                        let groups = [a, b].map(|s| {
                            (0..3)
                                .filter(|i| s & (1 << i) != 0)
                                .map(Z::from)
                                .collect::<Vec<_>>()
                        });
                        let mut words = [0; 4];
                        let mut injections = [0; 4];
                        for mut code in 0..m.pow(k) {
                            let mut seen = 0i32;
                            for _ in 0..k {
                                seen |= 1 << (code % m);
                                code /= m;
                            }
                            let t = usize::from(seen & a != 0) + usize::from(seen & b != 0);
                            words[t] += 1;
                            if seen.count_ones() == k {
                                injections[t] += 1;
                            }
                        }
                        for (mode, expected) in [("words", words), ("injections", injections)] {
                            for (t, n) in expected.into_iter().enumerate() {
                                assert_eq!(
                                    count(&m.into(), &groups, mode, k, &t.into()),
                                    Z::from(n)
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn counting_contract_and_fidelity() -> Result<()> {
        let grid = family::expand(&example("counting"))?;
        let ps = vec![
            grid[0].clone(),
            grid[9].clone(),
            grid[18].clone(),
            j!({"where":["counting",3,["groups",["labels",0,0],["labels",0],["labels",1,9]],["words",2,0],["words",2,1],["words",2,2],["words",2,3],["injections",2,3]],"ask":"all"}),
            j!({"where":["counting",0,["groups",["labels"]],["words",0,0],["words",1,0],["injections",0,1],["words",0,["div",1,0]]],"ask":"all"}),
            j!({"where":["counting",2,["groups",["labels",["div",1,2]]],["words",0,0]],"ask":"count"}),
            j!({"where":["counting",["div",6,2],["groups"],["words",2,["when",["lt",1,0],0]],["injections",2,0]],"ask":"unique"}),
        ];
        let bs = certify(ps.clone())?;
        assert_eq!(bs[0]["refutation"], j!(["empty"]));
        assert_eq!(bs[1]["answer"], j!([0, 1]));
        assert_eq!(bs[2]["answer"], j!([[7, 1], [6, 1]]));
        assert_eq!(bs[3]["answer"], j!([[1, 1], [3, 1], [2, 1]]));
        assert_eq!(bs[4]["answer"], j!([[1, 1], [0, 1]]));
        assert_eq!(bs[5]["answer"], 0);
        assert_eq!(bs[6]["answer"], j!([6, 1]));
        let case = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
        let changed = case
            .code
            .replacen("Counting.Mode.words", "Counting.Mode.injections", 1);
        assert_ne!(changed, case.code);
        reject_lean(&changed, &case.targets);
        Ok(())
    }

    #[test]
    fn limits_and_partial_inputs() -> Result<()> {
        let groups = |n| {
            V::Array(
                std::iter::once(j!("groups"))
                    .chain(vec![j!(["labels", 0]); n])
                    .collect(),
            )
        };
        let mut labels = vec![j!("labels")];
        labels.extend(vec![j!(0); 33]);
        for e in [
            j!(["counting", 2]),
            j!(["counting", 2, ["labels", 0]]),
            j!(["counting", 2, ["groups", ["values", 0]]]),
            j!(["counting", 2, groups(8), ["words", 1, 0]]),
            j!(["counting", 2, ["groups", labels], ["words", 1, 0]]),
            j!(["counting", 2, groups(7), ["words", 64, 0]]),
            j!(["counting", 2, groups(0), ["words", 65, 0]]),
            j!(["counting", 2, groups(0), ["words", param(0), 0]]),
            j!(["counting", 2, groups(0), ["words", 1]]),
            j!(["counting", 2, groups(0), ["words", 1, "bad"]]),
            j!(["counting", 2, groups(0), ["unknown", 1, 0]]),
        ] {
            assert!(raw(&e).is_err(), "{e}");
        }
        let edge = j!([
            "counting",
            2,
            groups(0),
            ["words", 64, 0],
            ["injections", 64, 0],
            ["words", 1, -1],
            ["words", 1, ["div", 3, 2]]
        ]);
        raw(&edge)?;
        assert_eq!(
            values(&edge)?,
            vec![
                Some(Fraction(Z::one() << 64, Z::one())),
                Some(Fraction(Z::zero(), Z::one())),
                None,
                None
            ]
        );
        Ok(())
    }
}
