//! Coupled integer boxes. Rust sums signed contributions over subsets of
//! violated caps. Lean proves an iterated difference formula by telescoping.
use super::*;
use fractions::Fraction;

pub const WORDING: &str = "Choose $x from distinct defined results for integer tuples. The lower and upper coordinate lists and the next two bounds on the sum are inclusive. Population counts feasible tuples. Position gives the lexicographic rank of a feasible tuple. Unrank gives the indicated coordinate at a rank. Ranks and axes start at zero. Least and greatest optimize the sum of axes marked 1. Bounds, coordinates and ranks must be integers.";
pub const OPERATORS: &[&str] = &[
    "regions",
    "lowers",
    "uppers",
    "population",
    "position",
    "unrank",
    "least",
    "greatest",
];

fn axis(v: &V, n: usize) -> Result<usize> {
    let i = small(v)?;
    ensure!((0..n as i128).contains(&i), "axis outside region");
    Ok(i as usize)
}

pub fn mask(xs: &[V], n: usize) -> Result<Vec<bool>> {
    ensure!(xs.len() == n, "expected one bit per axis");
    collect(xs.iter().map(|x| match small(x)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => bail!("expected a zero-one objective"),
    }))
}

// After scalar validation, bound numerator and denominator bits without
// evaluating symbolic terms. Each arithmetic node needs at most one carry.
fn bits(v: &V) -> usize {
    if let Some(args) = v.as_array() {
        1 + args[1..].iter().map(bits).sum::<usize>()
    } else {
        v.as_i64().map_or(100, |x| {
            (64 - x.unsigned_abs().leading_zeros()).max(1) as usize
        })
    }
}

pub fn raw(e: &V) -> Result<String> {
    let ("regions", [lo, hi, l, h, qs @ ..]) = op(e)? else {
        bail!("expected coordinate and sum bounds")
    };
    let (("lowers", a), ("uppers", b)) = (op(lo)?, op(hi)?) else {
        bail!("expected lower and upper coordinate lists")
    };
    let d = a.len();
    ensure!(
        (2..=8).contains(&d) && b.len() == d,
        "expected matching bounds on 2 to 8 axes"
    );
    ensure!(qs.len() <= 32, "at most 32 region queries");
    let mut nodes = 0;
    let mut term = |v| Ok(format!("{}.eval", fractions::term(v, 1, &mut nodes)?));
    let lower = collect(a.iter().map(&mut term))?.join(", ");
    let upper = collect(b.iter().map(&mut term))?.join(", ");
    let (left, right) = (term(l)?, term(h)?);
    let search = (0..d)
        .map(|i| (bits(&a[i]).max(bits(&b[i])) + 2) << (d - i))
        .sum::<usize>();
    let mut work = 0;
    let queries = collect(qs.iter().map(|q| {
        let (cost, text) = match op(q)? {
            ("population", []) => (1 << d, ".population".to_owned()),
            ("position", xs) if xs.len() == d => {
                let row = collect(xs.iter().map(&mut term))?.join(", ");
                (2 << d, format!(".position [{row}]"))
            }
            ("unrank", [r, i]) => (search, format!(".unrank {} {}", term(r)?, axis(i, d)?)),
            (tag @ ("least" | "greatest"), xs) => (
                d,
                format!(".extremum {} {:?}", tag == "greatest", mask(xs, d)?),
            ),
            _ => bail!("invalid integer region query"),
        };
        work += cost;
        ensure!(work <= limits::STATES, "region query budget exceeded");
        Ok(text)
    }))?;
    Ok(format!(
        "(IntegerRegion.solve [{lower}] [{upper}] {left} {right} [{}])",
        queries.join(", ")
    ))
}

pub fn reading(e: &V) -> Result<String> {
    use reference::{column, fraction};
    let ("regions", [a, b, u, v, qs @ ..]) = op(e)? else {
        bail!("missing region bounds")
    };
    let d = op(a)?.1.len();
    let mut items = Vec::new();
    for q in qs {
        let item = match op(q)? {
            ("population", []) => "IntegerRegion.Query.population".to_owned(),
            ("position", xs) if xs.len() == d => {
                format!("IntegerRegion.Query.position {}", column(q, "position")?)
            }
            ("unrank", [k, j]) => format!(
                "IntegerRegion.Query.unrank {} {}",
                fraction(k)?,
                axis(j, d)?
            ),
            (key @ ("least" | "greatest"), xs) => {
                let flags = collect(xs.iter().map(|x| match small(x)? {
                    0 => Ok("false"),
                    1 => Ok("true"),
                    _ => bail!("invalid objective coefficient"),
                }))?;
                let g = if key == "least" { "false" } else { "true" };
                format!("IntegerRegion.Query.extremum {g} [{}]", flags.join(", "))
            }
            _ => bail!("unknown region query"),
        };
        items.push(item);
    }
    Ok(format!(
        "(IntegerRegion.reading {} {} {} {} [{}])",
        column(a, "lowers")?,
        column(b, "uppers")?,
        fraction(u)?,
        fraction(v)?,
        items.join(", ")
    ))
}

pub fn integer(v: &V) -> Result<Option<Z>> {
    Ok(fractions::eval(v)?.and_then(|Fraction(x, d)| d.is_one().then_some(x)))
}

pub fn row(xs: &[V]) -> Result<Option<Vec<Z>>> {
    xs.iter().map(integer).collect()
}

#[inline]
fn simplex_band(dim: usize, start: &Z, l: &Z, h: &Z) -> Z {
    if start > h {
        return Z::zero();
    }
    let hi = h - start;
    let hi_term = (1..=dim).fold(Z::one(), |r, k| r * (&hi + k) / k);
    let lo: Z = l - start - 1;
    if lo.is_negative() {
        hi_term
    } else {
        let lo_term = (1..=dim).fold(Z::one(), |r, k| r * (&lo + k) / k);
        hi_term - lo_term
    }
}

// The k selected caps translate a simplex by the sum of their widths
// and contribute with sign (-1)^k. Loopless Gray code updates start in O(1).
pub fn count(a: &[Z], b: &[Z], l: &Z, h: &Z) -> Z {
    if l > h || a.iter().zip(b).any(|(x, y)| x > y) {
        return Z::zero();
    }
    let n = a.len();
    if n == 0 {
        return simplex_band(0, &Z::zero(), l, h);
    }
    let widths: Vec<Z> = a.iter().zip(b).map(|(x, y)| (y - x) + 1).collect();
    let mut start: Z = a.iter().sum();
    let mut gray = 0u32;
    let mut odd = false;
    let mut total = Z::zero();
    for step in 0u32..(1u32 << n) {
        if step > 0 {
            let bit = step.trailing_zeros() as usize;
            let mask = 1u32 << bit;
            gray ^= mask;
            odd = !odd;
            if gray & mask != 0 {
                start += &widths[bit];
            } else {
                start -= &widths[bit];
            }
        }
        let term = simplex_band(n, &start, l, h);
        if odd {
            total -= term;
        } else {
            total += term;
        }
    }
    total
}

fn position(a: &[Z], b: &[Z], l: &Z, h: &Z, xs: &[Z]) -> Option<Z> {
    let sum = xs.iter().sum::<Z>();
    if sum < *l || sum > *h {
        return None;
    }
    let mut cap = b.to_vec();
    let mut rank = Z::zero();
    let mut prefix = Z::zero();
    for (j, x) in xs.iter().enumerate() {
        if x < &a[j] || x > &b[j] {
            return None;
        }
        cap[j] = x - 1;
        rank += count(&a[j..], &cap[j..], &(l - &prefix), &(h - &prefix));
        prefix += x;
    }
    Some(rank)
}

// Find the least first-coordinate cap covering the requested rank,
// hoisting the 2^(n-1-j) suffix subset starts out of the binary search (Law 6).
fn unrank(a: &[Z], b: &[Z], l: &Z, h: &Z, mut r: Z, axis: usize) -> Option<Z> {
    if r.is_negative() || r >= count(a, b, l, h) {
        return None;
    }
    let mut prefix = Z::zero();
    for j in 0..=axis {
        let (lo, hi) = (l - &prefix, h - &prefix);
        let dim = a.len() - j;
        let tail_a = &a[j + 1..];
        let tail_b = &b[j + 1..];
        let m = tail_a.len();
        let widths: Vec<Z> = tail_a
            .iter()
            .zip(tail_b)
            .map(|(x, y)| (y - x) + 1)
            .collect();
        let mut suffix = Vec::with_capacity(1usize << m);
        let mut start: Z = tail_a.iter().sum();
        let mut gray = 0u32;
        let mut odd = false;
        let mut base_sum = Z::zero();
        for step in 0u32..(1u32 << m) {
            if step > 0 {
                let bit = step.trailing_zeros() as usize;
                let mask = 1u32 << bit;
                gray ^= mask;
                odd = !odd;
                if gray & mask != 0 {
                    start += &widths[bit];
                } else {
                    start -= &widths[bit];
                }
            }
            let base_term = simplex_band(dim, &(&start + &a[j]), &lo, &hi);
            if odd {
                base_sum -= base_term;
            } else {
                base_sum += base_term;
            }
            suffix.push((start.clone(), odd));
        }
        let mass = |t: &Z| -> Z {
            if t < &a[j] {
                return Z::zero();
            }
            let cap_shift = t + 1;
            let mut shifted = Z::zero();
            for (s, is_odd) in &suffix {
                let term = simplex_band(dim, &(s + &cap_shift), &lo, &hi);
                if *is_odd {
                    shifted -= term;
                } else {
                    shifted += term;
                }
            }
            &base_sum - shifted
        };
        let (mut x, mut y) = (a[j].clone(), b[j].clone());
        while x < y {
            let mid: Z = (&x + &y) >> 1;
            if mass(&mid) > r { y = mid } else { x = mid + 1 }
        }
        if j == axis {
            return Some(x);
        }
        r -= mass(&(&x - 1));
        prefix += x;
    }
    None
}

// Start at the lower corner. To maximize, fill marked axes first up
// to the sum ceiling. To minimize, cover the floor with unmarked axes first.
fn optimum(a: &[Z], b: &[Z], l: &Z, h: &Z, m: &[bool], greatest: bool) -> Option<Z> {
    let base = a.iter().sum::<Z>();
    if l > h || base > *h || b.iter().sum::<Z>() < *l {
        return None;
    }
    let mut value = Z::zero();
    let mut capacity = Z::zero();
    for i in 0..a.len() {
        if a[i] > b[i] {
            return None;
        }
        if m[i] {
            value += &a[i];
        }
        if m[i] == greatest {
            capacity += &b[i] - &a[i];
        }
    }
    Some(
        value
            + if greatest {
                capacity.min(h - base)
            } else {
                (l - base - capacity).max(Z::zero())
            },
    )
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("regions", [lo, hi, l, h, qs @ ..]) = op(e)? else {
        bail!("missing integer region")
    };
    let (("lowers", lower), ("uppers", upper)) = (op(lo)?, op(hi)?) else {
        bail!("missing coordinate bounds")
    };
    let d = lower.len();
    ensure!(
        (2..=8).contains(&d) && upper.len() == d,
        "invalid dimensions"
    );
    let (Some(a), Some(b), Some(l), Some(h)) = (row(lower)?, row(upper)?, integer(l)?, integer(h)?)
    else {
        return Ok(vec![]);
    };
    collect(qs.iter().map(|q| {
        let z = match op(q)? {
            ("population", []) => Some(count(&a, &b, &l, &h)),
            ("position", xs) if xs.len() == d => {
                row(xs)?.and_then(|x| position(&a, &b, &l, &h, &x))
            }
            ("unrank", [r, i]) => {
                let j = axis(i, d)?;
                integer(r)?.and_then(|t| unrank(&a, &b, &l, &h, t, j))
            }
            (tag @ ("least" | "greatest"), xs) => {
                optimum(&a, &b, &l, &h, &mask(xs, d)?, tag == "greatest")
            }
            _ => bail!("invalid region observation"),
        };
        Ok(z.map(|v| Fraction(v, Z::one())))
    }))
}

#[cfg(test)]
mod tests;
