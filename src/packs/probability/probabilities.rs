//! A finite weighted space with zero-based outcome indices. Compile events
//! to predicates for Lean. The candidate solver uses masks over the outcomes.
use super::*;
use fractions::Fraction;

pub use reference::probabilities as reading;
pub const WORDING: &str = "Choose $x from distinct defined probabilities and independence indicators (1 if true, 0 if false). Weights must be defined and nonnegative. Conditioning requires positive mass.";
pub const OPERATORS: &[&str] = &["probabilities", "chance", "independent", "event"];

fn event(e: &V, len: usize, depth: usize, size: &mut usize) -> Result<String> {
    *size += 1;
    ensure!(depth <= 12 && *size <= 127, "event expression too large");
    let mut child = |v| event(v, len, depth + 1, size);
    Ok(match op(e)? {
        ("event", ids) => {
            ensure!(ids.len() <= 64, "too many event indices");
            let indices = collect(ids.iter().map(|x| {
                let i = x.as_u64().context("expected a fixed outcome index")?;
                ensure!(i < len as u64, "outcome index outside the space");
                Ok(i.to_string())
            }))?;
            format!("(fun i => decide (i ∈ [{}]))", indices.join(", "))
        }
        ("full", []) => "Probability.whole".into(),
        ("intersection", [a, b]) => format!("(Probability.meet {} {})", child(a)?, child(b)?),
        ("union", [a, b]) => format!("(fun i => {} i || {} i)", child(a)?, child(b)?),
        ("difference", [a, b]) => format!("(fun i => {} i && !({} i))", child(a)?, child(b)?),
        ("complement", [a]) => format!("(fun i => !({} i))", child(a)?),
        _ => bail!("invalid event"),
    })
}

pub fn raw(e: &V) -> Result<String> {
    let ("probabilities", [space, qs @ ..]) = op(e)? else {
        bail!("expected a weighted space")
    };
    let ("weights", ws) = op(space)? else {
        bail!("expected weights")
    };
    ensure!(
        ws.len() <= 64 && qs.len() <= 64,
        "at most 64 outcomes and 64 queries"
    );
    let mut size = 0;
    let weights = collect(
        ws.iter()
            .map(|v| Ok(format!("{}.eval", fractions::term(v, 1, &mut size)?))),
    )?;
    let queries = collect(qs.iter().map(|q| {
        size += 1;
        let mut pred = |x| event(x, ws.len(), 1, &mut size);
        let (name, args) = op(q)?;
        let (request, condition) = match (name, args) {
            ("chance", [a, tail @ ..]) => (format!("chance {}", pred(a)?), tail),
            ("independent", [a, b, tail @ ..]) => {
                (format!("independent {} {}", pred(a)?, pred(b)?), tail)
            }
            _ => bail!("invalid probability query"),
        };
        let given = match condition {
            [] => "Probability.whole".into(),
            [g] => pred(g)?,
            _ => bail!("expected at most one conditioning event"),
        };
        Ok(format!("(.{request} {given})"))
    }))?;
    Ok(format!(
        "(Probability.solve [{}] [{}])",
        weights.join(", "),
        queries.join(", ")
    ))
}

pub fn mask(e: &V) -> Result<u64> {
    Ok(match op(e)? {
        ("event", ids) => {
            let mut bits = 0;
            for x in ids {
                let i = x
                    .as_u64()
                    .filter(|&i| i < 64)
                    .context("invalid outcome index")?;
                bits |= 1u64 << i;
            }
            bits
        }
        ("full", []) => u64::MAX,
        ("union", [a, b]) => mask(a)? | mask(b)?,
        ("intersection", [a, b]) => mask(a)? & mask(b)?,
        ("difference", [a, b]) => mask(a)? & !mask(b)?,
        ("complement", [a]) => !mask(a)?,
        _ => bail!("invalid event"),
    })
}

fn mass(weights: &[Z], full: u64, bits: u64) -> Z {
    let mut sum = Z::zero();
    let mut m = bits & full;
    while m != 0 {
        let i = m.trailing_zeros() as usize;
        sum += &weights[i];
        m &= m - 1;
    }
    sum
}

fn query(ws: &[Z], full: u64, q: &V) -> Result<Option<Fraction>> {
    let (a, b, g) = match op(q)? {
        ("chance", [a]) => (a, None, None),
        ("chance", [a, g]) => (a, None, Some(g)),
        ("independent", [a, b]) => (a, Some(b), None),
        ("independent", [a, b, g]) => (a, Some(b), Some(g)),
        _ => bail!("invalid probability query"),
    };
    let given = g.map(mask).transpose()?.unwrap_or(u64::MAX);
    let total = mass(ws, full, given);
    if total.is_zero() {
        return Ok(None);
    }
    let left = mask(a)? & given;
    let x = mass(ws, full, left);
    if let Some(b) = b {
        let right = mask(b)? & given;
        let y = mass(ws, full, right);
        let z = mass(ws, full, left & right);
        let independent = z * total == x * y;
        Ok(Some(Fraction(Z::from(independent), Z::one())))
    } else {
        Ok(Fraction::new(x, total))
    }
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let [space, qs @ ..] = op(e)?.1 else {
        bail!("expected weights")
    };
    let mut raw = Vec::new();
    let mut den = Z::one();
    for v in op(space)?.1 {
        let Some(w) = fractions::eval(v)?.filter(|x| !x.0.is_negative()) else {
            return Ok(vec![]);
        };
        den = den.lcm(&w.1);
        raw.push(w);
    }
    let full = if raw.len() == 64 {
        u64::MAX
    } else {
        (1u64 << raw.len()) - 1
    };
    let weights: Vec<Z> = raw.into_iter().map(|w| w.0 * (&den / w.1)).collect();
    collect(qs.iter().map(|q| query(&weights, full, q)))
}
