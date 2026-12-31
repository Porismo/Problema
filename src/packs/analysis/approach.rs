//! Finite limits on the rational line. Rust compares formal derivatives
//! at the point. Lean translates the origin and cancels common factors.
use super::*;
use fractions::Fraction;

pub const WORDING: &str = "Choose $x from the distinct finite limits on the rational line. Each query gives the point, then one formula or a left and right pair. A values list starts with the constant coefficient. Use over to divide polynomials. The leftlimit and rightlimit queries use only the indicated side. A limit requires both sides to agree. Required coefficients must be defined and denominators must be nonzero sufficiently close to the point on the requested side, excluding the point itself.";
pub const OPERATORS: &[&str] = &["approach", "limit", "leftlimit", "rightlimit"];

pub fn raw(e: &V) -> Result<String> {
    let ("approach", qs) = op(e)? else {
        bail!("expected limit queries")
    };
    ensure!(qs.len() <= 32, "at most 32 limits");
    let (mut nodes, mut work) = (0, 0);
    let mut queries = Vec::new();
    for q in qs {
        let (name, [a, fs @ ..]) = op(q)? else {
            bail!("missing limit point")
        };
        let side = match name {
            "limit" => "both",
            "leftlimit" => "left",
            "rightlimit" => "right",
            _ => bail!("invalid direction"),
        };
        let before = nodes;
        let x = fractions::term(a, 1, &mut nodes)?;
        let cost = nodes - before;
        let mut polynomial = |p| -> Result<String> {
            let ("values", cs) = op(p)? else {
                bail!("expected polynomial coefficients")
            };
            let n = cs.len();
            ensure!(n <= 17, "degree above 16");
            let degree = n.saturating_sub(1);
            work += n * degree / 2;
            ensure!(work <= 512 && degree * cost <= 48, "limit shift too large");
            let terms = collect(cs.iter().map(|c| fractions::term(c, 1, &mut nodes)))?;
            Ok(format!("([{}].map Fraction.Term.eval)", terms.join(", ")))
        };
        let mut branch = |f| -> Result<String> {
            Ok(match op(f)? {
                ("values", _) => format!("⟨{}, [some 1]⟩", polynomial(f)?),
                ("over", [p, q]) => format!("⟨{}, {}⟩", polynomial(p)?, polynomial(q)?),
                _ => bail!("invalid limit formula"),
            })
        };
        let formula = match fs {
            [f] => format!(".single {}", branch(f)?),
            [l, r] => format!(".split {} {}", branch(l)?, branch(r)?),
            _ => bail!("expected a formula or a pair of branches"),
        };
        queries.push(format!("⟨.{side}, {x}.eval, {formula}⟩"));
    }
    Ok(format!("(FunctionLimit.solve [{}])", queries.join(", ")))
}

pub fn reading(e: &V) -> Result<String> {
    fn formula(v: &V) -> Result<String> {
        let column = |p| reference::column(p, "values");
        Ok(match op(v)? {
            ("over", [a, b]) => format!("⟨{}, {}⟩", column(a)?, column(b)?),
            ("values", _) => format!("⟨{}, [some 1]⟩", column(v)?),
            _ => bail!("unknown branch"),
        })
    }
    let ("approach", items) = op(e)? else {
        bail!("expected limits")
    };
    let mut rows = vec![];
    for item in items {
        let (dir, args) = op(item)?;
        let (point, f) = match args {
            [a, l, r] => (a, format!(".split {} {}", formula(l)?, formula(r)?)),
            [a, g] => (a, format!(".single {}", formula(g)?)),
            _ => bail!("invalid limit query"),
        };
        let s = match dir {
            "leftlimit" => ".left",
            "rightlimit" => ".right",
            "limit" => ".both",
            _ => bail!("invalid limit side"),
        };
        rows.push(format!("⟨{s}, {}, {f}⟩", reference::fraction(point)?));
    }
    Ok(format!("(FunctionLimit.reading [{}])", rows.join(", ")))
}

fn coefficients(v: &V) -> Result<Option<Vec<Fraction>>> {
    let ("values", cs) = op(v)? else {
        bail!("expected polynomial")
    };
    cs.iter().map(fractions::eval).collect()
}

fn horner_int(cs: &[Z], num: &Z, den: &Z) -> Z {
    let (mut val, mut pow) = (Z::zero(), Z::one());
    for c in cs.iter().rev() {
        val = c * &pow + num * val;
        pow *= den;
    }
    val
}

fn deriv_int(cs: Vec<Z>) -> Vec<Z> {
    cs.into_iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| c * i)
        .collect()
}

// Clear denominators once and evaluate derivatives in Z[x] with O(d) Horner.
pub(crate) fn eval_ratio(p: &[Fraction], q: &[Fraction], a: &Fraction) -> Result<Option<Fraction>> {
    let dp = p.iter().fold(Z::one(), |d, c| d.lcm(&c.1));
    let dq = q.iter().fold(Z::one(), |d, c| d.lcm(&c.1));
    let mut p_int: Vec<Z> = p.iter().map(|c| &c.0 * (&dp / &c.1)).collect();
    let mut q_int: Vec<Z> = q.iter().map(|c| &c.0 * (&dq / &c.1)).collect();
    while !q_int.is_empty() {
        let vp = horner_int(&p_int, &a.0, &a.1);
        let vq = horner_int(&q_int, &a.0, &a.1);
        if !vp.is_zero() || !vq.is_zero() {
            if vq.is_zero() {
                return Ok(None);
            }
            if vp.is_zero() {
                return Ok(Some(Fraction(Z::zero(), Z::one())));
            }
            let p_deg = p_int.len() - 1;
            let q_deg = q_int.len() - 1;
            let (mut num, mut den) = (vp * &dq, vq * &dp);
            if p_deg > q_deg {
                den *= a.1.pow((p_deg - q_deg) as u32);
            } else if q_deg > p_deg {
                num *= a.1.pow((q_deg - p_deg) as u32);
            }
            let r = Fraction::new(num, den);
            if let Some(v) = &r {
                ensure!(v.0.bits() <= 8192 && v.1.bits() <= 8192, "limit too large");
            }
            return Ok(r);
        }
        p_int = deriv_int(p_int);
        q_int = deriv_int(q_int);
    }
    Ok(None)
}

// The first order for which either derivative is nonzero decides the
// limit. Equal orders cancel the same factorial in the quotient.
pub(crate) fn branch(v: &V, a: &Fraction) -> Result<Option<Fraction>> {
    let (p, q) = match op(v)? {
        ("values", _) => (coefficients(v)?, Some(vec![Fraction(Z::one(), Z::one())])),
        ("over", [u, w]) => (coefficients(u)?, coefficients(w)?),
        _ => bail!("expected rational function"),
    };
    let (Some(p), Some(q)) = (p, q) else {
        return Ok(None);
    };
    eval_ratio(&p, &q, a)
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("approach", qs) = op(e)? else {
        bail!("expected limits")
    };
    collect(qs.iter().map(|v| {
        let (side, [point, fs @ ..]) = op(v)? else {
            bail!("missing point")
        };
        let Some(a) = fractions::eval(point)? else {
            return Ok(None);
        };
        match (side, fs) {
            ("limit" | "leftlimit" | "rightlimit", [f])
            | ("leftlimit", [f, _])
            | ("rightlimit", [_, f]) => branch(f, &a),
            ("limit", [l, r]) => {
                let x = branch(l, &a)?;
                Ok(if x == branch(r, &a)? { x } else { None })
            }
            _ => bail!("invalid limit"),
        }
    }))
}

#[cfg(test)]
mod tests;
