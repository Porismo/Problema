//! Triangular systems over the rationals. Substitute full prefixes into
//! polynomial coefficients, then project the assignments satisfying every row.
use super::*;
use fractions::Fraction;

pub const WORDING: &str = "Choose $x from the distinct values of the last polynomial on rational solutions. Each monic row sets a polynomial in the next coordinate to zero. It lists coefficients from the constant term up to but excluding the leading one. A sparse sum lists terms with coefficient first, then exponents in coordinate order. Row coefficients use only earlier coordinates. Every polynomial under zeros must vanish. An undefined scalar gives no results.";
pub const OPERATORS: &[&str] = &["polysys", "triangular", "monic", "zeros", "sparse", "term"];

type Poly<T> = Vec<(T, Vec<u32>)>;
pub struct System<T> {
    pub rows: Vec<Vec<Poly<T>>>,
    pub zeros: Vec<Poly<T>>,
    pub image: Poly<T>,
}

pub fn parse<T>(e: &V, mut scalar: impl FnMut(&V) -> Result<T>) -> Result<System<T>> {
    let ("polysys", [triangle, constraints, image]) = op(e)? else {
        bail!("expected a triangular system, constraints and image")
    };
    let (("triangular", rows), ("zeros", zeros)) = (op(triangle)?, op(constraints)?) else {
        bail!("expected triangular rows and zero conditions")
    };
    ensure!(rows.len() <= 12 && zeros.len() <= 8, "too many equations");
    let mut poly = |p: &V, n: usize| -> Result<Poly<T>> {
        let Ok(("sparse", ts)) = op(p) else {
            return Ok(vec![(scalar(p)?, vec![])]);
        };
        ensure!(!ts.is_empty() && ts.len() <= 32, "expected 1 to 32 terms");
        collect(ts.iter().map(|t| {
            let ("term", [c, powers @ ..]) = op(t)? else {
                bail!("expected a coefficient and exponents")
            };
            ensure!(powers.len() == n, "expected {n} exponents");
            let k = collect(powers.iter().map(|v| {
                let i = small(v)?;
                ensure!((0..=32).contains(&i), "invalid exponent");
                Ok(i as u32)
            }))?;
            ensure!(k.iter().sum::<u32>() <= 32, "term degree above 32");
            Ok((scalar(c)?, k))
        }))
    };
    let mut branches = 1;
    let rows = collect(rows.iter().enumerate().map(|(i, r)| {
        let ("monic", ps) = op(r)? else {
            bail!("expected a monic equation")
        };
        ensure!((1..=16).contains(&ps.len()), "expected degree 1 to 16");
        branches *= ps.len();
        ensure!(branches <= 64, "degree product exceeds 64");
        collect(ps.iter().map(|p| poly(p, i)))
    }))?;
    let zeros = collect(zeros.iter().map(|p| poly(p, rows.len())))?;
    let image = poly(image, rows.len())?;
    Ok(System { rows, zeros, image })
}

pub fn raw(e: &V) -> Result<String> {
    let mut nodes = 0;
    let s = parse(e, |c| fractions::term(c, 1, &mut nodes))?;
    let poly = |p: &Poly<String>| {
        let terms = p
            .iter()
            .map(|(c, k)| format!("({c}.eval, {k:?})"))
            .collect::<Vec<_>>();
        format!("[{}]", terms.join(", "))
    };
    let list = |ps: &Vec<Poly<String>>| {
        format!("[{}]", ps.iter().map(poly).collect::<Vec<_>>().join(", "))
    };
    let rows = s.rows.iter().map(list).collect::<Vec<_>>().join(", ");
    Ok(format!(
        "(PolySystem.solve (PolySystem.input [{rows}] {} {}))",
        list(&s.zeros),
        poly(&s.image)
    ))
}

pub fn reading(e: &V) -> Result<String> {
    fn read(p: &V) -> Result<String> {
        if let Ok(("sparse", terms)) = op(p) {
            let mut out = vec![];
            for t in terms {
                let ("term", [c, ks @ ..]) = op(t)? else {
                    bail!("expected a sparse term")
                };
                let powers = collect(ks.iter().map(|k| Ok(int(k)?.to_string())))?;
                out.push(format!(
                    "({}, [{}])",
                    reference::fraction(c)?,
                    powers.join(", ")
                ));
            }
            Ok(format!("[{}]", out.join(", ")))
        } else {
            Ok(format!("[({}, [])]", reference::fraction(p)?))
        }
    }
    let ("polysys", [rs, zs, target]) = op(e)? else {
        bail!("missing system")
    };
    let ("triangular", rows) = op(rs)? else {
        bail!("missing equations")
    };
    let mut out = vec![];
    for row in rows {
        let ("monic", cs) = op(row)? else {
            bail!("missing coefficients")
        };
        out.push(format!("[{}]", collect(cs.iter().map(read))?.join(", ")));
    }
    let ("zeros", ps) = op(zs)? else {
        bail!("missing side conditions")
    };
    Ok(format!(
        "(PolySystem.reading (PolySystem.input [{}] [{}] {}))",
        out.join(", "),
        collect(ps.iter().map(read))?.join(", "),
        read(target)?
    ))
}

#[derive(Default)]
struct Budget {
    trials: usize,
    tests: usize,
    terms: usize,
}

fn bounded(q: Fraction) -> Result<Fraction> {
    ensure!(
        q.0.bits() <= 8192 && q.1.bits() <= 8192,
        "polynomial value too large"
    );
    Ok(q)
}

impl Budget {
    fn eval(&mut self, p: &Poly<Fraction>, point: &[Fraction]) -> Result<Fraction> {
        self.terms += p.len();
        ensure!(self.terms <= 1024, "over 1024 term evaluations");
        let mut sum = Fraction(Z::zero(), Z::one());
        for (c, ks) in p {
            let mut t = c.clone();
            for (x, &k) in point.iter().zip(ks) {
                if k != 0 {
                    ensure!(
                        x.0.bits().max(x.1.bits()) * u64::from(k) <= 8192,
                        "power too large"
                    );
                    t = bounded(
                        Fraction::new(t.0 * x.0.pow(k), t.1 * x.1.pow(k))
                            .context("invalid term")?,
                    )?;
                }
            }
            sum = bounded(
                Fraction::new(&sum.0 * &t.1 + &t.0 * &sum.1, sum.1 * t.1).context("invalid sum")?,
            )?;
        }
        Ok(sum)
    }

    fn divisors(&mut self, a: &Z) -> Result<Vec<u32>> {
        let n = a.abs().to_u32().context("divisor search too large")?;
        self.trials += n.isqrt() as usize;
        ensure!(self.trials <= 256, "over 256 divisor trials");
        let mut ds = vec![];
        for i in 1..=n.isqrt() {
            if n.is_multiple_of(i) {
                ds.push(i);
                if n / i != i {
                    ds.push(n / i);
                }
            }
        }
        Ok(ds)
    }

    fn roots(&mut self, row: &[Fraction]) -> Result<Vec<Fraction>> {
        if let [c] = row {
            return Ok(vec![Fraction(-&c.0, c.1.clone())]);
        }
        let d = row.iter().fold(Z::one(), |d, c| d.lcm(&c.1));
        let denominators = self.divisors(&d)?;
        let mut cs = row.iter().map(|c| &c.0 * (&d / &c.1)).collect::<Vec<_>>();
        cs.push(d);
        let low = cs
            .iter()
            .find(|c| !c.is_zero())
            .context("missing leading coefficient")?;
        let numerators = self.divisors(low)?;
        self.tests += (1 + 2 * numerators.len() * denominators.len()) * cs.len();
        ensure!(self.tests <= 1024, "over 1024 root test terms");
        const M: u64 = 2_147_483_647;
        let m_z = Z::from(M);
        let cs_mod_rev: Vec<u64> = cs
            .iter()
            .rev()
            .map(|c| c.mod_floor(&m_z).to_u64().unwrap())
            .collect();
        let mod_zero = |a_m: u64, b_m: u64| -> bool {
            let (mut val, mut pow) = (0u64, 1u64);
            for &c in &cs_mod_rev {
                val = (c * pow + a_m * val) % M;
                pow = (pow * b_m) % M;
            }
            val == 0
        };
        let exact_zero = |num: &Z, den: &Z| -> bool {
            let (mut val, mut pow) = (Z::zero(), Z::one());
            for c in cs.iter().rev() {
                val = c * &pow + num * val;
                pow *= den;
            }
            val.is_zero()
        };
        let mut out = vec![];
        if cs[0].is_zero() {
            out.push(Fraction(Z::zero(), Z::one()));
        }
        for a in numerators {
            let a_m = u64::from(a) % M;
            let neg_a_m = if a_m == 0 { 0 } else { M - a_m };
            for &b in &denominators {
                if a.gcd(&b) != 1 {
                    continue;
                }
                let b_m = u64::from(b) % M;
                let pos_ok = mod_zero(a_m, b_m);
                let neg_ok = mod_zero(neg_a_m, b_m);
                if pos_ok || neg_ok {
                    let (az, bz) = (Z::from(a), Z::from(b));
                    if pos_ok && exact_zero(&az, &bz) {
                        out.push(Fraction(az.clone(), bz.clone()));
                    }
                    if neg_ok {
                        let neg_az = -az;
                        if exact_zero(&neg_az, &bz) {
                            out.push(Fraction(neg_az, bz));
                        }
                    }
                }
            }
        }
        Ok(out)
    }
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let mut defined = true;
    let s = parse(e, |c| match fractions::eval(c)? {
        Some(q) => bounded(q),
        None => {
            defined = false;
            Ok(Fraction(Z::zero(), Z::one()))
        }
    })?;
    if !defined {
        return Ok(vec![]);
    }
    let mut work = Budget::default();
    let mut points = vec![vec![]];
    for row in &s.rows {
        let mut next = vec![];
        for pre in points {
            let cs = collect(row.iter().map(|p| work.eval(p, &pre)))?;
            for x in work.roots(&cs)? {
                let mut xs = pre.clone();
                xs.push(x);
                next.push(xs);
            }
        }
        points = next;
    }
    let mut out = vec![];
    'point: for xs in points {
        for p in &s.zeros {
            if !work.eval(p, &xs)?.0.is_zero() {
                continue 'point;
            }
        }
        out.push(Some(work.eval(&s.image, &xs)?));
    }
    Ok(out)
}

pub fn check_size(e: &V) -> Result<()> {
    values(e).map(|_| ())
}

#[cfg(test)]
mod tests;
