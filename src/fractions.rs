//! Exact, partial rational arithmetic. The untrusted evaluator cancels gcds.
//! The compiled checker uses Lean's Rat and independently deduplicates values.
use super::*;
use model::{Kind, Model};
use std::cmp::Ordering;
use std::sync::{Arc, OnceLock};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fraction(pub Z, pub Z);

impl Ord for Fraction {
    fn cmp(&self, rhs: &Self) -> Ordering {
        (&self.0 * &rhs.1).cmp(&(&rhs.0 * &self.1))
    }
}
impl PartialOrd for Fraction {
    fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> {
        Some(self.cmp(rhs))
    }
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Fraction {
    pub fn new(n: Z, d: Z) -> Option<Self> {
        if d.is_zero() {
            return None;
        }
        if n.is_zero() {
            return Some(Self(Z::zero(), Z::one()));
        }
        if d.is_one() {
            return Some(Self(n, d));
        }
        if let (Some(ni), Some(di)) = (n.to_i64(), d.to_i64())
            && ni != i64::MIN
            && di != i64::MIN
        {
            let g = gcd_u64(ni.unsigned_abs(), di.unsigned_abs()) as i64;
            let (mut nr, mut dr) = (ni / g, di / g);
            if dr < 0 {
                nr = -nr;
                dr = -dr;
            }
            return Some(Self(Z::from(nr), Z::from(dr)));
        }
        let g = n.gcd(&d) * d.signum();
        Some(Self(n / &g, d / g))
    }

    pub fn pair(&self) -> V {
        j!([value(&self.0), value(&self.1)])
    }

    pub fn read(row: &V) -> Result<Self> {
        let [n, d] = array(row)? else {
            bail!("expected a numerator and denominator")
        };
        let (n, d) = (int(n)?, int(d)?);
        ensure!(
            n.bits() <= 8192 && d.bits() <= 8192 && d.is_positive() && n.gcd(&d).is_one(),
            "expected a reduced fraction with positive denominator"
        );
        Ok(Self(n, d))
    }
}

pub fn witness(row: &V) -> Result<String> {
    let Fraction(n, d) = Fraction::read(row)?;
    Ok(format!("(Rat.mk' ({n} : Int) {d} (by decide) (by decide))"))
}

pub fn eval(e: &V) -> Result<Option<Fraction>> {
    if !e.is_array() {
        return Ok(Some(Fraction(int(e)?, Z::one())));
    }
    let (name, args) = op(e)?;
    if let ("when", [test, v]) = (name, args) {
        let (cmp, [a, b]) = op(test)? else {
            bail!("invalid comparison")
        };
        let (Some(x), Some(y)) = (eval(a)?, eval(b)?) else {
            return Ok(None);
        };
        let keep = match cmp {
            "eq" => x == y,
            "ne" => x != y,
            "lt" => x < y,
            "le" => x <= y,
            "gt" => x > y,
            "ge" => x >= y,
            _ => bail!("invalid comparison"),
        };
        return if keep { eval(v) } else { Ok(None) };
    }
    let Some(x) = eval(&e[1])? else {
        return Ok(None);
    };
    if name == "neg" {
        return Ok(Some(Fraction(-x.0, x.1)));
    }
    if name == "abs" {
        return Ok(Some(Fraction(x.0.abs(), x.1)));
    }
    let Some(y) = eval(&e[2])? else {
        return Ok(None);
    };
    let out = match name {
        "add" => {
            ensure!(
                x.0.bits() + y.1.bits() <= 16384 && y.0.bits() + x.1.bits() <= 16384,
                "rational expression value too large"
            );
            Fraction::new(&x.0 * &y.1 + &y.0 * &x.1, &x.1 * &y.1)
        }
        "sub" => {
            ensure!(
                x.0.bits() + y.1.bits() <= 16384 && y.0.bits() + x.1.bits() <= 16384,
                "rational expression value too large"
            );
            Fraction::new(&x.0 * &y.1 - &y.0 * &x.1, &x.1 * &y.1)
        }
        "mul" => {
            ensure!(
                x.0.bits() + y.0.bits() <= 16384 && x.1.bits() + y.1.bits() <= 16384,
                "rational expression value too large"
            );
            Fraction::new(x.0 * y.0, x.1 * y.1)
        }
        "div" => {
            ensure!(
                x.0.bits() + y.1.bits() <= 16384 && x.1.bits() + y.0.bits() <= 16384,
                "rational expression value too large"
            );
            Fraction::new(x.0 * y.1, x.1 * y.0)
        }
        "min" => Some(x.min(y)),
        "max" => Some(x.max(y)),
        _ => bail!("invalid rational operator"),
    };
    if let Some(ref q) = out {
        ensure!(
            q.0.bits() <= 8192 && q.1.bits() <= 8192,
            "rational expression value too large"
        );
    }
    Ok(out)
}

pub fn finite(e: &V) -> bool {
    fragments::find(e).is_some()
}

/// Whether a word names a family.
pub fn known(word: &str) -> bool {
    fragments::named(word).is_some()
}

/// Whether a family can read its arguments.
pub fn readable(e: &V) -> Result<()> {
    (family(e)?.raw)(e).map(drop)
}

/// Whether a family can read its arguments and is small enough.
pub fn check(e: &V) -> Result<()> {
    readable(e)?;
    family(e)?.check_size.map_or(Ok(()), |check| check(e))
}

fn family(e: &V) -> Result<&'static fragments::Family> {
    fragments::find(e).context("expected rational values")
}

pub fn values(e: &V) -> Result<Vec<Fraction>> {
    Ok(distinct((family(e)?.values)(e)?))
}

fn distinct(raw: Vec<Option<Fraction>>) -> Vec<Fraction> {
    let mut seen = Set::new();
    let mut xs = Vec::new();
    for q in raw.into_iter().rev().flatten() {
        if seen.insert(q.clone()) {
            xs.push(q);
        }
    }
    xs.reverse();
    xs
}

pub fn term(e: &V, depth: usize, n: &mut usize) -> Result<String> {
    *n += 1;
    ensure!(depth <= 12 && *n <= 127, "rational expression too large");
    if !e.is_array() {
        integer(e)?;
        return Ok(format!("(Fraction.Term.int {})", number(e)?));
    }
    let mut child = |v| term(v, depth + 1, n);
    Ok(match op(e)? {
        (op @ ("neg" | "abs"), [a]) => format!("(Fraction.Term.{op} {})", child(a)?),
        (op @ ("add" | "sub" | "mul" | "div" | "min" | "max"), [a, b]) => {
            format!("(Fraction.Term.{op} {} {})", child(a)?, child(b)?)
        }
        ("when", [t, v]) => {
            let (cmp @ ("eq" | "ne" | "lt" | "le" | "gt" | "ge"), [a, b]) = op(t)? else {
                bail!("invalid rational guard")
            };
            format!(
                "(Fraction.Term.guard .{cmp} {} {} {})",
                child(a)?,
                child(b)?,
                child(v)?
            )
        }
        _ => bail!("invalid rational expression"),
    })
}

pub fn bound(p: &V) -> Result<String> {
    Ok(format!("{}.eval", term(&p["bound"], 1, &mut 0)?))
}

pub fn criterion(e: &V, b: &str) -> Result<(String, String)> {
    let xs = (family(e)?.raw)(e)?;
    let ys = format!("(Fraction.domain {xs}).values");
    Ok((
        format!("{ys} ≠ [] ∧ {ys}.all (Fraction.upper {b}) = true"),
        format!("Fraction.criterion {xs} {b}"),
    ))
}

// A grid varies the question while keeping the same finite domain. Only
// successful preparation is shared, never a submission or a proof result.
pub struct Prepared {
    expression: V,
    symbolic: bool,
    raw: String,
    #[cfg(feature = "probability")]
    distribution: Option<crate::packs::probability::estimation::Table>,
    values: OnceLock<Vec<Fraction>>,
}

impl Prepared {
    pub fn values(&self) -> Result<&[Fraction]> {
        if let Some(xs) = self.values.get() {
            return Ok(xs);
        }
        #[cfg(feature = "probability")]
        let xs = match &self.distribution {
            Some(table) => distinct(crate::packs::probability::estimation::answers(
                &self.expression,
                table,
            )?),
            None => values(&self.expression)?,
        };
        #[cfg(not(feature = "probability"))]
        let xs = values(&self.expression)?;
        Ok(self.values.get_or_init(|| xs))
    }
}

pub fn model(p: &V, symbolic: bool, cached: &mut Option<Arc<Prepared>>) -> Result<Model> {
    let q = string(&p["ask"])?;
    if q == "prove-le" {
        fields(p, &["where", "ask", "bound"])?;
    } else {
        fields(p, &["where", "ask"])?;
    }
    let e = &p["where"];
    if cached
        .as_ref()
        .is_none_or(|prev| prev.symbolic != symbolic || prev.expression != *e)
    {
        let f = family(e)?;
        let raw = (f.raw)(e)?;
        let precomputed = OnceLock::new();
        #[cfg(feature = "probability")]
        let distribution = if symbolic {
            None
        } else if e[0] == "estimation" {
            // Only its table shows the size, and a large one takes seconds.
            // Keep it for the values.
            Some(crate::packs::probability::estimation::table(&e[1], &mut 0)?)
        } else {
            if let Some(check) = f.check_size {
                // Built-in families' `check_size` validates by evaluating `values(e)`.
                // Compute once and cache in `Prepared.values` instead of solving twice (Law 6).
                if fragments::builtin_named(f.tag).is_some() {
                    let xs = distinct((f.values)(e)?);
                    let _ = precomputed.set(xs);
                } else {
                    check(e)?;
                }
            }
            None
        };
        #[cfg(not(feature = "probability"))]
        if !symbolic && let Some(check) = f.check_size {
            if fragments::builtin_named(f.tag).is_some() {
                let xs = distinct((f.values)(e)?);
                let _ = precomputed.set(xs);
            } else {
                check(e)?;
            }
        }
        *cached = Some(Arc::new(Prepared {
            expression: e.clone(),
            symbolic,
            raw,
            #[cfg(feature = "probability")]
            distribution,
            values: precomputed,
        }));
    }
    let raw = &cached.as_ref().unwrap().raw;
    let mut defs = format!("def solutions := Fraction.domain {raw}\n");
    let (query, stmt) = match q {
        "one" | "unique" | "all" | "count" => {
            (format!(".{q}"), format!("(Ask.{q} solutions.holds)"))
        }
        "classify" => (
            ".classify".into(),
            "(Domain.classify solutions.holds)".into(),
        ),
        "min" | "max" => {
            let sign = if q == "min" { "" } else { "-" };
            defs += &format!("def cost (x : Rat) := {sign}x\n");
            (
                format!("(.{q} (fun x => x))"),
                "(Ask.optimize solutions.holds cost)".into(),
            )
        }
        "prove-le" => {
            defs += &format!("def claim := Fraction.upper {}\n", bound(p)?);
            (
                "(.prove (fun x => claim x = true))".into(),
                "(Ask.prove (∀ x, solutions.holds x → claim x = true))".into(),
            )
        }
        _ => bail!("unknown rational question"),
    };
    defs += &format!("def compiled := Meaning.mk (X := Rat) none solutions.holds {query}\n");
    Ok(Model {
        kind: Kind::Rational,
        rational: cached.clone(),
        defs,
        stmt,
        sets: None,
        vars: Map::new(),
        axes: vec![],
        volume: op(&p["where"])?.1.len().max(1),
        general: None,
    })
}

// Moments, regression and projections share the same aligned, partial column grammar.
#[cfg(any(feature = "analysis", feature = "probability"))]
pub fn terms(xs: &[V], len: usize, size: &mut usize) -> Result<String> {
    ensure!(xs.len() == len, "one value required per outcome");
    let mut nodes = 0;
    let ts = collect(xs.iter().map(|x| term(x, 1, &mut nodes)))?;
    *size += nodes;
    ensure!(*size <= 256, "weighted expressions too large");
    Ok(format!("([{}].map Fraction.Term.eval)", ts.join(", ")))
}

fn bounded_ratio(a: Z, b: Z) -> Result<Fraction> {
    let x = Fraction::new(a, b).context("zero pivot")?;
    ensure!(
        x.0.bits() <= 8192 && x.1.bits() <= 8192,
        "linear system value too large"
    );
    Ok(x)
}

fn subtract_scaled(x: &Fraction, c: &Fraction, y: &Fraction) -> Result<Fraction> {
    let d = &c.1 * &y.1;
    bounded_ratio(&x.0 * &d - &c.0 * &y.0 * &x.1, &x.1 * d)
}

/// Fraction-free Bareiss (1968) Gauss-Jordan elimination over cleared integer rows.
/// Returns `Ok(Some((pivots, rank)))` on success, or `Ok(None)` if cleared integers exceed
/// the fast-path bit budget (in which case the caller falls back to rational Gauss-Jordan).
fn reduce_bareiss(
    rows: &mut [Vec<Fraction>],
    n: usize,
) -> Result<Option<(Vec<Option<usize>>, usize)>> {
    const BAREISS_BITS: u64 = 16384;
    let m = rows.len();
    let cols = n + 1;
    let mut a = vec![Z::zero(); m * cols];
    for (i, row) in rows.iter().enumerate() {
        let mut scale = Z::one();
        for q in row {
            if !q.0.is_zero() && !q.1.is_one() {
                scale = scale.lcm(&q.1);
                if scale.bits() > BAREISS_BITS {
                    return Ok(None);
                }
            }
        }
        let base = i * cols;
        for (c, q) in row.iter().enumerate() {
            if !q.0.is_zero() {
                let v = if q.1 == scale {
                    q.0.clone()
                } else {
                    &q.0 * (&scale / &q.1)
                };
                if v.bits() > BAREISS_BITS {
                    return Ok(None);
                }
                a[base + c] = v;
            }
        }
    }

    let mut pivots = vec![None; n];
    let mut rank = 0usize;
    let mut prev_pivot = Z::one();
    for (j, slot) in pivots.iter_mut().enumerate() {
        let col = j + 1;
        let Some(p) = (rank..m).find(|&r| !a[r * cols + col].is_zero()) else {
            continue;
        };
        if p != rank {
            for c in 0..cols {
                a.swap(p * cols + c, rank * cols + c);
            }
        }
        let piv = a[rank * cols + col].clone();
        let unit_prev = prev_pivot.is_one();
        for i in 0..m {
            if i == rank {
                continue;
            }
            let f = a[i * cols + col].clone();
            let f_zero = f.is_zero();
            if f_zero && piv == prev_pivot {
                continue;
            }
            let row_i = i * cols;
            let row_r = rank * cols;
            for c in 0..cols {
                if c == col {
                    a[row_i + c] = Z::zero();
                    continue;
                }
                let x = &a[row_i + c];
                let y = &a[row_r + c];
                let num = if f_zero || y.is_zero() {
                    if x.is_zero() {
                        continue;
                    }
                    &piv * x
                } else if x.is_zero() {
                    -(&f * y)
                } else {
                    &piv * x - &f * y
                };
                let next = if unit_prev { num } else { num / &prev_pivot };
                if next.bits() > BAREISS_BITS {
                    return Ok(None);
                }
                a[row_i + c] = next;
            }
        }
        prev_pivot = piv;
        *slot = Some(rank);
        rank += 1;
    }

    let mut reduced = Vec::with_capacity(m);
    for i in 0..m {
        let base = i * cols;
        let mut row = Vec::with_capacity(cols);
        for c in 0..cols {
            let v = &a[base + c];
            if v.is_zero() {
                row.push(Fraction(Z::zero(), Z::one()));
            } else {
                row.push(bounded_ratio(v.clone(), prev_pivot.clone())?);
            }
        }
        reduced.push(row);
    }
    for (dst, src) in rows.iter_mut().zip(reduced) {
        *dst = src;
    }
    Ok(Some((pivots, rank)))
}

/// Reduce the augmented rational system `[b | A]` in place by exact Gauss-Jordan elimination.
/// Uses fraction-free Bareiss elimination (Law 8) first, falling back to rational elimination
/// only if intermediate cleared integers exceed `16384` bits.
pub fn reduce(rows: &mut [Vec<Fraction>], n: usize) -> Result<(Vec<Option<usize>>, usize)> {
    if let Some(res) = reduce_bareiss(rows, n)? {
        return Ok(res);
    }
    let mut pivots = vec![None; n];
    let mut rank = 0;
    for (j, slot) in pivots.iter_mut().enumerate() {
        let Some(p) = (rank..rows.len()).find(|&r| !rows[r][j + 1].0.is_zero()) else {
            continue;
        };
        rows.swap(p, rank);
        let divisor = rows[rank][j + 1].clone();
        for v in &mut rows[rank] {
            if !v.0.is_zero() {
                *v = bounded_ratio(&v.0 * &divisor.1, &v.1 * &divisor.0)?;
            }
        }
        let pivot = rows[rank].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i == rank || row[j + 1].0.is_zero() {
                continue;
            }
            let factor = row[j + 1].clone();
            for (x, y) in row.iter_mut().zip(&pivot) {
                if !y.0.is_zero() {
                    *x = subtract_scaled(x, &factor, y)?;
                }
            }
        }
        *slot = Some(rank);
        rank += 1;
    }
    Ok((pivots, rank))
}
