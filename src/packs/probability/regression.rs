//! Exact affine least squares. The untrusted candidate uses integer
//! determinants for one predictor and exact elimination for several.
//! Only quantities common to all minimizing fits survive.
use super::*;
use fractions::Fraction;

pub use reference::regression as reading;
pub const WORDING: &str = "Fit an affine line by weighted least squares. Choose $x from distinct defined results shared by every minimizing line. Weights must be defined and nonnegative with positive total. Both measurements must be defined at every positive weight.";
/// The opening for several predictors.
pub const DESIGN: &str = "Fit an affine function of the listed predictors by weighted least squares. Choose $x from distinct defined results shared by every minimizing fit. Coefficient j multiplies the j-th listed predictor. Weights must be defined and nonnegative with positive total. Every measurement must be defined at every positive weight.";
pub const OPERATORS: &[&str] = &[
    "regression",
    "predictors",
    "coefficient",
    "slope",
    "intercept",
    "predict",
    "residual",
    "mse",
    "rss",
    "rsquared",
];

/// Several predictors share the response, weights and size limits.
pub const PREDICTORS: usize = 8;

pub fn several(e: &V) -> bool {
    e[2][0] == "predictors"
}

pub fn raw(e: &V) -> Result<String> {
    let ("regression", [space, x, y, qs @ ..]) = op(e)? else {
        bail!("expected weights, predictor and response")
    };
    if x[0] == "predictors" {
        return design(space, x, y, qs);
    }
    let (("weights", ws), ("values", xs), ("values", ys)) = (op(space)?, op(x)?, op(y)?) else {
        bail!("expected weights and two value columns")
    };
    ensure!(
        ws.len() <= 64 && qs.len() <= 64,
        "at most 64 observations and 64 queries"
    );
    let mut size = 0;
    let columns = collect([ws, xs, ys].map(|vs| moments::terms(vs, ws.len(), &mut size)))?;
    let mut arg = |v| {
        let mut nodes = 0;
        let term = fractions::term(v, 1, &mut nodes)?;
        size += nodes;
        ensure!(size <= 256, "regression expressions too large");
        Ok(format!("{term}.eval"))
    };
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            (name @ ("slope" | "intercept" | "mse" | "rss" | "rsquared"), []) => format!(".{name}"),
            ("predict", [x]) => format!("(.predict {})", arg(x)?),
            ("residual", [x, y]) => format!("(.residual {} {})", arg(x)?, arg(y)?),
            _ => bail!("invalid regression query"),
        })
    }))?;
    Ok(format!(
        "(Regression.solve {} [{}])",
        columns.join(" "),
        queries.join(", ")
    ))
}

fn difference(a: &Fraction, b: &Fraction) -> Fraction {
    Fraction::new(&a.0 * &b.1 - &b.0 * &a.1, &a.1 * &b.1).expect("positive denominators")
}

struct Fit {
    mx: Fraction,
    my: Fraction,
    slope: Option<Fraction>,
    mse: Fraction,
    rss: Fraction,
    rsquared: Option<Fraction>,
}

impl Fit {
    fn predict(&self, t: &Fraction) -> Option<Fraction> {
        let Some(b) = &self.slope else {
            // Every slope is optimal. All lines meet at the weighted means.
            return (t == &self.mx).then(|| self.my.clone());
        };
        let offset = difference(&self.mx, t);
        let adjustment = Fraction::new(&b.0 * offset.0, &b.1 * offset.1)?;
        Some(difference(&self.my, &adjustment))
    }

    fn query(&self, q: &V) -> Result<Option<Fraction>> {
        Ok(match op(q)? {
            ("slope", []) => self.slope.clone(),
            ("intercept", []) => self.predict(&Fraction(Z::zero(), Z::one())),
            ("predict", [t]) => fractions::eval(t)?.and_then(|v| self.predict(&v)),
            ("residual", [t, y]) => {
                let (Some(p), Some(v)) = (
                    fractions::eval(t)?.and_then(|v| self.predict(&v)),
                    fractions::eval(y)?,
                ) else {
                    return Ok(None);
                };
                Some(difference(&v, &p))
            }
            ("mse", []) => Some(self.mse.clone()),
            ("rss", []) => Some(self.rss.clone()),
            ("rsquared", []) => self.rsquared.clone(),
            _ => bail!("invalid regression query"),
        })
    }
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    if several(e) {
        return design_values(e);
    }
    let [space, x, y, qs @ ..] = op(e)?.1 else {
        bail!("missing regression data")
    };
    let Some(w) = moments::weights(space)? else {
        return Ok(vec![]);
    };
    let (Some((xs, dx)), Some((ys, dy))) = (
        moments::column(x, &w.entries)?,
        moments::column(y, &w.entries)?,
    ) else {
        return Ok(vec![]);
    };
    let total = &w.total;
    let sum = |a: &[Z]| w.entries.iter().zip(a).map(|(w, x)| w * x).sum::<Z>();
    let cross = |a: &[Z], b: &[Z]| {
        total
            * w.entries
                .iter()
                .zip(a)
                .zip(b)
                .map(|((w, x), y)| w * x * y)
                .sum::<Z>()
    };
    let (sx, sy) = (sum(&xs), sum(&ys));
    let xx = cross(&xs, &xs) - &sx * &sx;
    let yy = cross(&ys, &ys) - &sy * &sy;
    let xy = cross(&xs, &ys) - &sx * &sy;
    let slope = Fraction::new(&xy * &dx, &xx * &dy);
    // Loss is Var(Y) minus the explained variance. A constant predictor
    // explains nothing, but still has a well-defined minimum loss.
    let scale = if xx.is_zero() { Z::one() } else { xx };
    let residual = &scale * &yy - &xy * &xy;
    let denom = &scale * total * &dy * &dy;
    let fit = Fit {
        mx: Fraction::new(sx, total * dx).context("invalid predictor mean")?,
        my: Fraction::new(sy, total * dy).context("invalid response mean")?,
        slope,
        mse: Fraction::new(residual.clone(), &denom * total)
            .context("invalid mean squared error")?,
        rss: Fraction::new(residual, denom * w.denominator)
            .context("invalid weighted residual sum")?,
        rsquared: Fraction::new(&xy * &xy, scale * yy),
    };
    collect(qs.iter().map(|q| fit.query(q)))
}

// A design keeps one column per predictor. Coefficient 0 is the intercept.
fn design(space: &V, x: &V, y: &V, qs: &[V]) -> Result<String> {
    let (("weights", ws), ("predictors", cols), ("values", ys)) = (op(space)?, op(x)?, op(y)?)
    else {
        bail!("expected weights, predictor columns and a response")
    };
    let k = cols.len();
    ensure!(
        (1..=PREDICTORS).contains(&k),
        "between one and {PREDICTORS} predictors"
    );
    ensure!(
        ws.len() <= 64 && qs.len() <= 64,
        "at most 64 observations and 64 queries"
    );
    let mut size = 0;
    let mut column = |vs: &[V]| -> Result<String> {
        ensure!(vs.len() == ws.len(), "one value required per outcome");
        let mut nodes = 0;
        let ts = collect(vs.iter().map(|v| fractions::term(v, 1, &mut nodes)))?;
        size += nodes;
        ensure!(size <= 1024, "regression expressions too large");
        Ok(format!("([{}].map Fraction.Term.eval)", ts.join(", ")))
    };
    let weights = column(ws)?;
    let columns = collect(cols.iter().map(|c| {
        let ("values", xs) = op(c)? else {
            bail!("expected a predictor column")
        };
        column(xs)
    }))?;
    let response = column(ys)?;
    let mut arg = |v: &V| -> Result<String> {
        let mut nodes = 0;
        let term = fractions::term(v, 1, &mut nodes)?;
        size += nodes;
        ensure!(size <= 1024, "regression expressions too large");
        Ok(format!("{term}.eval"))
    };
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("intercept", []) => "(.coefficient 0)".into(),
            ("coefficient", [j]) => format!("(.coefficient {})", index(j, k)?),
            ("predict", ts) if ts.len() == k => {
                format!(
                    "(.predict [{}])",
                    collect(ts.iter().map(&mut arg))?.join(", ")
                )
            }
            ("residual", [ts @ .., v]) if ts.len() == k => format!(
                "(.residual [{}] {})",
                collect(ts.iter().map(&mut arg))?.join(", "),
                arg(v)?
            ),
            (name @ ("mse" | "rss" | "rsquared"), []) => format!(".{name}"),
            _ => bail!("invalid regression query"),
        })
    }))?;
    Ok(format!(
        "(LeastSquares.solve {weights} [{}] {response} [{}])",
        columns.join(", "),
        queries.join(", ")
    ))
}

/// A coefficient names one predictor by its position, starting at 1.
pub fn index(j: &V, k: usize) -> Result<usize> {
    let j = j.as_u64().context("expected a predictor position")? as usize;
    ensure!((1..=k).contains(&j), "no such predictor");
    Ok(j)
}

fn sum(a: &Fraction, b: &Fraction) -> Fraction {
    Fraction::new(&a.0 * &b.1 + &b.0 * &a.1, &a.1 * &b.1).expect("positive denominators")
}
fn times(a: &Fraction, b: &Fraction) -> Fraction {
    Fraction::new(&a.0 * &b.0, &a.1 * &b.1).expect("positive denominators")
}
fn zero() -> Fraction {
    Fraction(Z::zero(), Z::one())
}
fn inner(a: &[Fraction], b: &[Fraction]) -> Fraction {
    a.iter()
        .zip(b)
        .fold(zero(), |s, (x, y)| sum(&s, &times(x, y)))
}

struct Design {
    n: usize,
    rank: usize,
    pivots: Vec<Option<usize>>,
    free_cols: Vec<usize>,
    /// RREF rows of the normal matrix `G = X^T W X` (columns 1..=n).
    rref: Vec<Vec<Fraction>>,
    coefficients: Vec<Fraction>,
    mse: Fraction,
    rss: Fraction,
    rsquared: Option<Fraction>,
}

impl Design {
    // A linear result is shared by every minimizer iff its gradient lies in
    // rowspace(X_support) = rowspace(X^T W X). Checked directly against the
    // precomputed RREF of G in O(r*(n - r)) (and O(1) when full rank).
    fn shared(&self, g: &[Fraction]) -> bool {
        if self.rank == self.n {
            return true;
        }
        for &k in &self.free_cols {
            let mut expected = zero();
            for (j, slot) in self.pivots.iter().enumerate() {
                if let Some(r) = *slot
                    && !g[j].0.is_zero()
                    && !self.rref[r][k + 1].0.is_zero()
                {
                    expected = sum(&expected, &times(&g[j], &self.rref[r][k + 1]));
                }
            }
            if g[k] != expected {
                return false;
            }
        }
        true
    }

    fn shared_unit(&self, j: usize) -> bool {
        if self.rank == self.n {
            return true;
        }
        let Some(r) = self.pivots[j] else {
            return false;
        };
        self.free_cols
            .iter()
            .all(|&k| self.rref[r][k + 1].0.is_zero())
    }

    fn point(&self, ts: &[V]) -> Result<Option<Vec<Fraction>>> {
        let mut g = vec![Fraction(Z::one(), Z::one())];
        for t in ts {
            let Some(v) = fractions::eval(t)? else {
                return Ok(None);
            };
            g.push(v);
        }
        Ok(self.shared(&g).then_some(g))
    }

    fn query(&self, q: &V) -> Result<Option<Fraction>> {
        Ok(match op(q)? {
            ("intercept", []) => self.shared_unit(0).then(|| self.coefficients[0].clone()),
            ("coefficient", [j]) => {
                let j = index(j, self.n - 1)?;
                self.shared_unit(j).then(|| self.coefficients[j].clone())
            }
            ("predict", ts) => self.point(ts)?.map(|g| inner(&g, &self.coefficients)),
            ("residual", [ts @ .., v]) => {
                let (Some(g), Some(v)) = (self.point(ts)?, fractions::eval(v)?) else {
                    return Ok(None);
                };
                Some(difference(&v, &inner(&g, &self.coefficients)))
            }
            ("mse", []) => Some(self.mse.clone()),
            ("rss", []) => Some(self.rss.clone()),
            ("rsquared", []) => self.rsquared.clone(),
            _ => bail!("invalid regression query"),
        })
    }
}

// Solve the normal equations by elimination and keep any solution. Every
// minimizer has the same fitted values on the positive support.
fn fit_design(space: &V, cols: &[V], y: &V) -> Result<Option<Design>> {
    let Some(w) = moments::weights(space)? else {
        return Ok(None);
    };
    let scale = Fraction::new(Z::one(), w.denominator.clone()).context("invalid weights")?;
    let weights: Vec<Fraction> = w
        .entries
        .iter()
        .map(|e| times(&Fraction(e.clone(), Z::one()), &scale))
        .collect();
    let read = |v: &V| -> Result<Option<Vec<Fraction>>> {
        let Some((xs, d)) = moments::column(v, &w.entries)? else {
            return Ok(None);
        };
        Ok(Some(
            xs.into_iter()
                .map(|x| Fraction::new(x, d.clone()).expect("positive denominator"))
                .collect(),
        ))
    };
    let mut columns = vec![];
    for c in cols {
        let Some(xs) = read(c)? else {
            return Ok(None);
        };
        columns.push(xs);
    }
    let Some(ys) = read(y)? else {
        return Ok(None);
    };
    let n = cols.len() + 1;
    let row = |i: usize| -> Vec<Fraction> {
        [Fraction(Z::one(), Z::one())]
            .into_iter()
            .chain(columns.iter().map(|c| c[i].clone()))
            .collect()
    };
    let m = weights.len();
    // Build the symmetric augmented normal equations [h | G], upper triangle only.
    let mut normal = vec![vec![zero(); n + 1]; n];
    for i in (0..m).filter(|&i| !weights[i].0.is_zero()) {
        let z = row(i);
        for (l, eq) in normal.iter_mut().enumerate() {
            let wz = times(&weights[i], &z[l]);
            eq[0] = sum(&eq[0], &times(&wz, &ys[i]));
            for (j, zj) in z.iter().enumerate().skip(l) {
                eq[j + 1] = sum(&eq[j + 1], &times(&wz, zj));
            }
        }
    }
    for l in 0..n {
        for j in (l + 1)..n {
            normal[j][l + 1] = normal[l][j + 1].clone();
        }
    }
    let (pivots, rank) = fractions::reduce(&mut normal, n)?;
    let free_cols: Vec<usize> = (0..n).filter(|&j| pivots[j].is_none()).collect();
    let coefficients: Vec<Fraction> = pivots
        .iter()
        .map(|p| p.map_or_else(zero, |r| normal[r][0].clone()))
        .collect();
    let total = weights.iter().fold(zero(), |s, x| sum(&s, x));
    let mean = |f: &dyn Fn(usize) -> Fraction| -> Fraction {
        let s = (0..m).fold(zero(), |s, i| sum(&s, &times(&weights[i], &f(i))));
        Fraction::new(&s.0 * &total.1, &s.1 * &total.0).expect("positive total")
    };
    let square = |x: &Fraction| times(x, x);
    let mse = mean(&|i| square(&difference(&ys[i], &inner(&row(i), &coefficients))));
    let my = mean(&|i| ys[i].clone());
    let spread = mean(&|i| square(&difference(&ys[i], &my)));
    let rsquared = (!spread.0.is_zero()).then(|| {
        let r = Fraction::new(&mse.0 * &spread.1, &mse.1 * &spread.0).expect("nonzero spread");
        difference(&Fraction(Z::one(), Z::one()), &r)
    });
    Ok(Some(Design {
        n,
        rank,
        pivots,
        free_cols,
        rref: normal,
        rss: times(&total, &mse),
        coefficients,
        mse,
        rsquared,
    }))
}

fn design_values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let [space, x, y, qs @ ..] = op(e)?.1 else {
        bail!("missing regression data")
    };
    let Some(d) = fit_design(space, op(x)?.1, y)? else {
        return Ok(vec![]);
    };
    collect(qs.iter().map(|q| d.query(q)))
}
