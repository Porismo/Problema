//! Sign charts on the real line. Rust probes sorted rational cells.
//! Lean works directly with one-sided signs at the unsorted cuts.
use super::*;
use fractions::Fraction;

pub const WORDING: &str = "Choose $x from distinct defined results of the real sign queries. A sign tests the scale times the first product divided by the second. root(r,n) means (z-r) to power n. A pole fails the test. Each query restricts z to its region. possible and every give 1 for true and 0 for false. Only finite bounds contribute and least and greatest require attainment. Each predicate requires all its scalars.";
pub const OPERATORS: &[&str] = &[
    "signs",
    "roots",
    "root",
    "positive",
    "negative",
    "nonnegative",
    "nonpositive",
    "zero",
    "nonzero",
    "line",
    "above",
    "below",
    "at",
    "atmost",
    "atleast",
    "and",
    "or",
    "not",
    "possible",
    "every",
    "infimum",
    "supremum",
    "least",
    "greatest",
];

fn exponent(v: &V) -> Result<i128> {
    let n = small(v)?;
    ensure!(n > 0, "expected a fixed positive multiplicity");
    Ok(n)
}

#[derive(Default)]
struct Size {
    nodes: usize,
    cuts: usize,
}

impl Size {
    fn scalar(&mut self, v: &V) -> Result<String> {
        Ok(format!("{}.eval", fractions::term(v, 1, &mut self.nodes)?))
    }

    fn factors(&mut self, v: &V) -> Result<String> {
        let ("roots", rs) = op(v)? else {
            bail!("expected a product of root factors")
        };
        self.cuts += rs.len();
        let data = collect(rs.iter().map(|r| {
            let ("root", [v, n]) = op(r)? else {
                bail!("expected root and multiplicity")
            };
            Ok(format!("({}, {})", self.scalar(v)?, exponent(n)?))
        }))?;
        Ok(format!("[{}]", data.join(", ")))
    }

    fn formula(&mut self, v: &V, depth: usize) -> Result<String> {
        self.nodes += 1;
        ensure!(depth <= 8 && self.nodes <= 127, "sign predicate too large");
        Ok(match op(v)? {
            ("line", []) => "(some SignChart.Formula.line)".into(),
            ("not", [p]) => format!("(SignChart.complement {})", self.formula(p, depth + 1)?),
            (op @ ("and" | "or"), [p, q]) => {
                let name = if op == "and" { "both" } else { "either" };
                format!(
                    "(SignChart.{name} {} {})",
                    self.formula(p, depth + 1)?,
                    self.formula(q, depth + 1)?
                )
            }
            (tag, [r]) => {
                let test = match tag {
                    "above" => "gt",
                    "atleast" => "ge",
                    "below" => "lt",
                    "atmost" => "le",
                    "at" => "eq",
                    _ => bail!("invalid comparison"),
                };
                self.cuts += 1;
                format!("(SignChart.cut .{test} {})", self.scalar(r)?)
            }
            (tag, [c, u, w]) => {
                let test = match tag {
                    "positive" => "gt",
                    "nonnegative" => "ge",
                    "negative" => "lt",
                    "nonpositive" => "le",
                    "zero" => "eq",
                    "nonzero" => "ne",
                    _ => bail!("invalid sign"),
                };
                format!(
                    "(SignChart.ratio .{test} {} {} {})",
                    self.scalar(c)?,
                    self.factors(u)?,
                    self.factors(w)?
                )
            }
            _ => bail!("invalid sign predicate"),
        })
    }
}

pub fn raw(e: &V) -> Result<String> {
    let ("signs", [p, qs @ ..]) = op(e)? else {
        bail!("expected a sign predicate")
    };
    ensure!(qs.len() <= 16, "at most 16 sign queries");
    let mut size = Size::default();
    let pred = size.formula(p, 1)?;
    let base = size.cuts;
    let mut work = 0;
    let rows = collect(qs.iter().map(|q| {
        let (tag, [region]) = op(q)? else {
            bail!("expected a query region")
        };
        let request = match tag {
            "possible" => ".possible",
            "every" => ".every",
            "infimum" => ".edge false false",
            "least" => ".edge false true",
            "supremum" => ".edge true false",
            "greatest" => ".edge true true",
            _ => bail!("invalid sign query"),
        };
        size.cuts = base;
        let region = size.formula(region, 1)?;
        work += (1 + size.cuts).pow(2);
        ensure!(work <= 512, "sign chart too large");
        Ok(format!("({request}, {region})"))
    }))?;
    Ok(format!("(SignChart.solve {pred} [{}])", rows.join(", ")))
}

pub fn reading(e: &V) -> Result<String> {
    use reference::fraction;
    fn product(v: &V) -> Result<String> {
        let ("roots", factors) = op(v)? else {
            bail!("missing factors")
        };
        let mut out = vec![];
        for f in factors {
            let ("root", [r, n]) = op(f)? else {
                bail!("invalid linear factor")
            };
            out.push(format!("({}, {})", fraction(r)?, exponent(n)?));
        }
        Ok(format!("[{}]", out.join(", ")))
    }
    fn predicate(v: &V) -> Result<String> {
        let cut = |test: &str, r: &V| Ok(format!("(SignChart.cut .{test} {})", fraction(r)?));
        let ratio = |test: &str, c: &V, u: &V, w: &V| {
            Ok(format!(
                "(SignChart.ratio .{test} {} {} {})",
                fraction(c)?,
                product(u)?,
                product(w)?
            ))
        };
        match op(v)? {
            ("line", []) => Ok("(some SignChart.Formula.line)".into()),
            ("above", [x]) => cut("gt", x),
            ("below", [x]) => cut("lt", x),
            ("at", [x]) => cut("eq", x),
            ("atmost", [x]) => cut("le", x),
            ("atleast", [x]) => cut("ge", x),
            ("zero", [c, u, w]) => ratio("eq", c, u, w),
            ("nonzero", [c, u, w]) => ratio("ne", c, u, w),
            ("positive", [c, u, w]) => ratio("gt", c, u, w),
            ("negative", [c, u, w]) => ratio("lt", c, u, w),
            ("nonpositive", [c, u, w]) => ratio("le", c, u, w),
            ("nonnegative", [c, u, w]) => ratio("ge", c, u, w),
            ("and", [p, q]) => Ok(format!(
                "(SignChart.both {} {})",
                predicate(p)?,
                predicate(q)?
            )),
            ("or", [p, q]) => Ok(format!(
                "(SignChart.either {} {})",
                predicate(p)?,
                predicate(q)?
            )),
            ("not", [p]) => Ok(format!("(SignChart.complement {})", predicate(p)?)),
            _ => bail!("invalid sign expression"),
        }
    }
    let ("signs", [p, queries @ ..]) = op(e)? else {
        bail!("missing sign expression")
    };
    let mut rows = vec![];
    for q in queries {
        let (request, r) = match op(q)? {
            ("least", [r]) => (".edge false true", r),
            ("greatest", [r]) => (".edge true true", r),
            ("infimum", [r]) => (".edge false false", r),
            ("supremum", [r]) => (".edge true false", r),
            ("every", [r]) => (".every", r),
            ("possible", [r]) => (".possible", r),
            _ => bail!("invalid sign request"),
        };
        rows.push(format!("({request}, {})", predicate(r)?));
    }
    Ok(format!(
        "(SignChart.reading {} [{}])",
        predicate(p)?,
        rows.join(", ")
    ))
}

// Compile predicates into a typed AST and evaluate all cells simultaneously
// in a single u128 truth bitmask (zero mediant GCDs or boxed closures).
enum Pred {
    Line,
    Not(Box<Pred>),
    And(Box<Pred>, Box<Pred>),
    Or(Box<Pred>, Box<Pred>),
    Cut(CutKind, Fraction),
    Ratio {
        kind: SignKind,
        scale: i8,
        top: Vec<(Fraction, bool)>,
        bottom: Vec<(Fraction, bool)>,
    },
}

#[derive(Clone, Copy)]
enum CutKind {
    At,
    AtMost,
    AtLeast,
    Above,
    Below,
}

#[derive(Clone, Copy)]
enum SignKind {
    Positive,
    Negative,
    Zero,
    NonZero,
    NonNegative,
    NonPositive,
}

impl SignKind {
    #[inline]
    fn matches(self, s: i8) -> bool {
        match self {
            Self::Positive => s > 0,
            Self::Negative => s < 0,
            Self::Zero => s == 0,
            Self::NonZero => s != 0,
            Self::NonNegative => s >= 0,
            Self::NonPositive => s <= 0,
        }
    }
}

fn product(v: &V, cuts: &mut Vec<Fraction>) -> Result<Option<Vec<(Fraction, bool)>>> {
    let mut factors = vec![];
    let ("roots", rs) = op(v)? else {
        bail!("expected a product")
    };
    for r in rs {
        let ("root", [x, n]) = op(r)? else {
            bail!("invalid root")
        };
        let Some(t) = fractions::eval(x)? else {
            return Ok(None);
        };
        cuts.push(t.clone());
        factors.push((t, exponent(n)? % 2 == 1));
    }
    Ok(Some(factors))
}

fn compile_ast(v: &V, cuts: &mut Vec<Fraction>) -> Result<Option<Pred>> {
    Ok(Some(match op(v)? {
        ("line", []) => Pred::Line,
        ("not", [p]) => {
            let Some(p) = compile_ast(p, cuts)? else {
                return Ok(None);
            };
            Pred::Not(Box::new(p))
        }
        (tag @ ("and" | "or"), [p, q]) => {
            let (Some(p), Some(q)) = (compile_ast(p, cuts)?, compile_ast(q, cuts)?) else {
                return Ok(None);
            };
            if tag == "and" {
                Pred::And(Box::new(p), Box::new(q))
            } else {
                Pred::Or(Box::new(p), Box::new(q))
            }
        }
        (tag @ ("at" | "atmost" | "atleast" | "above" | "below"), [r]) => {
            let Some(t) = fractions::eval(r)? else {
                return Ok(None);
            };
            cuts.push(t.clone());
            let kind = match tag {
                "at" => CutKind::At,
                "atmost" => CutKind::AtMost,
                "atleast" => CutKind::AtLeast,
                "above" => CutKind::Above,
                _ => CutKind::Below,
            };
            Pred::Cut(kind, t)
        }
        (
            tag @ ("positive" | "negative" | "zero" | "nonzero" | "nonnegative" | "nonpositive"),
            [c, u, w],
        ) => {
            let (Some(c), Some(top), Some(bottom)) =
                (fractions::eval(c)?, product(u, cuts)?, product(w, cuts)?)
            else {
                return Ok(None);
            };
            let scale = c.0.signum().to_i8().context("missing coefficient sign")?;
            let kind = match tag {
                "positive" => SignKind::Positive,
                "negative" => SignKind::Negative,
                "zero" => SignKind::Zero,
                "nonzero" => SignKind::NonZero,
                "nonnegative" => SignKind::NonNegative,
                _ => SignKind::NonPositive,
            };
            Pred::Ratio {
                kind,
                scale,
                top,
                bottom,
            }
        }
        _ => bail!("invalid sign predicate"),
    }))
}

impl Pred {
    fn eval_point(&self, x: &Fraction) -> bool {
        match self {
            Self::Line => true,
            Self::Not(p) => !p.eval_point(x),
            Self::And(p, q) => p.eval_point(x) && q.eval_point(x),
            Self::Or(p, q) => p.eval_point(x) || q.eval_point(x),
            Self::Cut(kind, t) => match kind {
                CutKind::At => x == t,
                CutKind::AtMost => x <= t,
                CutKind::AtLeast => x >= t,
                CutKind::Above => x > t,
                CutKind::Below => x < t,
            },
            Self::Ratio {
                kind,
                scale,
                top,
                bottom,
            } => {
                let sign_of = |xs: &[(Fraction, bool)]| -> i8 {
                    let mut value = 1i8;
                    for (r, odd) in xs {
                        if x == r {
                            return 0;
                        }
                        if *odd && x < r {
                            value = -value;
                        }
                    }
                    value
                };
                let d = sign_of(bottom);
                if d == 0 {
                    return false;
                }
                kind.matches(scale * sign_of(top) * d)
            }
        }
    }

    /// Evaluate predicate across all `2 * cuts.len() + 1` cells as a `u128` bitmask.
    fn eval_mask(&self, cuts: &[Fraction], all_mask: u128) -> u128 {
        match self {
            Self::Line => all_mask,
            Self::Not(p) => (!p.eval_mask(cuts, all_mask)) & all_mask,
            Self::And(p, q) => p.eval_mask(cuts, all_mask) & q.eval_mask(cuts, all_mask),
            Self::Or(p, q) => p.eval_mask(cuts, all_mask) | q.eval_mask(cuts, all_mask),
            Self::Cut(kind, t) => {
                let idx = cuts.binary_search(t).expect("cut present");
                let p = 2 * idx + 1;
                match kind {
                    CutKind::At => 1u128 << p,
                    CutKind::AtMost => (1u128 << (p + 1)) - 1,
                    CutKind::Below => (1u128 << p) - 1,
                    CutKind::AtLeast => all_mask & !((1u128 << p) - 1),
                    CutKind::Above => all_mask & !((1u128 << (p + 1)) - 1),
                }
            }
            Self::Ratio {
                kind,
                scale,
                top,
                bottom,
            } => {
                let m = cuts.len();
                let mut pole_mask = 0u128;
                let mut zero_mask = 0u128;
                let mut flips = [false; 64];
                for (r, odd) in top {
                    let idx = cuts.binary_search(r).expect("top root present");
                    zero_mask |= 1u128 << (2 * idx + 1);
                    if *odd {
                        flips[idx] = !flips[idx];
                    }
                }
                for (r, odd) in bottom {
                    let idx = cuts.binary_search(r).expect("bottom root present");
                    pole_mask |= 1u128 << (2 * idx + 1);
                    if *odd {
                        flips[idx] = !flips[idx];
                    }
                }
                let mut s = *scale;
                let mut mask = 0u128;
                for i in (0..=m).rev() {
                    if kind.matches(s) {
                        mask |= 1u128 << (2 * i);
                    }
                    if i > 0 {
                        let p = 2 * (i - 1) + 1;
                        if (pole_mask >> p) & 1 == 0 {
                            let point_sign = if (zero_mask >> p) & 1 != 0 { 0 } else { s };
                            if kind.matches(point_sign) {
                                mask |= 1u128 << p;
                            }
                        }
                        if flips[i - 1] {
                            s = -s;
                        }
                    }
                }
                mask
            }
        }
    }
}

pub type Predicate<'a> = Box<dyn Fn(&Fraction) -> bool + 'a>;

/// Public point-predicate compatibility wrapper used by downstream manifest exporters.
pub fn compile<'a>(v: &'a V, cuts: &mut Vec<Fraction>) -> Result<Option<Predicate<'a>>> {
    let Some(ast) = compile_ast(v, cuts)? else {
        return Ok(None);
    };
    Ok(Some(Box::new(move |x| ast.eval_point(x))))
}

/// Even indices represent open cells, odd indices their separating points.
/// Use a mediant in each bounded open cell and unit offsets on both tails.
pub fn samples(cuts: &[Fraction]) -> Result<Vec<Fraction>> {
    let mut points = vec![];
    for (i, t) in cuts.iter().enumerate() {
        let sample = if i == 0 {
            Fraction(&t.0 - &t.1, t.1.clone())
        } else {
            let u = &cuts[i - 1];
            Fraction::new(&t.0 + &u.0, &t.1 + &u.1).context("invalid mediant")?
        };
        points.extend([sample, t.clone()]);
    }
    points.push(match cuts.last() {
        Some(t) => Fraction(&t.0 + &t.1, t.1.clone()),
        None => Fraction(Z::zero(), Z::one()),
    });
    Ok(points)
}

fn query(p: &Pred, base: &[Fraction], q: &V) -> Result<Option<Fraction>> {
    let (tag @ ("possible" | "every" | "least" | "greatest" | "infimum" | "supremum"), [r]) =
        op(q)?
    else {
        bail!("missing region")
    };
    let mut cuts = base.to_vec();
    let Some(region) = compile_ast(r, &mut cuts)? else {
        return Ok(None);
    };
    cuts.sort();
    cuts.dedup();
    ensure!(cuts.len() <= 63, "sign chart too large");
    let n_cells = 2 * cuts.len() + 1;
    let all_mask = if n_cells == 128 {
        u128::MAX
    } else {
        (1u128 << n_cells) - 1
    };
    let region_mask = region.eval_mask(&cuts, all_mask);
    let pred_mask = p.eval_mask(&cuts, all_mask);
    if tag == "possible" {
        return Ok(Some(Fraction(
            Z::from((region_mask & pred_mask) != 0),
            Z::one(),
        )));
    }
    if tag == "every" {
        return Ok(Some(Fraction(
            Z::from((region_mask & !pred_mask) == 0),
            Z::one(),
        )));
    }
    let hit = region_mask & pred_mask;
    if hit == 0 {
        return Ok(None);
    }
    let right = matches!(tag, "greatest" | "supremum");
    let i = if right {
        (127 - hit.leading_zeros()) as usize
    } else {
        hit.trailing_zeros() as usize
    };
    if i % 2 == 1 {
        return Ok(Some(cuts[i / 2].clone()));
    }
    if matches!(tag, "least" | "greatest") || (right && i + 1 == n_cells) || (!right && i == 0) {
        return Ok(None);
    }
    Ok(Some(cuts[if right { i / 2 } else { i / 2 - 1 }].clone()))
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("signs", [p, qs @ ..]) = op(e)? else {
        bail!("missing sign predicate")
    };
    let mut base = vec![];
    let Some(p) = compile_ast(p, &mut base)? else {
        return Ok(vec![None; qs.len()]);
    };
    collect(qs.iter().map(|q| query(&p, &base, q)))
}

#[cfg(test)]
mod tests;
