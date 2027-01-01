//! What a condition says about the names in it before they have values, like
//! `Problema/{Bounds,Estimate}.lean`.
use super::interval::*;
use super::*;
use std::rc::Rc;

/// A polynomial in some names, with intervals as coefficients: a number, or
/// the powers of the first name with a polynomial in the others for each.
#[derive(Clone)]
enum Form {
    Number(Interval),
    Powers(Vec<Form>),
}
use Form::{Number as Flat, Powers};

fn product(i: &Interval, j: &Interval, work: &Meter) -> Interval {
    let k = i.times(j);
    work.spend(1);
    work.ends(&k);
    k
}

fn zip(p: Vec<Form>, q: Vec<Form>, work: &Meter) -> Vec<Form> {
    let (mut p, mut q) = (p.into_iter(), q.into_iter());
    let mut out = vec![];
    loop {
        out.push(match (p.next(), q.next()) {
            (Some(a), Some(b)) => a.plus(b, work),
            (Some(a), None) | (None, Some(a)) => a,
            (None, None) => return out,
        });
    }
}

impl Form {
    fn constant(i: Interval, names: usize) -> Self {
        (0..names).fold(Flat(i), |form, _| Powers(vec![form]))
    }

    fn zero(names: usize) -> Self {
        Self::constant(Interval::point(Fraction::integer(0)), names)
    }

    fn one(names: usize) -> Self {
        Self::constant(Interval::point(Fraction::integer(1)), names)
    }

    /// The name `n`. Its interval is `i`, if the polynomial has no such name.
    fn name(n: usize, i: &Interval, names: &[usize]) -> Self {
        let Some((m, rest)) = names.split_first() else {
            return Flat(i.clone());
        };
        let k = rest.len();
        Powers(if *m == n {
            vec![Self::zero(k), Self::one(k)]
        } else {
            vec![Self::name(n, i, rest)]
        })
    }

    fn map(&self, f: &dyn Fn(&Interval) -> Interval) -> Self {
        match self {
            Flat(i) => Flat(f(i)),
            Powers(p) => Powers(p.iter().map(|c| c.map(f)).collect()),
        }
    }

    fn negated(&self) -> Self {
        self.map(&Interval::negated)
    }

    fn scale(&self, a: Fraction, work: &Meter) -> Self {
        let i = Interval::point(a);
        self.map(&|j| product(&i, j, work))
    }

    fn plus(self, other: Self, work: &Meter) -> Self {
        match (self, other) {
            (Flat(i), Flat(j)) => {
                work.spend(1);
                Flat(i.plus(&j))
            }
            (Powers(p), Powers(q)) => Powers(zip(p, q, work)),
            _ => unreachable!("polynomials in the same names"),
        }
    }

    fn times(&self, other: &Self, names: usize, work: &Meter) -> Self {
        match (self, other) {
            (Flat(i), Flat(j)) => Flat(product(i, j, work)),
            (Powers(p), Powers(q)) => Powers(p.iter().rev().fold(vec![], |rest, c| {
                if !work.spend(1) {
                    return vec![];
                }
                let first = q.iter().map(|d| c.times(d, names - 1, work)).collect();
                let rest = std::iter::once(Self::zero(names - 1)).chain(rest);
                zip(first, rest.collect(), work)
            })),
            _ => unreachable!("polynomials in the same names"),
        }
    }

    fn power(&self, n: u32, names: usize, work: &Meter) -> Self {
        (0..n).fold(Self::one(names), |q, _| self.times(&q, names, work))
    }

    /// An end of the values of a polynomial for the numbers in a region.
    fn least(&self, x: &Region, names: &[usize], work: &Meter) -> End {
        if !work.spend(1) {
            return None;
        }
        let p = match self {
            Flat(i) => return i.low.clone(),
            Powers(p) => p,
        };
        let (n, rest) = names.split_first().unwrap();
        let least = |f: &Self| f.least(x, rest, work);
        let j = x.find(*n);
        let ends = if nonneg(&j.low) {
            along(p, &j, rest.len(), &least, work).and_then(|f| least(&f))
        } else if nonneg(&j.high) {
            // The polynomial for the negated name.
            let turned = p.iter().enumerate();
            let turned: Vec<_> = turned
                .map(|(i, c)| if i % 2 == 0 { c.clone() } else { c.negated() })
                .collect();
            along(&turned, &j.negated(), rest.len(), &least, work).and_then(|f| least(&f))
        } else {
            let zero = Interval::point(Fraction::integer(0));
            let all = p.iter().rev().fold(zero, |rest, c| {
                Interval::new(least(c), least(&c.negated())).plus(&j.times(&rest))
            });
            all.low
        };
        let [c, d, e] = p.as_slice() else {
            return ends;
        };
        if positive(&ends) {
            return ends;
        }
        // For `e ≥ u > 0`, `c + d x + e x²` is not below `c - d² / (4 u)`.
        let square = || {
            let u = least(e).filter(|u| u.0.is_positive())?;
            let part = u.times(&Fraction::integer(4)).inverse().negated();
            let dd = d.times(d, rest.len(), work).scale(part, work);
            least(&c.clone().plus(dd, work))
        };
        both(&ends, &square())
    }

    /// The rational roots of a polynomial in one name, if its coefficients are
    /// exact, not all 0 and not too large, like `PolynomialRoot.compute`.
    fn roots(&self, work: &Meter) -> Option<Vec<Fraction>> {
        let Powers(p) = self else { return None };
        let exact = |c: &Self| match c {
            Flat(i) => i.pointed().cloned(),
            Powers(_) => None,
        };
        let row: Vec<_> = p.iter().map(exact).collect::<Option<_>>()?;
        let d = row.iter().fold(Z::one(), |d, c| d.lcm(&c.1));
        let cs: Vec<_> = row.iter().map(|c| &c.0 * (&d / &c.1)).collect();
        let low = cs.iter().find(|c| !c.is_zero())?.magnitude().to_u32()?;
        let high = cs.iter().rfind(|c| !c.is_zero())?.magnitude().to_u32()?;
        if low.checked_add(high)? > 1 << 31 {
            return None;
        }
        // A root in lowest terms has a divisor of each of them in its parts. Lean
        // tries two numbers, or eight parts of a sum, in one step of the search.
        if !work.divide((low.isqrt() + high.isqrt()) as usize / 2) {
            return None;
        }
        let divisors = |c: u32| {
            let some = (1..=c.isqrt()).filter(|k| c.is_multiple_of(*k));
            some.flat_map(|k| [c / k, k]).collect::<Set<_>>()
        };
        let (tops, bottoms) = (divisors(low), divisors(high));
        // It looks at two pairs of divisors in one step. A pair in lowest terms
        // takes three steps for each coefficient. Count pairs before allocating
        // BigInt Fractions so over-budget polynomials bail in O(1) memory (Law 11).
        if !work.divide(tops.len() * bottoms.len() / 2) {
            return None;
        }
        let mut pairs = Vec::new();
        for &a in &tops {
            for &b in &bottoms {
                if a.gcd(&b) == 1 {
                    pairs.push((a, b));
                }
            }
        }
        if !work.divide(pairs.len() * cs.len() * 3) {
            return None;
        }
        // Screen candidates in 64-bit modular arithmetic (M = 2^31 - 1) before
        // allocating any BigInt Fraction, then verify survivors in exact Z.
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
            let (mut value, mut power) = (Z::zero(), Z::one());
            for c in cs.iter().rev() {
                value = c * &power + num * value;
                power *= den;
            }
            value.is_zero()
        };
        let mut out = Vec::new();
        if cs.first().is_none_or(Z::is_zero) {
            out.push(Fraction::integer(0));
        }
        for (a, b) in pairs {
            let a_m = u64::from(a) % M;
            let b_m = u64::from(b) % M;
            let neg_a_m = if a_m == 0 { 0 } else { M - a_m };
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
        Some(out)
    }
}

/// A polynomial in the other names that is not above `c₀ + c₁ x + c₂ x² + …`
/// for `x ≥ 0` in `j`.
fn along(
    p: &[Form],
    j: &Interval,
    names: usize,
    least: &dyn Fn(&Form) -> End,
    work: &Meter,
) -> Option<Form> {
    let Some((last, rest)) = p.split_last() else {
        return Some(Form::zero(names));
    };
    rest.iter().rev().try_fold(last.clone(), |r, c| {
        let low = least(&r);
        Some(if nonneg(&low) {
            c.clone().plus(r.scale(j.low.clone()?, work), work)
        } else {
            let end = j.high.as_ref()?.times(&low?).negated();
            c.clone()
                .plus(Form::constant(Interval::point(end), names), work)
        })
    })
}

/// A number that is not known yet. There is no interval for it if it has no
/// value in a region.
pub(super) enum Number {
    Constant(Fraction),
    Name(usize),
    Neg(Rc<Number>),
    Add(Rc<Number>, Rc<Number>),
    Mul(Rc<Number>, Rc<Number>),
    Div(Rc<Number>, Rc<Number>),
    /// `|a| ^ n`, if the first part is true, or `a ^ n` for an odd `n`.
    Raise(bool, u32, Rc<Number>),
    Floor(Rc<Number>),
    Mod(Rc<Number>, Rc<Number>),
    Max(Rc<Number>, Rc<Number>),
    Given(Rc<Claim>, Rc<Number>),
    Union(Rc<Number>, Rc<Number>),
}

/// What follows from a condition.
pub(super) enum Claim {
    Any,
    Never,
    And(Rc<Claim>, Rc<Claim>),
    Or(Rc<Claim>, Rc<Claim>),
    /// The claim, if both numbers are known to be integers.
    Integers(Rc<Number>, Rc<Number>, Rc<Claim>),
    /// `a ≤ b`, or `a < b` if the first part is true.
    Less(bool, Rc<Number>, Rc<Number>),
    Same(Rc<Number>, Rc<Number>),
    Differ(Rc<Number>, Rc<Number>),
    Within(Rc<Number>, Interval),
}

impl Number {
    pub fn image(&self, x: &Region, work: &Meter) -> Option<Interval> {
        if !work.spend(1) {
            return None;
        }
        let one = |a: &Number| a.image(x, work);
        let i = match self {
            Number::Constant(a) => Interval::point(a.clone()),
            Number::Name(n) => x.find(*n),
            Number::Neg(a) => one(a)?.negated(),
            Number::Add(a, b) => one(a)?.plus(&one(b)?),
            Number::Mul(a, b) => one(a)?.times(&one(b)?),
            Number::Div(a, b) => one(a)?.times(&one(b)?.inverse()?),
            Number::Raise(even, n, a) => one(a)?.power(*even, *n, work),
            Number::Floor(a) => {
                let i = one(a)?;
                Interval {
                    low: i.low.map(|a| Fraction::integer(a.floor())),
                    high: i.high.map(|a| Fraction::integer(a.ceil())),
                    whole: true,
                }
            }
            Number::Mod(_, b) => {
                let j = one(b)?;
                let high = either(&j.low, &j.high);
                Interval {
                    low: Some(Fraction::integer(0)),
                    high: sum(&high, &Some(Fraction::integer(1))),
                    whole: true,
                }
            }
            Number::Max(a, b) => {
                let (i, j) = (one(a)?, one(b)?);
                Interval {
                    low: both(&i.low, &j.low),
                    high: either(&i.high, &j.high),
                    whole: i.whole && j.whole,
                }
            }
            Number::Given(c, a) => a.image(&c.narrow(x.clone(), work)?, work)?,
            Number::Union(a, b) => match (one(a), one(b)) {
                (Some(i), Some(j)) => i.join(&j),
                (i, j) => i.or(j)?,
            },
        };
        work.ends(&i).then_some(i)
    }

    /// The region, if the number is in `t`.
    fn narrow(&self, t: &Interval, x: Region, work: &Meter) -> Option<Region> {
        if !work.spend(1) {
            return None;
        }
        match self {
            Number::Constant(a) => t.allows(a).then_some(x),
            Number::Name(n) => work.ends(t).then(|| x.cut(*n, t))?,
            Number::Neg(a) => a.narrow(&t.negated(), x, work),
            Number::Add(a, b) => {
                let (i, j) = (a.image(&x, work)?, b.image(&x, work)?);
                let x = a.narrow(&t.plus(&j.negated()), x, work)?;
                b.narrow(&t.plus(&i.negated()), x, work)
            }
            Number::Mul(a, b) => {
                let (i, j) = (a.image(&x, work)?, b.image(&x, work)?);
                let x = a.narrow(&t.quotient(&j)?, x, work)?;
                b.narrow(&t.quotient(&i)?, x, work)
            }
            Number::Div(a, b) => {
                let (i, j) = (a.image(&x, work)?, b.image(&x, work)?);
                let x = a.narrow(&t.times(&j), x, work)?;
                b.narrow(&i.quotient(t)?, x, work)
            }
            Number::Raise(even, n, a) => {
                let i = a.image(&x, work)?;
                if *even {
                    let r = roots(*n, i.whole, t, work)?;
                    if nonneg(&i.low) {
                        a.narrow(&r, x, work)
                    } else if nonneg(&i.high) {
                        a.narrow(&r.negated(), x, work)
                    } else {
                        a.narrow(&Interval::new(r.high.clone(), r.high), x, work)
                    }
                } else if nonneg(&i.low) || nonneg(&t.low) {
                    a.narrow(&roots(*n, i.whole, t, work)?, x, work)
                } else if nonneg(&i.high) || nonneg(&t.high) {
                    let r = roots(*n, i.whole, &t.negated(), work)?;
                    a.narrow(&r.negated(), x, work)
                } else {
                    Some(x)
                }
            }
            Number::Floor(a) => {
                let high = sum(&t.high, &Some(Fraction::integer(-1)));
                a.narrow(&Interval::new(t.low.clone(), high), x, work)
            }
            // If `a - r` is not 0, `b` is at most as large, because it divides it.
            Number::Mod(a, b) => {
                let rest = a.image(&x, work)?.plus(&t.negated());
                if !rest.apart() {
                    return Some(x);
                }
                let size = either(&rest.low, &rest.high);
                b.narrow(&Interval::new(size.clone(), size), x, work)
            }
            Number::Max(a, b) => {
                let high = Interval::new(None, t.high.clone());
                let one = |a: &Number, b: &Number| {
                    let x = a.narrow(t, x.clone(), work)?;
                    b.narrow(&high, x, work)
                };
                Region::hull(one(a, b), one(b, a))
            }
            Number::Given(c, a) => a.narrow(t, c.narrow(x, work)?, work),
            Number::Union(a, b) => Region::hull(a.narrow(t, x.clone(), work), b.narrow(t, x, work)),
        }
    }

    /// The number as a polynomial.
    fn form(&self, names: &[usize], x: &Region, work: &Meter) -> Option<Form> {
        if !work.spend(1) {
            return None;
        }
        let k = names.len();
        Some(match self {
            Number::Constant(a) => Form::constant(Interval::point(a.clone()), k),
            Number::Name(n) => Form::name(*n, &x.find(*n), names),
            Number::Neg(a) => a.form(names, x, work)?.negated(),
            Number::Add(a, b) => {
                let (p, q) = (a.form(names, x, work)?, b.form(names, x, work)?);
                p.plus(q, work)
            }
            Number::Mul(a, b) => {
                let (p, q) = (a.form(names, x, work)?, b.form(names, x, work)?);
                p.times(&q, k, work)
            }
            Number::Div(a, b) => {
                let p = a.form(names, x, work)?;
                let part = b.image(x, work)?.inverse()?;
                p.times(&Form::constant(part, k), k, work)
            }
            Number::Raise(even, n, a) if u32::from(*even) < *n && *n <= 8 => {
                a.form(names, x, work)?.power(*n, k, work)
            }
            Number::Given(c, a) => a.form(names, &c.narrow(x.clone(), work)?, work)?,
            _ => Form::constant(self.image(x, work)?, k),
        })
    }
}

/// `a - b` as a polynomial in these names.
fn difference(a: &Number, b: &Number, names: &[usize], x: &Region, work: &Meter) -> Option<Form> {
    let (p, q) = (a.form(names, x, work)?, b.form(names, x, work)?);
    Some(p.plus(q.negated(), work))
}

/// `a - b` is above 0 everywhere, or at least 0 if `strict` is true.
fn above(strict: bool, a: &Number, b: &Number, x: &Region, work: &Meter) -> bool {
    let names: Vec<_> = x.0.iter().map(|(n, _)| *n).collect();
    let Some(p) = difference(a, b, &names, x, work) else {
        return true;
    };
    let least = p.least(x, &names, work);
    if strict {
        nonneg(&least)
    } else {
        positive(&least)
    }
}

/// Whether two numbers are integers, as far as they have values.
fn integers(a: &Number, b: &Number, x: &Region, work: &Meter) -> bool {
    let images = a.image(x, work).zip(b.image(x, work));
    images.is_none_or(|(i, j)| i.whole && j.whole)
}

/// The number `a` in `i` differs from the only number in `j`.
fn beside(a: &Number, i: &Interval, j: &Interval, x: Region, work: &Meter) -> Option<Region> {
    let Some(c) = j.pointed() else {
        return Some(x);
    };
    if i.whole && c.whole() {
        let next = |end: &End, c: Fraction| {
            (end.as_ref() == Some(&c)).then(|| c.plus(&Fraction::integer(1)))
        };
        let t = Interval::new(next(&i.low, c.clone()), next(&i.high, c.negated()));
        return a.narrow(&t, x, work);
    }
    (i.pointed() != Some(c)).then_some(x)
}

impl Claim {
    /// The region, if the condition is true. There is none if this is impossible.
    pub fn narrow(&self, x: Region, work: &Meter) -> Option<Region> {
        if !work.spend(1) {
            return None;
        }
        match self {
            Claim::Any => Some(x),
            Claim::Never => None,
            Claim::And(a, b) => b.narrow(a.narrow(x, work)?, work),
            Claim::Or(a, b) => Region::hull(a.narrow(x.clone(), work), b.narrow(x, work)),
            Claim::Integers(a, b, c) => {
                if integers(a, b, &x, work) {
                    c.narrow(x, work)
                } else {
                    Some(x)
                }
            }
            Claim::Less(strict, a, b) => {
                let (i, j) = (a.image(&x, work)?, b.image(&x, work)?);
                let mut ends = (i.low, j.high);
                if *strict {
                    if i.whole && j.whole {
                        let one = Some(Fraction::integer(1));
                        ends = (sum(&ends.0, &one), sum(&ends.1, &one));
                    } else if nonneg(&sum(&ends.0, &ends.1)) {
                        return None;
                    }
                }
                let x = a.narrow(&Interval::new(None, ends.1), x, work)?;
                b.narrow(&Interval::new(ends.0, None), x, work)
            }
            Claim::Same(a, b) => {
                let (i, j) = (a.image(&x, work)?, b.image(&x, work)?);
                b.narrow(&i, a.narrow(&j, x, work)?, work)
            }
            Claim::Differ(a, b) => {
                let (i, j) = (a.image(&x, work)?, b.image(&x, work)?);
                let x = beside(a, &i, &j, x, work)?;
                beside(b, &j, &i, x, work)
            }
            Claim::Within(a, i) => a.narrow(i, x, work),
        }
    }

    /// A stronger test that the condition is impossible.
    pub fn clash(&self, x: &Region, work: &Meter) -> bool {
        match self {
            Claim::Never => true,
            Claim::And(a, b) => a.clash(x, work) || b.clash(x, work),
            Claim::Or(a, b) => a.clash(x, work) && b.clash(x, work),
            Claim::Integers(a, b, c) => integers(a, b, x, work) && c.clash(x, work),
            Claim::Less(strict, a, b) => above(*strict, a, b, x, work),
            Claim::Same(a, b) => above(false, a, b, x, work) || above(false, b, a, x, work),
            Claim::Any | Claim::Differ(..) | Claim::Within(..) => false,
        }
    }

    /// All numbers that a name can be if the condition is true, if it finds them.
    pub fn roots(&self, x: &Region, n: usize, work: &Meter) -> Option<Vec<Fraction>> {
        match self {
            Claim::Never => Some(vec![]),
            Claim::And(a, b) => a.roots(x, n, work).or_else(|| b.roots(x, n, work)),
            Claim::Or(a, b) => Some([a.roots(x, n, work)?, b.roots(x, n, work)?].concat()),
            Claim::Integers(a, b, c) if integers(a, b, x, work) => c.roots(x, n, work),
            Claim::Same(a, b) => difference(a, b, &[n], x, work)?.roots(work),
            _ => None,
        }
    }
}

/// What is known about an expression: its value, or that it is a number or a
/// truth value if it has a value. The last claim of both follows if it has none.
#[derive(Clone)]
pub(super) enum Estimate {
    Known(Option<Atom>),
    Number(Rc<Number>, Rc<Claim>),
    /// What follows if it is true, false or undefined.
    Truth(Rc<Claim>, Rc<Claim>, Rc<Claim>),
    Nothing,
}

pub(super) fn never() -> Rc<Claim> {
    Rc::new(Claim::Never)
}

pub(super) fn any() -> Rc<Claim> {
    Rc::new(Claim::Any)
}

pub(super) fn and(a: Rc<Claim>, b: Rc<Claim>) -> Rc<Claim> {
    Rc::new(Claim::And(a, b))
}

fn or(a: Rc<Claim>, b: Rc<Claim>) -> Rc<Claim> {
    Rc::new(Claim::Or(a, b))
}

type Relation = fn(Rc<Number>, Rc<Number>) -> Claim;

impl Estimate {
    fn truth(yes: Rc<Claim>, no: Rc<Claim>, void: Rc<Claim>) -> Self {
        Self::Truth(yes, no, void)
    }

    fn with_number(&self, f: impl FnOnce(Rc<Number>, Rc<Claim>) -> Self) -> Self {
        match self {
            Self::Known(None) => Self::Known(None),
            Self::Known(Some(Atom::Number(a))) => f(Rc::new(Number::Constant(a.clone())), never()),
            Self::Number(a, void) => f(a.clone(), void.clone()),
            _ => Self::Nothing,
        }
    }

    fn with_truth(&self, f: impl FnOnce(Rc<Claim>, Rc<Claim>, Rc<Claim>) -> Self) -> Self {
        match self {
            Self::Known(Some(Atom::Truth(true))) => f(any(), never(), never()),
            Self::Known(Some(Atom::Truth(false))) => f(never(), any(), never()),
            Self::Known(_) | Self::Number(..) => f(never(), never(), any()),
            Self::Truth(yes, no, void) => f(yes.clone(), no.clone(), void.clone()),
            Self::Nothing => f(any(), any(), any()),
        }
    }

    /// What follows if the expression is true.
    pub fn yes(&self) -> Rc<Claim> {
        match self {
            Self::Known(Some(Atom::Truth(true))) | Self::Nothing => any(),
            Self::Known(_) | Self::Number(..) => never(),
            Self::Truth(yes, ..) => yes.clone(),
        }
    }

    /// What follows if the expression is not true.
    pub fn other(&self) -> Rc<Claim> {
        match self {
            Self::Known(Some(Atom::Truth(true))) => never(),
            Self::Truth(_, no, void) => or(no.clone(), void.clone()),
            _ => any(),
        }
    }

    fn join(&self, b: &Self, f: impl FnOnce(Rc<Number>, Rc<Number>) -> Number) -> Self {
        self.with_number(|a, u| b.with_number(|b, w| Self::Number(Rc::new(f(a, b)), or(u, w))))
    }

    fn map(&self, f: impl FnOnce(Rc<Number>) -> Number) -> Self {
        self.with_number(|a, u| Self::Number(Rc::new(f(a)), u))
    }

    fn divide(&self, b: &Self) -> Self {
        self.with_number(|a, u| {
            b.with_number(|b, w| {
                let void = or(or(u, w), zero(&b));
                Self::Number(Rc::new(Number::Div(a, b)), void)
            })
        })
    }

    fn modulo(&self, b: &Self) -> Self {
        self.with_number(|a, u| {
            b.with_number(|b, w| {
                let void = or(or(u, w), zero(&b));
                let void = Claim::Integers(a.clone(), b.clone(), void);
                Self::Number(Rc::new(Number::Mod(a, b)), Rc::new(void))
            })
        })
    }

    pub fn order(&self, b: &Self, yes: Relation, no: Relation) -> Self {
        self.with_number(|a, u| {
            b.with_number(|b, w| {
                let (yes, no) = (yes(a.clone(), b.clone()), no(a, b));
                Self::truth(Rc::new(yes), Rc::new(no), or(u, w))
            })
        })
    }

    /// `a ^ n` for a number `n`.
    pub fn raised(&self, n: u32) -> Self {
        self.map(|a| match n {
            0 => Number::Constant(Fraction::integer(1)),
            _ => Number::Raise(n.is_multiple_of(2), n, a),
        })
    }

    /// A power whose exponent is known. The work of a huge one is too much.
    fn power(&self, b: &Self) -> Self {
        let n = match b {
            Self::Known(None) => return Self::Known(None),
            Self::Known(Some(Atom::Number(n))) if n.whole() => &n.0,
            _ => return Self::Nothing,
        };
        match n.magnitude().to_u32().unwrap_or(u32::MAX) {
            k if !n.is_negative() => self.raised(k),
            k => Self::Known(Some(Atom::integer(1))).divide(&self.raised(k)),
        }
    }

    fn opposite(&self) -> Self {
        self.with_truth(|yes, no, void| Self::truth(no, yes, void))
    }

    fn both(&self, b: &Self) -> Self {
        self.with_truth(|y, n, u| {
            b.with_truth(|yes, no, void| Self::truth(and(y, yes), or(n, no), or(u, void)))
        })
    }

    fn either(&self, b: &Self) -> Self {
        self.with_truth(|y, n, u| {
            b.with_truth(|yes, no, void| Self::truth(or(y, yes), and(n, no), or(u, void)))
        })
    }

    /// What is known if `c` is true as well.
    fn given(&self, c: Rc<Claim>) -> Self {
        let number = |a, void| Self::Number(Rc::new(Number::Given(c.clone(), a)), void);
        match self {
            Self::Known(Some(Atom::Number(a))) => {
                number(Rc::new(Number::Constant(a.clone())), never())
            }
            Self::Known(Some(Atom::Truth(true))) => Self::truth(c, never(), never()),
            Self::Known(Some(Atom::Truth(false))) => Self::truth(never(), c, never()),
            Self::Number(a, void) => number(a.clone(), and(c.clone(), void.clone())),
            Self::Truth(yes, no, void) => {
                let with = |claim: &Rc<Claim>| and(c.clone(), claim.clone());
                Self::truth(with(yes), with(no), with(void))
            }
            _ => Self::Nothing,
        }
    }

    /// What is known about one of two expressions, or about no value if `c` holds.
    fn union(&self, b: &Self, c: Rc<Claim>) -> Self {
        match (self, b) {
            (Self::Number(a, u), Self::Number(b, w)) => {
                let void = or(c, or(u.clone(), w.clone()));
                Self::Number(Rc::new(Number::Union(a.clone(), b.clone())), void)
            }
            (Self::Truth(y, n, u), Self::Truth(yes, no, void)) => Self::truth(
                or(y.clone(), yes.clone()),
                or(n.clone(), no.clone()),
                or(c, or(u.clone(), void.clone())),
            ),
            _ => Self::Nothing,
        }
    }

    fn select(&self, a: &Self, b: &Self) -> Self {
        match self {
            Self::Known(Some(Atom::Truth(c))) => (if *c { a } else { b }).clone(),
            Self::Known(_) => Self::Known(None),
            _ => self.with_truth(|yes, no, void| a.given(yes).union(&b.given(no), void)),
        }
    }

    fn guard(&self, a: &Self) -> Self {
        match self {
            Self::Known(Some(Atom::Truth(true))) => a.clone(),
            Self::Known(_) => Self::Known(None),
            _ => self.with_truth(|yes, no, void| {
                let void = or(no, void);
                match a.given(yes) {
                    Self::Number(a, w) => Self::Number(a, or(void, w)),
                    Self::Truth(yes, no, w) => Self::truth(yes, no, or(void, w)),
                    _ => Self::Nothing,
                }
            }),
        }
    }

    /// What is known about an operator from what is known about its parts.
    pub fn apply(tag: &str, xs: &[Self]) -> Self {
        let less: Relation = |a, b| Claim::Less(true, a, b);
        let at_most: Relation = |a, b| Claim::Less(false, a, b);
        let more: Relation = |a, b| Claim::Less(true, b, a);
        let at_least: Relation = |a, b| Claim::Less(false, b, a);
        let chain = |f: &dyn Fn(&Self, &Self) -> Self| {
            let first = xs[0].clone();
            xs[1..].iter().fold(first, |a, b| f(&a, b))
        };
        match (tag, xs) {
            ("add", _) => chain(&|a, b| a.join(b, Number::Add)),
            ("and", _) => chain(&Self::both),
            ("or", _) => chain(&Self::either),
            ("sub", [a, b]) => a.join(b, |a, b| Number::Add(a, Rc::new(Number::Neg(b)))),
            ("div", [a, b]) => a.divide(b),
            ("mod", [a, b]) => a.modulo(b),
            ("pow", [a, b]) => a.power(b),
            ("min", [a, b]) => a.join(b, |a, b| {
                let neg = |a| Rc::new(Number::Neg(a));
                Number::Neg(Rc::new(Number::Max(neg(a), neg(b))))
            }),
            ("max", [a, b]) => a.join(b, Number::Max),
            ("neg", [a]) => a.map(Number::Neg),
            ("abs", [a]) => a.map(|a| Number::Raise(true, 1, a)),
            ("floor", [a]) => a.map(Number::Floor),
            ("eq", [a, b]) => a.order(b, Claim::Same, Claim::Differ),
            ("ne", [a, b]) => a.order(b, Claim::Differ, Claim::Same),
            ("le", [a, b]) => a.order(b, at_most, more),
            ("lt", [a, b]) => a.order(b, less, at_least),
            ("ge", [a, b]) => a.order(b, at_least, less),
            ("gt", [a, b]) => a.order(b, more, at_most),
            ("not", [a]) => a.opposite(),
            ("implies", [a, b]) => a.opposite().either(b),
            ("if", [c, a, b]) => c.select(a, b),
            ("when", [c, a]) => c.guard(a),
            // The parts of a member are a row of a table with all members.
            ("in", [parts @ .., Self::Known(Some(Atom::Set(s)))]) => match s.len() {
                0 => Self::truth(never(), any(), any()),
                _ => Self::table(parts, &s.iter().cloned().collect::<Vec<_>>()),
            },
            _ => Self::Nothing,
        }
    }

    /// A product of powers.
    pub fn product(powers: &[(Self, u32)]) -> Self {
        let one = |(a, n): &(Self, u32)| if *n == 1 { a.clone() } else { a.raised(*n) };
        let Some((last, rest)) = powers.split_last() else {
            return Self::Nothing;
        };
        let first = rest.iter().rev();
        first.fold(one(last), |all, a| one(a).join(&all, Number::Mul))
    }

    /// A row of a table: each expression is in the interval of its column.
    pub fn table(cols: &[Self], rows: &[Vec<Atom>]) -> Self {
        let column = |i: usize| -> Option<Interval> {
            let numbers = rows.iter().map(|row| match &row[i] {
                Atom::Number(a) => Some(Interval::point(a.clone())),
                _ => None,
            });
            let numbers: Option<Vec<_>> = numbers.collect();
            numbers?.into_iter().reduce(|i, j| i.join(&j))
        };
        let parts = cols.iter().enumerate().rev();
        let yes = parts.fold(any(), |rest, (i, e)| match (e, column(i)) {
            (Self::Number(a, _), Some(i)) => and(Rc::new(Claim::Within(a.clone(), i)), rest),
            _ => rest,
        });
        Self::truth(yes, any(), any())
    }
}

fn zero(a: &Rc<Number>) -> Rc<Claim> {
    let zero = Rc::new(Number::Constant(Fraction::integer(0)));
    Rc::new(Claim::Same(a.clone(), zero))
}
