//! Intervals of exact numbers, like `Problema/Interval.lean`. The upper end is
//! kept as a lower end of the negated number.
use super::*;
use std::cell::Cell;

/// The size of a number that takes one more unit of work.
pub(super) const WORD: u64 = 512;
/// The size of the largest numbers.
pub(super) const BITS: u64 = 8192;

/// Counts the work that the kernels repeat. When nothing is left, results are
/// worthless, and the search ends.
pub(super) struct Meter {
    left: Cell<Option<usize>>,
    /// Whether it ended with the divisors of large coefficients.
    pub divisors: Cell<bool>,
}

impl Meter {
    pub fn new(work: usize) -> Self {
        Self {
            left: Cell::new(Some(work)),
            divisors: Cell::new(false),
        }
    }

    pub fn left(&self) -> usize {
        self.left.get().unwrap_or(0)
    }

    /// Whether there was enough left.
    pub fn spend(&self, n: usize) -> bool {
        let left = self.left.get().and_then(|left| left.checked_sub(n));
        self.left.set(left);
        left.is_some()
    }

    /// Count the work for the divisors of coefficients.
    pub fn divide(&self, n: usize) -> bool {
        let before = self.left.get().is_some();
        let enough = self.spend(n);
        if before && !enough {
            self.divisors.set(true);
        }
        enough
    }

    /// Large numbers take more work, and too large ones end it.
    fn size(&self, bits: u64) -> bool {
        self.spend(if bits > BITS {
            usize::MAX
        } else {
            (bits / WORD) as usize
        })
    }

    /// Whether a power can be calculated.
    fn power(&self, a: &Fraction, n: u32) -> bool {
        let bits = a.0.bits().max(a.1.bits());
        self.size(bits.saturating_mul(n.into()))
    }

    /// Count the ends of an interval.
    pub fn ends(&self, i: &Interval) -> bool {
        let ends = [&i.low, &i.high].into_iter().flatten();
        let bits = ends.map(|a| a.0.bits().max(a.1.bits()));
        self.size(bits.max().unwrap_or(0))
    }
}

impl Fraction {
    pub fn integer(n: impl Into<Z>) -> Self {
        Self(n.into(), Z::one())
    }
    pub fn whole(&self) -> bool {
        self.1.is_one()
    }
    pub fn plus(&self, b: &Self) -> Self {
        Self::new(&self.0 * &b.1 + &b.0 * &self.1, &self.1 * &b.1).unwrap()
    }
    pub fn times(&self, b: &Self) -> Self {
        Self::new(&self.0 * &b.0, &self.1 * &b.1).unwrap()
    }
    pub fn negated(&self) -> Self {
        Self(-&self.0, self.1.clone())
    }
    /// `1 / a` for a number other than 0.
    pub fn inverse(&self) -> Self {
        Self::new(self.1.clone(), self.0.clone()).unwrap()
    }
    pub fn floor(&self) -> Z {
        self.0.div_floor(&self.1)
    }
    pub fn ceil(&self) -> Z {
        -(-&self.0).div_floor(&self.1)
    }
    fn power(&self, n: u32, work: &Meter) -> Self {
        if !work.power(self, n) {
            return Self::integer(0);
        }
        Self(self.0.pow(n), self.1.pow(n))
    }
}

/// A number that is not above the numbers of an interval, if there is one.
pub(super) type End = Option<Fraction>;

pub(super) fn sum(a: &End, b: &End) -> End {
    Some(a.as_ref()?.plus(b.as_ref()?))
}

/// The greater one. Both are ends of the same interval.
pub(super) fn both(a: &End, b: &End) -> End {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.max(b).clone()),
        _ => a.as_ref().or(b.as_ref()).cloned(),
    }
}

/// The smaller one. It is an end of both intervals.
pub(super) fn either(a: &End, b: &End) -> End {
    Some(a.as_ref()?.min(b.as_ref()?).clone())
}

pub(super) fn nonneg(a: &End) -> bool {
    a.as_ref().is_some_and(|a| !a.0.is_negative())
}

pub(super) fn positive(a: &End) -> bool {
    a.as_ref().is_some_and(|a| a.0.is_positive())
}

/// The numbers `q` with `low ≤ q` and `high ≤ -q`. If `whole` is true, they
/// are integers.
#[derive(Clone, Debug, Default)]
pub(super) struct Interval {
    pub low: End,
    pub high: End,
    pub whole: bool,
}

impl Interval {
    pub fn new(low: End, high: End) -> Self {
        let whole = false;
        Self { low, high, whole }
    }

    pub fn point(a: Fraction) -> Self {
        Self {
            high: Some(a.negated()),
            whole: a.whole(),
            low: Some(a),
        }
    }

    pub fn negated(&self) -> Self {
        Self {
            low: self.high.clone(),
            high: self.low.clone(),
            whole: self.whole,
        }
    }

    pub fn plus(&self, j: &Self) -> Self {
        Self {
            low: sum(&self.low, &j.low),
            high: sum(&self.high, &j.high),
            whole: self.whole && j.whole,
        }
    }

    /// An interval with the numbers of both.
    pub fn join(&self, j: &Self) -> Self {
        Self {
            low: either(&self.low, &j.low),
            high: either(&self.high, &j.high),
            whole: self.whole && j.whole,
        }
    }

    pub fn empty(&self) -> bool {
        positive(&sum(&self.low, &self.high))
    }

    /// The number that the interval has, if there is only one.
    pub fn pointed(&self) -> Option<&Fraction> {
        self.low
            .as_ref()
            .filter(|_| nonneg(&sum(&self.low, &self.high)))
    }

    pub fn allows(&self, a: &Fraction) -> bool {
        self.low.as_ref().is_none_or(|low| low <= a)
            && self.high.as_ref().is_none_or(|high| *high <= a.negated())
    }

    /// Only 0 is in the interval.
    fn zero(&self) -> bool {
        nonneg(&self.low) && nonneg(&self.high)
    }

    /// 0 is not in the interval.
    pub fn apart(&self) -> bool {
        positive(&self.low) || positive(&self.high)
    }

    /// The least product of a number `p ≥ 0` in here and a number in `j`.
    fn lowest(&self, j: &Self) -> End {
        let c = j.low.as_ref()?;
        if c.0.is_negative() {
            Some(self.high.as_ref()?.times(c).negated())
        } else {
            Some(self.low.as_ref()?.times(c))
        }
    }

    /// The least product of numbers in two intervals.
    fn least(&self, j: &Self) -> End {
        if nonneg(&self.low) {
            self.lowest(j)
        } else if nonneg(&self.high) {
            self.negated().lowest(&j.negated())
        } else if nonneg(&j.low) {
            j.lowest(self)
        } else if nonneg(&j.high) {
            j.negated().lowest(&self.negated())
        } else {
            let one = self.low.as_ref()?.times(j.high.as_ref()?).negated();
            let two = self.high.as_ref()?.times(j.low.as_ref()?).negated();
            Some(one.min(two))
        }
    }

    pub fn times(&self, j: &Self) -> Self {
        if self.zero() || j.zero() {
            return Self::point(Fraction::integer(0));
        }
        Self {
            low: self.least(j),
            high: self.negated().least(j),
            whole: self.whole && j.whole,
        }
    }

    /// The numbers `1 / q` for `q > 0` in the interval, if there is such a `q`.
    fn under(&self) -> Option<Self> {
        if nonneg(&self.high) {
            return None;
        }
        let low = self
            .high
            .as_ref()
            .map_or(Fraction::integer(0), |b| b.inverse().negated());
        let high = if positive(&self.low) {
            self.low.as_ref().map(|a| a.inverse().negated())
        } else {
            self.whole.then(|| Fraction::integer(-1))
        };
        Some(Self::new(Some(low), high))
    }

    /// The numbers `1 / q` for `q ≠ 0` in the interval, if there is such a `q`.
    pub fn inverse(&self) -> Option<Self> {
        if nonneg(&self.low) {
            self.under()
        } else if nonneg(&self.high) {
            Some(self.negated().under()?.negated())
        } else {
            let end = self.whole.then(|| Fraction::integer(-1));
            Some(Self::new(end.clone(), end))
        }
    }

    /// The numbers `q` such that `q * p` is in here for some `p` in `j`.
    pub fn quotient(&self, j: &Self) -> Option<Self> {
        if self.apart() || j.apart() {
            Some(self.times(&j.inverse()?))
        } else {
            Some(Self::default())
        }
    }

    /// The numbers that are in `t`, too. The ends of integers are rounded.
    fn shrink(&self, t: &Self) -> Self {
        let round = |a: &End| match a {
            Some(a) if self.whole => Some(Fraction::integer(a.ceil())),
            _ => a.clone(),
        };
        Self {
            low: both(&self.low, &round(&t.low)),
            high: both(&self.high, &round(&t.high)),
            whole: self.whole || t.whole,
        }
    }

    /// The values of `|q| ^ n`, if `even` is true, or of `q ^ n` for an odd `n`.
    pub fn power(&self, even: bool, n: u32, work: &Meter) -> Self {
        let up = |a: &End| a.as_ref().map(|a| a.power(n, work));
        let down = |a: &End| a.as_ref().map(|a| a.negated().power(n, work).negated());
        let (low, high) = if !even {
            (up(&self.low), up(&self.high))
        } else if nonneg(&self.low) {
            (up(&self.low), down(&self.high))
        } else if nonneg(&self.high) {
            (up(&self.high), down(&self.low))
        } else {
            let high = either(&down(&self.low), &down(&self.high));
            (Some(Fraction::integer(0)), high)
        };
        let whole = self.whole;
        Self { low, high, whole }
    }

    /// How many integers there are, or 1 if there is only one number.
    pub fn size(&self) -> Option<Z> {
        let (a, b) = (self.low.as_ref()?, self.high.as_ref()?);
        if self.whole {
            Some((Z::one() - a.ceil() - b.ceil()).max(Z::zero()))
        } else {
            (!a.plus(b).0.is_negative()).then(Z::one)
        }
    }
}

/// The numbers `w ≥ 0` with `w ^ n` in `t`, if there are any. If `whole` is
/// true, they are integers.
pub(super) fn roots(n: u32, whole: bool, t: &Interval, work: &Meter) -> Option<Interval> {
    if n == 1 {
        return Some(t.clone());
    }
    if positive(&t.high) {
        return None;
    }
    // The root of the numerator, if the denominator is a power, and whether it is exact.
    let root = |a: &Fraction| {
        if !work.power(a, n) {
            return (Z::zero(), true);
        }
        let scaled = a.0.abs() * a.1.pow(n - 1);
        let b = scaled.nth_root(n);
        let exact = b.pow(n) == scaled;
        (b, exact)
    };
    let over = |b: Z, a: &Fraction| Fraction::new(b, a.1.clone()).unwrap();
    if let Some(a) = t.pointed() {
        let (b, exact) = root(a);
        return exact.then(|| Interval::point(over(b, a)));
    }
    let round = |a: &Fraction| {
        if whole {
            Fraction::integer(a.ceil())
        } else {
            a.clone()
        }
    };
    let low = match &t.low {
        Some(a) if a.0.is_positive() => {
            let a = round(a);
            let (b, exact) = root(&a);
            over(if whole && !exact { b + 1 } else { b }, &a)
        }
        _ => Fraction::integer(0),
    };
    let high = t.high.as_ref().map(|b| {
        let a = round(b).negated();
        let (b, exact) = root(&a);
        over(if whole || exact { b } else { b + 1 }, &a).negated()
    });
    Some(Interval::new(Some(low), high))
}

/// An interval for each of some names. The names are places in a row.
#[derive(Clone, Debug, Default)]
pub(super) struct Region(pub Vec<(usize, Interval)>);

impl Region {
    pub fn find(&self, n: usize) -> Interval {
        let known = self.0.iter().find(|(m, _)| *m == n);
        known.map_or_else(Interval::default, |(_, i)| i.clone())
    }

    /// The value of the name `n` is in `t`, too, if this is possible.
    pub fn cut(mut self, n: usize, t: &Interval) -> Option<Self> {
        if let Some((_, i)) = self.0.iter_mut().find(|(m, _)| *m == n) {
            *i = i.shrink(t);
            if i.empty() {
                return None;
            }
        }
        Some(self)
    }

    /// A region with the rows of both.
    pub fn hull(x: Option<Self>, y: Option<Self>) -> Option<Self> {
        let (Some(x), Some(y)) = (&x, &y) else {
            return x.or(y);
        };
        let pairs = x.0.iter().zip(&y.0);
        Some(Self(
            pairs.map(|((n, i), (_, j))| (*n, i.join(j))).collect(),
        ))
    }
}
