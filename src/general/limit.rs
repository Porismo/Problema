//! The limits that conditions give to names without a list of values, like
//! `Problema/Seek.lean`.
use super::bounds::Claim;
use super::interval::*;
use super::*;
use std::rc::Rc;

/// So many values of one name are listed at most, on each side of 0.
const REACH: u32 = 65536;
const ROUNDS: usize = 4;

/// The conditions, the names without a list of values and those that are integers.
pub(super) struct Limits<'a> {
    pub claims: Vec<Rc<Claim>>,
    pub names: Vec<usize>,
    pub integers: Vec<usize>,
    pub work: &'a Meter,
}

/// What the conditions say: there is no solution, one of the names has only
/// these values, or neither.
pub(super) enum Limit {
    Never,
    Among(usize, Vec<Atom>, Region),
    Open(Region),
}

/// Some integers from the first one on.
type Run = (Z, Z);

fn below(up: bool, end: Z) -> Interval {
    let end = Some(Fraction::integer(end));
    if up {
        Interval::new(None, end)
    } else {
        Interval::new(end, None)
    }
}

/// The numbers `q ≥ t`, or `-q ≥ t`.
fn beyond(up: bool, t: &Z) -> Interval {
    below(!up, t.clone())
}

/// The other integers.
fn before(up: bool, t: &Z) -> Interval {
    below(up, 1 - t)
}

/// The second interval has an end that the first one has not, or at most three
/// quarters of its integers.
fn progress(x: &Region, y: &Region) -> bool {
    x.0.iter().zip(&y.0).any(|((_, i), (_, j))| {
        i.low.is_none() && j.low.is_some()
            || i.high.is_none() && j.high.is_some()
            || i.size().zip(j.size()).is_some_and(|(m, n)| n * 4 <= m * 3)
    })
}

/// The name with the fewest values and their number.
fn fewest(x: &Region, names: &[usize]) -> Option<(Z, usize)> {
    let sizes = names.iter().filter_map(|n| Some((x.find(*n).size()?, *n)));
    sizes.reduce(|a, b| if a.0 <= b.0 { a } else { b })
}

fn upward((first, size): Run) -> Vec<Atom> {
    let last = &first + size;
    search::integers(first, last - 1)
        .map(Atom::integer)
        .collect()
}

/// Halve `w`, as long as nothing is possible from the half on.
fn halve(out: &dyn Fn(&Z) -> bool, mut w: Z) -> Z {
    for _ in 0..16 {
        let half = &w / 2;
        if !out(&half) {
            break;
        }
        w = half;
    }
    w
}

/// Double `w` until nothing is possible from there on.
fn climb(out: &dyn Fn(&Z) -> bool) -> Z {
    let mut w = Z::one();
    for _ in 0..16 {
        if out(&w) {
            break;
        }
        w *= 2;
    }
    w
}

fn ceil(a: &End) -> Z {
    a.as_ref().map_or_else(Z::zero, Fraction::ceil)
}

impl Limits<'_> {
    /// Use all conditions some times, as long as this makes the region much
    /// smaller and none of these names has only one value left.
    fn tighten(&self, names: &[usize], mut x: Region) -> Option<Region> {
        for _ in 0..ROUNDS {
            let mut y = x.clone();
            for claim in &self.claims {
                y = claim.narrow(y, self.work)?;
            }
            let more = progress(&x, &y) && fewest(&y, names).is_none_or(|(k, _)| k > Z::one());
            x = y;
            if !more {
                break;
            }
        }
        Some(x)
    }

    fn squeeze(&self, x: Region) -> Option<Region> {
        self.tighten(&self.names, x)
    }

    /// The conditions are impossible in a region.
    fn fails(&self, x: Option<Region>) -> bool {
        let Some(x) = x.and_then(|x| self.tighten(&[], x)) else {
            return true;
        };
        self.claims.iter().any(|c| c.clash(&x, self.work))
    }

    /// The conditions are impossible if the name `n` has a value beyond `t`.
    fn out(&self, x: &Region, n: usize, up: bool, t: &Z) -> bool {
        self.fails(x.clone().cut(n, &beyond(up, t)))
    }

    /// Look for a limit of a name on one side, if it has none there.
    fn side(&self, x: Region, n: usize, up: bool) -> Option<Region> {
        let i = x.find(n);
        let (near, far) = if up { (i.low, i.high) } else { (i.high, i.low) };
        if far.is_some() {
            return Some(x);
        }
        let start = ceil(&near);
        let out = |w: &Z| self.out(&x, n, up, &(&start + w));
        if !out(&REACH.into()) {
            return Some(x);
        }
        let w = climb(&out);
        if !out(&w) {
            return Some(x);
        }
        x.clone().cut(n, &before(up, &(&start + w)))
    }

    /// The integers of an interval. If there are many, those at the far end are
    /// left out where the conditions are impossible.
    fn range(&self, x: &Region, n: usize, up: bool) -> Option<Run> {
        let i = x.find(n);
        let (a, b) = (i.low.as_ref()?.ceil(), i.high.as_ref()?.ceil());
        let k = (Z::one() - &a - &b).max(Z::zero());
        if k <= Z::from(16) {
            return Some((a, k));
        }
        if k > Z::from(REACH) {
            return None;
        }
        let start = if up { a.clone() } else { b };
        let out = |w: &Z| self.out(x, n, up, &(&start + w));
        let w = halve(&out, k.clone());
        Some(if !out(&w) {
            (a, k)
        } else if up {
            (a, w)
        } else {
            (1 - (&start + &w), w)
        })
    }

    /// What `f` finds where the name is at least `t`, or at most `-t`.
    fn half<T: Default>(
        &self,
        x: &Region,
        n: usize,
        up: bool,
        t: u8,
        f: impl Fn(&Region) -> Option<T>,
    ) -> Option<T> {
        let part = x.clone().cut(n, &beyond(up, &t.into()));
        let Some(x) = part.and_then(|x| self.squeeze(x)) else {
            return Some(T::default());
        };
        f(&x)
    }

    /// The integers below 0 and the others.
    fn halves(&self, x: &Region, n: usize) -> Option<Vec<Atom>> {
        let part = |up, t| {
            self.half(x, n, up, t, |x: &Region| {
                self.range(x, n, up).filter(|_| x.find(n).whole)
            })
        };
        let (a, b): (Run, Run) = (part(false, 1)?, part(true, 0)?);
        if !a.1.is_zero() && &a.0 + &a.1 > b.0 {
            return None;
        }
        let mut out = upward(a);
        out.extend(upward(b));
        Some(out)
    }

    /// The values of a name, if it has limits.
    fn list(&self, x: &Region, n: usize) -> Option<Vec<Atom>> {
        let i = x.find(n);
        let single = |x: &Region| Some(vec![Atom::Number(x.find(n).pointed()?.clone())]);
        if i.whole {
            let k = i.size()?;
            if k <= Z::from(4) {
                Some(upward((ceil(&i.low), k)))
            } else if nonneg(&i.low) {
                self.range(x, n, true).map(upward)
            } else if positive(&i.high) {
                self.range(x, n, false).map(upward)
            } else {
                self.halves(x, n)
            }
        } else if self.integers.contains(&n) {
            None
        } else {
            let sides = || {
                let mut out = self.half(x, n, false, 0, single)?;
                out.extend(self.half(x, n, true, 0, single)?);
                Some(search::once(out))
            };
            single(x).or_else(sides).or_else(|| self.solved(x, n))
        }
    }

    /// The values that an equation leaves for a name.
    fn solved(&self, x: &Region, n: usize) -> Option<Vec<Atom>> {
        let mut roots = self.claims.iter().map(|c| c.roots(x, n, self.work));
        let roots = roots.find_map(|roots| roots)?;
        Some(search::once(roots.into_iter().map(Atom::Number).collect()))
    }

    /// The first name with a list of values.
    fn first(&self, x: Region) -> Limit {
        let mut lists = self.names.iter().map(|n| (*n, self.list(&x, *n)));
        match lists.find_map(|(n, vs)| Some((n, vs?))) {
            Some((n, vs)) => Limit::Among(n, vs, x),
            None => Limit::Open(x),
        }
    }

    /// Leave out the least value of a name, or the greatest one, if the
    /// conditions are impossible there.
    fn shave(&self, x: &Region, n: usize, up: bool) -> Option<Option<Region>> {
        let i = x.find(n);
        let end = if up { i.high } else { i.low };
        let t = end.filter(|_| i.whole)?.ceil() + 1;
        self.fails(x.clone().cut(n, &before(!up, &t)))
            .then(|| x.clone().cut(n, &beyond(!up, &t)))
    }

    /// The values of the name with the fewest ones, if there are limits for one.
    fn pick(&self, x: &Region) -> Option<Limit> {
        let (_, n) = fewest(x, &self.names)?;
        Some(Limit::Among(n, self.list(x, n)?, x.clone()))
    }

    /// Look for limits, then for ends that can be left out.
    pub fn find(&self, mut x: Region) -> Limit {
        for _ in 0..16 {
            let Some(y) = self.squeeze(x) else {
                return Limit::Never;
            };
            if let Some(limit) = self.pick(&y) {
                return limit;
            }
            let sides = self.names.iter().try_fold(y, |y, n| {
                if !y.find(*n).whole {
                    return Some(y);
                }
                self.side(self.side(y, *n, true)?, *n, false)
            });
            let Some(y) = sides else {
                return Limit::Never;
            };
            if let Some(limit) = self.pick(&y) {
                return limit;
            }
            let ends = self.names.iter().flat_map(|n| [(*n, false), (*n, true)]);
            let shaved = { ends }.find_map(|(n, up)| self.shave(&y, n, up));
            match shaved {
                None => return self.first(y),
                Some(None) => return Limit::Never,
                Some(Some(y)) => x = y,
            }
        }
        Limit::Open(x)
    }
}
