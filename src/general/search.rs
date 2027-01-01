//! The search for an answer. Nothing here is trusted: Lean repeats it.
use super::bounds::{Claim, Estimate, Number, and, never};
use super::interval::{BITS, Interval, Meter, Region, WORD};
use super::limit::{Limit, Limits};
use super::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ops::ControlFlow::{self, Break, Continue};
use std::rc::Rc;

/// The work of one question, counted in values and expressions. Lean and
/// Nanoda repeat this work in their kernels.
pub(super) const WORK: usize = 1 << 17;
/// The work of a search with candidates. Lean tests only the rows it finds.
const TRIAL: usize = 1 << 18;
/// The work of all these searches for one question.
pub(super) const TRIALS: usize = 1 << 21;
/// The work of an ordinary family.
const FAMILY: usize = 1 << 6;
/// The tuples from which `subset` forms sets. There are 2^n of these.
pub(super) const BASE: usize = 15;
/// The work of a search after which another way to search is worth a try.
const MUCH: usize = 1 << 12;

/// The values of the names that have one, by their places.
type Row = Vec<Option<Atom>>;

/// Why a calculation ends without a result. If something is not settled, the
/// rest of a question can still decide it. The kernel says the same.
pub(super) enum Stop {
    Open(String),
    Fail(anyhow::Error),
}
pub(super) type Settled<T> = std::result::Result<T, Stop>;

impl From<anyhow::Error> for Stop {
    fn from(e: anyhow::Error) -> Self {
        Stop::Fail(e)
    }
}

impl From<Stop> for anyhow::Error {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Open(why) => anyhow::anyhow!(why),
            Stop::Fail(e) => e,
        }
    }
}

/// A condition of a search.
#[derive(Clone, Copy)]
pub(super) struct Clause<'a> {
    places: Places,
    test: Test<'a>,
    /// Whether it needs the answer to a question of the dictionary.
    asks: bool,
}

#[derive(Clone, Copy)]
enum Test<'a> {
    True(&'a Expr),
    /// The value of a name is in its range.
    Within(&'a Item),
    /// The expression is not true.
    Other(&'a Expr),
    /// A cost is less than the given one, if the second part is true, or greater.
    Better(&'a [Expr], bool, &'a [Fraction]),
}

impl<'a> Clause<'a> {
    fn within(item: &'a Item) -> Self {
        Self {
            places: item.needs | 1 << item.place,
            test: Test::Within(item),
            asks: item.values.asks(),
        }
    }

    fn other(e: &'a Expr) -> Self {
        Self {
            places: e.places(),
            test: Test::Other(e),
            asks: e.asks(),
        }
    }

    fn better(cost: &'a [Expr], least: bool, than: &'a [Fraction]) -> Self {
        Self {
            places: cost.iter().fold(0, |out, e| out | e.places()),
            test: Test::Better(cost, least, than),
            asks: cost.iter().any(Expr::asks),
        }
    }
}

/// Candidates for names without limits. Rationals are built lazily only when
/// an unbounded rational variable is actually enumerated (Law 6).
struct Trial {
    integers: Candidates,
    rationals: OnceCell<Candidates>,
    size: i64,
}

/// Numbers in the order of the search, and their places from the least to the
/// greatest.
struct Candidates(Vec<Fraction>, Vec<usize>);

impl Candidates {
    fn new(xs: Vec<Fraction>) -> Self {
        let mut places: Vec<_> = (0..xs.len()).collect();
        places.sort_by(|i, j| xs[*i].cmp(&xs[*j]));
        Self(xs, places)
    }

    /// Those in an interval. This looks only at a few of the others.
    fn within(&self, i: &Interval) -> impl Iterator<Item = &Fraction> {
        let Self(xs, places) = self;
        let below = |k: &usize| i.low.as_ref().is_some_and(|low| xs[*k] < *low);
        let places = &places[places.partition_point(below)..];
        let end = places.partition_point(|k| i.allows(&xs[*k]));
        let mut places = places[..end].to_vec();
        places.sort_unstable();
        places.into_iter().map(|k| &xs[k])
    }
}

/// The search for one question.
#[derive(Clone, Copy)]
struct Scan<'a> {
    plan: &'a Plan,
    trial: Option<&'a Trial>,
}

/// What is left of a search: names without a value, the conditions about them,
/// and an interval for each of them that is a number.
struct Rest<'a> {
    items: Vec<&'a Item>,
    clauses: Vec<Clause<'a>>,
    region: Region,
}

/// Takes a row that was found, or a part of a row and why the rows with this
/// part are not settled. The search ends if the result is `true`.
type Visit<'a> = dyn FnMut(&Search, &mut Row, Option<String>) -> Settled<bool> + 'a;

pub(super) struct Search<'a> {
    given: &'a given::Given,
    work: Meter,
    results: RefCell<HashMap<String, Settled<Vec<Atom>>>>,
    /// The ranges in which the work ran out, first the one inside all others.
    long: RefCell<Vec<Key>>,
}

/// The work of a family. Lean calculates the results again each time.
pub(super) fn weight(family: &V) -> usize {
    let cost = fragments::find(family).map_or(1, |f| (f.cost)(family));
    FAMILY.saturating_mul(cost)
}

/// The start of a long expression, for a message.
fn brief(v: &V) -> String {
    let text = spaced(v);
    match text.char_indices().nth(200) {
        Some((end, _)) => format!("{} …", &text[..end]),
        None => text,
    }
}

/// A family with 1 for every name.
fn ones(v: &V) -> V {
    match v {
        V::Array(xs) if xs.first().is_some_and(|x| x == "var") => j!(1),
        V::Array(xs) => V::Array(xs.iter().map(ones).collect()),
        _ => v.clone(),
    }
}

/// The defined results of a family, each of them once.
pub(super) fn results(family: &V) -> Result<Vec<Atom>> {
    fractions::check(family)?;
    let xs = fractions::values(family)?;
    Ok(xs.into_iter().map(Atom::Number).collect())
}

/// The last copy of a repeated value stays, as in `General.once`.
pub(super) fn once(xs: Vec<Atom>) -> Vec<Atom> {
    let mut seen = Set::new();
    let mut keep = vec![false; xs.len()];
    for (i, x) in xs.iter().enumerate().rev() {
        keep[i] = seen.insert(x);
    }
    xs.into_iter()
        .zip(keep)
        .filter_map(|(x, k)| k.then_some(x))
        .collect()
}

pub(super) fn integers(lo: Z, hi: Z) -> impl Iterator<Item = Z> {
    std::iter::successors(Some(lo), |x| Some(x + 1)).take_while(move |x| *x <= hi)
}

/// The steps for a member. Lean compares up to four parts in one step.
fn steps<'a>(members: impl IntoIterator<Item = &'a Tuple>) -> usize {
    members.into_iter().next().map_or(0, Vec::len).div_ceil(4)
}

/// The work to put a list in order. Lean begins with the parts that are in
/// order, and puts two together each time.
fn order<T: Ord>(xs: &[T]) -> usize {
    let cuts = xs.windows(2).filter(|w| w[0] >= w[1]).count();
    let rounds = (cuts + 1).next_power_of_two().ilog2() as usize;
    xs.len() * (2 + rounds) / 2
}

/// The number of steps to compare two lists. It ends at the first difference.
fn common<T: PartialEq>(a: impl IntoIterator<Item = T>, b: impl IntoIterator<Item = T>) -> usize {
    a.into_iter().zip(b).take_while(|(x, y)| x == y).count()
}

/// The work for the members that Lean looks at or compares for an operator on
/// sets.
fn effort(tag: &str, xs: &[Atom]) -> usize {
    let size = |x: &Atom| match x {
        Atom::Set(s) => s.len(),
        _ => 0,
    };
    let sizes = xs.iter().map(size);
    let members = match (tag, xs) {
        ("in" | "size" | "eq" | "ne", _) => sizes.max().unwrap_or(0),
        ("subset" | "intersection" | "difference", [s, rest @ ..]) => {
            size(s) * rest.iter().map(size).sum::<usize>()
        }
        _ => 0,
    };
    let steps = xs.iter().map(|x| match x {
        Atom::Set(s) => steps(s.as_ref()),
        _ => 0,
    });
    members * steps.max().unwrap_or(0)
}

/// The values that a name can have. Lean writes down only the part of a range
/// that it looks at. Subsets stream lazily by bitmask without materializing 2^n sets.
enum List {
    All(Vec<Atom>),
    Range(Z, Z),
    Subsets(Vec<Tuple>),
}

fn subset_at(tuples: &[Tuple], bits: usize) -> Atom {
    Atom::set(
        tuples
            .iter()
            .enumerate()
            .filter(|(i, _)| (bits >> i) & 1 == 1)
            .map(|(_, m)| m.clone()),
    )
}

impl List {
    fn each<'a>(self, search: &'a Search) -> Box<dyn Iterator<Item = Settled<Atom>> + 'a> {
        match self {
            List::All(xs) => Box::new(xs.into_iter().map(Ok)),
            // One step for the number and one for the name.
            List::Range(lo, hi) => Box::new(integers(lo, hi).map(|x| {
                search.spend(2)?;
                Ok(Atom::integer(x))
            })),
            List::Subsets(tuples) => {
                let count = 1usize << tuples.len();
                Box::new((0..count).map(move |bits| Ok(subset_at(&tuples, bits))))
            }
        }
    }

    fn len(&self) -> usize {
        match self {
            List::All(xs) => xs.len(),
            List::Range(lo, hi) if hi < lo => 0,
            List::Range(lo, hi) => usize::try_from(hi - lo + 1).unwrap_or(usize::MAX),
            List::Subsets(tuples) => 1usize << tuples.len(),
        }
    }

    fn all(&self) -> Vec<Atom> {
        match self {
            List::All(xs) => xs.clone(),
            List::Range(lo, hi) => integers(lo.clone(), hi.clone())
                .map(Atom::integer)
                .collect(),
            List::Subsets(tuples) => (0..1usize << tuples.len())
                .map(|bits| subset_at(tuples, bits))
                .collect(),
        }
    }

    fn has(&self, v: &Atom) -> bool {
        match (self, v) {
            (List::All(xs), v) => xs.contains(v),
            (List::Range(lo, hi), Atom::Number(n)) => n.whole() && *lo <= n.0 && n.0 <= *hi,
            (List::Subsets(tuples), Atom::Set(s)) => {
                s.iter().all(|m| tuples.binary_search(m).is_ok())
            }
            _ => false,
        }
    }
}

fn apply(tag: &str, xs: &[Atom]) -> Result<Option<Atom>> {
    use Atom::{Number as N, Set as S, Truth as T};
    let q = match (tag, xs) {
        ("tuple", _) => return Ok(Some(Atom::Tuple(xs.to_vec()))),
        ("in", [parts @ .., S(s)]) => return Ok(Some(T(s.contains(parts)))),
        ("size", [S(s)]) => return Ok(Some(Atom::integer(s.len()))),
        ("subset", [S(s), S(t)]) => return Ok(Some(T(s.is_subset(t)))),
        ("intersection" | "difference", [S(first), rest @ ..]) => {
            let mut all = first.as_ref().clone();
            for x in rest {
                let S(s) = x else { bail!("expected a set") };
                all.retain(|m| s.contains(m) == (tag == "intersection"));
            }
            return Ok(Some(S(Arc::new(all))));
        }
        ("eq", [a, b]) => return Ok(Some(T(a == b))),
        ("ne", [a, b]) => return Ok(Some(T(a != b))),
        ("distinct", _) => {
            let all = xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x));
            return Ok(Some(T(all)));
        }
        ("not", [T(a)]) => return Ok(Some(T(!a))),
        ("le", [N(a), N(b)]) => return Ok(Some(T(a <= b))),
        ("lt", [N(a), N(b)]) => return Ok(Some(T(a < b))),
        ("ge", [N(a), N(b)]) => return Ok(Some(T(a >= b))),
        ("gt", [N(a), N(b)]) => return Ok(Some(T(a > b))),
        ("neg", [N(a)]) => Some(a.negated()),
        ("abs", [N(a)]) => Some(Fraction(a.0.abs(), a.1.clone())),
        ("floor", [N(a)]) => Some(Fraction::integer(a.floor())),
        ("add", [N(first), rest @ ..]) => {
            let mut sum = first.clone();
            for x in rest {
                let N(b) = x else { bail!("expected a number") };
                sum = sum.plus(b);
            }
            Some(sum)
        }
        ("mul", [N(first), rest @ ..]) => {
            let mut product = first.clone();
            for x in rest {
                let N(b) = x else { bail!("expected a number") };
                product = product.times(b);
            }
            Some(product)
        }
        ("sub", [N(a), N(b)]) => Some(a.plus(&b.negated())),
        ("div", [N(a), N(b)]) => Fraction::new(&a.0 * &b.1, &a.1 * &b.0),
        ("min", [N(a), N(b)]) => Some(a.min(b).clone()),
        ("max", [N(a), N(b)]) => Some(a.max(b).clone()),
        ("mod", [N(a), N(b)]) => {
            // Defined for integers. The result is not negative.
            if a.whole() && b.whole() && !b.0.is_zero() {
                Some(Fraction::integer(a.0.mod_floor(&b.0.abs())))
            } else {
                None
            }
        }
        ("pow", [N(a), N(n)]) => {
            if !n.whole() || (a.0.is_zero() && n.0.is_negative()) {
                None
            } else {
                let size = n.0.magnitude().to_u32().filter(|&k| {
                    u64::from(k) <= BITS && u64::from(k) * a.0.bits().max(a.1.bits()) <= BITS
                });
                let k = size.context("a power is too large")?;
                let (x, y) = (a.0.pow(k), a.1.pow(k));
                if n.0.is_negative() {
                    Fraction::new(y, x)
                } else {
                    Fraction::new(x, y)
                }
            }
        }
        _ => bail!("invalid operands of {tag}"),
    };
    if let Some(q) = &q {
        ensure!(
            q.0.bits() <= BITS && q.1.bits() <= BITS,
            "a number is too large"
        );
    }
    Ok(q.map(N))
}

impl<'a> Search<'a> {
    pub fn new(given: &'a given::Given, work: usize) -> Self {
        Self {
            given,
            work: Meter::new(work),
            results: RefCell::default(),
            long: RefCell::default(),
        }
    }

    fn spend(&self, n: usize) -> Result<()> {
        let enough = self.work.spend(n);
        ensure!(
            enough || !self.work.divisors.get(),
            "the search for rational values is too long. Use an equation with smaller coefficients, or fewer values of the other names"
        );
        ensure!(
            enough,
            "the search is too long. Give the names fewer values or add a condition that fails early"
        );
        Ok(())
    }

    /// The set of the members in a list.
    fn set(&self, members: Vec<Tuple>) -> Result<Option<Atom>> {
        let most = limits::STATES;
        ensure!(
            members.len() <= most,
            "a set can be made from up to {most} values"
        );
        self.spend(order(&members) * steps(&members))?;
        Ok(Some(Atom::set(members)))
    }

    /// The work to see whether the values differ from each other, as in
    /// `General.Members.differ`. Lean puts many single values in order. It
    /// compares all pairs of sets and of up to 16 single values.
    fn differ(&self, xs: &[Atom]) -> Result<()> {
        let sets = xs.iter().filter_map(|x| match x {
            Atom::Set(s) => Some(s),
            _ => None,
        });
        let sets: Vec<_> = sets.collect();
        if sets.is_empty() {
            let n = xs.len();
            self.spend(if n > 16 { order(xs) } else { n * n / 16 })?;
        }
        for (i, a) in sets.iter().enumerate() {
            let same = sets[i + 1..].iter().map(|b| common(a.iter(), b.iter()));
            self.spend((xs.len() + same.sum::<usize>()) / 4)?;
        }
        Ok(())
    }

    /// The values in a list, each of them once, as in `General.Members.apart`.
    fn apart(&self, xs: Vec<Atom>) -> Result<Vec<Atom>> {
        let n = xs.len();
        self.differ(&xs)?;
        let xs = once(xs);
        if xs.len() < n {
            // Lean compares all pairs in order to find the repeated values.
            self.differ(&xs)?;
            self.spend(n * n)?;
        }
        Ok(xs)
    }

    /// Calculations with large numbers and with sets take more work.
    fn apply(&self, tag: &str, xs: &[Atom]) -> Result<Option<Atom>> {
        match tag {
            "set" => return self.set(xs.iter().map(|x| x.clone().member()).collect()),
            "union" => {
                let members = xs.iter().filter_map(|x| match x {
                    Atom::Set(s) => Some(s.iter().cloned()),
                    _ => None,
                });
                return self.set(members.flatten().collect());
            }
            "distinct" => self.differ(xs)?,
            _ => self.spend(effort(tag, xs))?,
        }
        let v = apply(tag, xs)?;
        if let Some(Atom::Number(q)) = &v {
            self.spend(((q.0.bits() + q.1.bits()) / WORD) as usize)?;
        }
        Ok(v)
    }

    /// The results of a family. If it cannot read its arguments in this row,
    /// nothing is settled here.
    fn call(&self, c: &Call, row: &Row) -> Settled<Vec<Atom>> {
        let values = c.values(row)?;
        let family = c.fill(&values);
        self.spend(weight(&family))?;
        let key = family.to_string();
        if let Some(xs) = self.results.borrow().get(&key) {
            return match xs {
                Err(Stop::Open(why)) => Err(Stop::Open(why.clone())),
                xs => Ok(xs.as_ref().map_or(vec![], Vec::clone)),
            };
        }
        let place = || format!("in {}", brief(&family));
        let found = match fractions::readable(&family) {
            Err(e) => Err(Stop::Open(format!("{}: {e:#}", place()))),
            Ok(()) => Ok(results(&family).with_context(place)?),
        };
        let out = match &found {
            Err(Stop::Open(why)) => Err(Stop::Open(why.clone())),
            _ => {
                _ = c.sample.set(values);
                Ok(found.as_ref().map_or(vec![], Vec::clone))
            }
        };
        self.results.borrow_mut().insert(key, found);
        out
    }

    /// The answer to a question of the dictionary. Without a certificate,
    /// nothing is settled here.
    fn answer(&self, c: &Call, row: &Row) -> Settled<Option<Atom>> {
        self.spend(FAMILY)?;
        let values = c.values(row)?;
        if c.sample.get().is_none() && c.readable(&values) {
            _ = c.sample.set(values.clone());
        }
        self.given.answer(&c.family[1], &values)
    }

    pub fn eval(&self, e: &Expr, row: &mut Row) -> Settled<Option<Atom>> {
        self.spend(1)?;
        Ok(match e {
            Expr::Atom(v) => Some(v.clone()),
            Expr::Name(i) => row[*i].clone(),
            Expr::Table(cols, rows) => {
                self.spend(rows.len())?;
                let key = self.each(cols, row)?;
                if let Some(key) = &key {
                    let same = rows.iter().map(|row| common(row, key));
                    self.spend(same.sum::<usize>() / 4)?;
                }
                key.map(|key| Atom::Truth(rows.contains(&key)))
            }
            Expr::Result(call) => match self.call(call, row)?.as_slice() {
                [x] => Some(x.clone()),
                _ => None,
            },
            Expr::Answer(call) => self.answer(call, row)?,
            Expr::Ask(tag, plan, body) => self.ask(tag, plan, body, row)?,
            Expr::Apply(tag, xs) => match (tag.as_str(), xs.as_slice()) {
                // The other part does not have to be settled.
                ("if" | "when", [c, parts @ ..]) => match (self.eval(c, row)?, parts) {
                    (Some(Atom::Truth(true)), [a, ..]) => self.eval(a, row)?,
                    (Some(Atom::Truth(false)), [_, b]) => self.eval(b, row)?,
                    _ => None,
                },
                _ => {
                    let v = self.operate(tag, xs, row)?;
                    self.settled(v, xs, row)?
                }
            },
        })
    }

    /// The value of a part, if it has one that is settled.
    fn part(&self, e: &Expr, row: &mut Row) -> Settled<Option<Atom>> {
        match self.eval(e, row) {
            Err(Stop::Open(_)) => Ok(None),
            v => v,
        }
    }

    /// That there is no value is settled only if all parts are.
    fn settled<T>(&self, v: Option<T>, parts: &[Expr], row: &mut Row) -> Settled<Option<T>> {
        if v.is_none() {
            for e in parts.iter().filter(|e| !e.sure()) {
                self.eval(e, row)?;
            }
        }
        Ok(v)
    }

    fn operate(&self, tag: &str, xs: &[Expr], row: &mut Row) -> Settled<Option<Atom>> {
        use Atom::Truth as T;
        Ok(match (tag, xs) {
            // One part can decide the value even if another is undefined.
            ("and" | "or", xs) => {
                let end = tag == "or";
                let mut known = true;
                for x in xs {
                    match self.part(x, row)? {
                        Some(T(b)) if b == end => return Ok(Some(T(end))),
                        Some(_) => (),
                        None => known = false,
                    }
                }
                known.then_some(T(!end))
            }
            ("implies", [a, b]) => match (self.part(a, row)?, self.part(b, row)?) {
                (Some(T(false)), _) | (_, Some(T(true))) => Some(T(true)),
                (Some(_), Some(_)) => Some(T(false)),
                _ => None,
            },
            (_, [a]) => {
                let Some(v0) = self.part(a, row)? else {
                    return Ok(None);
                };
                self.apply(tag, &[v0])?
            }
            (_, [a, b]) => {
                let Some(v0) = self.part(a, row)? else {
                    return Ok(None);
                };
                let Some(v1) = self.part(b, row)? else {
                    return Ok(None);
                };
                self.apply(tag, &[v0, v1])?
            }
            (_, xs) => {
                let mut values = Vec::with_capacity(xs.len());
                for x in xs {
                    match self.part(x, row)? {
                        Some(v) => values.push(v),
                        None => return Ok(None),
                    }
                }
                self.apply(tag, &values)?
            }
        })
    }

    /// The values of several expressions, if all of them have one.
    fn each(&self, xs: &[Expr], row: &mut Row) -> Settled<Option<Vec<Atom>>> {
        let mut out = Some(Vec::with_capacity(xs.len()));
        for x in xs {
            let v = self.part(x, row)?;
            out = out.zip(v).map(|(mut out, v)| {
                out.push(v);
                out
            });
            if out.is_none() {
                break;
            }
        }
        self.settled(out, xs, row)
    }

    /// The numbers of a cost, if all of them have a value.
    fn cost(&self, xs: &[Expr], row: &mut Row) -> Settled<Option<Vec<Fraction>>> {
        let numbers = self.each(xs, row)?.map(|xs| {
            let numbers = xs.into_iter().filter_map(|x| match x {
                Atom::Number(q) => Some(q),
                _ => None,
            });
            numbers.collect()
        });
        Ok(numbers)
    }

    fn truth(&self, e: &Expr, row: &mut Row) -> Settled<bool> {
        Ok(self.eval(e, row)? == Some(Atom::Truth(true)))
    }

    fn holds(&self, clause: &Clause, row: &mut Row) -> Settled<bool> {
        match clause.test {
            Test::True(e) => self.truth(e, row),
            Test::Within(item) => {
                let values = self.values(&item.values, row)?;
                Ok(row[item.place].as_ref().is_some_and(|v| values.has(v)))
            }
            Test::Other(e) => Ok(!self.truth(e, row)?),
            Test::Better(cost, least, than) => Ok(self.cost(cost, row)?.is_some_and(|w| {
                if least {
                    w.as_slice() < than
                } else {
                    w.as_slice() > than
                }
            })),
        }
    }

    fn ask(&self, tag: &str, plan: &Plan, all: &[Expr], row: &mut Row) -> Settled<Option<Atom>> {
        let direct = plan.direct && all.iter().all(Expr::sure);
        let body = all.first();
        // A claim holds if no solution makes it fail.
        let fails = body.filter(|_| tag == "prove" && !direct);
        let fails = fails.map(Clause::other);
        let any = tag == "exists" || fails.is_some();
        let mut open = None;
        let mut count = 0usize;
        let mut members = vec![];
        let mut total = match tag {
            "sum" => Some(Atom::integer(0)),
            "product" => Some(Atom::integer(1)),
            _ => None,
        };
        let mut known = true;
        let more = fails.as_slice();
        self.find(plan, more, None, row, &mut |search, row, why| {
            if let Some(why) = why {
                open.get_or_insert(why);
                return Ok(!any);
            }
            count += 1;
            search.spend(1)?;
            let Some(body) = body.filter(|_| !any) else {
                return Ok(any);
            };
            if tag == "prove" {
                known = search.truth(body, row)?;
                return Ok(!known);
            }
            if tag == "set" {
                match search.each(all, row)? {
                    Some(member) => members.push(member),
                    None => known = false,
                }
                let enough = members.len() > limits::STATES;
                return Ok(enough || !known && direct);
            }
            if tag == "unique" {
                total = if count == 1 || !direct {
                    search.eval(body, row)?.filter(|_| count == 1)
                } else {
                    None
                };
                return Ok(false);
            }
            let v = search.eval(body, row)?;
            let op = match tag {
                "sum" => "add",
                "product" => "mul",
                _ => tag,
            };
            total = match (total.take(), v) {
                (Some(t), Some(v)) => search.apply(op, &[t, v])?,
                (t, v) if matches!(tag, "min" | "max") => t.or(v),
                _ => {
                    known = false;
                    None
                }
            };
            Ok(!known && direct)
        })?;
        if let Some(why) = open.filter(|_| !any || count == 0) {
            return Err(Stop::Open(why));
        }
        Ok(match tag {
            "count" => Some(Atom::integer(count)),
            "exists" => Some(Atom::Truth(count > 0)),
            "prove" => Some(Atom::Truth(known && (direct || count == 0))),
            "set" => self.set(members)?.filter(|_| known),
            _ => total,
        })
    }

    /// The values of a name, in the order of `General.pool`.
    fn values(&self, values: &Values, row: &mut Row) -> Settled<List> {
        let xs = match values {
            Values::List(es) => {
                let mut xs = vec![];
                for e in es {
                    xs.extend(self.eval(e, row)?);
                }
                self.apart(xs)?
            }
            Values::Range(a, b) => {
                let (a, b) = (self.eval(a, row)?, self.eval(b, row)?);
                let (Some(Atom::Number(a)), Some(Atom::Number(b))) = (a, b) else {
                    return Ok(List::All(vec![]));
                };
                return Ok(List::Range(a.ceil(), b.floor()));
            }
            Values::From(call) => self.apart(self.call(call, row)?)?,
            Values::Subset(axes) => {
                let lists = axes.iter().map(|axis| self.values(axis, row));
                let tuples = self.subset_tuples(&lists.collect::<Settled<Vec<_>>>()?)?;
                self.spend(1usize << tuples.len())?;
                return Ok(List::Subsets(tuples));
            }
            Values::In(e) => match self.eval(e, row)? {
                Some(Atom::Set(s)) => {
                    self.spend(s.len())?;
                    s.iter().flatten().cloned().collect()
                }
                _ => vec![],
            },
            Values::Integers | Values::Rationals => vec![],
        };
        self.spend(xs.len())?;
        Ok(List::All(xs))
    }

    /// Sorted base tuples from which `List::Subsets` lazily generates every subset
    /// in the exact order of `General.Members.subsets`.
    fn subset_tuples(&self, lists: &[List]) -> Result<Vec<Tuple>> {
        for list in lists {
            self.spend(list.len())?;
        }
        let size = lists.iter().map(List::len);
        let size = size.fold(1usize, |n, len| n.saturating_mul(len));
        ensure!(
            size <= BASE,
            "this base has more than {BASE} members, so it has too many subsets. Use a smaller one or the form with \"sets\""
        );
        // Refuse many sets before they are written down.
        self.spend(1 << size)?;
        let mut tuples: Set<Tuple> = Set::from([vec![]]);
        for list in lists.iter().map(List::all) {
            let longer = tuples.iter().flat_map(|m| {
                list.iter().map(|v| {
                    let mut m = m.clone();
                    m.push(v.clone());
                    m
                })
            });
            tuples = longer.collect();
        }
        Ok(tuples.into_iter().collect())
    }

    /// Whether a value is in a domain, like `General.admits`.
    fn admits(&self, values: &Values, v: &Atom, row: &mut Row) -> Settled<bool> {
        Ok(match (values, v) {
            (Values::Integers, Atom::Number(n)) => n.whole(),
            (Values::Rationals, Atom::Number(_)) => true,
            (Values::Subset(axes), Atom::Set(members)) => {
                let lists = axes.iter().map(|axis| self.values(axis, row));
                let lists = lists.collect::<Settled<Vec<_>>>()?;
                members.iter().all(|m| {
                    m.len() == lists.len() && m.iter().zip(&lists).all(|(v, list)| list.has(v))
                })
            }
            (Values::Integers | Values::Rationals | Values::Subset(_), _) => false,
            _ => self.values(values, row)?.has(v),
        })
    }

    /// Whether all conditions are true. One that is false settles it. So those
    /// that need another answer come last, and no answer is found in vain.
    fn judge(&self, clauses: &[Clause], row: &mut Row) -> Settled<bool> {
        let mut out = Ok(true);
        let clauses = || clauses.iter().enumerate();
        let asking = || clauses().filter(|(_, c)| c.asks);
        for (i, clause) in clauses().filter(|(_, c)| !c.asks).chain(asking()) {
            match self.holds(clause, row) {
                Ok(true) => (),
                Ok(false) => {
                    if !clause.asks {
                        // Lean keeps the order and looks for these answers.
                        self.spend(FAMILY * asking().filter(|(k, _)| *k < i).count())?;
                    }
                    return Ok(false);
                }
                Err(Stop::Open(why)) => out = out.and(Err(Stop::Open(why))),
                end => return end,
            }
        }
        out
    }

    /// Visit the solutions in the order of `General.search`, and between them
    /// what is not settled.
    fn find(
        &self,
        plan: &Plan,
        more: &[Clause],
        trial: Option<&Trial>,
        row: &mut Row,
        visit: &mut Visit,
    ) -> Settled<bool> {
        let items: Vec<_> = plan.items.iter().collect();
        let parts = plan.parts.iter().map(|p| Clause {
            places: p.places,
            test: Test::True(&p.test),
            asks: p.asks,
        });
        let wide = plan.items.iter().filter(|i| i.wide()).map(Clause::within);
        let all: Vec<_> = wide.chain(parts).chain(more.iter().copied()).collect();
        let mut region = Region::default();
        if !plan.direct {
            let start = |i: &&Item| Some((i.place, i.values.start()?));
            region.0 = items.iter().filter_map(start).collect();
        }
        let (now, clauses) = ready(&items, &all);
        let rest = Rest {
            items,
            clauses,
            region,
        };
        self.after(Scan { plan, trial }, &now, &rest, row, visit)
    }

    /// Test conditions, then go on.
    fn after(
        &self,
        scan: Scan,
        now: &[Clause],
        rest: &Rest,
        row: &mut Row,
        visit: &mut Visit,
    ) -> Settled<bool> {
        match self.judge(now, row) {
            Ok(true) => self.seek(scan, rest, row, visit),
            Err(Stop::Open(why)) => {
                // It does not matter if nothing follows.
                let mut some = false;
                self.seek(scan, rest, row, &mut |_, _, _| {
                    some = true;
                    Ok(true)
                })?;
                Ok(some && visit(self, row, Some(why))?)
            }
            end => end,
        }
    }

    /// Give the next name its values. The first one with a list that is settled
    /// comes first, then one that the conditions limit, like `Bounds.seek`.
    fn seek(&self, scan: Scan, rest: &Rest, row: &mut Row, visit: &mut Visit) -> Settled<bool> {
        let items = &rest.items;
        if items.is_empty() {
            return visit(self, row, None);
        }
        let waiting = places(items);
        let known = |i: &&&Item| i.listed() && i.needs & waiting == 0;
        let (mut listed, mut unsettled, mut missing) = (None, None, None);
        for item in items.iter().filter(known) {
            match self.values(&item.values, row) {
                Ok(values) => {
                    listed = Some((item.place, values));
                    break;
                }
                Err(Stop::Open(why)) => _ = unsettled.get_or_insert(why),
                Err(e) => return Err(e),
            }
        }
        let (place, values, region) = if let Some((place, values)) = listed {
            (place, values, rest.region.clone())
        } else {
            match self.limit(rest, row)? {
                Limit::Never => return Ok(false),
                Limit::Among(place, values, region) => {
                    self.spend(values.len())?;
                    (place, List::All(values), region)
                }
                Limit::Open(region) => {
                    let endless = items.iter().filter(|i| !i.listed());
                    let endless: Vec<_> = endless.copied().collect();
                    let (why, trial) = match unsettled {
                        // Values of the other names do not change this.
                        Some(why) => (why, None),
                        None => (unlimited(scan.plan, &endless, &region), scan.trial),
                    };
                    let Some(trial) = trial else {
                        return visit(self, row, Some(why));
                    };
                    missing = Some(why);
                    let place = endless[0].place;
                    let whole = !matches!(endless[0].values, Values::Rationals);
                    let values = trial.list(whole, &region.find(place));
                    (place, List::All(values), region)
                }
            }
        };
        let range = items.iter().find(|i| i.place == place);
        let range = range.filter(|_| matches!(values, List::Range(..)));
        let others = items.iter().filter(|i| i.place != place);
        let items: Vec<_> = others.copied().collect();
        let (now, mut clauses) = ready(&items, &rest.clauses);
        if !scan.plan.direct {
            // Conditions on the newest name come first.
            clauses.sort_by_key(|c| c.places & 1 << place == 0);
        }
        let intervals = region.0.into_iter().filter(|(n, _)| *n != place);
        let rest = Rest {
            items,
            clauses,
            region: Region(intervals.collect()),
        };
        let failed = |stop: &Stop| {
            if let Some(item) = range.filter(|_| matches!(stop, Stop::Fail(_))) {
                self.long.borrow_mut().push(item.key.clone());
            }
        };
        for v in values.each(self) {
            if missing.is_some() {
                // A candidate can take no work of its own.
                self.spend(1)?;
            }
            row[place] = Some(v.inspect_err(failed)?);
            let end = self.after(scan, &now, &rest, row, visit);
            let end = end.inspect_err(failed)?;
            row[place] = None;
            if end {
                return Ok(true);
            }
        }
        match missing {
            Some(why) => visit(self, row, Some(why)),
            None => Ok(false),
        }
    }

    /// Look for limits of the names without a list of values.
    fn limit(&self, rest: &Rest, row: &mut Row) -> Settled<Limit> {
        let items = &rest.items;
        let numbers = items.iter().filter(|i| i.values.start().is_some());
        let mut gap = Gap {
            waiting: places(items),
            numbers: numbers.fold(0, |out, i| out | 1 << i.place),
            defined: vec![],
        };
        // An expression can contain other names that stand for one.
        let definitions = items.iter().filter_map(|i| Some((*i, i.definition()?)));
        let mut definitions: Vec<_> = definitions.collect();
        while !definitions.is_empty() {
            let left = definitions.iter().fold(0, |out, (i, _)| out | 1 << i.place);
            let ready = definitions.iter().position(|(i, _)| i.needs & left == 0);
            let (item, e) = definitions.remove(ready.context("a circle of definitions")?);
            let known = self.guess(e, &gap, row)?;
            gap.defined.push((item.place, known));
        }
        let mut claims = vec![];
        for item in items.iter().filter(|i| i.listed()) {
            claims.extend(self.within(item, &gap, row)?);
        }
        for clause in &rest.clauses {
            claims.push(self.claim(clause, &gap, row)?);
        }
        let select = |f: &dyn Fn(&Item) -> bool| {
            let some = items.iter().filter(|i| f(i));
            some.map(|i| i.place).collect()
        };
        let limits = Limits {
            claims,
            names: select(&|i| !i.listed()),
            integers: select(&|i| i.values.start().is_some_and(|start| start.whole)),
            work: &self.work,
        };
        let limit = limits.find(rest.region.clone());
        self.spend(0)?;
        Ok(limit)
    }

    /// What the two ends of a range say about the name, like `Look.within`.
    fn within(&self, item: &Item, gap: &Gap, row: &mut Row) -> Settled<Option<Rc<Claim>>> {
        let Values::Range(a, b) = &item.values else {
            return Ok(None);
        };
        let name = self.guess(&Expr::Name(item.place), gap, row)?;
        let (a, b) = (self.guess(a, gap, row)?, self.guess(b, gap, row)?);
        Ok(Some(and(at_most(&a, &name), at_most(&name, &b))))
    }

    /// What follows from a condition while some names wait for a value.
    fn claim(&self, clause: &Clause, gap: &Gap, row: &mut Row) -> Settled<Rc<Claim>> {
        Ok(match clause.test {
            Test::True(e) => self.guess(e, gap, row)?.yes(),
            Test::Within(item) => self.within(item, gap, row)?.unwrap_or_else(bounds::any),
            Test::Other(e) => self.guess(e, gap, row)?.other(),
            Test::Better(cost, least, than) => {
                let first = self.guess(&cost[0], gap, row)?;
                let Some(bound) = than.first() else {
                    return Ok(bounds::any());
                };
                let bound = Estimate::Known(Some(Atom::Number(bound.clone())));
                let (a, b) = if least {
                    (first, bound)
                } else {
                    (bound, first)
                };
                // If there are several numbers, the first one is not worse.
                let less: fn(Rc<Number>, Rc<Number>) -> Claim = if cost.len() == 1 {
                    |a, b| Claim::Less(true, a, b)
                } else {
                    |a, b| Claim::Less(false, a, b)
                };
                a.order(&b, less, less).yes()
            }
        })
    }

    /// What is known about an expression, like `General.run`.
    fn guess(&self, e: &Expr, gap: &Gap, row: &mut Row) -> Settled<Estimate> {
        if let Expr::Name(i) = e {
            if gap.numbers & 1 << i != 0 {
                return Ok(Estimate::Number(Rc::new(Number::Name(*i)), never()));
            }
            if let Some((_, known)) = gap.defined.iter().find(|(n, _)| n == i) {
                return Ok(known.clone());
            }
        }
        if e.places() & gap.waiting == 0 {
            return match self.eval(e, row) {
                Ok(v) => Ok(Estimate::Known(v)),
                Err(Stop::Open(_)) => Ok(Estimate::Nothing),
                Err(e) => Err(e),
            };
        }
        let mut all = |xs: &[Expr]| -> Settled<Vec<Estimate>> {
            xs.iter().map(|x| self.guess(x, gap, row)).collect()
        };
        Ok(match e {
            Expr::Table(cols, rows) => Estimate::table(&all(cols)?, rows),
            Expr::Apply(tag, xs) if tag == "mul" => {
                // Equal factors side by side are one power.
                let mut powers: Vec<(Estimate, u32)> = vec![];
                for (i, x) in all(xs)?.into_iter().enumerate() {
                    match powers.last_mut() {
                        Some((_, n)) if xs[i].alike(&xs[i - 1]) => *n += 1,
                        _ => powers.push((x, 1)),
                    }
                }
                Estimate::product(&powers)
            }
            Expr::Apply(tag, xs) => {
                let parts = all(xs)?;
                if let [columns @ .., Estimate::Known(Some(Atom::Set(s)))] = &parts[..] {
                    // Lean looks for the least and the greatest number in each column.
                    self.spend(2 * columns.len() * s.len())?;
                }
                Estimate::apply(tag, &parts)
            }
            _ => Estimate::Nothing,
        })
    }
}

/// The names that wait for a value, those of them that are numbers, and what is
/// known about those that stand for an expression.
struct Gap {
    waiting: Places,
    numbers: Places,
    defined: Vec<(usize, Estimate)>,
}

fn places(items: &[&Item]) -> Places {
    items.iter().fold(0, |out, i| out | 1 << i.place)
}

/// The conditions that depend on none of the names, and the others.
fn ready<'a>(items: &[&Item], clauses: &[Clause<'a>]) -> (Vec<Clause<'a>>, Vec<Clause<'a>>) {
    let waiting = places(items);
    let clauses = clauses.iter().copied();
    clauses.partition(|c| c.places & waiting == 0)
}

fn at_most(a: &Estimate, b: &Estimate) -> Rc<Claim> {
    a.order(
        b,
        |a, b| Claim::Less(false, a, b),
        |a, b| Claim::Less(true, b, a),
    )
    .yes()
}

/// Why nothing is settled about names without a list of values.
fn unlimited(plan: &Plan, items: &[&Item], region: &Region) -> String {
    let name = |i: &&Item| format!("${}", plan.names[i.place]);
    let rational = |i: &&&Item| matches!(i.values, Values::Rationals);
    let endless = |i: &&&Item| {
        let end = region.find(i.place);
        !rational(i) && (end.low.is_none() || end.high.is_none())
    };
    let names: Vec<_> = items.iter().filter(endless).map(name).collect();
    if let Some(first) = names.first() {
        return format!(
            "the search finds no least and greatest value for {}, so there is no end. Add a condition such as [\"le\", [\"abs\", [\"var\", {:?}]], 100]",
            names.join(", "),
            &first[1..]
        );
    }
    // Between two rational numbers there are always others.
    let names: Vec<_> = items.iter().filter(rational).map(name).collect();
    match &names[..] {
        [] => format!("there are too many values for {}", name(&items[0])),
        [x] => format!(
            "the search finds no list of values for the rational number {x}. Add an equation between polynomials in {x} alone, with small coefficients and exponents up to 8"
        ),
        [x, y, ..] => format!(
            "the search finds no list of values for the rational numbers {}. Add an equation between polynomials in one of them alone, with small coefficients and exponents up to 8. The domains can define the others, such as {:?}: [[\"sub\", 10, [\"var\", {:?}]]]",
            names.join(", "),
            &y[1..],
            &x[1..]
        ),
    }
}

impl Trial {
    fn new(p: &V, size: i64) -> Self {
        let mut constants = Set::new();
        collect_integers(p, &mut constants);
        let near = constants.iter().flat_map(|n| [n - 1, n.clone(), n + 1, -n]);
        let mut xs: Vec<Z> = (-size..=size).map(Z::from).chain(near).collect();
        xs.sort_by_key(|x| (x.abs(), x.is_negative()));
        xs.dedup();
        let integers: Vec<_> = xs.into_iter().map(Fraction::integer).collect();
        Self {
            integers: Candidates::new(integers),
            rationals: OnceCell::new(),
            size,
        }
    }

    fn rationals(&self) -> &Candidates {
        self.rationals.get_or_init(|| {
            let mut rationals = self.integers.0.clone();
            for d in 2..=self.size.min(16) {
                let parts = (-self.size..=self.size).filter(|n| n.gcd(&d) == 1);
                rationals.extend(parts.map(|n| Fraction(n.into(), d.into())));
            }
            Candidates::new(rationals)
        })
    }

    /// The first integers from the ends of an interval on, then the other
    /// candidates in it.
    fn list(&self, whole: bool, i: &Interval) -> Vec<Atom> {
        let ends = [(&i.low, 1), (&i.high, -1)].into_iter();
        let ends = ends.filter_map(|(end, sign)| Some((end.as_ref()?.ceil(), sign)));
        let near = ends.flat_map(|(end, sign)| {
            let near = (0..=self.size).map(move |k| Fraction::integer((&end + k) * sign));
            near.take_while(|a| i.allows(a))
        });
        let all = if whole {
            &self.integers
        } else {
            self.rationals()
        };
        let mut known = Set::new();
        near.chain(all.within(i).cloned())
            .filter(|a| known.insert(a.clone()))
            .map(Atom::Number)
            .collect()
    }
}

fn collect_integers(v: &V, out: &mut Set<Z>) {
    match v {
        V::Array(xs) => xs.iter().for_each(|x| collect_integers(x, out)),
        V::Object(o) => o.values().for_each(|x| collect_integers(x, out)),
        V::Number(_) => out.extend(int(v)),
        _ => (),
    }
}

impl Question {
    /// A search in which the families without names are calculated already.
    fn search(&self, work: usize) -> Search<'_> {
        Search::new(&self.given, work.saturating_sub(self.fixed))
    }

    fn object(&self, row: &Row) -> V {
        let mut out = j!({});
        for (name, i) in &self.names {
            out[name] = row[*i].as_ref().map_or(V::Null, Atom::json);
        }
        out
    }

    /// Visit the solutions. An optimum is about those with a cost. The result
    /// says why there can be others. If `all` is true, the search ends there.
    fn visit(
        &self,
        search: &Search,
        more: &[Clause],
        trial: Option<&Trial>,
        all: bool,
        visit: &mut dyn FnMut(&Search, &mut Row) -> Settled<bool>,
    ) -> Result<Option<String>> {
        let mut open = None;
        let mut row = vec![None; NAMES];
        let end = search.find(
            &self.plan,
            more,
            trial,
            &mut row,
            &mut |search, row, why| {
                let end = match (why, &self.goal) {
                    (Some(why), _) => Err(Stop::Open(why)),
                    (None, Goal::Best(cost)) => match search.cost(cost, row) {
                        Ok(None) => Ok(false),
                        Ok(Some(_)) => visit(search, row),
                        Err(e) => Err(e),
                    },
                    _ => visit(search, row),
                };
                let Err(Stop::Open(why)) = end else {
                    return end;
                };
                let known = self.names.iter().filter_map(|(n, i)| {
                    let v = row[*i].as_ref()?;
                    Some(format!("{n} = {}", spaced(&v.json())))
                });
                let known: Vec<_> = known.collect();
                open.get_or_insert_with(|| match known.as_slice() {
                    [] => why,
                    _ => format!("at {}: {why}", known.join(", ")),
                });
                Ok(all)
            },
        );
        self.long.borrow_mut().append(&mut search.long.borrow_mut());
        end?;
        Ok(open)
    }

    /// All solutions that meet the other conditions, too.
    pub(super) fn all(&self, more: &[Clause], work: usize) -> Result<Vec<Row>> {
        let search = self.search(work);
        let mut rows = vec![];
        let open = self.visit(&search, more, None, true, &mut |_, row| {
            rows.push(row.clone());
            Ok(false)
        })?;
        if let Some(why) = open {
            bail!(why);
        }
        self.work.set(work - search.work.left());
        Ok(rows)
    }

    /// Some of the solutions that meet the other conditions, too. There are no
    /// more if these are less than `most`. If the search finds no limits for some
    /// names, it goes on with candidates for them, as long as trials are left.
    fn some(&self, p: &V, more: &[Clause], most: usize) -> Result<Vec<Row>> {
        let mut error = None;
        let known = self.given.mark();
        for size in [0, 2, 8, 32, 128, 512, 2048] {
            let left = self.trials.get();
            if size > 0 && (left == 0 || self.plan.direct) {
                break;
            }
            let trial = (size > 0).then(|| Trial::new(p, size));
            let work = if size > 0 { TRIAL.min(left) } else { WORK };
            let search = self.search(work);
            let mut rows = vec![];
            let open = self.visit(&search, more, trial.as_ref(), false, &mut |_, row| {
                rows.push(row.clone());
                Ok(rows.len() == most)
            });
            if size > 0 {
                self.trials.set(left - (work - search.work.left()));
            }
            if rows.len() == most {
                // Lean tests only these rows.
                self.work.set(self.fixed);
                self.given.back(known);
                return Ok(rows);
            }
            if size == 0 && matches!(open, Ok(None)) {
                self.work.set(work - search.work.left());
                return Ok(rows);
            }
            self.given.back(known);
            let why = match open {
                Ok(None) => continue,
                Ok(Some(why)) => anyhow::anyhow!(why),
                Err(e) => e,
            };
            error.get_or_insert(why);
        }
        Err(error.context("the question is not settled")?)
    }

    /// The best solution, if there is one. No other solution is better.
    fn best(&self, p: &V, cost: &[Expr], least: bool) -> Result<Option<Row>> {
        let price = |row: &Row| -> Result<Vec<Fraction>> {
            let value = self.search(WORK).cost(cost, &mut row.clone())?;
            value.context("a solution without a cost")
        };
        let known = self.given.mark();
        let mut error = None;
        let mut best: Option<(Row, Vec<Fraction>)> = None;
        // The best of all solutions, or of those with a small cost.
        for k in 0..64 {
            let left = self.trials.get();
            if k > 0 && left == 0 {
                break;
            }
            let bound: Z = Z::one() << (k - 1).max(0);
            let bound = [Fraction::integer(if least { bound } else { -bound })];
            let small = [Clause::better(cost, least, &bound)];
            // Lean repeats neither, except if there are no solutions at all.
            let (more, work): (&[Clause], _) = if k == 0 {
                (&[], WORK)
            } else {
                (&small, TRIAL.min(left))
            };
            let search = self.search(work);
            let mut rows = vec![];
            let open = self.visit(&search, more, None, true, &mut |_, row| {
                rows.push(row.clone());
                Ok(false)
            });
            let spent = work - search.work.left();
            if k > 0 {
                self.trials.set(left.saturating_sub(spent));
            }
            let result = match open {
                Ok(None) => {
                    self.work.set(spent);
                    Ok(rows)
                }
                Ok(Some(why)) => Err(anyhow::anyhow!(why)),
                Err(e) => Err(e),
            };
            match result {
                Ok(rows) if rows.is_empty() && k == 0 => return Ok(None),
                Ok(rows) => {
                    for row in rows {
                        let one = price(&row)?;
                        if best
                            .as_ref()
                            .is_none_or(|(_, b)| if least { one < *b } else { one > *b })
                        {
                            best = Some((row, one));
                        }
                    }
                }
                Err(e) => {
                    let first = error.is_none();
                    error.get_or_insert(e);
                    if !first {
                        break;
                    }
                }
            }
            if best.is_some() {
                break;
            }
        }
        // Without limits, begin with any solution and look for better ones.
        self.given.back(known);
        let (mut row, mut row_cost) = match best {
            Some(pair) => pair,
            None => match self.some(p, &[], 1) {
                Ok(mut rows) if !rows.is_empty() => {
                    let r = rows.remove(0);
                    let c = price(&r)?;
                    (r, c)
                }
                Ok(_) => return Ok(None),
                Err(e) => return Err(error.unwrap_or(e)),
            },
        };
        const STEPS: usize = 64;
        // The next one has to be better by a jump. It grows until there is none,
        // then it gets smaller each time.
        let (mut jump, mut grows) = (Z::zero(), true);
        for _ in 0..STEPS {
            let mut than = row_cost.clone();
            if let Some(first) = than.first_mut() {
                let jump = if least { -&jump } else { jump.clone() };
                *first = first.plus(&Fraction::integer(jump));
            }
            // Lean needs only the last search.
            self.given.back(known);
            match self.some(p, &[Clause::better(cost, least, &than)], 1) {
                Ok(mut rows) if !rows.is_empty() => {
                    row = rows.remove(0);
                    row_cost = price(&row)?;
                    jump = if grows { jump * 16 + 15 } else { jump / 2 };
                }
                Ok(_) if jump.is_zero() => return Ok(Some(row)),
                Ok(_) => (jump, grows) = (jump / 2, false),
                Err(e) if jump.is_zero() => return Err(e),
                Err(_) => (jump, grows) = (Z::zero(), false),
            }
        }
        let why = error.unwrap_or_else(|| anyhow::anyhow!("the search is too long"));
        Err(why.context(format!(
            "{STEPS} times there was a better solution than the last one"
        )))
    }

    /// The answer if a calculation can leave something open. Each search is
    /// one that Lean repeats, or it finds rows that Lean only tests.
    fn settle(&self, p: &V, ask: &str) -> Result<V> {
        let object = |row: Option<&Row>| row.map(|row| self.object(row));
        let (first, other, rows) = match (&self.goal, ask) {
            (_, "one" | "unique") => {
                let rows = self.some(p, &[], if ask == "one" { 1 } else { 2 })?;
                (object(rows.first()), object(rows.get(1)), rows)
            }
            (Goal::Best(cost), _) => {
                let best = self.best(p, cost, ask == "min")?;
                let x = object(best.as_ref());
                (x.clone(), x, best.into_iter().collect())
            }
            (Goal::Prove(claim), _) => {
                let other = object(self.some(p, &[Clause::other(claim)], 1)?.first());
                let work = self.work.get();
                let first = match &other {
                    Some(x) => Some(x.clone()),
                    None => object(self.some(p, &[], 1)?.first()),
                };
                self.work.set(work + self.work.get());
                (first, other, vec![])
            }
            _ => {
                let rows = self.all(&[], WORK)?;
                (object(rows.first()), object(rows.get(1)), rows)
            }
        };
        let all = if ask == "all" { rows.as_slice() } else { &[] };
        let all = all.iter().map(|row| self.object(row)).collect();
        generate::issue(p, ask, first, other, rows.len(), all)
    }

    /// A question has several ways to search. The first one takes the values of
    /// each range one after another, and it looks into every expression that has
    /// a name and is not large. The others look into large expressions too, or
    /// turn some of the names (`Item`). That pays off if other conditions leave
    /// few of the values of a range. An answer with little work ends the choice.
    /// Candidates come last.
    fn choose(&self, p: &V) -> (Result<V>, Option<Box<Question>>) {
        self.long.take();
        let mut found = answer(p, self, 0);
        let work = self.work.get();
        if found.as_ref().is_ok_and(|b| work <= MUCH || shown(b)) {
            return (found, None);
        }
        let mut ways = Ways {
            p,
            first: self,
            most: if found.is_ok() { work / 2 } else { usize::MAX },
            tried: vec![Way {
                turned: self.turned.clone(),
                long: self.long.take(),
                question: None,
            }],
        };
        let all = |names: &Set<Key>| self.turned.union(names).cloned().collect::<Set<_>>();
        let ranges = all(&self.ranges);
        if found.is_ok() {
            if let Break((b, q)) = ways.attempt(&ranges) {
                return (Ok(b), Some(q));
            }
            return (found, None);
        }
        if let Break((b, q)) = ways.ranges(&ranges) {
            return (Ok(b), Some(q));
        }
        // A calculation that settles everything does not look into expressions.
        let direct = usize::from(self.plan.direct);
        if !self.turned.is_disjoint(&self.definitions) {
            // Look into the large expressions too.
            for names in [&self.turned, &ranges].into_iter().skip(direct) {
                let names = names.difference(&self.definitions).cloned().collect();
                if let Break((b, q)) = ways.attempt(&names) {
                    return (Ok(b), Some(q));
                }
            }
        }
        let some = ways.tried.len();
        for names in [&self.turned, &ranges].into_iter().skip(direct) {
            let names = names.union(&self.definitions).cloned().collect();
            if let Break((b, q)) = ways.attempt(&names) {
                return (Ok(b), Some(q));
            }
        }
        if !self.plan.direct {
            found = answer(p, self, TRIALS);
            if found.is_ok() {
                return (found, None);
            }
        }
        ways.tried.truncate(some);
        match ways.candidates() {
            Some((b, q)) => (Ok(b), Some(q)),
            None => (found, None),
        }
    }

    /// The question with the names turned that suit its search.
    pub(super) fn chosen(&self, p: &V) -> &Self {
        if self.chosen.get().is_none() {
            _ = propose(p, self);
        }
        self.chosen.get().and_then(Option::as_deref).unwrap_or(self)
    }
}

/// An answer, and the question that led to it.
type Found = (V, Box<Question>);

/// The ways to search a question that were tried. The first one is its own.
struct Ways<'a> {
    p: &'a V,
    first: &'a Question,
    /// Another way must not take more work.
    most: usize,
    tried: Vec<Way>,
}

/// The names that are turned, and the ranges in which the work ran out.
struct Way {
    turned: Set<Key>,
    long: Vec<Key>,
    question: Option<Box<Question>>,
}

impl Ways<'_> {
    /// Search in another way, without candidates. If nothing is found, there are
    /// the ranges in which the work ran out.
    fn attempt(&mut self, turned: &Set<Key>) -> ControlFlow<Found, Vec<Key>> {
        if let Some(way) = self.tried.iter().find(|way| way.turned == *turned) {
            return Continue(way.long.clone());
        }
        let Ok(mut q) = Question::with(self.p, turned.clone()) else {
            return Continue(vec![]);
        };
        q.given = self.first.given.share();
        _ = q.chosen.set(None);
        match answer(self.p, &q, 0) {
            Ok(b) if q.work.get() <= self.most => return Break((b, Box::new(q))),
            _ => (),
        }
        let long = q.long.take();
        self.tried.push(Way {
            turned: turned.clone(),
            long: long.clone(),
            question: Some(Box::new(q)),
        });
        Continue(long)
    }

    /// Turn the ranges in which the work ran out, one more each time. Begin with
    /// the one around all others, then with the one inside them. At last turn all
    /// ranges.
    fn ranges(&mut self, all: &Set<Key>) -> ControlFlow<Found> {
        for around in [true, false] {
            let first = &self.tried[0];
            let (mut turned, mut long) = (first.turned.clone(), first.long.clone());
            loop {
                let mut left = long.iter().filter(|key| !turned.contains(*key));
                let next = if around {
                    left.next_back()
                } else {
                    left.next()
                };
                let Some(next) = next.cloned() else {
                    break;
                };
                turned.insert(next);
                long = self.attempt(&turned)?;
            }
        }
        self.attempt(all)?;
        Continue(())
    }

    /// Search with candidates where the work did not run out in a range. There is
    /// enough for two ways, and more ways share it.
    fn candidates(self) -> Option<Found> {
        let ways = self.tried.into_iter().filter(|way| way.long.is_empty());
        let mut ways: Vec<_> = ways.filter_map(|way| way.question).collect();
        let mut trials = 2 * TRIALS;
        while !ways.is_empty() {
            let share = TRIALS.min(trials / ways.len());
            let q = ways.remove(0);
            if let Ok(b) = answer(self.p, &q, share) {
                return Some((b, q));
            }
            trials -= share - q.trials.get();
        }
        None
    }
}

/// Whether Lean only tests the rows that a certificate shows.
fn shown(b: &V) -> bool {
    let rule = b.get("refutation").unwrap_or(&b["coherence"]);
    matches!(op(rule), Ok(("exists" | "two" | "counterexample", _)))
}

/// A solution, or `None` if there is none.
pub(crate) fn support(p: &V, q: &Question) -> Result<Option<V>> {
    let q = q.chosen(p);
    q.trials.set(TRIALS);
    Ok(q.some(p, &[], 1)?.first().map(|row| q.object(row)))
}

pub(crate) fn propose(p: &V, q: &Question) -> Result<V> {
    if let Some(chosen) = q.chosen.get() {
        return answer(p, chosen.as_deref().unwrap_or(q), TRIALS);
    }
    let (found, chosen) = q.choose(p);
    _ = q.chosen.set(chosen);
    found
}

/// The answer to a question. The searches with candidates have so much work.
fn answer(p: &V, q: &Question, trials: usize) -> Result<V> {
    let ask = string(&p["ask"])?;
    q.trials.set(trials);
    if !q.plan.direct {
        return q.settle(p, ask);
    }
    let (mut first, mut other) = (None, None);
    let mut best: Option<Vec<Fraction>> = None;
    let mut count = 0;
    let mut all = vec![];
    let known = q.given.mark();
    let search = q.search(WORK);
    // A counterexample settles a claim, whatever stays open elsewhere.
    let claimed = matches!(q.goal, Goal::Prove(_));
    let open = q.visit(&search, &[], None, !claimed, &mut |search, row| {
        count += 1;
        if first.is_none() {
            first = Some(q.object(row));
        }
        Ok(match (&q.goal, ask) {
            (_, "one") => true,
            (_, "unique" | "classify") => {
                let x = q.object(row);
                let second = first.as_ref() != Some(&x);
                if second {
                    other = Some(x);
                }
                second
            }
            (_, "all") => {
                all.push(q.object(row));
                false
            }
            (Goal::Best(cost), _) => {
                let cost = search.cost(cost, row)?.context("no cost")?;
                if best
                    .as_ref()
                    .is_none_or(|b| if ask == "min" { cost < *b } else { cost > *b })
                {
                    best = Some(cost);
                    other = Some(q.object(row));
                }
                false
            }
            (Goal::Prove(claim), _) => {
                let bad = !search.truth(claim, row)?;
                if bad {
                    other = Some(q.object(row));
                }
                bad
            }
            _ => false,
        })
    })?;
    if claimed && other.is_some() {
        // Lean tests only the counterexample. Everything is settled there.
        q.given.back(known);
        if open.is_some() {
            first.clone_from(&other);
        }
    } else if let Some(why) = open {
        bail!(why);
    }
    q.work.set(WORK - search.work.left());
    generate::issue(p, ask, first, other, count, all)
}

/// A row for each family with names in its arguments and for each question of the
/// dictionary. It shows that they can be read. If no easy values do, the search
/// finds some.
pub(super) fn samples(p: &V, q: &Question) -> Result<Vec<String>> {
    if q.open.iter().any(|(_, sample)| sample.get().is_none()) {
        let trial = Trial::new(p, 8);
        let known = q.given.mark();
        _ = q.visit(&q.search(WORK), &[], Some(&trial), false, &mut |_, _| {
            Ok(false)
        });
        q.given.back(known);
    }
    let missing = q.open.iter().any(|(_, sample)| sample.get().is_none());
    if missing && !q.ranges.is_subset(&q.turned) {
        // The first values of a long range can all be wrong.
        let mut other = Question::with(p, q.turned.union(&q.ranges).cloned().collect())?;
        other.given = q.given.share();
        return samples(p, &other);
    }
    let mut out = Set::new();
    for (family, sample) in &q.open {
        let row = sample.get().with_context(|| {
            if let Some(q) = given::asked(family) {
                return format!(
                    "no values of the names that were tried make {} a question with an answer. With 1 for each \"$n\": {}",
                    spaced(q),
                    given::flaw(q)
                );
            }
            let why = results(&ones(family)).err();
            format!(
                "{} cannot read its arguments{}. A family takes numbers and names. Give a calculated number a name first, such as \"m\": [[\"mod\", [\"var\", \"n\"], 5]]",
                brief(family),
                why.map_or(String::new(), |e| format!(": {e:#}"))
            )
        })?;
        out.insert(proof::cells(row));
    }
    Ok(out.into_iter().collect())
}

/// Search once more for what the certificate says, so that all the answers that
/// Lean needs are known.
pub(super) fn explore(p: &V, q: &Question, b: &V) -> Result<()> {
    let names: Vec<_> = q.names.keys().map(String::as_str).collect();
    let row = |x: &V| -> Result<()> {
        if fields(x, &names).is_ok() {
            sight(q, x)?;
        }
        Ok(())
    };
    // A submission can say more than a search finds.
    _ = support(p, q);
    _ = propose(p, q);
    let witness = row(&b["coverage"]["witness"]);
    if !matches!(q.goal, Goal::Prove(_)) {
        // A claim can stay open there.
        witness?;
    }
    row(&b["answer"])?;
    row(&b["counterexample"])?;
    for rule in ["coherence", "validity", "refutation"] {
        for x in b[rule].as_array().into_iter().flatten() {
            row(x)?;
        }
    }
    Ok(())
}

/// The first solutions of a question, or its first rows without the rule.
pub(super) fn rows(p: &V, q: &Question, rule: bool) -> Result<Vec<V>> {
    let mut all = j!({"domains":p["domains"],"where":true,"ask":"all"});
    if rule {
        all["where"] = p["where"].clone();
    }
    let mut free = Question::with(&all, q.turned.clone())?;
    free.given = q.given.share();
    let q = free;
    let mut out = vec![];
    for size in [8, 128] {
        out.clear();
        let trial = Trial::new(&all, size);
        // A search that ends early still gives rows to look at.
        let _ = q.visit(&q.search(TRIAL), &[], Some(&trial), false, &mut |_, row| {
            out.push(q.object(row));
            Ok(out.len() >= limits::STATES)
        });
        if q.plan.direct || out.len() >= limits::STATES {
            break;
        }
    }
    Ok(out)
}

/// Put the rows of an answer into the order of the search. Lean compares two
/// lists. A wrong answer stays as it is.
pub(super) fn arrange(q: &Question, mut xs: Vec<V>) -> Result<Vec<V>> {
    let mut place: Map<Vec<Option<Atom>>, usize> = Map::new();
    q.visit(&q.search(WORK), &[], None, true, &mut |_, row| {
        let tuple: Vec<Option<Atom>> = q.names.values().map(|&i| row[i].clone()).collect();
        let next = place.len();
        place.insert(tuple, next);
        Ok(false)
    })?;
    let mut keys = Vec::with_capacity(xs.len());
    for x in &xs {
        let Some(obj) = x.as_object() else {
            return Ok(xs);
        };
        if obj.len() != q.names.len() {
            return Ok(xs);
        }
        let mut tuple = Vec::with_capacity(q.names.len());
        for name in q.names.keys() {
            let Some(val) = obj.get(name) else {
                return Ok(xs);
            };
            let Ok(atom) = Atom::read(val) else {
                return Ok(xs);
            };
            tuple.push(Some(atom));
        }
        let Some(&pos) = place.get(&tuple) else {
            return Ok(xs);
        };
        keys.push(pos);
    }
    let mut paired: Vec<(usize, V)> = keys.into_iter().zip(xs).collect();
    paired.sort_by_key(|(pos, _)| *pos);
    xs = paired.into_iter().map(|(_, v)| v).collect();
    Ok(xs)
}

/// What a question says about one row, like `General.Sight`.
#[derive(PartialEq, Debug)]
pub(super) struct Sight {
    pub scope: bool,
    pub rule: bool,
    pub cost: Option<Vec<Atom>>,
    pub claim: bool,
}

pub(super) fn sight(q: &Question, x: &V) -> Result<Sight> {
    let search = q.search(WORK);
    let mut row = vec![None; NAMES];
    for (name, i) in &q.names {
        row[*i] = Some(Atom::read(&x[name])?);
    }
    let mut scope = true;
    for item in &q.plan.items {
        let v = row[item.place].clone().context("a name without a value")?;
        scope = scope && search.admits(&item.values, &v, &mut row)?;
    }
    let mut rule = search.truth(&q.rule, &mut row)?;
    let cost = match &q.goal {
        Goal::Best(xs) => {
            let cost = search.each(xs, &mut row)?;
            rule &= cost.is_some();
            cost
        }
        _ => None,
    };
    let claim = match &q.goal {
        Goal::Prove(claim) => search.truth(claim, &mut row)?,
        _ => false,
    };
    Ok(Sight {
        scope,
        rule,
        cost,
        claim,
    })
}
