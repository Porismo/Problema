//! The search for an answer. Nothing here is trusted: Lean repeats it.
use super::bounds::{Claim, Estimate, Number, and, never};
use super::interval::{BITS, Interval, Meter, Region, WORD};
use super::limit::{Limit, Limits};
use super::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// The work of one question, counted in values and expressions. Lean and
/// Nanoda repeat this work in their kernels.
pub(super) const WORK: usize = 1 << 16;
/// The work of a search with candidates. Lean tests only the rows it finds.
const TRIAL: usize = 1 << 18;
/// The work of all these searches for one question.
pub(super) const TRIALS: usize = 1 << 21;
/// The work of an ordinary family.
const FAMILY: usize = 1 << 6;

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
    /// The expression is not true.
    Other(&'a Expr),
    /// A cost is less than the given one, if the second part is true, or greater.
    Better(&'a [Expr], bool, &'a [Fraction]),
}

impl<'a> Clause<'a> {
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

/// Candidates for names without limits.
struct Trial {
    integers: Candidates,
    rationals: Candidates,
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
    let mut out: Vec<Atom> = vec![];
    for x in xs.into_iter().rev() {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out.reverse();
    out
}

pub(super) fn integers(lo: Z, hi: Z) -> impl Iterator<Item = Z> {
    std::iter::successors(Some(lo), |x| Some(x + 1)).take_while(move |x| *x <= hi)
}

/// The values that a name can have. Lean writes down only the part of a range
/// that it looks at.
enum List {
    All(Vec<Atom>),
    Range(Z, Z),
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
        }
    }

    fn has(&self, v: &Atom) -> bool {
        match (self, v) {
            (List::All(xs), v) => xs.contains(v),
            (List::Range(lo, hi), Atom::Number(n)) => n.whole() && *lo <= n.0 && n.0 <= *hi,
            _ => false,
        }
    }
}

fn apply(tag: &str, xs: &[Atom]) -> Result<Option<Atom>> {
    use Atom::{Number as N, Truth as T};
    let q = match (tag, xs) {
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
            if !n.whole() {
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
        }
    }

    fn spend(&self, n: usize) -> Result<()> {
        ensure!(
            self.work.spend(n),
            "the search is too long. Give the names fewer values or add a condition that fails early"
        );
        Ok(())
    }

    /// Calculations with large numbers take more work.
    fn apply(&self, tag: &str, xs: &[Atom]) -> Result<Option<Atom>> {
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
                key.map(|key| Atom::Truth(rows.contains(&key)))
            }
            Expr::Result(call) => match self.call(call, row)?.as_slice() {
                [x] => Some(x.clone()),
                _ => None,
            },
            Expr::Answer(call) => self.answer(call, row)?,
            Expr::Ask(tag, plan, body) => self.ask(tag, plan, body.as_deref(), row)?,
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

    fn ask(
        &self,
        tag: &str,
        plan: &Plan,
        body: Option<&Expr>,
        row: &mut Row,
    ) -> Settled<Option<Atom>> {
        let direct = plan.direct && body.is_none_or(Expr::sure);
        // A claim holds if no solution makes it fail.
        let fails = body.filter(|_| tag == "prove" && !direct);
        let fails = fails.map(Clause::other);
        let any = tag == "exists" || fails.is_some();
        let mut open = None;
        let mut count = 0usize;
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
                once(xs)
            }
            Values::Range(a, b) => {
                let (a, b) = (self.eval(a, row)?, self.eval(b, row)?);
                let (Some(Atom::Number(a)), Some(Atom::Number(b))) = (a, b) else {
                    return Ok(List::All(vec![]));
                };
                return Ok(List::Range(a.ceil(), b.floor()));
            }
            Values::From(call) => self.call(call, row)?,
            Values::Integers | Values::Rationals => vec![],
        };
        self.spend(xs.len())?;
        Ok(List::All(xs))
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
        let all: Vec<_> = parts.chain(more.iter().copied()).collect();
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

    /// Give the next name its values. The first one with a list comes first,
    /// then one that the conditions limit, like `Bounds.seek`.
    fn seek(&self, scan: Scan, rest: &Rest, row: &mut Row, visit: &mut Visit) -> Settled<bool> {
        let items = &rest.items;
        if items.is_empty() {
            return visit(self, row, None);
        }
        let waiting = places(items);
        let listed = |i: &&&Item| i.values.listed() && i.needs & waiting == 0;
        let mut missing = None;
        let (place, values, region) = if let Some(item) = items.iter().find(listed) {
            match self.values(&item.values, row) {
                Ok(values) => (item.place, values, rest.region.clone()),
                Err(Stop::Open(why)) => return visit(self, row, Some(why)),
                Err(e) => return Err(e),
            }
        } else {
            match self.limit(rest, row)? {
                Limit::Never => return Ok(false),
                Limit::Among(place, values, region) => {
                    self.spend(values.len())?;
                    (place, List::All(values), region)
                }
                Limit::Open(region) => {
                    let endless = items.iter().filter(|i| !i.values.listed());
                    let endless: Vec<_> = endless.copied().collect();
                    let why = unlimited(scan.plan, &endless, &region);
                    let Some(trial) = scan.trial else {
                        return visit(self, row, Some(why));
                    };
                    missing = Some(why);
                    let place = endless[0].place;
                    let whole = matches!(endless[0].values, Values::Integers);
                    let values = trial.list(whole, &region.find(place));
                    (place, List::All(values), region)
                }
            }
        };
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
        for v in values.each(self) {
            if missing.is_some() {
                // A candidate can take no work of its own.
                self.spend(1)?;
            }
            row[place] = Some(v?);
            let end = self.after(scan, &now, &rest, row, visit)?;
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
        let gap = Gap {
            waiting: places(items),
            numbers: numbers.fold(0, |out, i| out | 1 << i.place),
        };
        let mut claims = vec![];
        for item in items {
            if let Values::Range(a, b) = &item.values {
                let name = Estimate::Number(Rc::new(Number::Name(item.place)), never());
                let (a, b) = (self.guess(a, &gap, row)?, self.guess(b, &gap, row)?);
                claims.push(and(at_most(&a, &name), at_most(&name, &b)));
            }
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
            names: select(&|i| !i.values.listed()),
            integers: select(&|i| i.values.start().is_some_and(|start| start.whole)),
            work: &self.work,
        };
        let limit = limits.find(rest.region.clone());
        self.spend(0)?;
        Ok(limit)
    }

    /// What follows from a condition while some names wait for a value.
    fn claim(&self, clause: &Clause, gap: &Gap, row: &mut Row) -> Settled<Rc<Claim>> {
        Ok(match clause.test {
            Test::True(e) => self.guess(e, gap, row)?.yes(),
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
        if let Expr::Name(i) = e
            && gap.numbers & 1 << i != 0
        {
            return Ok(Estimate::Number(Rc::new(Number::Name(*i)), never()));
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
            Expr::Apply(tag, xs) => Estimate::apply(tag, &all(xs)?),
            _ => Estimate::Nothing,
        })
    }
}

/// The names that wait for a value, and those of them that are numbers.
struct Gap {
    waiting: Places,
    numbers: Places,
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
    match names.first() {
        None => format!("there are too many values for {}", name(&items[0])),
        Some(first) => format!(
            "the search finds no list of values for the rational unknown {}. Add an equation that leaves one value, such as [\"eq\", [\"mul\", 2, [\"var\", {:?}]], 3]",
            names.join(" or "),
            &first[1..]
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
        let mut rationals = integers.clone();
        for d in 2..=size.min(16) {
            let parts = (-size..=size).filter(|n| n.gcd(&d) == 1);
            rationals.extend(parts.map(|n| Fraction(n.into(), d.into())));
        }
        Self {
            integers: Candidates::new(integers),
            rationals: Candidates::new(rationals),
            size,
        }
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
            &self.rationals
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
        search.find(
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
        )?;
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
    /// more if these are less than `most`.
    fn some(&self, p: &V, more: &[Clause], most: usize) -> Result<Vec<Row>> {
        let mut error = None;
        let known = self.given.mark();
        for size in [0, 2, 8, 32, 128, 512, 2048] {
            let trial = (size > 0).then(|| Trial::new(p, size));
            let left = self.trials.get();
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
            if self.plan.direct {
                break;
            }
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
        let mut best: Option<Row> = None;
        // The best of all solutions, or of those with a small cost.
        for k in 0..64 {
            let bound: Z = Z::one() << (k - 1).max(0);
            let bound = [Fraction::integer(if least { bound } else { -bound })];
            let small = [Clause::better(cost, least, &bound)];
            // Lean repeats neither, except if there are no solutions at all.
            let (more, work): (&[Clause], _) = if k == 0 { (&[], WORK) } else { (&small, TRIAL) };
            match self.all(more, work) {
                Ok(rows) if rows.is_empty() && k == 0 => return Ok(None),
                Ok(rows) => {
                    for row in rows {
                        let than = best.as_ref().map(&price).transpose()?;
                        let one = price(&row)?;
                        if than.is_none_or(|b| if least { one < b } else { one > b }) {
                            best = Some(row);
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
        let mut row = match best {
            Some(row) => row,
            None => match self.some(p, &[], 1) {
                Ok(mut rows) if !rows.is_empty() => rows.remove(0),
                Ok(_) => return Ok(None),
                Err(e) => return Err(error.unwrap_or(e)),
            },
        };
        const STEPS: usize = 64;
        for _ in 0..STEPS {
            let than = price(&row)?;
            // Lean needs only the last search.
            self.given.back(known);
            match self
                .some(p, &[Clause::better(cost, least, &than)], 1)?
                .pop()
            {
                Some(other) => row = other,
                None => return Ok(Some(row)),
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
}

/// A solution, or `None` if there is none.
pub(crate) fn support(p: &V, q: &Question) -> Result<Option<V>> {
    Ok(q.some(p, &[], 1)?.first().map(|row| q.object(row)))
}

pub(crate) fn propose(p: &V, q: &Question) -> Result<V> {
    let ask = string(&p["ask"])?;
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
    let mut free = Question::new(&all)?;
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
    let mut place = HashMap::new();
    q.visit(&q.search(WORK), &[], None, true, &mut |_, row| {
        place.insert(q.object(row).to_string(), place.len());
        Ok(false)
    })?;
    let key = |x: &V| place.get(&x.to_string()).copied();
    if xs.iter().all(|x| key(x).is_some()) {
        xs.sort_by_key(key);
    }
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
        scope = scope
            && match (&item.values, &v) {
                (Values::Integers, Atom::Number(n)) => n.whole(),
                (Values::Rationals, Atom::Number(_)) => true,
                (Values::Integers | Values::Rationals, _) => false,
                (values, v) => search.values(values, &mut row)?.has(v),
            };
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
