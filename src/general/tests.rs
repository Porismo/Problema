//! What the search finds has to pass Lean, and nothing else may pass.
use super::*;
use crate::tests::reject_lean;
use generate::candidate;
use verify::{Case, Judgment, prepare_model};
mod sets;

fn example(name: &str) -> V {
    read(format!("examples/general/{name}.json")).unwrap()
}

fn proposal(p: &V, i: usize) -> Result<(V, Case, usize)> {
    let m = model(p)?;
    let b = candidate(p, &m)?;
    let size = m.size();
    Ok((b.clone(), prepare_model(p, m, b, Judgment::All, i)?, size))
}

/// Certify many questions, a few Lean runs at a time.
fn release(mut cases: Vec<Case>) -> Result<Vec<V>> {
    let part = cases.len().div_ceil(3).max(1);
    let done = std::thread::scope(|scope| {
        let threads = cases.chunks_mut(part).map(|chunk| {
            scope.spawn(|| -> Result<Vec<V>> {
                let mut out = vec![];
                for run in chunk.chunks_mut(limits::BATCH) {
                    let done = verify::release(run, Check::default())?;
                    out.extend(done.into_iter().map(|o| o.certificate));
                }
                Ok(out)
            })
        });
        let threads: Vec<_> = threads.collect();
        collect(threads.into_iter().map(|t| t.join().unwrap()))
    })?;
    Ok(done.into_iter().flatten().collect())
}

/// A fixed seed keeps any counterexample reproducible.
struct Random {
    state: u64,
    /// The names that have a value here, with their types.
    scope: Vec<(String, Type)>,
    names: usize,
    /// Without families, and all names have lists of values.
    plain: bool,
    /// Whether some ranges are long.
    far: bool,
}

use Type::{Label, Number, Truth};

/// A set with these columns.
fn sets(columns: &[Type]) -> Type {
    Type::Set(Some(columns.iter().cloned().map(Some).collect()))
}

impl Random {
    fn new(seed: u64) -> Self {
        let mut r = Self {
            state: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1,
            scope: vec![],
            names: 0,
            plain: false,
            far: false,
        };
        (0..4).for_each(|_| _ = r.below(2));
        r
    }

    fn below(&mut self, n: usize) -> usize {
        self.state = self.state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (self.state >> 33) as usize % n
    }

    fn pick(&mut self, xs: &[V]) -> V {
        xs[self.below(xs.len())].clone()
    }

    fn word(&mut self, xs: &[&'static str]) -> &'static str {
        xs[self.below(xs.len())]
    }

    /// The type of some sets.
    fn sets(&mut self) -> Type {
        match self.below(6) {
            0 | 1 => sets(&[Number]),
            2 => sets(&[Label]),
            3 => sets(&[Truth]),
            4 => sets(&[Label, Number]),
            _ => sets(&[Number, Number]),
        }
    }

    fn name(&mut self, kind: &Type) -> Option<V> {
        let known = self.scope.iter().filter(|(_, t)| t == kind);
        let known: Vec<_> = known.map(|(n, _)| j!(["var", n])).collect();
        (!known.is_empty()).then(|| self.pick(&known))
    }

    fn fresh(&mut self) -> String {
        self.names += 1;
        // The dictionary order differs from the order of the names.
        let first = self.word(&["a", "m", "x", "Z", "_"]);
        format!("{first}{}", self.names)
    }

    fn constant(&mut self, kind: &Type) -> V {
        match kind {
            Number => match self.below(9) {
                0 => j!(["div", 1, 2]),
                1 => j!(["div", -4, 6]),
                n => j!(n as i64 - 4),
            },
            Truth => j!(self.below(2) == 0),
            Label => j!(self.word(&["red", "true", "a\"b\\", "$x. Let 1..2"])),
            Type::Set(columns) => {
                let n = self.below(4);
                self.written(columns.as_ref().unwrap(), n, 0)
            }
        }
    }

    /// A set that is written out.
    fn written(&mut self, columns: &Columns, n: usize, depth: usize) -> V {
        let mut out = vec![j!("set")];
        for _ in 0..n {
            let parts = columns.iter().flatten().map(|t| self.expr(t, depth));
            let mut parts: Vec<_> = parts.collect();
            out.push(match parts.len() {
                1 => parts.remove(0),
                _ => {
                    parts.insert(0, j!("tuple"));
                    V::Array(parts)
                }
            });
        }
        V::Array(out)
    }

    /// An expression whose value is a set.
    fn set(&mut self, kind: &Type, depth: usize) -> V {
        let Type::Set(Some(columns)) = kind else {
            unreachable!("a set with columns")
        };
        match self.below(9) {
            0..=2 => {
                let n = self.below(4);
                self.written(columns, n, depth.min(1))
            }
            3 | 4 => {
                let tag = self.word(&["union", "intersection"]);
                let mut xs = vec![j!(tag), self.expr(kind, depth), self.expr(kind, depth)];
                if self.below(3) == 0 {
                    xs.push(self.expr(kind, depth));
                }
                V::Array(xs)
            }
            5 => j!(["difference", self.expr(kind, depth), self.expr(kind, depth)]),
            6 | 7 => self.inner("set", kind, depth),
            _ => self.leaf(kind),
        }
    }

    /// A condition about sets.
    fn compared(&mut self, depth: usize) -> V {
        let kind = self.sets();
        let Type::Set(Some(columns)) = &kind else {
            unreachable!("a set with columns")
        };
        match self.below(5) {
            0 | 1 => {
                let mut xs = vec![j!("in")];
                xs.extend(columns.iter().flatten().map(|t| self.expr(t, depth.min(1))));
                xs.push(self.expr(&kind, depth));
                V::Array(xs)
            }
            2 => j!(["subset", self.expr(&kind, depth), self.expr(&kind, depth)]),
            3 => {
                let tag = self.word(&["eq", "ne"]);
                j!([tag, self.expr(&kind, depth), self.expr(&kind, depth)])
            }
            _ => j!([
                "distinct",
                self.leaf(&kind),
                self.expr(&kind, depth),
                self.leaf(&kind)
            ]),
        }
    }

    fn leaf(&mut self, kind: &Type) -> V {
        if self.below(3) > 0
            && let Some(x) = self.name(kind)
        {
            return x;
        }
        self.constant(kind)
    }

    /// An argument of a family is a number or a name.
    fn family(&mut self) -> V {
        let arg = |r: &mut Self| {
            r.name(&Number)
                .filter(|_| r.below(3) > 0)
                .unwrap_or_else(|| j!(r.below(30)))
        };
        let (a, b, c) = (arg(self), arg(self), arg(self));
        match self.below(4) {
            0 => j!(["divisors", ["gcd", a, b]]),
            1 => j!(["divisors", ["lcm", a, b], ["gcd", b, c]]),
            2 => j!(["values", ["div", a, b], ["add", b, 1]]),
            _ => j!(["values", ["sub", ["mul", a, b], c]]),
        }
    }

    fn expr(&mut self, kind: &Type, depth: usize) -> V {
        if depth == 0 || self.below(5) == 0 {
            return self.leaf(kind);
        }
        let d = depth - 1;
        match self.below(12) {
            0 => {
                let c = self.expr(&Truth, d);
                return j!(["if", c, self.expr(kind, d), self.expr(kind, d)]);
            }
            1 => return j!(["when", self.expr(&Truth, d), self.expr(kind, d)]),
            2 => return self.inner("unique", kind, d),
            _ => (),
        }
        let any = &[Number, Truth, Label][self.below(3)];
        match kind {
            Number => match self.below(14) {
                0..=2 => {
                    let tag = self.word(&["add", "mul"]);
                    let mut xs = vec![j!(tag), self.expr(kind, d), self.expr(kind, d)];
                    if self.below(3) == 0 {
                        xs.push(self.expr(kind, d));
                    }
                    V::Array(xs)
                }
                3 | 4 => {
                    let tag = self.word(&["sub", "div", "mod", "min", "max"]);
                    j!([tag, self.expr(kind, d), self.expr(kind, d)])
                }
                5 => j!([self.word(&["neg", "abs", "floor"]), self.expr(kind, d)]),
                6 => j!(["pow", self.leaf(kind), self.below(6) as i64 - 2]),
                7 if !self.plain => self.family(),
                8 => {
                    let tag = self.word(&["sum", "product", "min", "max"]);
                    self.inner(tag, kind, d)
                }
                9 | 10 => {
                    let kind = self.sets();
                    j!(["size", self.expr(&kind, d)])
                }
                _ => self.inner("count", kind, d),
            },
            Truth => match self.below(15) {
                0..=2 => {
                    let tag = self.word(&["le", "lt", "ge", "gt"]);
                    j!([tag, self.expr(&Number, d), self.expr(&Number, d)])
                }
                3 => j!([
                    self.word(&["eq", "ne"]),
                    self.expr(any, d),
                    self.expr(any, d)
                ]),
                4 => j!([
                    "distinct",
                    self.expr(any, d),
                    self.expr(any, d),
                    self.expr(any, d)
                ]),
                5 => j!(["not", self.expr(kind, d)]),
                6 | 7 => j!([
                    self.word(&["and", "or"]),
                    self.expr(kind, d),
                    self.expr(kind, d)
                ]),
                8 => j!(["implies", self.expr(kind, d), self.expr(kind, d)]),
                9 => {
                    let rows: Vec<_> = (0..self.below(4))
                        .map(|_| {
                            // Rows hold integers, truth values and labels.
                            let n = self.below(5) as i64 - 1;
                            let x = if *any == Number {
                                j!(n)
                            } else {
                                self.constant(any)
                            };
                            j!([x, self.below(2) == 0])
                        })
                        .collect();
                    j!(["table", [self.expr(any, d), self.expr(&Truth, d)], rows])
                }
                10 => self.inner("exists", kind, d),
                11..=13 => self.compared(d),
                _ => self.inner("prove", kind, d),
            },
            Label => self.leaf(kind),
            Type::Set(_) => self.set(kind, d),
        }
    }

    /// A condition that often limits a name without an end.
    fn limit(&mut self, name: &str) -> V {
        let x = j!(["var", name]);
        let (a, b) = (self.leaf(&Number), self.leaf(&Number));
        match self.below(10) {
            0 => j!(["le", ["abs", x], a]),
            1 => j!(["eq", ["mul", x, x], a]),
            2 => j!(["and", ["ge", x, a], ["lt", x, ["add", a, 3]]]),
            3 => j!(["eq", ["mul", 2, x], a]),
            4 => j!(["le", ["add", ["mul", x, x], ["mul", x, a]], 6]),
            5 => j!(["table", [x], [[1], [3], [-2]]]),
            6 => j!(["or", ["eq", x, a], ["eq", ["sub", x, 1], b]]),
            7 => j!(["eq", ["mul", ["sub", ["mul", 2, x], a], ["add", x, b]], 0]),
            8 => j!(["eq", ["add", ["mul", x, x], x], ["add", a, b]]),
            _ => j!(["not", ["or", ["gt", x, 3], ["lt", ["add", x, a], b]]]),
        }
    }

    /// A rule for some names. Most of those without an end get a limit.
    fn rule(&mut self, domains: &V, depth: usize) -> V {
        let mut parts = vec![j!("and")];
        for (name, d) in domains.as_object().unwrap() {
            if (d.is_string() || self.far && has(d, "range")) && self.below(5) > 0 {
                parts.push(self.limit(name));
            }
        }
        let rest = if self.below(3) == 0 {
            j!(true)
        } else {
            self.expr(&Truth, depth)
        };
        if parts.len() == 1 {
            return rest;
        }
        let i = 1 + self.below(parts.len());
        parts.insert(i, rest);
        V::Array(parts)
    }

    fn inner(&mut self, tag: &str, kind: &Type, depth: usize) -> V {
        let outside = self.scope.len();
        let n = 1 + self.below(2);
        let domains = self.domains(n, depth);
        let rule = self.rule(&domains, depth);
        let mut xs = vec![j!(tag), domains, rule];
        if let ("set", Type::Set(Some(columns))) = (tag, kind) {
            xs.extend(columns.iter().flatten().map(|t| self.expr(t, depth)));
        } else if OBSERVING.contains(&tag) {
            xs.push(self.expr(kind, depth));
        }
        self.scope.truncate(outside);
        V::Array(xs)
    }

    fn domains(&mut self, n: usize, depth: usize) -> V {
        let mut out = vec![];
        for _ in 0..n {
            let kind = match self.below(5) {
                0 | 1 => Number,
                2 => Truth,
                3 => Label,
                _ => self.sets(),
            };
            let d = self.domain(&kind, depth);
            let name = self.fresh();
            out.push((name.clone(), d));
            self.scope.push((name, kind));
        }
        // The order in the text is free.
        if self.below(2) == 0 {
            out.reverse();
        }
        V::Object(out.into_iter().collect())
    }

    fn domain(&mut self, kind: &Type, depth: usize) -> V {
        match (kind, self.below(6)) {
            (Number, 0) if !self.plain => j!(self.word(&["integer", "integer", "rational"])),
            (Number, 1 | 2) => {
                let (a, b) = (self.expr(kind, depth.min(1)), self.below(5) as i64);
                let b = if self.below(2) == 0 {
                    j!(["add", a, b])
                } else {
                    j!(b)
                };
                if !self.far || self.below(3) == 0 {
                    return j!({"range": [a, b]});
                }
                let far = [100, 10_000, 1_000_000_000_000i64][self.below(3)];
                match self.below(3) {
                    0 => j!({"range": [a, ["add", b, far]]}),
                    1 => j!({"range": [["sub", a, far], b]}),
                    _ => j!({"range": [-far, far]}),
                }
            }
            (Number, 3) if !self.plain => j!({"from": self.family()}),
            (Type::Set(Some(columns)), 0..=3) => {
                let far = std::mem::take(&mut self.far);
                let axes = columns.iter().flatten().map(|t| {
                    // Sets of the values that a name has take part, too.
                    let d = self.domain(t, 0);
                    if d.is_string() { j!([1, 2]) } else { d }
                });
                let axes: Vec<_> = axes.collect();
                self.far = far;
                j!({"subset": axes})
            }
            (Number | Truth | Label, 4) => {
                j!({"in": self.expr(&sets(std::slice::from_ref(kind)), depth.min(1))})
            }
            _ => {
                let mut xs: Vec<V> = vec![];
                for _ in 0..self.below(4) {
                    let x = self.expr(kind, depth.min(1));
                    if !xs.contains(&x) {
                        xs.push(x);
                    }
                }
                if xs.is_empty() {
                    xs.push(self.constant(kind));
                }
                V::Array(xs)
            }
        }
    }

    fn question(&mut self) -> V {
        self.scope.clear();
        self.names = 0;
        let ask = self.word(&[
            "one", "unique", "all", "count", "classify", "min", "max", "prove",
        ]);
        let n = 1 + self.below(3);
        let domains = self.domains(n, 1);
        let rule = self.rule(&domains, 3);
        let mut p = j!({"domains": domains, "where": rule, "ask": ask});
        match ask {
            "min" | "max" => {
                let cost = self.expr(&Number, 2);
                p["cost"] = if self.below(2) == 0 {
                    j!(["tuple", cost, self.expr(&Number, 1)])
                } else {
                    cost
                };
            }
            "prove" => p["claim"] = self.expr(&Truth, 2),
            _ => (),
        }
        p
    }
}

impl Random {
    /// A number made of some integer names.
    fn number(&mut self, depth: usize) -> V {
        let n = self.below(15) as i64 - 4;
        if depth == 0 {
            let name = self.name(&Number);
            return name.filter(|_| self.below(3) > 0).unwrap_or(j!(n));
        }
        let d = depth - 1;
        match self.below(13) {
            0..=2 => j!(["add", self.number(d), self.number(d)]),
            3 | 4 => j!(["mul", self.number(d), self.number(d)]),
            5 => j!([self.word(&["sub", "div"]), self.number(d), self.number(d)]),
            6 => j!([self.word(&["min", "max"]), self.number(d), self.number(d)]),
            7 => j!([self.word(&["neg", "abs"]), self.number(d)]),
            8 => j!(["floor", ["div", self.number(d), n]]),
            9 => j!(["mod", self.number(d), n]),
            10 => j!(["pow", self.number(d), self.below(5) as i64 - 1]),
            11 => j!(["if", self.fact(d), self.number(d), self.number(d)]),
            _ => self.number(0),
        }
    }

    /// A condition on these numbers.
    fn fact(&mut self, depth: usize) -> V {
        let d = depth.saturating_sub(1);
        match self.below(if depth == 0 { 6 } else { 13 }) {
            0..=2 => j!(["eq", self.number(d + 1), self.number(d)]),
            3..=6 => {
                let tag = self.word(&["le", "lt", "ge", "gt"]);
                j!([tag, self.number(d + 1), self.number(d)])
            }
            7 => j!(["or", self.fact(d), self.fact(d)]),
            8 => j!(["not", self.fact(d)]),
            9 => j!(["implies", self.fact(d), self.fact(d)]),
            10 => j!(["if", self.fact(d), self.fact(d), self.fact(d)]),
            11 => j!(["distinct", self.number(d), self.number(d), self.number(d)]),
            _ => {
                let mut cell = || self.below(9) as i64 - 3;
                let rows = [[cell(), cell()], [cell(), cell()], [cell(), cell()]];
                j!(["table", [self.number(d), self.number(d)], rows])
            }
        }
    }
}

/// The search lists all solutions in a box if it says that a rule has limits.
#[test]
fn limits_leave_out_no_solution() -> Result<()> {
    let mut random = Random::new(3);
    let (mut settled, mut solutions, mut rational) = (0, 0, 0);
    while settled < 500 {
        let n = 1 + random.below(3);
        let names = &["x", "y", "z"][..n];
        random.scope.clear();
        let mut domains = Map::new();
        for name in names {
            let d = match random.below(6) {
                0 => j!("rational"),
                1 if !domains.is_empty() => j!([random.number(1)]),
                _ => j!("integer"),
            };
            domains.insert(*name, d);
            random.scope.push(((*name).to_owned(), Number));
        }
        let ask = |rule: V| j!({"domains": domains, "where": rule, "ask": "all"});
        let given = given::Given::default();
        let search = search::Search::new(&given, usize::MAX);
        // A division by the literal 0 is refused.
        let Ok(start) = Question::new(&ask(j!(true))) else {
            continue;
        };
        // The names without a definition get these numbers.
        let row = |f: &mut dyn FnMut(usize) -> i64| -> Result<Option<Vec<_>>> {
            let mut row = vec![None; NAMES];
            for (i, name) in names.iter().enumerate() {
                let k = f(i);
                let item = start.plan.items.iter().find(|item| item.place == i);
                row[i] = match &item.context("no such name")?.values {
                    Values::List(es) => search.eval(&es[0], &mut row)?,
                    Values::Rationals => {
                        let part = Fraction::new(k.into(), (1 + k.rem_euclid(3)).into());
                        Some(Atom::Number(part.context(*name)?))
                    }
                    _ => Some(Atom::integer(k)),
                };
                if row[i].is_none() {
                    return Ok(None);
                }
            }
            Ok(Some(row))
        };
        // Every part is true in one row, so that there is a solution.
        let Some(mut one) = row(&mut |_| random.below(9) as i64 - 3)? else {
            continue;
        };
        let mut parts = vec![j!("and")];
        while parts.len() < n + 3 {
            let e = random.fact(2);
            let Ok(q) = Question::new(&ask(e.clone())) else {
                continue;
            };
            match search.eval(&q.rule, &mut one)? {
                Some(Atom::Truth(true)) => parts.push(e),
                Some(_) => parts.push(j!(["not", e])),
                None => (),
            }
        }
        for (i, name) in names.iter().enumerate() {
            let x = j!(["var", name]);
            if domains[name] == "rational" {
                // The polynomial has the same value as in this row.
                let (a, b) = (random.below(7) as i64 - 3, random.below(4) as i64);
                let side = |x: &V| {
                    j!([
                        "add",
                        ["mul", a, ["pow", x, 3]],
                        ["mul", ["sub", x, a], ["add", ["mul", b, x], 1]]
                    ])
                };
                let v = one[i].as_ref().context(*name)?.json();
                parts.push(j!(["eq", side(&x), side(&v)]));
            } else if domains[name] == "integer" && random.below(2) == 0 {
                parts.push(j!(["le", ["abs", x], 5 + random.below(20)]));
            }
        }
        let p = ask(V::Array(parts));
        let q = Question::new(&p)?;
        let Ok(found) = q.all(&[], search::WORK) else {
            continue;
        };
        settled += 1;
        rational += usize::from(domains.values().any(|d| d == "rational"));
        for row in &found {
            let holds = search.eval(&q.rule, &mut row.clone())?;
            assert_eq!(holds, Some(Atom::Truth(true)), "{p} at {row:?}");
        }
        let found: Set<_> = found.into_iter().collect();
        let size = [40i64, 10, 4][n - 1];
        for i in 0..(2 * size + 1).pow(n as u32) {
            let place = |k: usize| i / (2 * size + 1).pow(k as u32) % (2 * size + 1) - size;
            let Some(mut row) = row(&mut { place })? else {
                continue;
            };
            let holds = search.eval(&q.rule, &mut row)? == Some(Atom::Truth(true));
            solutions += usize::from(holds);
            assert_eq!(holds, found.contains(&row), "{p} at {row:?}");
        }
        assert!(found.contains(&one), "{p} at {one:?}");
    }
    assert!(solutions > 10_000, "{solutions}");
    assert!(rational > 50, "{rational}");
    Ok(())
}

#[test]
fn random_questions() -> Result<()> {
    let mut random = Random::new(3);
    let (mut cases, mut seen) = (vec![], Set::new());
    while cases.len() < 3 * limits::BATCH {
        let p = random.question();
        assert_eq!(phrase::read(&write(&p)?)?, p);
        // Some questions are refused, too long or not settled.
        let Ok((b, case, _)) = proposal(&p, cases.len()) else {
            continue;
        };
        let empty = b["coverage"]["status"] == "empty";
        if empty && random.below(4) > 0 {
            continue;
        }
        seen.insert((p["ask"].to_string(), has(&b, "refutation")));
        cases.push(case);
    }
    // Every request, and a refutation of each that can fail.
    assert_eq!(seen.len(), 8 + 5);
    release(cases)?;
    Ok(())
}

/// Write each range as an integer with two conditions.
fn respell(v: &V) -> V {
    let mut v = match v {
        V::Array(xs) => xs.iter().map(respell).collect(),
        V::Object(o) => V::Object(o.iter().map(|(k, x)| (k.clone(), respell(x))).collect()),
        _ => v.clone(),
    };
    let (names, rule) = if has(&v, "domains") {
        ("/domains", "/where")
    } else if v.pointer("/1").is_some_and(V::is_object) {
        ("/1", "/2")
    } else {
        return v;
    };
    let mut parts = vec![j!("and")];
    for (name, d) in v.pointer_mut(names).unwrap().as_object_mut().unwrap() {
        if let Some([a, b]) = d["range"].as_array().map(Vec::as_slice) {
            let x = j!(["var", name]);
            parts.extend([j!(["le", a, x]), j!(["le", x, b])]);
            *d = j!("integer");
        }
    }
    if parts.len() > 1 {
        let rule = v.pointer_mut(rule).unwrap();
        parts.push(rule.take());
        *rule = V::Array(parts);
    }
    v
}

/// A range is an integer with two limits, so the answers are the same.
#[test]
fn two_spellings_of_a_range() -> Result<()> {
    let mut random = Random::new(5);
    random.far = true;
    let (mut cases, mut same) = (vec![], 0);
    // Both kernels check the answers that need limits for a range.
    while same < 100 || cases.len() < 24 {
        let p = random.question();
        let other = respell(&p);
        if p == other {
            continue;
        }
        let (Ok(q), Ok(r)) = (Question::new(&p), Question::new(&other)) else {
            continue;
        };
        let (a, b) = match (search::propose(&p, &q), search::propose(&other, &r)) {
            (Ok(a), Ok(b)) => (a, b),
            (Err(e), Ok(_)) => bail!("only the integers are settled: {e:#}\n{p}"),
            // Some ranges can be searched without other limits.
            (_, Err(_)) => continue,
        };
        same += 1;
        assert_eq!(a["refutation"][0], b["refutation"][0], "{p}");
        assert_eq!(a["coverage"]["status"], b["coverage"]["status"], "{p}");
        let sorted = |b: &V| -> Set<String> {
            let rows = b["answer"].as_array().unwrap().iter();
            rows.map(V::to_string).collect()
        };
        match string(&p["ask"])? {
            _ if !has(&a, "answer") => (),
            "one" => (),
            "all" => assert_eq!(sorted(&a), sorted(&b), "{p}"),
            "min" | "max" => {
                let a = search::sight(q.chosen(&p), &a["answer"]);
                let b = search::sight(r.chosen(&other), &b["answer"]);
                match (a, b) {
                    (Ok(a), Ok(b)) => assert_eq!(a, b, "{p}"),
                    // A search with candidates can take more work for one row.
                    (a, b) => [a.err(), b.err()]
                        .iter()
                        .flatten()
                        .for_each(|e| assert!(e.to_string().contains("too long"), "{e:#}")),
                }
            }
            _ => assert_eq!(a["answer"], b["answer"], "{p}"),
        }
        if q.chosen.get().is_some_and(Option::is_some) {
            let (_, case, size) = proposal(&p, cases.len())?;
            // The kernels get short ones, because several share a process.
            if size <= limits::STATES / 8 {
                cases.push(case);
            }
        }
    }
    release(cases)?;
    Ok(())
}

/// Each family gives its results to a name.
#[test]
fn every_family_is_a_domain() -> Result<()> {
    let mut found = Map::new();
    for file in std::fs::read_dir("examples")? {
        let path = file?.path();
        if path.extension().is_none_or(|x| x != "json") {
            continue;
        }
        let f = read(&path)?;
        let e = &f["where"];
        if e[0].as_str().is_some_and(fractions::known) {
            found.insert(string(&e[0])?.to_owned(), family::expand(&f)?.remove(0));
        }
    }
    assert_eq!(found.len(), 57);
    let mut cases = vec![];
    for old in found.values() {
        let e = &old["where"];
        let p = j!({"domains":{"x":{"from":e}},"where":true,"ask":"count"});
        let (b, case, _) = proposal(&p, cases.len())?;
        assert_eq!(b["answer"], j!(fractions::values(e)?.len()));
        cases.push(case);
    }
    release(cases)?;
    Ok(())
}

/// A short form that is too narrow names the question to ask instead.
#[test]
fn advice_for_narrow_forms() -> Result<()> {
    let x = || j!(["var", "x"]);
    let values = |n: i64| j!(["values", 3, n]);
    let choice = || j!(["eq", ["if", ["var", "a"], 1, 2], 1]);
    let both = j!(["exists", {"y":{"from":values(3)}}, ["eq", x(), ["var", "y"]]]);
    let size = |name: &str| j!(["size", ["var", name]]);
    let row = |x: &str, y: &str| j!(["in", ["var", x], ["var", y], ["var", "R"]]);
    let before = || j!(["sub", x(), 1]);
    let cases = [
        (
            j!({"where":values(2),"ask":"min","cost":["neg",x()]}),
            j!({"domains":{"x":{"from":values(2)}},"where":true,"ask":"min","cost":["neg",x()]}),
            j!({"x":3}),
        ),
        (
            j!({"where":["and",["gt",x(),2],values(2),values(3)],"ask":"count"}),
            j!({"domains":{"x":{"from":values(2)}},"where":["and",["gt",x(),2],both],"ask":"count"}),
            j!(1),
        ),
        (
            j!({"booleans":["a"],"where":["var","a"],"ask":"prove","claim":choice()}),
            j!({"domains":{"a":[false,true]},"where":["var","a"],"ask":"prove","claim":choice()}),
            j!(true),
        ),
        (
            j!({"sets":{"universes":{"V":["a","b","c"]},"variables":[["A","V"]]},
                "where":["eq",size("A"),2],"ask":"count"}),
            j!({"domains":{"A":{"subset":[["a","b","c"]]}},"where":["eq",size("A"),2],"ask":"count"}),
            j!(3),
        ),
        (
            j!({"sets":{"universes":{"V":[1,2]},"variables":[["R","V","V"],["A","V"]]},
                "where":["and",["subset",["compose",["var","R"],["var","R"]],["var","R"]],
                    ["eq",["project",["var","R"]],["complement",["var","A"]]]],
                "ask":"min","cost":["sub",size("R"),size("A")]}),
            j!({"domains":{"R":{"subset":[[1,2],[1,2]]},"A":{"subset":[[1,2]]}},
                "where":["and",
                    ["subset",["set",{"x1":[1,2],"x2":[1,2],"x3":[1,2]},
                        ["and",row("x1","x2"),row("x2","x3")],["var","x1"],["var","x3"]],["var","R"]],
                    ["eq",["set",{"x4":[1,2],"x5":[1,2]},row("x4","x5"),["var","x4"]],
                        ["difference",["set",{"x6":[1,2]},true,["var","x6"]],["var","A"]]]],
                "ask":"min","cost":["sub",size("R"),size("A")]}),
            j!({"A":["set",1,2],"R":["set"]}),
        ),
        (
            j!({"sets":{"universes":{"V":["a","b","c"]},"variables":[["A","V"]]},
                "where":["and",["le",size("A"),2],["in","a",["var","A"]]],"ask":"count"}),
            j!({"domains":{"A":{"subset":[["a","b","c"]]}},
                "where":["and",["le",size("A"),2],["in","a",["var","A"]]],"ask":"count"}),
            j!(3),
        ),
        // A set of the general language.
        (
            j!({"sets":{"universes":{"V":[1,2,3]},"variables":[["A","V"]]},
                "where":["eq",["var","A"],["set",{"y":{"range":[1,2]}},true,["var","y"]]],"ask":"all"}),
            j!({"domains":{"A":{"subset":[[1,2,3]]}},
                "where":["eq",["var","A"],["set",{"y":{"range":[1,2]}},true,["var","y"]]],"ask":"all"}),
            j!([{"A":["set",1,2]}]),
        ),
        // These labels are no conditions.
        (
            j!({"where":["and",["le",-1,0],["le",1,9],["exists",{"y":["free","busy"]},["table",[["var","y"],x()],[["free",4],["busy",5]]]]],"ask":"count"}),
            j!({"domains":{"x":"integer"},"where":["and",["le",["mul",-1,x()],0],["le",["mul",1,x()],9],
                ["exists",{"y":["free","busy"]},["table",[["var","y"],x()],[["free",4],["busy",5]]]]],"ask":"count"}),
            j!(2),
        ),
        // Sets of both forms.
        (
            j!({"sets":{"universes":{"V":[1,2,3]},"variables":[["A","V"]]},
                "where":["and",["subset",["set",1],["var","A"]],["subset",["set","V",["add",1,1]],["var","A"]]],"ask":"count"}),
            j!({"domains":{"A":{"subset":[[1,2,3]]}},
                "where":["and",["subset",["set",1],["var","A"]],["subset",["set",["add",1,1]],["var","A"]]],"ask":"count"}),
            j!(2),
        ),
        (
            j!({"sets":{"universes":{"V":["a","b"]},"variables":[["A","V"],["R","V","V"]]},
                "where":["and",["eq",["union",["var","A"],["set","a"]],["set","a","b"]],["subset",["set",["tuple","a","b"]],["var","R"]]],"ask":"count"}),
            j!({"domains":{"A":{"subset":[["a","b"]]},"R":{"subset":[["a","b"],["a","b"]]}},
                "where":["and",["eq",["union",["var","A"],["set","a"]],["set","a","b"]],["subset",["set",["tuple","a","b"]],["var","R"]]],"ask":"count"}),
            j!(16),
        ),
        // The inner question has sets of the older form, also in its domains.
        (
            j!({"sets":{"universes":{"V":[1,2,3]},"variables":[["A","V"]]},
                "where":["eq",["count",{"y":{"in":["full","V"]},"n":{"range":[["size",["empty","V"]],1]},
                    "k":[["size",["set","V",1,2]]],"T":{"subset":[{"in":["set","V",3]}]}},
                    ["in",["var","y"],["var","A"]]],8],"ask":"count"}),
            j!({"domains":{"A":{"subset":[[1,2,3]]}},
                "where":["eq",["count",{"y":{"in":["set",{"x1":[1,2,3]},true,["var","x1"]]},"n":{"range":[["size",["set"]],1]},
                    "k":[["size",["set",1,2]]],"T":{"subset":[{"in":["set",3]}]}},
                    ["in",["var","y"],["var","A"]]],8],"ask":"count"}),
            j!(3),
        ),
        (
            j!({"sets":{"universes":{"V":[1,2,3]},"variables":[["A","V"]]},
                "where":["eq",["product",{"y":{"in":["var","A"]}},true,["var","y"]],6],"ask":"count"}),
            j!({"domains":{"A":{"subset":[[1,2,3]]}},
                "where":["eq",["product",{"y":{"in":["var","A"]}},true,["var","y"]],6],"ask":"count"}),
            j!(2),
        ),
        // The first column of the table is a label, and the last one has a short set.
        (
            j!({"sets":{"universes":{"V":["member","in","a"]},"variables":[["A","V"]]},
                "where":["exists",{"y":{"in":["var","A"]}},["table",["member",["var","y"],["size",["set","V","a"]]],[["member","in",1]]]],"ask":"count"}),
            j!({"domains":{"A":{"subset":[["member","in","a"]]}},
                "where":["exists",{"y":{"in":["var","A"]}},["table",["member",["var","y"],["size",["set","a"]]],[["member","in",1]]]],"ask":"count"}),
            j!(4),
        ),
        // Here `le` has a factor for the unknown.
        (
            j!({"where":["and",values(9),["le",2,5]],"ask":"prove","claim":["not",["le",-1,-3]]}),
            j!({"domains":{"x":{"from":values(9)}},"where":["le",["mul",2,x()],5],"ask":"prove","claim":["not",["le",["mul",-1,x()],-3]]}),
            j!(true),
        ),
        (
            j!({"where":["and",values(9),["le",2,5]],"ask":"prove-le","bound":2}),
            j!({"domains":{"x":{"from":values(9)}},"where":["le",["mul",2,x()],5],"ask":"prove","claim":["le",x(),2]}),
            j!(true),
        ),
        (
            j!({"integers":["x"],"where":["and",["le",0,x()],["le",x(),3]],"ask":"prove-le","bound":5}),
            j!({"domains":{"x":"integer"},"where":["and",["le",0,x()],["le",x(),3]],"ask":"prove","claim":["le",x(),5]}),
            j!(true),
        ),
        (
            j!({"where":["except",["move",1,["square",9]],["reflect",["le",-1,3]]],"ask":"min","cost":x()}),
            j!({"domains":{"x":"integer"},"where":["and",["eq",["mul",before(),before()],9],["not",["le",["mul",-1,["neg",x()]],3]]],"ask":"min","cost":x()}),
            j!({"x":4}),
        ),
        (
            j!({"where":["and",["power",2,9],["quadratic",1,-2,-3]],"ask":"max","cost":x()}),
            j!({"domains":{"x":"integer"},"where":["and",["eq",["pow",x(),2],9],["eq",["add",["mul",1,x(),x()],["mul",-2,x()],-3],0]],"ask":"max","cost":x()}),
            j!({"x":3}),
        ),
        // This form is refused only when it looks for an answer.
        (
            j!({"integers":["x","y"],"where":["and",["eq",["mul",x(),["var","y"]],6],["le",1,x()],["le",x(),["var","y"]]],"ask":"count"}),
            j!({"domains":{"x":"integer","y":"integer"},"where":["and",["eq",["mul",x(),["var","y"]],6],["le",1,x()],["le",x(),["var","y"]]],"ask":"count"}),
            j!(2),
        ),
    ];
    for (narrow, wide, answer) in cases {
        let error = format!("{:#}", generate::propose(&narrow).unwrap_err());
        assert!(error.contains(&wide.to_string()), "{error}");
        assert_eq!(generate::propose(&wide)?["answer"], answer);
    }
    // No form can ask these.
    let mut wrong = vec![
        j!({"where":["values",["dif",1,2]],"ask":"count"}),
        j!({"where":values(2),"ask":"min","cost":["red"]}),
        j!({"integers":["x","x"],"where":["le",["mul",x(),x()],4],"ask":"count"}),
        j!({"integers":["x"],"booleans":["y"],"where":["le",["mul",x(),x()],4],"ask":"count"}),
        j!({"integers":["x","y"],"where":["and",["le",0,x()],["le",x(),3],["eq",["var","y"],1]],"ask":"prove-le","bound":5}),
    ];
    // Here it is not clear what the question asks.
    let slip = |universe: V, variables: V, rule: V, cost: V| {
        j!({"sets":{"universes":{"U":["a","b","c"],"V":universe},"variables":variables},
            "where":rule,"ask":"min","cost":cost})
    };
    let set = |name: &str| j!(["var", name]);
    let few = || j!(["atmost", set("A"), 1]);
    let both = || j!([["A", "U"], ["B", "V"]]);
    let outside = |rule: V| {
        slip(
            j!(["a", "d"]),
            j!([["A", "U"], ["R", "U", "V"]]),
            rule,
            size("A"),
        )
    };
    wrong.extend([
        slip(
            j!(["a", "d"]),
            j!([["A", "U"], ["A", "V"]]),
            few(),
            size("A"),
        ),
        slip(j!(["a", "a"]), j!([["A", "V"]]), few(), size("A")),
        slip(j!(["a", "d"]), both(), few(), j!(["weights", 1])),
        slip(
            j!(["a", "d"]),
            both(),
            few(),
            j!(["weights", ["cells", 1, 2], 0]),
        ),
        outside(j!(["member", set("A"), "d"])),
        outside(j!(["ne", set("A"), ["set", "U", "d"]])),
        outside(j!(["ne", set("A"), ["set", "U", "a", "a"]])),
        outside(j!([
            "ne",
            set("R"),
            ["relation", "U", "V", ["pair", "d", "a"]]
        ])),
        outside(j!(["ne", ["row", set("R"), "d"], ["empty", "V"]])),
        outside(j!([
            "ne",
            ["complement", ["union", set("A"), ["row", set("R"), "a"]]],
            ["set"]
        ])),
        slip(
            j!(["a", "d"]),
            j!([["A"]]),
            j!(["ne", ["project", set("A")], ["set"]]),
            size("A"),
        ),
    ]);
    let row = || j!(["row", set("R"), "a"]);
    let sets = [
        j!(["compose", set("A"), set("R")]),
        j!(["compose", set("R"), set("A")]),
        // The two middle universes are different.
        j!(["compose", set("R"), set("R")]),
        j!(["product", set("A"), set("R")]),
        j!(["project", set("A")]),
        j!(["inverse", set("A")]),
        j!(["row", set("A"), "a"]),
        j!(["set", "u", "a"]),
        j!(["union", set("A"), row()]),
        j!(["intersection", set("A"), row()]),
        j!(["if", true, set("A"), row()]),
    ];
    wrong.extend(sets.map(|s| outside(j!(["ne", s, ["set"]]))));
    let rules = [
        j!(["ne", set("A"), row()]),
        j!(["subset", set("A"), row()]),
        j!(["disjoint", set("A"), row()]),
        j!(["iff", set("A"), set("A")]),
        j!(["in", "d", set("A")]),
        j!(["table", [["in", "d", set("A")]], [[false]]]),
        j!(["in", "d", ["if", true, set("A"), set("A")]]),
        j!(["subset", ["set", "a", "d"], set("A")]),
        j!(["subset", ["union", ["set", "a"], ["set", "d"]], set("A")]),
        // The first label could be a wrong name of a universe.
        j!(["exactly", ["set", "d", "b"], 1]),
    ];
    wrong.extend(rules.map(outside));
    // A condition without a name could be about the unknown.
    let short = || j!(["le", 1, 5]);
    let rules = [
        j!(["ge", 1, 0]),
        j!(["implies", short(), ["le", 1, 3]]),
        j!(["if", short(), ["le", 1, 3], true]),
        j!(["eq", short(), true]),
        j!(["exists", {"y":[1, 2]}, ["and", ["eq", ["var", "y"], 1], short()]]),
        j!(["exists", {"y":[short()]}, ["var", "y"]]),
        j!(["exists", {"from":[["if", short(), 1, 2]]}, ["eq", ["var", "from"], 1]]),
        j!(["exists", {"y":{"range":[["if", short(), 1, 2], 2]}}, ["eq", ["var", "y"], 1]]),
        j!(["table", [["if", short(), 1, 2]], [[1]]]),
        j!(["move", 1, ["gt", x(), 2]]),
        j!(["reflect", ["gt", x(), 2]]),
        // The names inside are those of another question.
        j!(["le", ["answer", {"integers":["x"],"where":["and",["le",0,x()],["le",x(),3]],"ask":"count"}], 5]),
    ];
    wrong.extend(rules.map(|rule| j!({"where":["and",["le",-1,0],["le",1,9],rule],"ask":"count"})));
    wrong.push(j!({"where":values(3),"ask":"min","cost":["if",short(),1,2]}));
    // The certificate would have too many answers.
    wrong.push(
        j!({"sets":{"universes":{"U":(0..12).collect::<Vec<_>>()},"variables":[["A","U"]]},
        "where":["le",size("A"),12],"ask":"all"}),
    );
    // The general language would take too long.
    let universe: Vec<_> = (0..14).collect();
    wrong.push(
        j!({"sets":{"universes":{"U":universe},"variables":[["A","U"]]},
        "where":["eq",size("A"),2],"ask":"count"}),
    );
    for p in wrong {
        let error = format!("{:#}", generate::propose(&p).unwrap_err());
        assert!(!error.contains("instead"), "{error}");
    }
    Ok(())
}

/// The kernels compare the members of sets one by one.
#[test]
fn large_sets_are_refused() -> Result<()> {
    let y = || j!(["var", "y"]);
    let row = |parts: usize, last: V| {
        let mut row = vec![j!(1); parts];
        row.push(last);
        row
    };
    let list = |xs: Vec<V>, more: &[V]| V::Array([&xs[..], more].concat());
    let some = |last: i64, parts: usize| {
        let begin = vec![j!("set"), j!({"y":{"range":[1,last]}}), j!(true)];
        list(begin, &row(parts, y()))
    };
    let ask = |rule: V| j!({"domains":{"x":[1]},"where":rule,"ask":"count"});
    let size = |s: V, n: i64| ask(j!(["eq", ["size", s], n]));
    // 200 long tuples are not among 200 others.
    let missing = |parts: usize| {
        let mut test = vec![j!("in")];
        test.extend(row(parts, j!(["var", "z"])));
        test.push(j!(["var", "s"]));
        ask(j!(["prove", {"s":[some(200, parts)],"z":{"range":[201,400]}}, true, ["not", test]]))
    };
    let subsets = |last: i64, rule: V| j!({"domains":{"s":{"subset":[{"range":[1,last]}]}},"where":rule,"ask":"count"});
    let pair = || j!(["eq", ["size", ["var", "s"]], 2]);
    for (p, answer) in [
        (size(some(4096, 0), 4096), 1),
        (missing(3), 1),
        (subsets(13, pair()), 78),
        (subsets(15, j!(true)), 1 << 15),
    ] {
        assert_eq!(generate::propose(&p)?["answer"], answer);
    }
    let limits = |from: V| {
        let rule = j!([
            "and",
            ["in", ["var", "x"], ["var", "s"]],
            ["lt", ["var", "x"], 0]
        ]);
        j!({"domains":{"s":[from],"x":"integer"},"where":rule,"ask":"count"})
    };
    for (p, reason) in [
        (size(some(4097, 0), 4097), "from up to 4096 values"),
        (limits(some(32700, 0)), "from up to 4096 values"),
        (
            size(j!(["union", some(4000, 0), some(97, 0)]), 4000),
            "from up to 4096 values",
        ),
        (missing(100), "the search is too long"),
        (subsets(14, pair()), "the search is too long"),
        (subsets(16, j!(true)), "too many subsets"),
    ] {
        let error = format!("{:#}", generate::propose(&p).unwrap_err());
        assert!(error.contains(reason), "{error}");
    }
    Ok(())
}

/// The larger of two similar questions takes too long, and only because Lean also
/// compares values or puts them in order.
#[test]
fn comparisons_count_as_work() -> Result<()> {
    let [s, w, x, y, z] = ["s", "w", "x", "y", "z"].map(|n| j!(["var", n]));
    let numbers = |n: i64| j!(["set", {"y":{"range":[1,n]}}, true, y]);
    let times = |n: i64, s: V, rule: V| j!({"domains":{"s":[s],"x":{"range":[1,n]}},"where":rule,"ask":"count"});
    let list = |tag: &str, xs: Vec<V>| V::Array([vec![j!(tag)], xs].concat());
    let many = |n: i64, f: &dyn Fn(i64) -> V| (0..n).map(f).collect::<Vec<_>>();
    // The members of a set are the values of a name.
    let member = |n| {
        times(
            n,
            numbers(1000),
            j!(["exists", {"z":{"in":s}}, ["ge", ["add", x, z], 0]]),
        )
    };
    // Lean looks for the limits of the first parts in all members.
    let limits = |n: i64| {
        let pairs = j!(["set", {"y":{"range":[1,2]},"z":{"range":[1,1500]}}, true, y, z]);
        let mut p = times(n, pairs, j!(["in", ["add", w, x], 1, s]));
        p["domains"]["w"] = j!("integer");
        p
    };
    // The last member comes first.
    let mixed = |n: i64| {
        let s = j!(["set", {"y":{"range":[1,1000]}}, true, ["sub", x, y]]);
        times(n, j!(0), j!(["eq", ["size", s], 1000]))
    };
    // Sets that are the same up to the last member.
    let sets = |n: i64| {
        let one = |i| j!(["union", s, ["set", 1000 + i]]);
        let mut p = times(1, numbers(100), j!(true));
        p["domains"]["t"] = V::Array(many(n, &one));
        p
    };
    // Rows that are the same up to the last part.
    let table = |n: i64| {
        let row = |last: V| V::Array([vec![j!(1); 20], vec![last]].concat());
        let rows = V::Array(many(21, &|i| row(j!(-i))));
        times(n, j!(0), j!(["not", ["table", row(x.clone()), rows]]))
    };
    let distinct = |n: i64| {
        let value = |i: i64| j!(["add", x, i * 7919 % 10007]);
        times(n, j!(0), list("distinct", many(60, &value)))
    };
    // Lean compares each pair of so few values.
    let pairs = |n: i64| {
        let value = |i: i64| if i < 15 { j!(-i) } else { x.clone() };
        times(n, j!(0), list("distinct", many(16, &value)))
    };
    // It looks at the common members again to find the set that is there twice.
    let again = |n: i64| {
        let mut p = sets(n);
        let xs = p["domains"]["t"].as_array_mut().unwrap();
        xs.push(j!(["union", ["set", 1000], s]));
        p
    };
    let from = |n: i64| {
        let value = |i: i64| {
            if i == 0 {
                x.clone()
            } else {
                j!(-i * 7919 % 10007)
            }
        };
        let results = j!({"z":{"from":list("values", many(60, &value))}});
        times(n, j!(0), j!(["exists", results, ["gt", z, 0]]))
    };
    // One of the values is there twice.
    let twice = |n: i64| {
        let value = |i: i64| j!(["add", x, ["mul", i - 1, i - 1]]);
        let rule = j!(["exists", {"z":many(60, &value)}, ["gt", z, 0]]);
        times(n, j!(0), rule)
    };
    let cases = [
        ("member", member(50), member(100)),
        ("limits", limits(4), limits(12)),
        ("mixed", mixed(8), mixed(14)),
        ("sets", sets(60), sets(160)),
        ("table", table(300), table(1500)),
        ("distinct", distinct(200), distinct(500)),
        ("twice", twice(20), twice(100)),
        ("pairs", pairs(3000), pairs(5000)),
        ("again", again(50), again(75)),
        ("from", from(300), from(600)),
    ];
    for (name, few, more) in cases {
        generate::propose(&few).context(name)?;
        let error = format!("{:#}", generate::propose(&more).unwrap_err());
        assert!(error.contains("the search is too long"), "{name}: {error}");
    }
    Ok(())
}

#[test]
fn examples_and_their_answers() -> Result<()> {
    let half = j!(["div", 1, 2]);
    let squares = [-1, 0, 1, 2, 4, 9];
    let roots = |a: i32| (-9..=9).filter(|x| x * x == a).count();
    let mut changes = vec![];
    for (a, b) in squares.iter().flat_map(|a| squares.map(|b| (*a, b))) {
        if a < b && roots(a) < roots(b) {
            changes.push(j!({"a":a,"b":b,"m":roots(a),"n":roots(b)}));
        }
    }
    // Half of the walks begin with each useful move of a node. So walk number 10^19 follows the
    // binary digits of this number, and the digit 1 leads to the other node.
    let mut node = 0;
    let step = |i: u32| {
        let digit = (10u64.pow(19) >> (63 - i)) & 1;
        let position = 3 * node + digit;
        node ^= digit;
        j!({"i":i,"m":position})
    };
    let steps: Vec<_> = (0..64).map(step).collect();
    let wanted = [
        ("joint", j!({"g":42,"n":8})),
        ("nearest", j!({"x":half})),
        ("odd-sums", j!(true)),
        ("route", j!({"hour":6,"route":"north"})),
        ("half", j!({"x":["div",3,2]})),
        ("stamps", j!({"n":7,"ways":0})),
        ("hand", j!({"chance":["div",3,5]})),
        ("knapsack", j!({"bag":["set","food","lamp","rope","stove"]})),
        ("transitive", j!(171)),
        ("sum-free", j!({"s":["set",1,3,5,7,9]})),
        ("reserve", j!({"load":5,"reserve":9})),
        ("length", j!({"d":7})),
        ("changes", j!(changes)),
        ("euler", j!(["counterexample", {"n":40,"v":1681}])),
        ("routing", j!(steps)),
        (
            "unit-fractions",
            j!([{"x":2,"y":3,"z":6},{"x":2,"y":4,"z":4},{"x":3,"y":3,"z":3}]),
        ),
        (
            "circles",
            [5, 10, 13, 17, 20, 26, 29, 34, 37, 40]
                .map(|n| j!({"n":n}))
                .into_iter()
                .collect(),
        ),
    ];
    let mut problems: Vec<_> = wanted.iter().map(|(name, _)| example(name)).collect();
    let primes = family::expand(&example("primes"))?;
    assert_eq!(primes.len(), 9);
    problems.extend(primes);
    for p in &problems {
        assert_eq!(language::parse(&language::render(p)?)?, *p);
    }
    let cases = problems.iter().enumerate();
    let done = release(collect(cases.map(|(i, p)| Ok(proposal(p, i)?.1)))?)?;
    for (b, (name, answer)) in done.iter().zip(&wanted) {
        let key = if *name == "euler" {
            "refutation"
        } else {
            "answer"
        };
        assert_eq!(b[key], *answer, "{name}");
    }
    let names = ["all", "count", "max"].map(|ask| {
        let of = |b: &&V| b["problem"]["ask"] == ask;
        done[wanted.len()..]
            .iter()
            .filter(of)
            .map(|b| b["answer"].clone())
            .collect::<Vec<_>>()
    });
    let small = [2, 3, 5, 7].map(|p| j!({"p":p}));
    assert_eq!(names[0][0], j!(small));
    assert_eq!(names[1], [4, 10, 15].map(|n| j!(n)));
    assert_eq!(names[2], [7, 29, 47].map(|p| j!({"p":p})));
    Ok(())
}

/// An earlier certificate of a question that the general language can ask, too,
/// is read as before.
#[test]
fn the_earlier_reading_stays() -> Result<()> {
    let x = || j!(["var", "x"]);
    for p in [
        j!({"domains":{},"where":true,"ask":"count"}),
        j!({"domains":{"x":["div","mul"]},"where":["table",["div",x()],[["div","mul"]]],"ask":"all"}),
    ] {
        assert!(model::Model::new(&p, false)?.general.is_none(), "{p}");
    }
    for p in [
        j!({"domains":{},"where":["eq",["div",4,2],2],"ask":"count"}),
        j!({"domains":{"x":[1,2]},"where":["table",[["neg",x()]],[[-1]]],"ask":"all"}),
    ] {
        assert!(model::Model::new(&p, false)?.general.is_some(), "{p}");
    }
    Ok(())
}

/// Both sides of each `if`, also in an inner question and in a domain.
#[test]
fn conditions_everywhere() -> Result<()> {
    let x = || j!(["var", "x"]);
    let y = || j!(["var", "y"]);
    let sum = |least: i64| {
        let part = j!(["if", ["gt", y(), least], 100, 1]);
        j!(["sum", {"y":{"range":[1,3]}}, true, part])
    };
    let last = j!(["when", ["lt", x(), 2], 3]);
    let p = j!({
        "domains":{"x":{"range":[1,3]},"z":[["if",["eq",x(),4],0,1]]},
        "where":["and",["ge",sum(5),x()],["ge",sum(2),x()],["exists",{"w":{"range":[1,last]}},true]],
        "ask":"count",
    });
    let found = diagnostics::audit(&p, None, false, None)?;
    let status = |k: &str| found[k]["coverage"]["status"].clone();
    let wanted = [
        ("feasible", true),
        ("/domains/z/0/1=true", false),
        ("/domains/z/0/1=false", true),
        ("/where/1/1/3/1=true", false),
        ("/where/1/1/3/1=false", true),
        ("/where/2/1/3/1=true", true),
        ("/where/2/1/3/1=false", true),
        ("/where/3/1/w/range/1/1=true", true),
        // Then the range has no end, and `w` has no value.
        ("/where/3/1/w/range/1/1=false", false),
    ];
    assert_eq!(found.as_object().unwrap().len(), wanted.len());
    for (k, some) in wanted {
        let status = status(k);
        assert_eq!(status, if some { "inhabited" } else { "empty" }, "{k}");
    }
    Ok(())
}

/// Names over all integers or all rational numbers. The rule gives them limits.
#[test]
fn names_without_an_end() -> Result<()> {
    let wanted = [
        (
            r#"{"domains":{"x":"integer","y":"integer"},"where":["eq",["add",["mul",["var","x"],["var","x"]],["mul",["var","y"],["var","y"]]],25],"ask":"count"}"#,
            j!(12),
        ),
        (
            r#"{"domains":{"x":"integer","y":"integer"},"where":["and",["eq",["add",["var","x"],["var","y"]],10],["ge",["var","x"],0],["ge",["var","y"],0]],"ask":"all"}"#,
            (0..=10).map(|x| j!({"x":x,"y":10 - x})).collect(),
        ),
        (
            r#"{"domains":{"x":"integer","y":"integer"},"where":["eq",["mul",["var","x"],["var","y"]],12],"ask":"all"}"#,
            [-12, -6, -4, -3, -2, -1, 1, 2, 3, 4, 6, 12]
                .map(|x| j!({"x":x,"y":12 / x}))
                .into_iter()
                .collect(),
        ),
        (
            r#"{"domains":{"x":"integer","y":"integer","z":"integer"},"where":["and",["eq",["add",["div",1,["var","x"]],["div",1,["var","y"]],["div",1,["var","z"]]],1],["le",1,["var","x"]],["le",["var","x"],["var","y"]],["le",["var","y"],["var","z"]]],"ask":"all"}"#,
            j!([{"x":2,"y":3,"z":6},{"x":2,"y":4,"z":4},{"x":3,"y":3,"z":3}]),
        ),
        (
            r#"{"domains":{"n":{"range":[1,40]}},"where":["eq",["count",{"x":"integer","y":"integer"},["eq",["add",["mul",["var","x"],["var","x"]],["mul",["var","y"],["var","y"]]],["var","n"]]],8],"ask":"all"}"#,
            [5, 10, 13, 17, 20, 26, 29, 34, 37, 40]
                .map(|n| j!({"n":n}))
                .into_iter()
                .collect(),
        ),
        (
            r#"{"domains":{"a":[-1,0,1,2,4,9],"b":[-1,0,1,2,4,9]},"where":["and",["lt",["var","a"],["var","b"]],["lt",["count",{"x":"integer"},["eq",["mul",["var","x"],["var","x"]],["var","a"]]],["count",{"x":"integer"},["eq",["mul",["var","x"],["var","x"]],["var","b"]]]]],"ask":"all"}"#,
            [
                (-1, 0),
                (-1, 1),
                (-1, 4),
                (-1, 9),
                (0, 1),
                (0, 4),
                (0, 9),
                (2, 4),
                (2, 9),
            ]
            .map(|(a, b)| j!({"a":a,"b":b}))
            .into_iter()
            .collect(),
        ),
        (
            r#"{"domains":{"x":"integer","y":"integer","z":{"range":[0,50]}},"where":["and",["le",1,["var","x"]],["le",["var","x"],["var","y"]],["eq",["add",["mul",["var","x"],["var","x"]],["mul",["var","y"],["var","y"]]],["mul",["var","z"],["var","z"]]]],"ask":"count"}"#,
            j!(20),
        ),
        (
            r#"{"domains":{"x":"rational"},"where":["eq",["mul",2,["var","x"]],3],"ask":"unique"}"#,
            j!({"x":["div",3,2]}),
        ),
        // An equation in one name gives its rational values, and a name can stand
        // for an expression.
        (
            r#"{"domains":{"x":"rational"},"where":["eq",["add",["mul",6,["var","x"],["var","x"]],1],["mul",5,["var","x"]]],"ask":"all"}"#,
            j!([{"x":["div",1,2]},{"x":["div",1,3]}]),
        ),
        (
            r#"{"domains":{"x":"rational","y":"rational"},"where":["and",["eq",["add",["mul",["var","x"],["var","x"]],2],["mul",3,["var","x"]]],["eq",["mul",["var","y"],["var","y"]],["mul",["var","x"],["var","y"]]]],"ask":"all"}"#,
            j!([{"x":1,"y":0},{"x":1,"y":1},{"x":2,"y":0},{"x":2,"y":2}]),
        ),
        (
            r#"{"domains":{"x":"integer","y":[["sub",10,["var","x"]]]},"where":["eq",["mul",["var","x"],["var","y"]],21],"ask":"all"}"#,
            j!([{"x":3,"y":7},{"x":7,"y":3}]),
        ),
        // Operators that limit something.
        (
            r#"{"domains":{"x":"integer"},"where":["or",["eq",["pow",["var","x"],3],-27],["not",["or",["lt",["var","x"],1],["ge",["abs",["var","x"]],4]]]],"ask":"all"}"#,
            j!([{"x":-3},{"x":1},{"x":2},{"x":3}]),
        ),
        (
            r#"{"domains":{"x":"integer","y":"integer"},"where":["and",["table",[["min",["var","x"],5],["max",["var","y"],-1]],[[3,7],[4,8]]],["implies",["gt",["var","y"],7],["eq",["floor",["div",["var","x"],2]],1]],["if",["lt",["var","x"],["var","y"]],true,false]],"ask":"all"}"#,
            j!([{"x":3,"y":7}]),
        ),
        // No other solution is better, or none makes the claim fail.
        (
            r#"{"domains":{"m":"integer"},"where":["and",["ge",["var","m"],1],["eq",["mod",["var","m"],12],0],["eq",["mod",["var","m"],18],0]],"ask":"min","cost":["var","m"]}"#,
            j!({"m":36}),
        ),
        (
            r#"{"domains":{"x":"rational"},"where":["le",["mul",2,["var","x"]],3],"ask":"max","cost":["tuple",["var","x"],1]}"#,
            j!({"x":["div",3,2]}),
        ),
        (
            r#"{"domains":{"x":"integer"},"where":true,"ask":"prove","claim":["ge",["add",["mul",["var","x"],["var","x"]],1],["mul",2,["var","x"]]]}"#,
            j!(true),
        ),
        // A ring cannot have -1 beads. The rule leaves out this row.
        (
            r#"{"domains":{"k":{"range":[-1,3]},"x":{"from":["symmetry",["necklaces",["var","k"],2]]}},"where":["and",["ge",["var","x"],0],["ne",["var","k"],-1]],"ask":"count"}"#,
            j!(4),
        ),
        (
            r#"{"domains":{"k":{"range":[-1,3]}},"where":["implies",["ge",["var","k"],0],["gt",["symmetry",["necklaces",["var","k"],2]],2]],"ask":"all"}"#,
            j!([{"k":-1},{"k":2},{"k":3}]),
        ),
    ];
    let problems = collect(
        wanted
            .iter()
            .map(|(p, _)| Ok(serde_json::from_str::<V>(p)?)),
    )?;
    for p in &problems {
        assert_eq!(language::parse(&language::render(p)?)?, *p);
    }
    let cases = problems.iter().enumerate();
    let done = release(collect(cases.map(|(i, p)| Ok(proposal(p, i)?.1)))?)?;
    for (b, (p, answer)) in done.iter().zip(&wanted) {
        assert_eq!(b["answer"], *answer, "{p}");
    }
    Ok(())
}

#[test]
fn false_answers() -> Result<()> {
    let x = || j!(["var", "x"]);
    let domains = j!({"x":{"range":[-3,3]}});
    let square = j!(["eq", ["pow", x(), 2], 4]);
    let ask = |ask: &str| j!({"domains":domains,"where":square,"ask":ask});
    let mut min = ask("min");
    min["cost"] = j!(["tuple", ["abs", x()], x()]);
    let mut prove = ask("prove");
    prove["claim"] = j!(["gt", x(), -2]);
    let endless = |rule: V, ask: &str| j!({"domains":{"x":"integer"},"where":rule,"ask":ask});
    let small = |ask: &str| endless(j!(["le", ["mul", x(), x()], 2]), ask);
    let mut least = endless(j!(["ge", ["mul", 2, x()], -5]), "min");
    least["cost"] = x();
    let sides = [j!(["add", ["mul", 6, x(), x()], 1]), j!(["mul", 5, x()])];
    let parts = j!({"domains":{"x":"rational"},"where":["eq", sides[0], sides[1]],"ask":"all"});
    let edits: Vec<(V, &str, V)> = vec![
        (ask("count"), "answer", j!(3)),
        (ask("all"), "answer", j!([{"x":2}])),
        (ask("all"), "answer", j!([{"x":-2},{"x":2},{"x":3}])),
        (ask("one"), "answer", j!({"x":3})),
        (ask("classify"), "answer", j!("singleton")),
        (ask("classify"), "validity", j!(["two", {"x":2}, {"x":3}])),
        (min.clone(), "answer", j!({"x":2})),
        (min, "coverage", j!({"status":"empty"})),
        (
            ask("one"),
            "coverage",
            j!({"status":"inhabited","witness":{"x":1}}),
        ),
        (ask("unique"), "refutation", j!(["two", {"x":2}, {"x":2}])),
        (prove.clone(), "refutation", j!(["counterexample", {"x":2}])),
        // A solution is missing, or there is one too many.
        (small("count"), "answer", j!(2)),
        (small("count"), "answer", j!(4)),
        (small("all"), "answer", j!([{"x":-1},{"x":1}])),
        (
            small("all"),
            "answer",
            j!([{"x":-1},{"x":0},{"x":1},{"x":2}]),
        ),
        (least, "answer", j!({"x":-1})),
        (parts, "answer", j!([{"x":["div",1,2]}])),
        // Without limits, nothing shows that there is no solution.
        (
            endless(j!(["gt", x(), 5]), "one"),
            "refutation",
            j!(["empty"]),
        ),
        (
            endless(j!(["gt", x(), 5]), "one"),
            "coverage",
            j!({"status":"empty"}),
        ),
    ];
    let reject = |(p, key, v): &(V, &str, V)| -> Result<()> {
        let mut b = proposal(p, 0)?.0;
        if *key == "refutation" && has(&b, "answer") {
            for rule in ["answer", "coherence", "validity"] {
                b.as_object_mut().unwrap().remove(rule);
            }
            b["coverage"] = j!({"status":"empty"});
        }
        b[*key] = v.clone();
        match string(&p["ask"])? {
            "min" if *key == "answer" => b["coherence"] = j!(["optimum", v]),
            "classify" if *key == "answer" => b["validity"] = j!(["unique"]),
            _ => (),
        }
        let case = verify::prepare(p, b, Judgment::All, 0)?;
        reject_lean(&case.code, &case.targets);
        Ok(())
    };
    std::thread::scope(|scope| {
        let threads: Vec<_> = edits
            .chunks(4)
            .map(|chunk| scope.spawn(|| collect(chunk.iter().map(reject))))
            .collect();
        collect(threads.into_iter().map(|t| t.join().unwrap()))
    })?;
    // A claim that fails has no proof, and a wrong list has a counterexample.
    let mut b = proposal(&prove, 0)?.0;
    b.as_object_mut().unwrap().remove("refutation");
    for (k, v) in [("coherence", "universal"), ("validity", "universal")] {
        b[k] = j!([v]);
    }
    b["answer"] = j!(true);
    let case = verify::prepare(&prove, b, Judgment::All, 0)?;
    reject_lean(&case.code, &case.targets);
    let mut b = proposal(&ask("all"), 0)?.0;
    b.as_object_mut().unwrap().remove("validity");
    b["answer"] = j!([{"x":2}]);
    b["counterexample"] = j!({"x":-2});
    assert!(verify::verify(&ask("all"), &b, Check::default())?.refuted());
    // The reason has to be true if only the coherence is checked, too.
    let p = ask("unique");
    let mut b = proposal(&p, 0)?.0;
    b["refutation"] = j!(["empty"]);
    let e = verify::prepare(&p, b.clone(), Judgment::All, 0).err();
    let e = e.context("a false reason")?.to_string();
    assert!(e.contains("no reason"), "{e}");
    let case = verify::prepare(&p, b, Judgment::Coherence, 0)?;
    reject_lean(&case.code, &case.targets);
    Ok(())
}

/// A search with candidates ends, also if they hardly ever fit.
#[test]
fn candidates_take_little_time() -> Result<()> {
    let (x, y) = (|| j!(["var", "x"]), || j!(["var", "y"]));
    let gap = |n: i64| j!(["add", x(), ["div", 1, n]]);
    let p = j!({
        "domains":{"x":"rational","y":"rational"},
        "where":["and",["gt",x(),60],["gt",y(),gap(61)],["lt",y(),gap(59)]],
        "ask":"max",
        "cost":x(),
    });
    let e = format!("{:#}", generate::propose(&p).unwrap_err());
    assert!(e.contains("$x, $y"), "{e}");
    let p = j!({"domains":{"x":"integer"},"where":["gt",x(),0],"ask":"max","cost":x()});
    let e = format!("{:#}", generate::propose(&p).unwrap_err());
    assert!(e.contains("better solution") && e.contains("$x"), "{e}");
    Ok(())
}

/// Each judgment alone, and a text that asks something else.
#[test]
fn judgments_and_texts() -> Result<()> {
    let p = example("joint");
    let (b, ..) = proposal(&p, 0)?;
    for only in ["fidelity", "coverage", "coherence", "validity"] {
        let only: Judgment = only.parse()?;
        let checked = verify::verify(
            &p,
            &b,
            Check {
                only,
                ..Check::default()
            },
        )?;
        assert!(!checked.refuted(), "{}", checked.status);
    }
    let case = proposal(&p, 0)?.1;
    for (a, b) in [
        ("1..$g with", "1..$n with"),
        ("gcd(84, 126)", "gcd(84, 128)"),
        (r#"{\"g\":42,"#, r#"{\"g\":24,"#),
    ] {
        assert!(case.code.contains(a));
        reject_lean(&case.code.replace(a, b), &case.targets);
    }
    let mut other = b;
    other["fidelity"] = j!(write(&example("route"))?);
    assert!(verify::prepare(&p, other, Judgment::Fidelity, 0).is_err());
    // An answer can name its values and list its rows in any order.
    let p = j!({"domains":{"b":{"range":[1,2]},"a":[3,4]},"where":["ne",["var","b"],["sub",["var","a"],2]],"ask":"all"});
    let mut b = proposal(&p, 0)?.0;
    assert_eq!(b["answer"], j!([{"a":3,"b":2},{"a":4,"b":1}]));
    b["answer"] = j!([{"b":1,"a":4},{"b":2,"a":3}]);
    assert!(!verify::verify(&p, &b, Check::default())?.refuted());
    Ok(())
}

/// What depends on no name is calculated once, without a search.
#[test]
fn questions_without_names() -> Result<()> {
    for (n, refuted) in [(5050, false), (5051, true)] {
        let sum = j!(["sum", {"k":{"range":[1,100]}}, true, ["var", "k"]]);
        let p = j!({"domains":{},"where":true,"ask":"prove","claim":["eq", sum, n]});
        let checked = verify::verify(&p, &proposal(&p, 0)?.0, Check::default())?;
        assert_eq!(checked.refuted(), refuted, "{}", checked.status);
    }
    let p = j!({"domains":{},"where":["lt",["neg",1],0],"ask":"one"});
    assert_eq!(generate::propose(&p)?["answer"], j!({}));
    let p = j!({"domains":{"n":{"range":[1,3]}},"where":["and",["lt",2,1],["lt",["neg",["var","n"]],0]],"ask":"count"});
    assert_eq!(generate::propose(&p)?["answer"], 0);
    Ok(())
}

/// A search goes through a long range only until something is settled.
#[test]
fn long_ranges() -> Result<()> {
    let far = 10i64.pow(12);
    let x = || j!(["var", "x"]);
    let factor = j!(["exists", {"d":{"range":[2,17_568_538]}}, ["eq", ["mod", 17_568_539, ["var", "d"]], 0]]);
    for (domains, rule, answer) in [
        (
            j!({"x":{"range":[1,far]}}),
            j!(["eq", ["mul", x(), x()], 1_000_000]),
            j!(1000),
        ),
        (j!({"x":[factor]}), j!(true), j!(true)),
    ] {
        let p = j!({"domains":domains,"where":rule,"ask":"one"});
        let (b, ..) = proposal(&p, 0)?;
        assert_eq!(b["answer"]["x"], answer);
        assert!(!verify::verify(&p, &b, Check::default())?.refuted());
    }
    let p = j!({"domains":{"x":{"range":[1,far]}},"where":["eq",["mod",x(),2],0],"ask":"count"});
    let error = generate::propose(&p).unwrap_err().to_string();
    assert!(error.contains("the search is too long"), "{error}");
    let square = || j!(["mul", x(), x()]);
    let divisor = j!(["eq", ["mod", 17_568_539, x()], 0]);
    let inner = j!(["count", {"x":{"range":[0,far]}}, ["eq", square(), ["var", "n"]]]);
    // Rings with -1 beads are not settled. The rule leaves them out through `z`.
    let rings = j!({"k":{"range":[-1,3]},"x":{"from":["symmetry",["necklaces",["var","k"],2]]},"z":[["var","k"]]});
    let wanted = [
        (
            j!({"x":{"range":[0,far]}}),
            j!(["eq", square(), 144]),
            "all",
            j!([{"x":12}]),
        ),
        (j!({"x":{"range":[2,far]}}), divisor, "min", j!({"x":67})),
        (
            j!({"x":{"range":[5,far]}}),
            j!(["lt", x(), 3]),
            "count",
            j!(0),
        ),
        (
            j!({"x":{"range":[1,far]}}),
            j!(["eq", ["mod", square(), 1009], 5]),
            "one",
            j!({"x":244}),
        ),
        (
            j!({"x":{"range":[1,far]}}),
            j!(["eq", ["mod", x(), 1000], 7]),
            "max",
            j!({"x":far - 993}),
        ),
        (j!({"n":[1,4,5]}), j!(["eq", inner, 1]), "count", j!(2)),
        (rings, j!(["ge", ["var", "z"], 0]), "count", j!(4)),
    ];
    let cases = wanted.iter().enumerate();
    let cases = collect(cases.map(|(i, (domains, rule, ask, _))| {
        let mut p = j!({"domains":domains,"where":rule,"ask":ask});
        if matches!(*ask, "min" | "max") {
            p["cost"] = x();
        }
        Ok(proposal(&p, i)?.1)
    }))?;
    for (b, (.., answer)) in release(cases)?.iter().zip(&wanted) {
        assert_eq!(b["answer"], *answer, "{}", b["problem"]);
    }
    Ok(())
}

#[test]
fn other_ways_to_search() -> Result<()> {
    let far = 10i64.pow(12);
    let var = |n: &str| j!(["var", n]);
    let ask = |domains: V, rule: V, ask: &str| j!({"domains":domains,"where":rule,"ask":ask});
    let square = |n: &str| j!(["mul", var(n), var(n)]);
    let factor = |n: &str, last: V| j!(["exists", {"d":{"range":[2,last]}}, ["eq", ["mod", var(n), var("d")], 0]]);
    // Names that build on each other. The expression for the last one would have
    // thousands of parts.
    let chain = |steps: usize, next: &dyn Fn(V) -> V| {
        let mut domains = j!({"a00":"integer"});
        for i in 1..=steps {
            domains[format!("a{i:02}")] = j!([next(var(&format!("a{:02}", i - 1)))]);
        }
        domains
    };
    let halves = |n: V| {
        j!([
            "if",
            ["eq", ["mod", n, 2], 0],
            ["div", n, 2],
            ["add", ["mul", 3, n], 1]
        ])
    };
    let start =
        |low: i64, high: i64| j!(["and", ["ge", var("a00"), low], ["le", var("a00"), high]]);
    let residue = j!(["add", square("x"), ["mul", 6, var("x")], 44]);
    // The tenth number of a sequence like that of Fibonacci. It limits the first two.
    let mut sequence = j!({"f01":"integer","f02":"integer"});
    for i in 3..=10 {
        let before = |k: usize| var(&format!("f{:02}", i - k));
        sequence[format!("f{i:02}")] = j!([["add", before(1), before(2)]]);
    }
    let known = |i: usize, square: i64| {
        j!([
            "eq",
            ["mul", var(&format!("x{i}")), var(&format!("x{i}"))],
            square
        ])
    };
    let long = j!({"range":[2,far]});
    // Two ways to search need many candidates here.
    let mut costly = ask(
        j!({"x":{"range":[0,1_000_000_000]},"t":{"range":[0,13]},"n":"integer"}),
        j!([
            "and",
            ["ge", var("n"), 1],
            [
                "eq",
                ["mod", ["add", square("x"), ["mul", 7, var("x")], 3], 997],
                16
            ]
        ]),
        "min",
    );
    costly["cost"] = var("n");
    let wanted = [
        (
            ask(
                sequence,
                j!([
                    "and",
                    ["ge", var("f01"), 0],
                    ["ge", var("f02"), 0],
                    ["eq", var("f10"), 55]
                ]),
                "count",
            ),
            j!(1),
        ),
        // Conditions limit four ranges, but nothing limits `d`.
        (
            ask(
                j!({"x0":long,"x1":long,"x2":long,"x3":long}),
                j!([
                    "and",
                    known(0, 308_653_562_594_521),
                    known(1, 999_966_000_289),
                    known(2, 1_524_180_368_929),
                    known(3, 58_588_629_971_041),
                    factor("x0", j!(["sub", var("x0"), 1]))
                ]),
                "count",
            ),
            j!(1),
        ),
        (
            ask(
                chain(8, &halves),
                j!(["and", start(1, 30), ["eq", var("a08"), 1]]),
                "count",
            ),
            j!(3),
        ),
        (
            ask(
                chain(12, &|n| j!(["add", n, n])),
                j!(["and", start(-5, 5), ["ge", var("a12"), 0]]),
                "count",
            ),
            j!(6),
        ),
        (costly, j!({"n":1,"t":0,"x":426})),
        // The search tries many values of `x` before it finds one, and `a` has no end.
        (
            ask(
                j!({"x":{"range":[-3,1_000_000]},"s":{"range":[1,9]},"a":"integer"}),
                j!([
                    "and",
                    ["ge", var("a"), var("s")],
                    ["eq", ["mod", residue, 9973], 16],
                    factor("x", j!(["sub", var("x"), 1]))
                ]),
                "one",
            ),
            j!({"a":1,"s":1,"x":4634}),
        ),
        // Conditions limit `x`, but nothing limits `d`.
        (
            ask(
                j!({"x":{"range":[2,far]}}),
                j!([
                    "and",
                    factor("x", j!(["sub", var("x"), 1])),
                    ["eq", square("x"), 308_653_562_594_521i64]
                ]),
                "all",
            ),
            j!([{"x":17_568_539}]),
        ),
        // Two ranges for the same name: one for each way.
        (
            ask(
                j!({"n":[17_568_539]}),
                j!(["and", factor("n", j!(17_568_538)),
                    ["eq", ["count", {"d":{"range":[0,far]}}, ["eq", square("d"), 144]], 1]]),
                "count",
            ),
            j!(1),
        ),
        (
            ask(
                j!({"x":"rational"}),
                j!([
                    "eq",
                    ["mul", ["pow", var("x"), 1], var("x")],
                    ["mul", 2, var("x"), ["pow", ["add", var("x"), 1], 0]]
                ]),
                "count",
            ),
            j!(2),
        ),
        (
            ask(
                j!({"x":"rational"}),
                j!([
                    "eq",
                    ["mul", 1 << 26, square("x")],
                    ["mul", 1 << 26, var("x")]
                ]),
                "all",
            ),
            j!([{"x":0},{"x":1}]),
        ),
    ];
    let cases = wanted.iter().enumerate();
    let cases = collect(cases.map(|(i, (p, _))| Ok(proposal(p, i)?.1)))?;
    for (b, (p, answer)) in release(cases)?.iter().zip(&wanted) {
        assert_eq!(b["answer"], *answer, "{p}");
    }
    // The last expression in the chain waits if it has thousands of parts. Lean turns
    // all names with the same domain, so it waits in the second question too.
    let twice = |parts: usize, steps: usize| {
        let domains = chain(steps, &|n| j!(["add", n, n]));
        let last = || var(&format!("a{steps:02}"));
        let mut sum = vec![j!("add")];
        sum.resize(parts + 1, var("x"));
        let mut other = domains.clone();
        other["a00"] = j!([sum]);
        other["x"] = j!("integer");
        let first = j!([
            "count",
            other,
            ["and", ["le", ["abs", var("x")], 3], ["ge", last(), 0]]
        ]);
        let second = j!(["count", domains, ["le", ["abs", last()], 5 << (steps - 1)]]);
        ask(
            j!({"n":[0]}),
            j!(["eq", ["add", first, second], ["add", 9, var("n")]]),
            "count",
        )
    };
    for parts in [2, 40] {
        assert_eq!(generate::propose(&twice(parts, 1))?["answer"], 1);
    }
    let error = generate::propose(&twice(40, 7)).unwrap_err();
    assert!(format!("{error:#}").contains("$a00"), "{error:#}");
    // The reason names what is too large.
    let many = 21_621_600;
    let coefficients = j!(["sub", ["mul", many, square("x")], many]);
    for (a, b, end) in [
        (
            coefficients,
            j!(["mul", 7, var("x")]),
            "Use an equation with smaller coefficients, or fewer values of the other names",
        ),
        // These two numbers have few divisors in common, so there are many fractions.
        (
            j!(["sub", ["mul", 572_605_033, square("x")], 466_560_000]),
            j!(["mul", 7, var("x")]),
            "Use an equation with smaller coefficients, or fewer values of the other names",
        ),
        (
            j!(["pow", var("x"), 9]),
            square("x"),
            "with small coefficients and exponents up to 8",
        ),
    ] {
        let p = ask(j!({"x":"rational"}), j!(["eq", a, b]), "all");
        let error = generate::propose(&p).unwrap_err().to_string();
        assert!(error.ends_with(end), "{error}");
    }
    Ok(())
}

#[test]
fn comparisons() -> Result<()> {
    let p = example("route");
    let edit = |path: &str, v: V| {
        let mut p = p.clone();
        *p.pointer_mut(path).unwrap() = v;
        p
    };
    let claim = |c: V| j!({"domains":{"x":"rational"},"where":["gt",["var","x"],0],"ask":"prove","claim":c});
    let square = |tag: &str| claim(j!([tag, ["mul", ["var", "x"], ["var", "x"]], ["var", "x"]]));
    let far = |n: i64| j!({"domains":{"x":{"range":[0,10i64.pow(12)]}},"where":["eq",["mul",["var","x"],["var","x"]],n],"ask":"count"});
    for (left, right, field) in [
        (far(10i64.pow(10)), far(9 * 10i64.pow(10)), "rule"),
        (p.clone(), edit("/domains/hour/range/1", j!(10)), "scope"),
        (p.clone(), edit("/where/0", j!("and")), "rule"),
        (p.clone(), edit("/cost/1/2", j!(6)), "cost"),
        (square("ge"), square("gt"), "claim"),
    ] {
        assert_eq!(compare(&left, &right, None)?["field"], field);
    }
    assert!(compare(&p, &p, None).is_err());
    Ok(())
}

/// A message about a question that is not written right shows how to write it.
#[test]
fn messages_show_the_form() {
    let ask = |domains: V, rule: V| j!({"domains":domains,"where":rule,"ask":"count"});
    let one = || j!({"x":{"range":[1,3]}});
    let sets = |rule: V| ask(j!({"s":{"subset":[[1,2,3]]}}), rule);
    let s = || j!(["var", "s"]);
    let best = |cost: V| j!({"domains":{"d":["mon","tue"]},"where":true,"ask":"min","cost":cost});
    let members = r#"["sum", {"x": {"in": set}}, true, ["var", "x"]]"#;
    let values = r#"such as [false, true], {"range": [a, b]}"#;
    let subset = r#"as in {"subset": [[1, 2, 3]]}"#;
    let cost = "a cost is a number or a tuple of numbers";
    for (p, form) in [
        (
            sets(j!(["contains", s(), 2])),
            "implies, if, when, table, set, in",
        ),
        (sets(j!(["eq", ["max", s()], 3])), members),
        (sets(j!(["forall", {"x":{"in":s()}}, true])), members),
        (
            sets(j!(["in", ["tuple", 1, 2], s()])),
            r#"["in", a, b, set]"#,
        ),
        (sets(j!(["eq", s(), [1, 2]])), r#"["set", 1, 2]"#),
        (sets(j!(["ne", s(), []])), r#"["set", 1, 2]"#),
        (ask(one(), j!(["eq", "x", 1])), r#"["var", "x"]"#),
        (ask(j!({"x":"real"}), j!(true)), values),
        (ask(j!({"x":{"set":[1,2]}}), j!(true)), values),
        (ask(j!({"s":{"subset":[1,2]}}), j!(true)), subset),
        (ask(j!({"s":{"subset":["a","b"]}}), j!(true)), subset),
        (ask(j!({"s":{"subset":{"range":[1,2]}}}), j!(true)), subset),
        (best(j!(["var", "d"])), cost),
        (best(j!(["tuple", 1, ["var", "d"]])), cost),
        (
            j!({"domains":one(),"where":true,"ask":"sum"}),
            "asks for one, unique",
        ),
        (j!({"domains":one(),"where":true}), "asks for one, unique"),
    ] {
        let error = generate::propose(&p).expect_err(form);
        assert!(format!("{error:#}").contains(form), "{error:#}");
    }
    // All operators in the message exist.
    for tag in OPERATORS {
        let known = |n: usize| {
            let e = [vec![j!(tag)], vec![j!(1); n]].concat();
            let read = Question::new(&ask(one(), V::Array(e)));
            !read.is_err_and(|e| format!("{e:#}").contains("no operator"))
        };
        assert!((1..=3).any(known), "{tag}");
    }
}

#[test]
fn refused_questions() -> Result<()> {
    let ask = |domains: V, rule: V| j!({"domains":domains,"where":rule,"ask":"count"});
    let x = || j!(["var", "x"]);
    let one = || j!({"x":{"range":[1,3]}});
    let deep = (0..60).fold(x(), |e, _| j!(["neg", e]));
    let long = j!({"a":{"range":[1,500]},"b":{"range":[1,500]}});
    let gcd = |a: V| j!(["eq", ["divisors", ["gcd", a, 10]], 1]);
    // A ring cannot have -1 beads. This is not a ring without colorings.
    let ring = || j!(["symmetry", ["necklaces", x(), 2]]);
    let rings = |least: i64| j!({"x":{"range":[least,2]},"y":{"from":ring()}});
    let refusal = r#"at x = -1: in ["symmetry", ["necklaces", -1, 2]]: expected"#;
    assert_eq!(generate::propose(&ask(rings(0), j!(true)))?["answer"], 3);
    // Lean calculates families without names too.
    let walks = |k: i128| {
        j!([
            "walks",
            ["moves", ["move", 0, 0, 3]],
            ["ends", 0],
            0,
            k,
            ["count"]
        ])
    };
    let known = |n: i128| {
        ask(
            j!({"x":[["add", walks(32_766 - n), walks(32_766)]]}),
            j!(true),
        )
    };
    let mut sum = vec![j!("add")];
    sum.extend((0..8).map(|n| walks(32_766 - n)));
    generate::propose(&known(1))?;
    for (p, reason) in [
        (ask(j!({"x":[sum]}), j!(true)), "without names"),
        (
            ask(one(), j!(["count", {"x":[1]}, true])),
            "$x is already a name here",
        ),
        (
            ask(j!({"a":[["count", {"b":[1]}, true]],"b":[2]}), j!(true)),
            "$b is already a name here",
        ),
        (
            ask(one(), j!(["eq", ["var", "y"], 1])),
            "$y has no values here",
        ),
        (ask(one(), j!(["lt", x(), "a"])), "expected a number"),
        (
            ask(one(), j!(["eq", ["div", x(), true], 1])),
            "expected a number",
        ),
        (ask(one(), j!(["floor", x()])), "expected a condition"),
        (
            ask(
                one(),
                j!(["exists", {"y":"integer"}, ["gt", ["var", "y"], x()]]),
            ),
            "at x = 1: the search finds no least and greatest value for $y",
        ),
        (
            ask(one(), j!(["divisors", ["lcm", 2, x()], ["gcd", 2]])),
            "expected a condition",
        ),
        (
            ask(one(), j!(["bogus", ["neg", 1]])),
            "there is no operator",
        ),
        (
            ask(j!({"x":[["neg",["var","y"]]],"y":[["neg",x()]]}), j!(true)),
            "in a circle",
        ),
        (ask(j!({"x":[["neg",1],["neg",1]]}), j!(true)), "duplicate"),
        (
            ask(j!({"x":{"from":["bogus",1]}}), j!(true)),
            "there is no family",
        ),
        (
            ask(
                j!({"x":[],"y":{"from":["divisors",["gcd","x",2]]}}),
                j!(true),
            ),
            "expected integer",
        ),
        (ask(one(), j!(["exists", {}, true])), "expected a name"),
        (ask(one(), j!(["gt", deep, 0])), "too large"),
        (
            ask(long, j!(["lt", ["neg", ["var", "a"]], ["var", "b"]])),
            "too long",
        ),
        (ask(j!({"x":"integer"}), j!(["gt", x(), 0])), "no end"),
        (
            ask(j!({"x":"integer"}), j!(["gt", x(), 0])),
            "no least and greatest value for $x",
        ),
        (
            ask(j!({"x":"rational"}), j!(["le", ["abs", x()], 1])),
            "no list of values for the rational number $x",
        ),
        (
            ask(
                j!({"x":"rational","y":"rational"}),
                j!(["eq", ["add", x(), ["var", "y"]], 10]),
            ),
            r#"define the others, such as "y": [["sub", 10, ["var", "x"]]]"#,
        ),
        (
            ask(j!({"x":"integer"}), j!(["le", ["abs", x()], 1000000])),
            "too many values for $x",
        ),
        (ask(rings(-1), j!(true)), refusal),
        (
            ask(j!({"x":{"range":[-1,2]}}), j!(["ge", ring(), 2])),
            refusal,
        ),
        (ask(j!({"é":[["neg",1]]}), j!(true)), "ASCII letters"),
        (ask(j!({"x\u{a0}y":[["neg",1]]}), j!(true)), "ASCII letters"),
        (
            ask(j!({"x":["$a"],"y":[["neg",1]]}), j!(true)),
            "cannot start with $",
        ),
        (
            ask(one(), gcd(j!(["mod", x(), 5]))),
            "cannot read its arguments",
        ),
        (
            ask(one(), gcd(j!(["count", {"k":{"range":[1,x()]}}, true]))),
            "cannot read its arguments",
        ),
        (
            ask(one(), j!(["eq", ["divisors", ["lgcd", x(), 10]], 1])),
            "cannot read its arguments",
        ),
        (ask(j!({"x":["red"]}), gcd(x())), "$x is no number"),
    ] {
        let error = generate::propose(&p).expect_err(reason);
        assert!(format!("{error:#}").contains(reason), "{error:#}");
    }
    Ok(())
}

/// Lean takes these answers from the certificates of the questions.
#[test]
fn answers_of_other_questions() -> Result<()> {
    let free = |ask: &str| j!(["answer", {"where":["free"],"ask":ask}]);
    let size = j!({"sets":{"universes":{"u":["a","b","c"]},"variables":[["s","u"]]},
        "where":["subset",["set","u","a","b"],["var","s"]],"ask":"min","cost":["size",["var","s"]]});
    let bits = j!({"booleans":["a","b"],"where":["or",["var","a"],["var","b"]],"ask":"max","cost":["weights",-3,2]});
    let line = j!({"integers":["x","y"],"where":["eq",["add",["mul",3,["var","x"]],["mul",5,["var","y"]]],"$n"],
        "ask":"classify"});
    let mut cheap = line.clone();
    cheap["where"] = j!([
        "and",
        line["where"],
        ["ge", ["var", "x"], 0],
        ["ge", ["var", "y"], -1]
    ]);
    cheap["ask"] = j!("min");
    cheap["cost"] = j!(["add", ["var", "x"], ["var", "y"]]);
    let named = j!({"domains":{"k":{"range":[1,3]}},"where":["le",["var","k"],"$n"],"ask":"max","cost":["mul",2,["var","k"]]});
    let mut source = replay::HEADER.to_owned();
    let mut targets = vec![];
    let cases = [
        (j!({"where":["square","$n"],"ask":"count"}), 9, ".int 2"),
        (
            j!({"where":["square","$n"],"ask":"classify"}),
            0,
            ".word w!\"singleton\"",
        ),
        (
            j!({"where":["values",3,["div",1,"$n"]],"ask":"min"}),
            2,
            ".ratio (mkRat 1 2)",
        ),
        (
            j!({"where":["values",3,["div",1,"$n"]],"ask":"max"}),
            2,
            ".int 3",
        ),
        (
            j!({"where":["values",3,["div",1,"$n"]],"ask":"classify"}),
            2,
            ".word w!\"boundedMany\"",
        ),
        (
            j!({"where":["le",1,"$n"],"ask":"prove-le","bound":4}),
            4,
            ".bit true",
        ),
        (
            j!({"where":["le",1,"$n"],"ask":"prove-le","bound":4}),
            5,
            ".bit false",
        ),
        (size, 0, ".int 2"),
        (bits, 0, ".int 2"),
        (line, 1, ".word w!\"unbounded\""),
        (cheap, 4, ".int 2"),
        (named.clone(), 2, ".int 4"),
    ];
    let mut i = 0;
    let mut add = |q: V, n: i64, value: &str| -> Result<()> {
        let p = j!({"domains":{"n":[n]},"where":["eq",["answer",q],["answer",q]],"ask":"one"});
        let question = Question::new(&p)?;
        let b = propose(&p, &question)?;
        search::explore(&p, &question, &b)?;
        let (code, facts, _) = question.given.code()?;
        assert_eq!(facts, ["given0"]);
        source += &format!(
            "namespace Case{i}\n{code}theorem right : given0.value = {value} := rfl\nend Case{i}\n"
        );
        targets.push(format!("Case{i}.right"));
        i += 1;
        Ok(())
    };
    for (q, n, value) in cases {
        add(q, n, &format!("some ({value})"))?;
    }
    for (q, n) in [
        (free("count")[1].clone(), 0),
        (free("min")[1].clone(), 0),
        (free("max")[1].clone(), 0),
        (named, 0),
    ] {
        add(q, n, "none")?;
    }
    replay::check(&source, &targets)?;
    Ok(())
}

/// The same value with the fields of every object in the opposite order.
fn turned(v: &V) -> V {
    match v {
        V::Array(xs) => xs.iter().map(turned).collect(),
        V::Object(o) => {
            let xs = o.iter().rev().map(|(k, x)| (k.clone(), turned(x)));
            V::Object(xs.collect())
        }
        _ => v.clone(),
    }
}

/// A certificate has the answers that Lean needs and no others.
#[test]
fn certificates_of_other_questions() -> Result<()> {
    let ways = |rule: V| j!(["answer", {"where":rule,"ask":"count"}]);
    let square = j!(["eq", ways(j!(["square", "$n"])), 2]);
    let p = j!({"domains":{"n":{"range":[2,5]},"b":[true]},"where":square,"ask":"unique"});
    let b = proposal(&p, 0)?.1.bundle;
    assert_eq!(array(&b["given"])?.len(), 4, "{b}");
    let check = |b: &V, only| {
        let options = Check {
            only,
            ..Check::default()
        };
        verify::verify(&p, b, options).map(|o| o.certificate)
    };

    // The fields can stand in any order.
    let full = check(&turned(&b), Judgment::All)?;
    assert_eq!(array(&full["given"])?.len(), 4, "{full}");
    // The answers for a missing coverage are found again.
    let bare =
        j!({"problem":p,"answer":b["answer"],"coherence":b["coherence"],"validity":b["validity"]});
    let covered = check(&bare, Judgment::Coverage)?;
    assert_eq!(covered["coverage"]["status"], "inhabited", "{covered}");

    // A certificate of something that is no question is refused.
    let inner = |cost: V| j!({"domains":{"x":[1]},"where":true,"ask":"min","cost":cost});
    for cost in [j!(["sub"]), j!([]), j!(["mod", 1, 0]), j!({}), V::Null] {
        let mut bad = b.clone();
        bad["given"] = j!([{"problem":inner(cost.clone()),"answer":{"x":1}}]);
        assert!(check(&bad, Judgment::Coverage).is_err(), "{cost}");
    }

    // The message gives the reason.
    let wide = j!({"domains":{"x":{"range":[0,99]},"y":{"range":[0,99]}},
        "where":["le",["var","x"],"$n"],"ask":"count"});
    for (rule, reason) in [
        (j!(["ge", ["answer", wide], 1]), "belongs in brackets"),
        (j!(["ge", ways(j!(["squares", "$n"])), 1]), "squares"),
    ] {
        let p = j!({"domains":{"n":{"range":[1,3]}},"where":rule,"ask":"count"});
        let error = generate::propose(&p).expect_err(reason);
        assert!(format!("{error:#}").contains(reason), "{error:#}");
    }
    let question = Question::new(&p)?;
    question
        .given
        .spent
        .set(std::time::Duration::from_secs(301));
    let error = propose(&p, &question).unwrap_err();
    assert!(format!("{error:#}").contains("five minutes"), "{error:#}");

    // In a grid, a parameter and a name around the question differ.
    let mut grid = j!({"parameters":{"m":[3,5]},"domains":{"n":{"range":[0,"$m"]}},
        "where":["eq",ways(j!(["square","$n"])),ways(j!(["values","$m",1]))],"questions":[{"ask":"count"}]});
    let [three, five] = &family::expand(&grid)?[..] else {
        bail!("expected two questions")
    };
    assert_eq!(three["domains"]["n"]["range"], j!([0, 3]));
    assert_eq!(five["where"][1][1]["where"], j!(["square", "$n"]));
    assert_eq!(five["where"][2][1]["where"], j!(["values", 5, 1]));
    grid["parameters"] = j!({"m":[3],"n":[1]});
    let error = family::expand(&grid).unwrap_err();
    assert!(format!("{error:#}").contains("Rename"), "{error:#}");
    Ok(())
}

/// The order of values and conditions does not matter, and the text says which
/// name `"$n"` is and what the answer to an optimum is.
#[test]
fn orders_and_names_around_other_questions() -> Result<()> {
    let two = j!(["eq", ["answer", {"where":["square","$n"],"ask":"count"}], 2]);
    let pairs =
        j!({"domains":{"n":{"range":[0,2]},"x":{"range":[0,"$n"]}},"where":true,"ask":"count"});
    let least =
        j!({"domains":{"k":[1,2,3]},"where":true,"ask":"min","cost":["sub",10,["var","k"]]});
    let n = || j!(["var", "n"]);
    let wanted = [
        (
            j!({"domains":{"n":[3]},"where":["eq",["answer",pairs],12],"ask":"unique"}),
            ("answer", j!({"n":3})),
            1,
            "Let $x range over 0..\"$n\".",
        ),
        (
            j!({"domains":{"n":{"range":[0,10]}},"where":["eq",["answer",least],n()],"ask":"unique"}),
            ("answer", j!({"n":7})),
            1,
            "the answer is the least or the greatest value itself",
        ),
        (
            j!({"domains":{"n":{"range":[0,40]}},"where":["and",two,["le",n(),3]],"ask":"all"}),
            ("answer", j!([{"n":1}])),
            4,
            "Require ",
        ),
        // Nothing settles the claim for a half. The other value refutes it.
        (
            j!({"domains":{"n":[["div",1,2],3]},"where":true,"ask":"prove","claim":two}),
            ("refutation", j!(["counterexample", {"n":3}])),
            1,
            "Prove ",
        ),
    ];
    let cases = wanted.iter().enumerate();
    let done = release(collect(cases.map(|(i, (p, ..))| Ok(proposal(p, i)?.1)))?)?;
    for (b, (p, (field, value), given, words)) in done.iter().zip(&wanted) {
        assert_eq!(b[*field], *value, "{p}");
        assert_eq!(array(&b["given"])?.len(), *given, "{p}");
        assert!(language::render(p)?.contains(words), "{p}");
    }
    Ok(())
}

#[test]
fn answers_for_endless_names() -> Result<()> {
    let square = j!(["eq", ["answer", {"where":["square","$n"],"ask":"count"}], 2]);
    let above = |k: i64| j!(["gt", ["var", "n"], k]);
    let mut wanted = [
        (
            j!({"domains":{"n":"integer"},"where":["and",square,above(1)],"ask":"min","cost":["var","n"]}),
            j!({"n":4}),
            vec![2, 3, 4],
        ),
        (
            j!({"domains":{"n":"integer"},"where":["and",square,above(20)],"ask":"one"}),
            j!({"n":25}),
            vec![25],
        ),
        // No certificate fits a half. The other condition leaves it out.
        (
            j!({"domains":{"n":[["div",1,2],4,9]},"where":["and",square,above(1)],"ask":"count"}),
            j!(2),
            vec![4, 9],
        ),
        (
            j!({"domains":{"n":{"range":[10,24]}},"where":["le",["var","n"],12],"ask":"prove","claim":["not",square]}),
            j!(true),
            vec![10, 11, 12],
        ),
    ];
    let cases = wanted.iter().enumerate();
    let done = release(collect(cases.map(|(i, (p, ..))| Ok(proposal(p, i)?.1)))?)?;
    for (b, (p, answer, numbers)) in done.iter().zip(&mut wanted) {
        assert_eq!(b["answer"], *answer, "{p}");
        let given = array(&b["given"])?
            .iter()
            .map(|b| int(&b["problem"]["where"][1]));
        let mut given = collect(given)?;
        given.sort();
        assert_eq!(
            given,
            numbers.iter().map(|n| Z::from(*n)).collect::<Vec<_>>(),
            "{p}"
        );
    }
    let p = &mut wanted[2].0;
    p["where"][2] = j!(true);
    let error = generate::candidate(p, &model(p)?).unwrap_err();
    assert!(
        format!("{error:#}").contains("stands for an integer"),
        "{error:#}"
    );
    Ok(())
}
