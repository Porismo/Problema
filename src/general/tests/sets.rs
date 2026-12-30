//! Sets as values. Two calculations that share no code with the search have to
//! agree with it: a direct one, and the form for sets with decision diagrams.
use super::*;
use std::cell::Cell;

/// A value, as `Problema/General.lean` defines it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Plain {
    Number(Fraction),
    Truth(bool),
    Label(String),
    Set(Set<Vec<Plain>>),
}

type Row = Map<String, Plain>;

fn number(n: impl Into<Z>) -> Plain {
    Plain::Number(Fraction(n.into(), Z::one()))
}

/// A calculation that lists everything, straight from the definitions.
struct Direct {
    /// The rows that it still lists. Without any left, it is worth nothing.
    left: Cell<usize>,
}

impl Direct {
    /// The value of an expression.
    fn value(&self, e: &V, row: &Row) -> Option<Plain> {
        use Plain::{Label, Number, Set as S, Truth};
        let Ok((tag, args)) = op(e) else {
            return Some(match e {
                V::Bool(b) => Truth(*b),
                V::String(s) => Label(s.clone()),
                _ => number(int(e).unwrap()),
            });
        };
        let value = |e: &V| self.value(e, row);
        let truth = |e: &V| value(e).map(|v| v == Truth(true));
        let all = |es: &[V], row: &Row| {
            es.iter()
                .map(|e| self.value(e, row))
                .collect::<Option<Vec<_>>>()
        };
        match (tag, args) {
            ("var", [name]) => return row.get(string(name).unwrap()).cloned(),
            ("and" | "or", _) => {
                let (parts, end): (Vec<_>, _) = (args.iter().map(truth).collect(), tag == "or");
                return if parts.contains(&Some(end)) {
                    Some(Truth(end))
                } else {
                    (!parts.contains(&None)).then_some(Truth(!end))
                };
            }
            ("implies", [a, b]) => {
                return match (truth(a), truth(b)) {
                    (Some(false), _) | (_, Some(true)) => Some(Truth(true)),
                    (Some(_), Some(_)) => Some(Truth(false)),
                    _ => None,
                };
            }
            ("if", [c, a, b]) => return if truth(c)? { value(a) } else { value(b) },
            ("when", [c, a]) => return if truth(c)? { value(a) } else { None },
            ("table", [cells, rows]) => {
                let cells = all(array(cells).unwrap(), row)?;
                let mut rows = array(rows).unwrap().iter();
                return Some(Truth(
                    rows.any(|r| all(array(r).unwrap(), row).unwrap() == cells),
                ));
            }
            ("set", es) if !es.first().is_some_and(V::is_object) => {
                let member = |e: &V| match op(e) {
                    Ok(("tuple", parts)) => all(parts, row),
                    _ => value(e).map(|v| vec![v]),
                };
                return es.iter().map(member).collect::<Option<_>>().map(S);
            }
            (_, [domains, rule, es @ ..]) if domains.is_object() => {
                let rows = self.solutions(domains, rule, row);
                let mut found = rows.iter().map(|row| all(es, row));
                let numbers = |vs: Vec<Vec<Plain>>| -> Vec<Fraction> {
                    let vs = vs.into_iter().flatten().map(|v| match v {
                        Number(q) => q,
                        v => panic!("{v:?} is no number"),
                    });
                    vs.collect()
                };
                return match tag {
                    "count" => Some(number(rows.len())),
                    "exists" => Some(Truth(!rows.is_empty())),
                    "prove" => Some(Truth(found.all(|v| v == Some(vec![Truth(true)])))),
                    "unique" if rows.len() == 1 => found.next()?.map(|mut v| v.remove(0)),
                    "unique" => None,
                    "set" => found.collect::<Option<_>>().map(S),
                    // A solution without a value takes no part.
                    "min" => numbers(found.flatten().collect())
                        .into_iter()
                        .min()
                        .map(Number),
                    "max" => numbers(found.flatten().collect())
                        .into_iter()
                        .max()
                        .map(Number),
                    _ => {
                        let start = if tag == "sum" { Z::zero() } else { Z::one() };
                        let numbers = numbers(found.collect::<Option<_>>()?);
                        let total = numbers.iter().fold(Fraction(start, Z::one()), |t, q| {
                            let (n, d) = match tag {
                                "sum" => (&t.0 * &q.1 + &q.0 * &t.1, &t.1 * &q.1),
                                _ => (&t.0 * &q.0, &t.1 * &q.1),
                            };
                            Fraction::new(n, d).unwrap()
                        });
                        Some(Number(total))
                    }
                };
            }
            _ => (),
        }
        let vs = all(args, row)?;
        let size = |s: &Set<Vec<Plain>>| Some(number(s.len()));
        Some(match (tag, vs.as_slice()) {
            ("in", [parts @ .., S(s)]) => Truth(s.iter().any(|m| m == parts)),
            ("size", [S(s)]) => size(s)?,
            ("subset", [S(s), S(t)]) => Truth(s.iter().all(|m| t.contains(m))),
            ("difference", [S(s), S(t)]) => {
                S(s.iter().filter(|m| !t.contains(*m)).cloned().collect())
            }
            ("union" | "intersection", sets) => {
                let sets = sets.iter().map(|v| match v {
                    S(s) => s,
                    v => panic!("{v:?} is no set"),
                });
                let sets: Vec<_> = sets.collect();
                let members: Set<_> = sets.iter().flat_map(|s| s.iter()).collect();
                let kept = members.into_iter().filter(|m| match tag {
                    "union" => true,
                    _ => sets.iter().all(|s| s.contains(*m)),
                });
                S(kept.cloned().collect())
            }
            ("eq", [a, b]) => Truth(a == b),
            ("ne", [a, b]) => Truth(a != b),
            ("distinct", vs) => Truth(vs.iter().collect::<Set<_>>().len() == vs.len()),
            ("not", [Truth(b)]) => Truth(!b),
            ("le", [Number(a), Number(b)]) => Truth(a <= b),
            ("lt", [Number(a), Number(b)]) => Truth(a < b),
            ("ge", [Number(a), Number(b)]) => Truth(a >= b),
            ("gt", [Number(a), Number(b)]) => Truth(a > b),
            ("min", [a, b]) => a.min(b).clone(),
            ("max", [a, b]) => a.max(b).clone(),
            ("neg", [Number(a)]) => Number(Fraction(-&a.0, a.1.clone())),
            ("abs", [Number(a)]) => Number(Fraction(a.0.abs(), a.1.clone())),
            ("floor", [Number(a)]) => number(a.0.div_floor(&a.1)),
            ("add" | "mul", [Number(first), rest @ ..]) => {
                let mut total = first.clone();
                for v in rest {
                    let Number(q) = v else {
                        panic!("{v:?} is no number")
                    };
                    let n = match tag {
                        "add" => &total.0 * &q.1 + &q.0 * &total.1,
                        _ => &total.0 * &q.0,
                    };
                    total = Fraction::new(n, &total.1 * &q.1)?;
                }
                Number(total)
            }
            ("sub", [Number(a), Number(b)]) => {
                Number(Fraction::new(&a.0 * &b.1 - &b.0 * &a.1, &a.1 * &b.1)?)
            }
            ("div", [Number(a), Number(b)]) => Number(Fraction::new(&a.0 * &b.1, &a.1 * &b.0)?),
            ("mod", [Number(a), Number(b)]) => {
                if !a.1.is_one() || !b.1.is_one() || b.0.is_zero() {
                    return None;
                }
                number(a.0.mod_floor(&b.0.abs()))
            }
            ("pow", [Number(a), Number(n)]) => {
                if !n.1.is_one() {
                    return None;
                }
                let k: u32 = n.0.magnitude().try_into().unwrap();
                let (x, y) = (a.0.pow(k), a.1.pow(k));
                Number(if n.0.is_negative() {
                    Fraction::new(y, x)?
                } else {
                    Fraction::new(x, y)?
                })
            }
            _ => panic!("{tag} of {vs:?}"),
        })
    }

    fn spend(&self, n: usize) -> bool {
        self.left.set(self.left.get().saturating_sub(n));
        self.left.get() > 0
    }

    /// The values that a name can have.
    fn values(&self, d: &V, row: &Row) -> Set<Plain> {
        if let V::Array(es) = d {
            return es.iter().filter_map(|e| self.value(e, row)).collect();
        }
        let (kind, x) = obj(d).unwrap().iter().next().unwrap();
        match kind.as_str() {
            "range" => match (self.value(&x[0], row), self.value(&x[1], row)) {
                (Some(Plain::Number(a)), Some(Plain::Number(b))) => {
                    let (mut i, end) = (a.0.div_ceil(&a.1), b.0.div_floor(&b.1));
                    let mut out = Set::new();
                    while i <= end {
                        out.insert(number(i.clone()));
                        i += 1;
                    }
                    out
                }
                _ => Set::new(),
            },
            "in" => match self.value(x, row) {
                Some(Plain::Set(s)) => s.into_iter().map(|mut m| m.remove(0)).collect(),
                _ => Set::new(),
            },
            "subset" => {
                let mut sets = Set::from([Set::new()]);
                let mut tuples = vec![vec![]];
                for axis in array(x).unwrap() {
                    let vs = self.values(axis, row);
                    let longer = tuples.iter().flat_map(|m| {
                        vs.iter()
                            .map(|v| [&m[..], std::slice::from_ref(v)].concat())
                    });
                    tuples = longer.collect();
                }
                if !self.spend(
                    1usize
                        .checked_shl(tuples.len() as u32)
                        .unwrap_or(usize::MAX),
                ) {
                    return Set::new();
                }
                for m in tuples {
                    let with = sets.iter().map(|s| {
                        let mut s: Set<_> = s.clone();
                        s.insert(m.clone());
                        s
                    });
                    let with: Vec<_> = with.collect();
                    sets.extend(with);
                }
                sets.into_iter().map(Plain::Set).collect()
            }
            kind => panic!("no direct calculation for {kind}"),
        }
    }

    /// The rows, with the names around them, for which the rule is true.
    fn solutions(&self, domains: &V, rule: &V, row: &Row) -> Vec<Row> {
        fn mentions(e: &V, name: &str) -> bool {
            match e {
                V::Array(xs) => {
                    matches!(op(e), Ok(("var", [n])) if n == name)
                        || xs.iter().any(|x| mentions(x, name))
                }
                V::Object(xs) => xs.values().any(|x| mentions(x, name)),
                _ => false,
            }
        }
        let mut rows = vec![row.clone()];
        let mut rest: Vec<_> = obj(domains).unwrap().iter().collect();
        while !rest.is_empty() {
            let free = |(_, d): &(_, &V)| rest.iter().all(|(n, _)| !mentions(d, n));
            let (name, d) = rest.remove(rest.iter().position(free).unwrap());
            let longer = rows.iter().flat_map(|row| {
                self.values(d, row).into_iter().map(|v| {
                    let mut row = row.clone();
                    row.insert(name.clone(), v);
                    row
                })
            });
            rows = longer.collect();
            if !self.spend(rows.len()) {
                return vec![];
            }
        }
        rows.retain(|row| self.value(rule, row) == Some(Plain::Truth(true)));
        rows
    }

    /// Whether the certificate says what the direct calculation finds.
    fn agrees(&self, p: &V, b: &V) -> bool {
        let rows = self.solutions(&p["domains"], &p["where"], &Row::new());
        let row = |x: &V| -> Row {
            let value = |(n, v): (&String, &V)| (n.clone(), self.value(v, &Row::new()).unwrap());
            obj(x).unwrap().iter().map(value).collect()
        };
        let cost = |x: &Row| -> Option<Vec<Plain>> {
            match op(&p["cost"]) {
                Ok(("tuple", parts)) => parts.iter().map(|e| self.value(e, x)).collect(),
                _ => Some(vec![self.value(&p["cost"], x)?]),
            }
        };
        let (answer, refutation) = (&b["answer"], b.get("refutation"));
        let ask = p["ask"].as_str().unwrap();
        let empty = |rows: &[Row]| rows.is_empty() == (refutation == Some(&j!(["empty"])));
        match ask {
            "count" => *answer == rows.len(),
            "all" => {
                let listed = array(answer).unwrap();
                let found: Set<_> = listed.iter().map(row).collect();
                found.len() == listed.len() && found == rows.into_iter().collect()
            }
            "one" => empty(&rows) && (rows.is_empty() || rows.contains(&row(answer))),
            "unique" => match refutation.map(|r| op(r).unwrap()) {
                None => rows == [row(answer)],
                Some(("two", [x, y])) => x != y && rows.contains(&row(x)) && rows.contains(&row(y)),
                _ => empty(&rows) && rows.is_empty(),
            },
            "classify" => *answer == ["empty", "singleton", "boundedMany"][rows.len().min(2)],
            "prove" => {
                let good = |x: &Row| self.value(&p["claim"], x) == Some(Plain::Truth(true));
                match refutation.map(|r| op(r).unwrap()) {
                    None => *answer == true && rows.iter().all(good),
                    Some(("counterexample", [x])) => {
                        let x = row(x);
                        rows.contains(&x) && !good(&x)
                    }
                    _ => false,
                }
            }
            _ => {
                let rows: Vec<_> = rows.into_iter().filter(|x| cost(x).is_some()).collect();
                let costs = rows.iter().map(cost);
                let best = if ask == "min" {
                    costs.min()
                } else {
                    costs.max()
                };
                empty(&rows)
                    && best.is_none_or(|best| {
                        let x = row(answer);
                        rows.contains(&x) && cost(&x) == best
                    })
            }
        }
    }
}

/// Random questions have the answers that the definitions give.
#[test]
fn random_sets_by_definition() -> Result<()> {
    let mut random = Random::new(11);
    random.plain = true;
    let (mut done, mut words) = (0, Set::new());
    while done < 3000 {
        let p = random.question();
        let Ok(q) = Question::new(&p) else { continue };
        let Ok(b) = propose(&p, &q) else { continue };
        let direct = Direct {
            left: Cell::new(20_000),
        };
        let fine = direct.agrees(&p, &b);
        if !direct.spend(0) {
            continue;
        }
        assert!(fine, "{p} is not {b}");
        let text = p.to_string();
        words.extend(
            SETS.into_iter()
                .filter(|w| text.contains(&format!("[\"{w}\""))),
        );
        done += 1;
    }
    assert_eq!(words, SETS.into_iter().collect());
    Ok(())
}

/// Questions of the form with decision diagrams.
struct Older {
    random: Random,
    universes: V,
    /// Each set with one universe, and each relation with two.
    variables: Vec<(String, Vec<&'static str>)>,
}

impl Older {
    fn new(seed: u64) -> Self {
        Self {
            random: Random::new(seed),
            universes: V::Null,
            variables: vec![],
        }
    }

    fn universe(&mut self) -> &'static str {
        self.random.word(&["U", "V"])
    }

    fn some(&mut self, universe: &str) -> Option<V> {
        let xs = array(&self.universes[universe]).unwrap();
        (!xs.is_empty()).then(|| self.random.pick(xs))
    }

    /// A set of values from the universes `shape`.
    fn set(&mut self, shape: &[&'static str], depth: usize) -> V {
        let known = self.variables.iter().filter(|(_, s)| s == shape);
        let known: Vec<_> = known.map(|(n, _)| j!(["var", n])).collect();
        if !known.is_empty() && (depth == 0 || self.random.below(3) == 0) {
            return self.random.pick(&known);
        }
        let d = depth.saturating_sub(1);
        match (self.random.below(if depth == 0 { 4 } else { 11 }), shape) {
            (0, _) => list(["empty", "full"][self.random.below(2)], shape),
            (1..=3, _) => {
                let mut out = vec![j!(["set", "relation"][shape.len() - 1])];
                out.extend(shape.iter().map(|u| j!(u)));
                for _ in 0..self.random.below(4) {
                    let parts = shape
                        .iter()
                        .map(|u| self.some(u))
                        .collect::<Option<Vec<_>>>();
                    let Some(mut parts) = parts else { break };
                    let member = match parts.len() {
                        1 => parts.remove(0),
                        _ => j!(["pair", parts[0], parts[1]]),
                    };
                    if !out[shape.len() + 1..].contains(&member) {
                        out.push(member);
                    }
                }
                V::Array(out)
            }
            (4 | 5, _) => {
                let tag = self.random.word(&["union", "intersection", "difference"]);
                j!([tag, self.set(shape, d), self.set(shape, d)])
            }
            (6, _) => j!(["complement", self.set(shape, d)]),
            (7 | 8, &[u]) => {
                let w = self.universe();
                j!(["project", self.set(&[u, w], d)])
            }
            (_, &[u]) => {
                let w = self.universe();
                match self.some(w) {
                    Some(x) => j!(["row", self.set(&[w, u], d), x]),
                    None => self.set(shape, d),
                }
            }
            (7, &[u, v]) => j!(["product", self.set(&[u], d), self.set(&[v], d)]),
            (8, &[u, v]) => j!(["inverse", self.set(&[v, u], d)]),
            (_, &[u, v]) => {
                let w = self.universe();
                j!(["compose", self.set(&[u, w], d), self.set(&[w, v], d)])
            }
            _ => unreachable!("one or two universes"),
        }
    }

    fn rule(&mut self, depth: usize) -> V {
        let d = depth.saturating_sub(1);
        let shape = match self.random.below(2) {
            0 => vec![self.universe()],
            _ => vec![self.universe(), self.universe()],
        };
        match self.random.below(if depth == 0 { 7 } else { 13 }) {
            0 | 1 => {
                let parts = shape
                    .iter()
                    .map(|u| self.some(u))
                    .collect::<Option<Vec<_>>>();
                let Some(parts) = parts else { return j!(true) };
                let mut out = vec![j!("member"), self.set(&shape, 1)];
                out.extend(parts);
                V::Array(out)
            }
            2..=4 => {
                let tag = self.random.word(&["eq", "ne", "subset", "disjoint"]);
                j!([tag, self.set(&shape, 1), self.set(&shape, 1)])
            }
            5 | 6 => {
                let tag = self.random.word(&["exactly", "atleast", "atmost"]);
                j!([tag, self.set(&shape, 1), self.random.below(5) as i64 - 1])
            }
            7 => j!(["not", self.rule(d)]),
            8 => j!(["if", self.rule(d), self.rule(d), self.rule(d)]),
            _ => {
                let tag = self.random.word(&["and", "or", "implies", "iff", "xor"]);
                j!([tag, self.rule(d), self.rule(d)])
            }
        }
    }

    fn question(&mut self) -> V {
        let numbers = (0..self.random.below(4)).map(|i| j!([5, -1, 2][i]));
        let numbers: Vec<_> = numbers.collect();
        let labels = [j!(["b", "a"]), j!(["c"]), j!([true, false])];
        self.universes = j!({"U": numbers, "V": self.random.pick(&labels)});
        self.variables.clear();
        let mut cells = 0;
        for name in ["B", "x1", "A"].into_iter().take(1 + self.random.below(3)) {
            let mut shape = vec![self.universe()];
            if self.random.below(2) == 0 {
                shape.push(self.universe());
            }
            let sizes = shape
                .iter()
                .map(|u| self.universes[u].as_array().unwrap().len());
            let size = sizes.product::<usize>();
            if cells + size <= 9 {
                cells += size;
                self.variables.push((name.to_owned(), shape));
            }
        }
        let declared = self.variables.iter().map(|(name, shape)| {
            let shape = shape.iter().copied();
            V::Array(
                std::iter::once(name.as_str())
                    .chain(shape)
                    .map(|x| j!(x))
                    .collect(),
            )
        });
        let declared: Vec<_> = declared.collect();
        let ask = self.random.word(&[
            "one", "unique", "all", "count", "classify", "min", "max", "prove",
        ]);
        let mut p = j!({"sets":{"universes":self.universes,"variables":declared},"ask":ask});
        p["where"] = self.rule(2);
        match ask {
            "prove" => p["claim"] = self.rule(1),
            "min" | "max" if self.random.below(3) == 0 => {
                p["cost"] = j!(["size", ["var", declared[0][0]]]);
            }
            "min" | "max" => {
                let mut out = vec![j!("weights")];
                for (_, shape) in self.variables.clone() {
                    let sizes = shape
                        .iter()
                        .map(|u| self.universes[u].as_array().unwrap().len());
                    let mut weight = || self.random.below(7) as i64 - 3;
                    let size = sizes.product::<usize>();
                    if size % 2 == 0 {
                        out.push(j!(weight()));
                    } else {
                        let cells = (0..size).map(|_| j!(weight()));
                        out.push(V::Array(
                            std::iter::once(j!("cells")).chain(cells).collect(),
                        ));
                    }
                }
                p["cost"] = V::Array(out);
            }
            _ => (),
        }
        p
    }
}

fn list(tag: &str, xs: &[&str]) -> V {
    std::iter::once(&tag).chain(xs).map(|x| j!(x)).collect()
}

/// A row of a general question as the older form writes it.
fn listed(row: &V) -> V {
    let mut out = row.clone();
    for set in out.as_object_mut().unwrap().values_mut() {
        let members = op(set).unwrap().1.iter().map(|m| match op(m) {
            Ok(("tuple", parts)) => j!(parts),
            _ => m.clone(),
        });
        *set = members.collect();
    }
    out
}

/// Whether a decision diagram accepts the sets with these members.
fn accepts(diagram: &V, on: &dyn Fn(&V) -> bool) -> bool {
    let mut id = diagram["root"].as_u64().unwrap() as usize;
    while id > 1 {
        let node = &diagram["nodes"][id - 2];
        id = node[1 + usize::from(on(&node[0]))].as_u64().unwrap() as usize;
    }
    id == 1
}

/// The general language gives the answers of the form with decision diagrams.
#[test]
fn the_older_form_for_sets_agrees() -> Result<()> {
    let mut older = Older::new(5);
    let (mut cases, mut seen, mut done) = (vec![], Set::new(), 0);
    while done < 2000 {
        let old = older.question();
        let Ok(b) = generate::propose(&old) else {
            continue;
        };
        // Some lists are written as the values of a function, not as a diagram.
        if has(&b["answer"], "image") {
            continue;
        }
        let new = advice::named(&old).with_context(|| old.to_string())?;
        let q = Question::new(&new).with_context(|| format!("{old} as {new}"))?;
        let c = match propose(&new, &q) {
            Err(e) if format!("{e:#}").contains("too long") => continue,
            c => c.with_context(|| new.to_string())?,
        };
        let layout = logic::sets::Layout::new(&old)?;
        let view = |row: &V| layout.observe(&old, &listed(row));
        let ask = string(&old["ask"])?;
        let same = match (ask, b.get("refutation"), c.get("refutation")) {
            (_, Some(_), Some(y)) if b["coverage"]["status"] == c["coverage"]["status"] => {
                let views = collect(array(y)?[1..].iter().map(view))?;
                let wrong = |v: &V| ask != "prove" || v["claim"] == false;
                views.iter().all(|v| v["rule"] == true && wrong(v))
            }
            (_, None, None) => match ask {
                "all" => {
                    let rows: Vec<_> = array(&c["answer"])?.iter().map(listed).collect();
                    let labels = &layout.labels;
                    let every = (0..1usize << labels.len()).map(|bits| {
                        let on = |label: &V| {
                            let i = labels.iter().position(|l| l == label).unwrap();
                            bits >> i & 1 == 1
                        };
                        accepts(&b["answer"], &on)
                    });
                    every.filter(|x| *x).count() == rows.len()
                        && rows.iter().all(|row| {
                            accepts(&b["answer"], &|label| {
                                let label = array(label).unwrap();
                                let member = match &label[1..] {
                                    [x] => x.clone(),
                                    parts => j!(parts),
                                };
                                array(&row[string(&label[0]).unwrap()])
                                    .unwrap()
                                    .contains(&member)
                            })
                        })
                }
                "one" => view(&c["answer"])?["rule"] == true,
                "unique" => layout.encode(&b["answer"])? == layout.encode(&listed(&c["answer"]))?,
                "min" | "max" => {
                    let (x, y) = (layout.observe(&old, &b["answer"])?, view(&c["answer"])?);
                    y["rule"] == true && x["cost"] == y["cost"]
                }
                _ => b["answer"] == c["answer"],
            },
            _ => false,
        };
        assert!(same, "{old} is {b}\n{new} is {c}");
        done += 1;
        // Some of them pass the kernels, too.
        if q.work.get() < 2000 && seen.insert((ask.to_owned(), has(&c, "refutation"))) {
            cases.push(proposal(&new, cases.len())?.1);
        }
    }
    assert_eq!(seen.len(), 8 + 5);
    release(cases)?;
    Ok(())
}

/// The questions of the guide and a few more pass both kernels.
#[test]
fn sets_and_their_answers() -> Result<()> {
    let s = || j!(["var", "s"]);
    let wanted = [
        // The subsets of 1..10 with sum 15 and no two consecutive numbers.
        (
            r#"{"domains":{"s":{"subset":[{"range":[1,10]}]}},"where":["and",["eq",["sum",{"k":{"in":["var","s"]}},true,["var","k"]],15],["prove",{"k":{"in":["var","s"]}},true,["not",["in",["add",["var","k"],1],["var","s"]]]]],"ask":"count"}"#,
            j!(8),
        ),
        // The numbers whose divisors contain just these squares.
        (
            r#"{"domains":{"n":[12,18,36,48,50,64,72,100]},"where":["eq",["set",{"d":{"range":[1,["var","n"]]}},["and",["eq",["mod",["var","n"],["var","d"]],0],["exists",{"r":{"range":[1,["var","d"]]}},["eq",["mul",["var","r"],["var","r"]],["var","d"]]]],["var","d"]],["set",1,4,9,36]],"ask":"all"}"#,
            j!([{"n":36},{"n":72}]),
        ),
        (
            r#"{"domains":{"s":{"subset":[["a","b","c","d"]]},"t":{"subset":[["a","b","c","d"]]}},"where":true,"ask":"prove","claim":["eq",["add",["size",["union",["var","s"],["var","t"]]],["size",["intersection",["var","s"],["var","t"]]]],["add",["size",["var","s"]],["size",["var","t"]]]]}"#,
            j!(true),
        ),
        // Fibonacci numbers count the subsets of 1..n without neighbors.
        (
            r#"{"domains":{"n":{"range":[0,6]},"f":[["count",{"s":{"subset":[{"range":[1,["var","n"]]}]}},["prove",{"k":{"in":["var","s"]}},true,["not",["in",["add",["var","k"],1],["var","s"]]]]]]},"where":true,"ask":"all"}"#,
            [1, 2, 3, 5, 8, 13, 21]
                .into_iter()
                .enumerate()
                .map(|(n, f)| j!({"f":f,"n":n}))
                .collect(),
        ),
        // A set of pairs, a set with parts of three kinds and an empty set.
        (
            r#"{"domains":{"s":[["set",{"x":[2,1],"y":["b","a"]},["ne",["add",["var","x"],["if",["eq",["var","y"],"a"],1,2]],4],["var","y"],["var","x"]]]},"where":true,"ask":"one"}"#,
            j!({"s":["set",["tuple","a",1],["tuple","a",2],["tuple","b",1]]}),
        ),
        (
            r#"{"domains":{"s":[["set",["tuple",["div",1,2],true,"x y"],["tuple",0,false,"x y"],["tuple",["div",1,2],false,"z"]]]},"where":true,"ask":"unique"}"#,
            j!({"s":["set",["tuple",0,false,"x y"],["tuple",["div",1,2],false,"z"],["tuple",["div",1,2],true,"x y"]]}),
        ),
        (
            r#"{"domains":{"s":{"subset":[[3,-1,["div",1,2]]]}},"where":["le",["size",["var","s"]],1],"ask":"all"}"#,
            j!([{"s":["set"]},{"s":["set",-1]},{"s":["set",["div",1,2]]},{"s":["set",3]}]),
        ),
        // The values of a name are the members of a set.
        (
            r#"{"domains":{"s":{"subset":[{"in":["set","b","a"]},[true,false]]},"x":{"in":["set",{"y":["a","b"]},["in",["var","y"],true,["var","s"]],["var","y"]]}},"where":["eq",["size",["var","s"]],3],"ask":"count"}"#,
            j!(6),
        ),
        // A known set gives limits to a name without an end.
        (
            r#"{"domains":{"x":"integer","y":"integer"},"where":["and",["in",["add",["var","x"],1],["var","y"],["set",["tuple",3,7],["tuple",["div",9,2],5],["tuple",-2,0]]],["ne",["var","y"],0]],"ask":"all"}"#,
            j!([{"x":2,"y":7}]),
        ),
        (
            r#"{"domains":{"s":{"subset":[[2,3,5]]}},"where":["eq",["count",{"x":"integer"},["in",["mul",2,["var","x"]],["var","s"]]],0],"ask":"all"}"#,
            j!([{"s":["set"]},{"s":["set",3]},{"s":["set",5]},{"s":["set",3,5]}]),
        ),
        (
            r#"{"domains":{"s":{"subset":[[1,2,3,4]]}},"where":["distinct",["var","s"],["set"],["difference",["set",1,2,3,4],["var","s"]]],"ask":"min","cost":["tuple",["neg",["size",["var","s"]]],["sum",{"k":{"in":["var","s"]}},true,["var","k"]]]}"#,
            j!({"s":["set",1,2,3]}),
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
    // An answer is an expression again.
    let answer = &done[4]["answer"]["s"];
    let p = j!({"domains":{"s":[["set",["tuple","b",1],["tuple","a",2],["tuple","a",1]]]},
        "where":["eq",s(),answer],"ask":"count"});
    assert_eq!(generate::propose(&p)?["answer"], 1);
    Ok(())
}

/// Lean refuses sets that are no answer, and sets that are not in their one form.
#[test]
fn false_sets() -> Result<()> {
    let s = || j!(["var", "s"]);
    let two = |ask: &str| j!({"domains":{"s":{"subset":[[3,1,2]]}},"where":["and",["eq",["size",s()],2],["in",1,s()]],"ask":ask});
    let mut best = two("max");
    best["cost"] = j!(["sum", {"k":{"in":s()}}, true, ["var", "k"]]);
    let mut prove = two("prove");
    prove["claim"] = j!(["in", 2, s()]);
    let pair = j!({"domains":{"s":[["set",["tuple",1,"a"]]]},"where":true,"ask":"one"});
    // Another set, which the reader takes.
    for (p, key, v) in [
        (two("one"), "answer", j!({"s":["set",1]})),
        (two("one"), "answer", j!({"s":["set",1,2,3]})),
        (two("one"), "answer", j!({"s":["set",2,3]})),
        (two("one"), "answer", j!({"s":["set",1,4]})),
        (two("all"), "answer", j!([{"s":["set",1,2]}])),
        (
            two("all"),
            "answer",
            j!([{"s":["set",1,2]},{"s":["set",1,2,3]}]),
        ),
        (best, "answer", j!({"s":["set",1,2]})),
        (
            prove,
            "refutation",
            j!(["counterexample", {"s":["set",1,2]}]),
        ),
        (pair.clone(), "answer", j!({"s":["set",["tuple","a",1]]})),
        (pair.clone(), "answer", j!({"s":["set",1,"a"]})),
    ] {
        let mut b = proposal(&p, 0)?.0;
        b[key] = v.clone();
        if p["ask"] == "max" {
            b["coherence"] = j!(["optimum", v]);
        }
        let case = verify::prepare(&p, b, Judgment::All, 0)?;
        reject_lean(&case.code, &case.targets);
    }
    // Other ways to write the right set. The reader refuses them, and so does Lean,
    // both in the text and in the value.
    let ways = [
        (
            two("one"),
            (r#"["set",1,2]"#, "[[.int (1)], [.int (2)]]"),
            vec![
                (r#"["set",2,1]"#, "[[.int (2)], [.int (1)]]"),
                (r#"["set",1,1,2]"#, "[[.int (1)], [.int (1)], [.int (2)]]"),
                (r#"["set",["tuple",1],2]"#, "[[.int (1)], [.int (2)], []]"),
            ],
        ),
        (
            pair,
            (r#"["set",["tuple",1,"a"]]"#, r#"[[.int (1), .word w!"a"]]"#),
            vec![
                (r#"["set",["tuple",1]]"#, "[[.int (1)]]"),
                (r#"["set",["set",1,"a"]]"#, r#"[[.word w!"a", .int (1)]]"#),
            ],
        ),
    ];
    for (p, (text, value), others) in ways {
        let (b, case, _) = proposal(&p, 0)?;
        let quoted = |s: &str| s.replace('"', "\\\"");
        for (other, wrong) in others {
            let mut b = b.clone();
            b["answer"] = j!({"s":serde_json::from_str::<V>(other)?});
            assert!(verify::prepare(&p, b, Judgment::All, 0).is_err(), "{other}");
            for code in [
                case.code.replace(&quoted(text), &quoted(other)),
                case.code.replace(value, wrong),
            ] {
                assert_ne!(code, case.code);
                reject_lean(&code, &case.targets);
            }
        }
    }
    Ok(())
}

/// The words for sets are new. No family has one of them.
#[test]
fn no_family_has_the_name_of_an_operator_on_sets() {
    assert_eq!(SETS.into_iter().find(|w| fractions::known(w)), None);
}

#[test]
fn refused_sets() {
    let s = || j!(["var", "s"]);
    let ask = |rule: V| j!({"domains":{"s":{"subset":[[1,2,3]]}},"where":rule,"ask":"count"});
    let named = |d: V| j!({"domains":{"x":d},"where":true,"ask":"count"});
    let best =
        |cost: V| j!({"domains":{"s":{"subset":[[1]]}},"where":true,"ask":"max","cost":cost});
    let size = |e: V| ask(j!(["eq", ["size", e], 1]));
    let mix = "sets do not mix";
    let columns = "equally many parts";
    let stray = "a tuple is only a member of a set that is written out";
    let nested = "the members of a set are no sets";
    for (p, reason) in [
        (ask(j!(["in", "red", s()])), mix),
        (ask(j!(["eq", s(), ["set", "red"]])), mix),
        (size(j!(["set", 1, "red"])), mix),
        (ask(j!(["table", [s()], [[1]]])), mix),
        (ask(j!(["in", 1, 2, s()])), columns),
        (ask(j!(["eq", s(), ["set", ["tuple", 1, 2]]])), columns),
        (size(j!(["set", ["tuple", 1, 2], 3])), columns),
        (size(j!(["set", ["tuple", 1]])), "two or more parts"),
        (size(j!(1)), "expected a set"),
        (ask(j!(["le", s(), 3])), "expected a number"),
        (ask(s()), "expected a condition"),
        (best(s()), "expected a number"),
        (best(j!(["tuple", 1, s()])), "expected a number"),
        (
            ask(j!(["eq", ["divisors", ["gcd", s(), 6]], 1])),
            "divisors takes numbers, and $s is no number",
        ),
        (ask(j!(["eq", ["tuple", 1, 2], ["tuple", 1, 2]])), stray),
        (size(j!(["set", {"t":[1]}, true, ["tuple", 1, 2]])), stray),
        (size(j!(["set", s()])), nested),
        (
            size(j!(["set", {"t":{"subset":[[1]]}}, true, ["var", "t"]])),
            nested,
        ),
        (
            size(j!(["set", {"t":[1]}, true])),
            "there is no question set",
        ),
        (size(j!(["union", s()])), "there is no operator union"),
        (named(j!({"subset":[{"subset":[[1]]}]})), nested),
        (named(j!({"subset":["integer"]})), r#""integer" has no end"#),
        (
            named(j!({"subset":[]})),
            "expected the values of the members",
        ),
        (named(j!({"in":["add",1,2]})), "expected a set"),
        (
            named(j!({"in":["set",["tuple",1,2]]})),
            "the members of this set are tuples",
        ),
        (
            named(j!({"subset":[{"range":[1,16]}]})),
            "this base has more than 15 members, so it has too many subsets",
        ),
        (named(j!([["set", 1], ["set", 1]])), "duplicate"),
    ] {
        let error = generate::propose(&p).expect_err(reason);
        assert!(format!("{error:#}").contains(reason), "{p}: {error:#}");
    }
}

/// Two questions about sets differ at a set, or in what they say about it.
#[test]
fn comparisons_of_sets() -> Result<()> {
    let ask = |base: V, rule: V, cost: V| j!({"domains":{"s":{"subset":[base]}},"where":rule,"ask":"min","cost":cost});
    let s = || j!(["var", "s"]);
    let small = || j!(["le", ["size", s()], 1]);
    let left = ask(j!([1, 2]), small(), j!(["size", s()]));
    for (right, field) in [
        (ask(j!([1, 3]), small(), j!(["size", s()])), "scope"),
        (
            ask(
                j!([1, 2]),
                j!(["subset", s(), ["set", 1]]),
                j!(["size", s()]),
            ),
            "rule",
        ),
        (
            ask(
                j!([1, 2]),
                small(),
                j!(["if", ["in", 2, s()], 0, ["size", s()]]),
            ),
            "cost",
        ),
    ] {
        assert_eq!(compare(&left, &right, None)?["field"], field);
    }
    // The order of the base makes no difference.
    let other = ask(j!([2, 1]), small(), j!(["size", s()]));
    assert!(compare(&left, &other, None).is_err());
    Ok(())
}

/// `cover` finds the conditions in the domains of sets and of their members.
#[test]
fn conditions_in_domains() -> Result<()> {
    let x = |tag: &str, n: i64| j!([tag, ["var", "x"], n]);
    let p = j!({
        "domains":{
            "k":{"in":["if",x("lt", 4),["set",1,2],["set",3]]},
            "s":{"subset":[{"range":[1,["if",x("gt", 2),2,1]]},[["if",x("gt", 5),0,1]]]},
            "x":{"range":[1,3]},
        },
        "where":true,
        "ask":"count",
    });
    let found = diagnostics::audit(&p, None, false, None)?;
    let wanted = [
        ("feasible", true),
        ("/domains/k/in/1=true", true),
        ("/domains/k/in/1=false", false),
        ("/domains/s/subset/0/range/1/1=true", true),
        ("/domains/s/subset/0/range/1/1=false", true),
        ("/domains/s/subset/1/0/1=true", false),
        ("/domains/s/subset/1/0/1=false", true),
    ];
    assert_eq!(found.as_object().unwrap().len(), wanted.len());
    for (k, some) in wanted {
        let status = if some { "inhabited" } else { "empty" };
        assert_eq!(found[k]["coverage"]["status"], status, "{k}");
    }
    Ok(())
}
