//! The short forms are narrower than the general language. If one of them
//! refuses a question, look for a question of this language that asks the same.
use super::*;
use std::cell::Cell;
use std::slice::from_ref;

/// Whether an expression mentions a name.
fn open(e: &V) -> bool {
    let mut names = Set::new();
    mentions(e, &mut names);
    !names.is_empty()
}

/// Whether a condition in `e` mentions no name. In a question about one unknown
/// without a name, it could be about this unknown. The arguments of a family and
/// the question in an `answer` have a language of their own.
fn bare(e: &V) -> bool {
    let conditions = [
        "le",
        "lt",
        "ge",
        "gt",
        "eq",
        "ne",
        "free",
        "except",
        "move",
        "reflect",
        "square",
        "quadratic",
        "power",
    ];
    let parts = |x: &V| match x {
        V::Object(names) => names.values().flat_map(calculated).any(bare),
        _ => bare(x),
    };
    match op(e) {
        Ok(("answer", _)) | Err(_) => false,
        Ok(("table", [cols, _])) => calculated(cols).into_iter().any(bare),
        Ok((tag, args)) => conditions.contains(&tag) && !open(e) || args.iter().any(parts),
    }
}

/// The expressions in the values of a name. A list is no expression itself.
fn calculated(d: &V) -> Vec<&V> {
    match d {
        V::Array(xs) => xs.iter().collect(),
        V::Object(d) => match (d.get("range"), d.get("subset"), d.get("in")) {
            (Some(ends), ..) => calculated(ends),
            (_, Some(V::Array(axes)), _) => axes.iter().flat_map(calculated).collect(),
            (.., Some(s)) => vec![s],
            _ => vec![],
        },
        _ => vec![],
    }
}

/// What a short condition on one integer says about `x`. An expression with
/// names stays as it is, so nothing can move it.
fn long(e: &V, x: &V) -> Option<V> {
    if !e.is_array() {
        return Some(e.clone());
    }
    let all = |xs: &[V]| -> Option<Vec<V>> { xs.iter().map(|e| long(e, x)).collect() };
    Some(match op(e).ok()? {
        ("free", []) => j!(true),
        ("le", [a, b]) if a.is_number() && b.is_number() => j!(["le", ["mul", a, x], b]),
        ("except", [a, b]) => j!(["and", long(a, x)?, ["not", long(b, x)?]]),
        ("move", [_, e]) | ("reflect", [e]) if open(e) => return None,
        ("move", [k, e]) => long(e, &j!(["sub", x, k]))?,
        ("reflect", [e]) => long(e, &j!(["neg", x]))?,
        ("square", [n]) => j!(["eq", ["mul", x, x], n]),
        ("quadratic", [a, b, c]) => {
            j!(["eq", ["add", ["mul", a, x, x], ["mul", b, x], c], 0])
        }
        ("power", [m, n]) => j!(["eq", ["pow", x, m], n]),
        (tag @ ("and" | "or" | "not"), xs) => {
            let mut xs = all(xs)?;
            xs.insert(0, j!(tag));
            V::Array(xs)
        }
        _ if bare(e) => return None,
        _ => e.clone(),
    })
}

/// Whether no value is there twice.
fn distinct(xs: &[V]) -> bool {
    xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x))
}

/// The same question with a name for each unknown. There is none if the question
/// has a slip, because it is not clear what it asks.
pub(super) fn named(p: &V) -> Option<V> {
    let declared = ["integers", "booleans", "sets", "domains"];
    if declared.iter().filter(|k| has(p, k)).count() > 1 {
        return None;
    }
    let x = || j!(["var", "x"]);
    let mut out = j!({"domains":null,"where":p["where"]});
    let names = |names: &V, values: V| -> Option<V> {
        let name = |n: &V| Some((n.as_str()?.to_owned(), values.clone()));
        let names = names.as_array().filter(|xs| distinct(xs))?;
        Some(V::Object(names.iter().map(name).collect::<Option<_>>()?))
    };
    out["domains"] = if let Some(xs) = p.get("integers") {
        names(xs, j!("integer"))?
    } else if let Some(xs) = p.get("booleans") {
        names(xs, j!([false, true]))?
    } else if has(p, "sets") {
        return Sets::new(&p["sets"])?.question(p);
    } else if has(p, "domains") {
        return None;
    } else {
        // The unknown of a family has no name, and other conditions on it are new.
        let family = |e: &&V| op(e).is_ok_and(|(tag, _)| fractions::known(tag));
        let rule = &p["where"];
        let parts = match op(rule) {
            Ok(("and", parts)) => parts,
            _ => std::slice::from_ref(rule),
        };
        let first = parts.iter().position(|e| family(&e));
        let others = parts.iter().enumerate().filter(|(i, _)| Some(*i) != first);
        let rest = others.map(|(_, e)| match family(&e) {
            true => Some(j!(["exists", {"y":{"from":e}}, ["eq", x(), ["var", "y"]]])),
            false => long(e, &x()),
        });
        let mut rest = rest.collect::<Option<Vec<_>>>()?;
        out["where"] = match rest.len() {
            0 => j!(true),
            1 => rest.remove(0),
            _ => {
                rest.insert(0, j!("and"));
                V::Array(rest)
            }
        };
        match first {
            Some(i) => j!({"x":{"from":parts[i]}}),
            None => j!({"x":"integer"}),
        }
    };
    let one = !declared.iter().any(|k| has(p, k));
    for (k, v) in p.as_object()? {
        match k.as_str() {
            "where" | "integers" | "booleans" => (),
            "claim" if one => out[k] = long(v, &x())?,
            _ if one && bare(v) => return None,
            _ => out[k] = v.clone(),
        }
    }
    // This request is about the only unknown.
    let only = match p["integers"].as_array().map(Vec::as_slice) {
        Some([name]) => Some(j!(["var", name])),
        _ => one.then(x),
    };
    if let (Some(x), Some("prove-le"), Some(bound)) = (only, p["ask"].as_str(), p.get("bound")) {
        out["ask"] = j!("prove");
        out["claim"] = j!(["le", x, bound]);
        out.as_object_mut()?.remove("bound");
    }
    Some(out)
}

/// The declarations of a question about finite sets and relations.
struct Sets<'a> {
    universes: &'a V,
    /// Each set or relation with the values of its axes.
    variables: Vec<(String, Vec<V>)>,
    /// The number of names that inner questions use.
    names: Cell<usize>,
}

impl<'a> Sets<'a> {
    fn new(spec: &'a V) -> Option<Self> {
        fields(spec, &["universes", "variables"]).ok()?;
        let mut universes = spec["universes"].as_object()?.values();
        if !universes.all(|u| u.as_array().is_some_and(|xs| distinct(xs))) {
            return None;
        }
        let mut out = Self {
            universes: &spec["universes"],
            variables: vec![],
            names: Cell::new(0),
        };
        for x in spec["variables"].as_array()? {
            let (name, axes) = x.as_array()?.split_first()?;
            let axes = axes.iter().map(|u| out.values(u)).collect::<Option<_>>()?;
            if out.variables.iter().any(|(n, _)| name == n) {
                return None;
            }
            out.variables.push((name.as_str()?.to_owned(), axes));
        }
        Some(out)
    }

    fn question(&self, p: &V) -> Option<V> {
        let sizes = self.variables.iter().map(|(_, axes)| {
            let sizes = axes.iter().map(|xs| xs.as_array().map_or(0, Vec::len));
            sizes.product::<usize>()
        });
        // This language lists all sets.
        if sizes.sum::<usize>() > search::BASE {
            return None;
        }
        let domain = |(name, axes): &(String, Vec<V>)| (name.clone(), j!({"subset": axes}));
        let domains = V::Object(self.variables.iter().map(domain).collect());
        let mut out = j!({"domains": domains, "where": self.expr(&p["where"])?});
        for (k, v) in p.as_object()? {
            match k.as_str() {
                "sets" | "where" => (),
                "claim" => out[k] = self.expr(v)?,
                "cost" => out[k] = self.cost(v)?,
                _ => out[k] = v.clone(),
            }
        }
        Some(out)
    }

    /// The members of a universe.
    fn values(&self, name: &V) -> Option<V> {
        self.universes.get(name.as_str()?).cloned()
    }

    /// Whether a set begins with its universe, as in the short form. The name could
    /// be a wrong one if no universe has all the texts as values.
    fn universe(&self, set: &[V]) -> bool {
        let texts = set.iter().filter(|x| x.is_string());
        let mut universes = self.universes.as_object().into_iter().flatten();
        let first = set.first().filter(|u| u.is_string());
        first.is_some_and(|u| {
            let labels = |xs| texts.clone().all(|x| holds(xs, x));
            self.values(u).is_some() || !universes.any(|(_, xs)| labels(xs))
        })
    }

    /// Whether an expression is a set or a relation of the short form.
    fn set(&self, e: &V) -> bool {
        op(e).is_ok_and(|(tag, args)| match tag {
            "var" => self.variables.iter().any(|(name, _)| args == [j!(name)]),
            // In the general language a set has no universe, and a product can be
            // that of a value at all solutions of a question.
            "set" => self.universe(args),
            "product" => args.first().is_some_and(|a| !a.is_object()),
            "union" | "intersection" | "difference" | "if" => args.iter().any(|x| self.set(x)),
            "relation" | "empty" | "full" | "complement" | "inverse" | "project" | "row"
            | "compose" => true,
            _ => false,
        })
    }

    /// The two axes of a relation.
    fn relation(&self, e: &V) -> Option<[V; 2]> {
        self.axes(e)?.try_into().ok()
    }

    /// The values from which the parts of the members come. There are none if the
    /// short form does not allow the expression, such as a union of sets from
    /// different universes.
    fn axes(&self, e: &V) -> Option<Vec<V>> {
        let (tag, args) = op(e).ok()?;
        Some(match (tag, args) {
            ("var", [n]) => self.variables.iter().find(|(name, _)| n == name)?.1.clone(),
            ("set", [u, ..]) | ("empty" | "full", [u]) => vec![self.values(u)?],
            ("relation", [u, v, ..]) | ("empty" | "full", [u, v]) => {
                vec![self.values(u)?, self.values(v)?]
            }
            ("complement", [a]) => self.axes(a)?,
            ("union" | "intersection" | "difference" | "if", sets) => self.shared(sets)?,
            ("product", [a, b]) => {
                let axes = [self.axes(a)?, self.axes(b)?].concat();
                (axes.len() == 2).then_some(axes)?
            }
            ("inverse", [a]) => self.relation(a)?.into_iter().rev().collect(),
            ("project", [a]) => self.relation(a)?[..1].to_vec(),
            ("row", [a, _]) => self.relation(a)?[1..].to_vec(),
            ("compose", [a, b]) => {
                let ([first, middle], [other, last]) = (self.relation(a)?, self.relation(b)?);
                (middle == other).then_some(vec![first, last])?
            }
            _ => return None,
        })
    }

    /// The axes of the sets among these expressions. All of them have the same, and
    /// a set of the general language has members from there.
    fn shared(&self, xs: &[V]) -> Option<Vec<V>> {
        let mut sets = xs.iter().filter(|x| self.set(x)).map(|x| self.axes(x));
        let axes = sets.next()??;
        let same = sets.all(|other| other.as_ref() == Some(&axes));
        (same && xs.iter().all(|x| self.fits(x, &axes))).then_some(axes)
    }

    fn fits(&self, x: &V, axes: &[V]) -> bool {
        match op(x) {
            _ if self.set(x) => true,
            Ok(("set", [first, ..])) if first.is_object() => true,
            Ok(("set", members)) => members.iter().all(|m| inside(axes, m)),
            Ok(("union" | "intersection" | "difference" | "if", xs)) => {
                xs.iter().all(|x| self.fits(x, axes))
            }
            _ => true,
        }
    }

    /// A question about new names, with the expressions `body` for each solution.
    fn inner(
        &self,
        tag: &str,
        domains: &[V],
        rule: impl Fn(&[V]) -> V,
        body: impl Fn(&[V]) -> Vec<V>,
    ) -> V {
        let mut named = j!({});
        let mut names = vec![];
        while names.len() < domains.len() {
            self.names.set(self.names.get() + 1);
            let name = format!("x{}", self.names.get());
            if self.variables.iter().all(|(n, _)| *n != name) {
                named[&name] = domains[names.len()].clone();
                names.push(j!(["var", name]));
            }
        }
        list(tag, [vec![named, rule(&names)], body(&names)].concat())
    }

    fn full(&self, axes: &[V]) -> V {
        self.inner("set", axes, |_| j!(true), <[V]>::to_vec)
    }

    /// The same values of a name in an inner question.
    fn domain(&self, d: &V) -> Option<V> {
        let same = |(k, x): (&String, &V)| {
            let x = match k.as_str() {
                "in" => self.expr(x)?,
                "range" => self.each(x, Self::expr)?,
                "subset" => self.each(x, Self::domain)?,
                _ => x.clone(),
            };
            Some((k.clone(), x))
        };
        match d {
            V::Array(_) => self.each(d, Self::expr),
            V::Object(d) => d.iter().map(same).collect::<Option<_>>().map(V::Object),
            _ => Some(d.clone()),
        }
    }

    fn each(&self, xs: &V, same: impl Fn(&Self, &V) -> Option<V>) -> Option<V> {
        xs.as_array()?.iter().map(|x| same(self, x)).collect()
    }

    /// The same expression. Operators that both forms have stay as they are.
    fn expr(&self, e: &V) -> Option<V> {
        // The names of an inner question.
        if let V::Object(names) = e {
            let same = |(x, d): (&String, &V)| Some((x.clone(), self.domain(d)?));
            return names.iter().map(same).collect::<Option<_>>().map(V::Object);
        }
        let Ok((tag, args)) = op(e) else {
            return Some(e.clone());
        };
        let size = |tag: &str, a: &V, k: &V| Some(j!([tag, ["size", self.expr(a)?], k]));
        if self.set(e) {
            self.axes(e)?;
        } else if args.iter().any(|x| self.set(x)) {
            // Only sets from the same universes can be compared.
            self.shared(args)?;
            if matches!(tag, "iff" | "xor") {
                return None;
            }
        }
        Some(match (tag, args) {
            ("var", _) => e.clone(),
            ("empty", _) => j!(["set"]),
            ("full", _) => self.full(&self.axes(e)?),
            ("set", [_, members @ ..]) if self.set(e) => {
                written(&self.axes(e)?, members).then_some(())?;
                list(tag, members.to_vec())
            }
            ("relation", [_, _, pairs @ ..]) => {
                written(&self.axes(e)?, pairs).then_some(())?;
                let pairs = pairs.iter().map(|p| match op(p) {
                    Ok(("pair", [a, b])) => Some(j!(["tuple", a, b])),
                    _ => None,
                });
                list("set", pairs.collect::<Option<_>>()?)
            }
            ("complement", [a]) => {
                j!(["difference", self.full(&self.axes(a)?), self.expr(a)?])
            }
            ("product", [a, b]) => {
                let axes = [j!({"in": self.expr(a)?}), j!({"in": self.expr(b)?})];
                self.inner("set", &axes, |_| j!(true), <[V]>::to_vec)
            }
            ("inverse", [a]) => {
                let s = self.expr(a)?;
                self.inner(
                    "set",
                    &self.axes(a)?,
                    |x| member(x, &s),
                    |x| x.iter().rev().cloned().collect(),
                )
            }
            ("project", [a]) => {
                let s = self.expr(a)?;
                self.inner(
                    "set",
                    &self.axes(a)?,
                    |x| member(x, &s),
                    |x| x[..1].to_vec(),
                )
            }
            ("row", [a, first]) => {
                let (s, axes) = (self.expr(a)?, self.relation(a)?);
                within(&axes[..1], from_ref(first)).then_some(())?;
                self.inner(
                    "set",
                    &axes[1..],
                    |x| member(&[from_ref(first), x].concat(), &s),
                    <[V]>::to_vec,
                )
            }
            ("compose", [a, b]) => {
                let (s, t) = (self.expr(a)?, self.expr(b)?);
                let axes = [&self.relation(a)?[..], &self.relation(b)?[1..]].concat();
                let rule = |x: &[V]| j!(["and", member(&x[..2], &s), member(&x[1..], &t)]);
                self.inner("set", &axes, rule, |x| vec![x[0].clone(), x[2].clone()])
            }
            ("member", [a, parts @ ..]) | ("in", [parts @ .., a]) => {
                if self.set(a) && !within(&self.axes(a)?, parts) {
                    return None;
                }
                let parts: Option<Vec<_>> = parts.iter().map(|x| self.expr(x)).collect();
                member(&parts?, &self.expr(a)?)
            }
            ("disjoint", [a, b]) => {
                j!([
                    "eq",
                    ["intersection", self.expr(a)?, self.expr(b)?],
                    ["set"]
                ])
            }
            ("exactly", [a, k]) => size("eq", a, k)?,
            ("atleast", [a, k]) => size("ge", a, k)?,
            ("atmost", [a, k]) => size("le", a, k)?,
            ("iff", [a, b]) => j!(["eq", self.expr(a)?, self.expr(b)?]),
            ("xor", [a, b]) => j!(["ne", self.expr(a)?, self.expr(b)?]),
            ("table", [cols, rows]) => j!([tag, self.each(cols, Self::expr)?, rows]),
            ("answer", _) => e.clone(),
            _ => list(
                tag,
                args.iter().map(|x| self.expr(x)).collect::<Option<_>>()?,
            ),
        })
    }

    /// A cost can charge all members of a set the same or each its own weight.
    fn cost(&self, cost: &V) -> Option<V> {
        let Ok(("weights", weights)) = op(cost) else {
            return self.expr(cost);
        };
        if weights.len() != self.variables.len() {
            return None;
        }
        let terms = self.variables.iter().zip(weights).map(|((name, axes), w)| {
            let s = j!(["var", name]);
            let Ok(("cells", cells)) = op(w) else {
                return Some(j!(["mul", w, ["size", s]]));
            };
            let mut rows = vec![vec![]];
            for axis in axes {
                let longer = rows.iter().flat_map(|row: &Vec<V>| {
                    let values = axis.as_array().into_iter().flatten();
                    values.map(|x| [&row[..], from_ref(x)].concat())
                });
                rows = longer.collect();
            }
            if rows.len() != cells.len() {
                return None;
            }
            let rows = rows.iter().zip(cells);
            let rows: Vec<_> = rows
                .map(|(row, w)| [&row[..], from_ref(w)].concat())
                .collect();
            let prices: Set<_> = cells.iter().map(int).collect::<Result<_>>().ok()?;
            let prices = prices.iter().map(value).collect();
            Some(self.inner(
                "sum",
                &[&axes[..], &[prices]].concat(),
                |x| j!(["and", member(&x[..axes.len()], &s), ["table", x, rows]]),
                |x| x[axes.len()..].to_vec(),
            ))
        });
        let mut terms: Vec<V> = terms.collect::<Option<_>>()?;
        Some(match terms.len() {
            0 => j!(0),
            1 => terms.remove(0),
            _ => list("add", terms),
        })
    }
}

fn list(tag: &str, xs: Vec<V>) -> V {
    V::Array(std::iter::once(j!(tag)).chain(xs).collect())
}

fn holds(values: &V, x: &V) -> bool {
    values.as_array().is_some_and(|values| values.contains(x))
}

/// Whether each part is a value of its axis. A part can also be calculated.
fn within(axes: &[V], parts: &[V]) -> bool {
    let value = |(axis, x): (&V, &V)| x.is_array() || holds(axis, x);
    axes.len() == parts.len() && axes.iter().zip(parts).all(value)
}

/// The same for a member.
fn inside(axes: &[V], m: &V) -> bool {
    match op(m) {
        Ok(("pair" | "tuple", parts)) => within(axes, parts),
        _ => within(axes, from_ref(m)),
    }
}

/// Whether the members of a set of the short form are right.
fn written(axes: &[V], members: &[V]) -> bool {
    distinct(members) && members.iter().all(|m| inside(axes, m))
}

fn member(parts: &[V], s: &V) -> V {
    list("in", [parts, std::slice::from_ref(s)].concat())
}

/// Say what to ask instead of a refused question, if there is a certificate for
/// it that fits.
pub(crate) fn advised<T>(p: &V, result: Result<T>) -> Result<T> {
    let settled = |p: &V| -> Result<()> {
        let m = model(p)?;
        let b = search::propose(p, m.general.as_ref().unwrap())?;
        verify::fits(&verify::prepare_model(p, m, b, Judgment::All, 0)?.bundle)
    };
    result.map_err(|e| match named(p).filter(|p| settled(p).is_ok()) {
        Some(q) => e.context(format!("this form is too narrow. Ask {q} instead")),
        None => e,
    })
}
