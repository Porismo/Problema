//! One language for all questions. A name ranges over values. A value can be
//! calculated, be the result of a family or answer a question about other names.
//! `Problema/General.lean` says what a question means. The search follows the
//! order of `Problema/Compute.lean`, which checks the answer.
use super::*;
use fractions::Fraction;
use model::{Kind, Model};
use std::cell::{Cell, OnceCell, RefCell};
use std::sync::{Arc, OnceLock};
mod advice;
mod bounds;
mod compare;
mod given;
mod interval;
mod limit;
mod phrase;
mod proof;
mod search;
#[cfg(test)]
mod tests;
pub(crate) use advice::advised;
pub(crate) use compare::compare;
pub(crate) use phrase::{begins, check, parse, write};
pub(crate) use proof::{coverage, define, proofs, row, stated};
pub(crate) use search::{propose, support};

const NODES: usize = 1024;
const DEPTH: usize = 40;
const NAMES: usize = 32;
/// The size of an expression with a name into which a search does not look at
/// first, and of one into which it never looks.
const LARGE: usize = 64;
const HUGE: usize = 4096;

/// Questions in brackets: without and with an expression for each solution.
/// `set` has one or more of them.
const COUNTING: [&str; 2] = ["count", "exists"];
const OBSERVING: [&str; 6] = ["sum", "product", "min", "max", "unique", "prove"];
/// Operators on sets.
const SETS: [&str; 8] = [
    "tuple",
    "set",
    "in",
    "size",
    "subset",
    "union",
    "intersection",
    "difference",
];

// How a question is written, for the messages about one that is not.
const OPERATORS: [&str; 33] = [
    "var",
    "add",
    "mul",
    "sub",
    "div",
    "mod",
    "pow",
    "min",
    "max",
    "neg",
    "abs",
    "floor",
    "eq",
    "ne",
    "distinct",
    "le",
    "lt",
    "ge",
    "gt",
    "not",
    "and",
    "or",
    "implies",
    "if",
    "when",
    "table",
    "set",
    "in",
    "size",
    "subset",
    "union",
    "intersection",
    "difference",
];
const QUESTIONS: &str = r#"["count", {names}, rule] is a question about other names, as with exists. sum, product, min, max, unique, prove and set take an expression too, as in ["sum", {"x": {"in": set}}, true, ["var", "x"]]"#;
const EXPRESSION: &str =
    r#"a list in an expression starts with an operator, as in ["add", 1, 2] or ["set", 1, 2]"#;
const DOMAIN: &str = r#"expected a list of values, such as [false, true], {"range": [a, b]}, {"from": [family, …]}, {"in": set}, {"subset": [values, …]}, "integer" or "rational""#;
const SUBSET: &str =
    r#""subset" has the values for each part of its members, as in {"subset": [[1, 2, 3]]}"#;
const TUPLE: &str = r#"a tuple is only a member of a set that is written out, or the cost of an optimum. ["in", a, b, set] asks for a tuple in a set, and ["set", {names}, rule, a, b] collects tuples"#;

/// The types of the parts of a member. One is unknown if there are no values.
type Columns = Vec<Option<Type>>;

#[derive(Clone, PartialEq, Eq, Debug)]
enum Type {
    Number,
    Truth,
    Label,
    /// The empty set has no columns when it is written out. It fits every set.
    Set(Option<Columns>),
}

/// The parts of a member of a set. A single value is a tuple of one.
type Tuple = Vec<Atom>;

/// A value. The order of single values is the one in `General.Atom.place`:
/// numbers by size, then `false` and `true`, then labels.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Atom {
    Number(Fraction),
    Truth(bool),
    Label(String),
    /// Only a member of a set that is written out.
    Tuple(Tuple),
    Set(Arc<Set<Tuple>>),
}

impl Atom {
    fn integer(n: impl Into<Z>) -> Self {
        Atom::Number(Fraction::integer(n))
    }

    fn of(v: &V) -> Result<Self> {
        Ok(match v {
            V::Bool(b) => Atom::Truth(*b),
            V::String(s) => {
                quote(s)?;
                ensure!(!s.starts_with('$'), "a label cannot start with $");
                Atom::Label(s.clone())
            }
            _ => Atom::integer(small(v)?),
        })
    }

    /// Read a value of an answer. It has the only form that `json` writes.
    fn read(v: &V) -> Result<Self> {
        let Ok(("set", members)) = op(v) else {
            return Self::single(v);
        };
        let members = members.iter().map(|m| match op(m) {
            Ok(("tuple", parts)) => {
                ensure!(parts.len() > 1, "a tuple has two or more parts");
                collect(parts.iter().map(Self::single))
            }
            _ => Ok(vec![Self::single(m)?]),
        });
        let members = collect(members)?;
        ensure!(
            members.is_sorted_by(|a, b| a < b),
            "a set has each member once, in increasing order"
        );
        Ok(Self::set(members))
    }

    fn single(v: &V) -> Result<Self> {
        if !v.is_array() {
            return Ok(match v {
                V::Number(_) => Atom::Number(Fraction(int(v)?, Z::one())),
                _ => Self::of(v)?,
            });
        }
        let ("div", [n, d]) = op(v)? else {
            bail!("expected a value or a fraction such as [\"div\", 1, 2]")
        };
        let q = Fraction::read(&j!([n, d]))?;
        ensure!(!q.1.is_one(), "write an integer without a denominator");
        Ok(Atom::Number(q))
    }

    fn set(members: impl IntoIterator<Item = Tuple>) -> Self {
        Atom::Set(Arc::new(members.into_iter().collect()))
    }

    /// The value as a member of a set.
    fn member(self) -> Tuple {
        match self {
            Atom::Tuple(parts) => parts,
            v => vec![v],
        }
    }

    /// The value as it is written in a question.
    fn json(&self) -> V {
        let list = |tag: &str, xs: &mut dyn Iterator<Item = V>| {
            V::Array(std::iter::once(j!(tag)).chain(xs).collect())
        };
        let tuple = |parts: &[Atom]| list("tuple", &mut parts.iter().map(Atom::json));
        match self {
            Atom::Number(q) if q.1.is_one() => value(&q.0),
            Atom::Number(q) => j!(["div", value(&q.0), value(&q.1)]),
            Atom::Truth(b) => j!(b),
            Atom::Label(s) => j!(s),
            Atom::Tuple(parts) => tuple(parts),
            Atom::Set(members) => list(
                "set",
                &mut members.iter().map(|m| match m.as_slice() {
                    [x] => x.json(),
                    parts => tuple(parts),
                }),
            ),
        }
    }

    /// The type of a literal value.
    fn kind(&self) -> Option<Type> {
        match self {
            Atom::Number(_) => Some(Type::Number),
            Atom::Truth(_) => Some(Type::Truth),
            Atom::Label(_) => Some(Type::Label),
            Atom::Tuple(_) | Atom::Set(_) => None,
        }
    }
}

#[derive(Debug)]
enum Expr {
    Atom(Atom),
    Name(usize),
    Table(Vec<Expr>, Vec<Vec<Atom>>),
    Apply(String, Vec<Expr>),
    /// The only result of a family.
    Result(Call),
    /// The answer to a question of the dictionary.
    Answer(Call),
    /// A question about other names, and the expressions for each solution.
    Ask(String, Plan, Vec<Expr>),
}

/// The places of some names in a row, as bits.
type Places = u32;

impl Expr {
    /// The names that the expression mentions, with those of inner questions.
    fn places(&self) -> Places {
        let all = |xs: &[Expr]| xs.iter().fold(0, |out, x| out | x.places());
        match self {
            Expr::Atom(_) => 0,
            Expr::Name(i) => 1 << i,
            Expr::Table(xs, _) | Expr::Apply(_, xs) => all(xs),
            Expr::Result(call) | Expr::Answer(call) => call.places(),
            Expr::Ask(_, plan, body) => {
                let items = plan.items.iter().map(|i| i.needs);
                items
                    .chain(plan.parts.iter().map(|p| p.places))
                    .fold(all(body), |a, b| a | b)
            }
        }
    }

    /// Whether a calculation settles the expression in every row.
    fn sure(&self) -> bool {
        match self {
            Expr::Atom(_) | Expr::Name(_) => true,
            Expr::Table(xs, _) | Expr::Apply(_, xs) => xs.iter().all(Expr::sure),
            Expr::Result(call) => call.names.is_empty(),
            // Only a certificate settles it.
            Expr::Answer(_) => false,
            Expr::Ask(_, plan, body) => plan.direct && body.iter().all(Expr::sure),
        }
    }

    /// Whether the expression uses the answer to a question of the dictionary.
    fn asks(&self) -> bool {
        match self {
            Expr::Answer(_) => true,
            Expr::Atom(_) | Expr::Name(_) | Expr::Result(_) => false,
            Expr::Table(xs, _) | Expr::Apply(_, xs) => xs.iter().any(Expr::asks),
            Expr::Ask(_, plan, body) => {
                plan.items.iter().any(|i| i.values.asks())
                    || plan.parts.iter().any(|p| p.asks)
                    || body.iter().any(Expr::asks)
            }
        }
    }

    /// What there is to look at if some names stand for expressions of these
    /// sizes.
    fn size(&self, sizes: &Map<usize, usize>) -> usize {
        let all = |xs: &[Expr]| -> usize { xs.iter().map(|x| x.size(sizes)).sum() };
        match self {
            Expr::Name(i) => sizes.get(i).copied().unwrap_or(1),
            Expr::Table(xs, rows) => 1 + all(xs) + xs.len() * rows.len(),
            Expr::Apply(_, xs) => 1 + all(xs),
            _ => 1,
        }
    }

    /// Whether two factors are the same.
    fn alike(&self, other: &Self) -> bool {
        let all = |xs: &[Expr], ys: &[Expr]| {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.alike(y))
        };
        match (self, other) {
            (Expr::Atom(a), Expr::Atom(b)) => a == b,
            (Expr::Name(a), Expr::Name(b)) => a == b,
            (Expr::Table(xs, a), Expr::Table(ys, b)) => a == b && all(xs, ys),
            (Expr::Apply(a, xs), Expr::Apply(b, ys)) => a == b && all(xs, ys),
            _ => false,
        }
    }
}

/// Values of names with which a family can read its arguments, or with which a
/// question has a meaning.
type Sample = Arc<OnceLock<Vec<(String, Atom)>>>;

/// A family or a question of the dictionary, and the names that it uses with
/// their places in a row.
#[derive(Debug)]
struct Call {
    family: V,
    names: Vec<(String, usize)>,
    sample: Sample,
}

#[derive(Debug)]
enum Values {
    List(Vec<Expr>),
    Range(Box<Expr>, Box<Expr>),
    From(Call),
    /// All sets of tuples with one value from each axis.
    Subset(Vec<Values>),
    /// The members of a set of single values.
    In(Box<Expr>),
    Integers,
    Rationals,
}

impl Values {
    /// Whether the values can be listed when the names around are known.
    fn listed(&self) -> bool {
        !matches!(self, Values::Integers | Values::Rationals)
    }

    /// An interval for the values, if they are numbers.
    fn start(&self) -> Option<interval::Interval> {
        let whole = match self {
            Values::List(_) | Values::Subset(_) | Values::In(_) => return None,
            Values::Range(..) | Values::Integers => true,
            Values::From(_) | Values::Rationals => false,
        };
        Some(interval::Interval {
            whole,
            ..Default::default()
        })
    }

    /// Whether a calculation settles in every row what the values are.
    fn sure(&self) -> bool {
        match self {
            Values::List(xs) => xs.iter().all(Expr::sure),
            Values::Range(a, b) => a.sure() && b.sure(),
            Values::From(call) => call.names.is_empty(),
            Values::Subset(axes) => axes.iter().all(Values::sure),
            Values::In(e) => e.sure(),
            Values::Integers | Values::Rationals => false,
        }
    }

    /// Whether the values use the answer to a question of the dictionary.
    fn asks(&self) -> bool {
        match self {
            Values::List(xs) => xs.iter().any(Expr::asks),
            Values::Range(a, b) => a.asks() || b.asks(),
            Values::Subset(axes) => axes.iter().any(Values::asks),
            Values::In(e) => e.asks(),
            Values::From(_) | Values::Integers | Values::Rationals => false,
        }
    }

    /// The only value.
    fn definition(&self) -> Option<&Expr> {
        match self {
            Values::List(xs) if xs.len() == 1 => xs.first(),
            _ => None,
        }
    }

    /// The values that need no calculation. Of a range, the ends.
    fn constants(&self) -> Vec<Atom> {
        let constant = |e: &Expr| match e {
            Expr::Atom(v) => Some(v.clone()),
            _ => None,
        };
        match self {
            Values::List(xs) => xs.iter().filter_map(constant).collect(),
            Values::Range(a, b) => [a, b].into_iter().filter_map(|e| constant(e)).collect(),
            Values::In(e) => match e.as_ref() {
                Expr::Apply(tag, xs) if tag == "set" => xs.iter().filter_map(constant).collect(),
                _ => vec![],
            },
            _ => vec![],
        }
    }
}

impl Call {
    fn places(&self) -> Places {
        self.names.iter().fold(0, |out, (_, i)| out | 1 << i)
    }

    /// The family with values in place of the names.
    fn fill(&self, values: &[(String, Atom)]) -> V {
        fn fill(v: &V, values: &[(String, Atom)]) -> V {
            match v {
                V::Array(xs) => match xs.as_slice() {
                    [V::String(tag), V::String(n)] if tag == "var" => {
                        let (_, x) = values.iter().find(|(m, _)| m == n).unwrap();
                        x.json()
                    }
                    _ => V::Array(xs.iter().map(|x| fill(x, values)).collect()),
                },
                _ => v.clone(),
            }
        }
        fill(&self.family, values)
    }

    /// Whether it can be read with these values.
    fn readable(&self, values: &[(String, Atom)]) -> bool {
        match given::asked(&self.family) {
            Some(q) => given::readable(q, values),
            None => search::results(&self.fill(values)).is_ok(),
        }
    }

    /// The values of the names in this row.
    fn values(&self, row: &[Option<Atom>]) -> Result<Vec<(String, Atom)>> {
        let value = |(n, i): &(String, usize)| Some((n.clone(), row[*i].clone()?));
        let values: Option<_> = self.names.iter().map(value).collect();
        values.context("a name has no value")
    }
}

/// A name and the text of its domain.
type Key = (String, String);

/// A name with its place in a row, the names on which its values depend and
/// the values. If it is `turned`, the search goes the other way. It takes a
/// range as all integers, and its two ends as a condition. It does not look into
/// an expression before the name has its value.
#[derive(Debug)]
struct Item {
    key: Key,
    place: usize,
    needs: Places,
    values: Values,
    turned: bool,
}

impl Item {
    fn wide(&self) -> bool {
        self.turned && matches!(self.values, Values::Range(..))
    }

    /// Whether the values can be listed when the names around are known.
    fn listed(&self) -> bool {
        self.values.listed() && !self.wide()
    }

    /// The expression for which the name stands, if the search looks into it.
    fn definition(&self) -> Option<&Expr> {
        self.values.definition().filter(|_| !self.turned)
    }
}

/// A part of a rule, the names in it and whether it `asks` other questions.
#[derive(Debug)]
struct Part {
    places: Places,
    test: Expr,
    asks: bool,
}

/// What a search is about: names and the parts of a rule. If the search is
/// `direct`, a calculation settles everything, and the values of each name can
/// be listed.
#[derive(Debug)]
struct Plan {
    items: Vec<Item>,
    parts: Vec<Part>,
    direct: bool,
    /// All names that have a place here.
    names: Vec<String>,
}

#[derive(Debug)]
enum Goal {
    Find,
    Best(Vec<Expr>),
    Prove(Expr),
}

/// A question with a plan for its search.
#[derive(Debug)]
pub(crate) struct Question {
    /// The names in dictionary order, with their places in a row.
    names: Map<String, usize>,
    plan: Plan,
    rule: Expr,
    goal: Goal,
    /// The words of the families, in dictionary order.
    families: Set<String>,
    /// The families with names in their arguments and the questions of the
    /// dictionary. Lean asks for a sample of each.
    open: Vec<(V, Sample)>,
    /// The answers to these questions.
    given: given::Given,
    /// The work of the last search.
    work: Cell<usize>,
    /// The part of the work for families without names. Lean calculates them once.
    fixed: usize,
    /// The names with a range, also in inner questions.
    ranges: Set<Key>,
    /// The names that stand for an expression, also in inner questions.
    definitions: Set<Key>,
    /// The names that are searched in the other way. Lean has to know them.
    turned: Set<Key>,
    /// The ranges in which the work ran out, first the one inside all others.
    long: RefCell<Vec<Key>>,
    /// The same question with other names turned, if its search is shorter.
    chosen: OnceCell<Option<Box<Question>>>,
    /// What is left for the searches with candidates. Lean does not repeat them.
    trials: Cell<usize>,
}

impl Question {
    /// The part of a batch that the last search fills. A long one fills it alone.
    pub fn size(&self) -> usize {
        let chosen = self.chosen.get().and_then(Option::as_deref);
        let work = chosen.unwrap_or(self).work.get();
        work.div_ceil(16).clamp(1, limits::STATES)
    }

    pub fn new(p: &V) -> Result<Self> {
        Self::turning(p, Set::new(), LARGE)
    }

    /// The question with these names turned.
    fn with(p: &V, turned: Set<Key>) -> Result<Self> {
        Self::turning(p, turned, HUGE)
    }

    /// The question with these names turned, and with all that stand for an
    /// expression with more than `large` parts.
    fn turning(p: &V, mut turned: Set<Key>, large: usize) -> Result<Self> {
        loop {
            let (q, kept) = Self::read(p, turned, large)?;
            // Lean turns either all names with the same domain or none of them.
            if kept.is_disjoint(&q.turned) {
                return Ok(q);
            }
            turned = q.turned;
        }
    }

    /// The question and the names that are not turned.
    fn read(p: &V, turned: Set<Key>, large: usize) -> Result<(Self, Set<Key>)> {
        let ask = p["ask"].as_str().unwrap_or_default();
        let mut keys = vec!["domains", "where", "ask"];
        match ask {
            "one" | "unique" | "all" | "count" | "classify" => (),
            "min" | "max" => keys.push("cost"),
            "prove" => keys.push("claim"),
            _ => bail!("a question asks for one, unique, all, count, classify, min, max or prove"),
        }
        fields(p, &keys)?;
        let mut reader = Reader {
            turned,
            large,
            ..Reader::default()
        };
        let names = sorted(&p["domains"])?;
        let plan = reader.plan(&names, &p["domains"], &p["where"], 1)?;
        let rule = reader.typed(&p["where"], Type::Truth, 1)?;
        let goal = match ask {
            "min" | "max" => {
                let numbers = match op(&p["cost"]) {
                    Ok(("tuple", xs)) => {
                        ensure!(xs.len() > 1, "a tuple has two or more numbers");
                        xs
                    }
                    _ => std::slice::from_ref(&p["cost"]),
                };
                let xs = numbers.iter().map(|e| reader.typed(e, Type::Number, 1));
                Goal::Best(collect(xs).context("a cost is a number or a tuple of numbers")?)
            }
            "prove" => Goal::Prove(reader.typed(&p["claim"], Type::Truth, 1)?),
            _ => Goal::Find,
        };
        ensure!(
            reader.fixed <= search::WORK,
            "the families without names take too much work. Ask about some of them alone"
        );
        let q = Self {
            // The names of the question have the first places.
            names: names
                .into_iter()
                .enumerate()
                .map(|(i, n)| (n.to_owned(), i))
                .collect(),
            plan,
            rule,
            goal,
            families: reader.families,
            open: reader.open,
            given: given::Given::default(),
            work: Cell::new(search::WORK),
            fixed: reader.fixed,
            ranges: reader.ranges,
            definitions: reader.definitions,
            turned: reader.turned,
            long: RefCell::default(),
            chosen: OnceCell::new(),
            trials: Cell::new(search::TRIALS),
        };
        Ok((q, reader.kept))
    }
}

/// The names that an expression mentions, including those of its inner questions.
fn mentions<'a>(v: &'a V, out: &mut Set<&'a str>) {
    match v {
        V::Array(xs) => {
            if let [V::String(tag), V::String(name)] = xs.as_slice()
                && tag == "var"
            {
                out.insert(name);
            } else if let Some(q) = given::asked(v) {
                given::pointers(q, out);
            } else {
                xs.iter().for_each(|x| mentions(x, out));
            }
        }
        V::Object(o) => o.values().for_each(|x| mentions(x, out)),
        _ => (),
    }
}

/// The parts of a rule that `and` joins. They are tested one by one.
fn split<'a>(e: &'a V, out: &mut Vec<&'a V>) {
    match op(e) {
        Ok(("and", xs)) => xs.iter().for_each(|x| split(x, out)),
        _ => out.push(e),
    }
}

/// A name with a value. The type is unknown if it has no values at all.
struct Known {
    name: String,
    place: usize,
    kind: Option<Type>,
    /// Some of its values that need no calculation.
    values: Vec<Atom>,
}

/// Reads JSON and finds the type of every expression, like `General.declared`.
#[derive(Default)]
struct Reader {
    /// The names that have a value here.
    scope: Vec<Known>,
    /// All names around by their places in a row, also those that get their
    /// values later.
    around: Vec<String>,
    nodes: usize,
    families: Set<String>,
    open: Vec<(V, Sample)>,
    fixed: usize,
    ranges: Set<Key>,
    definitions: Set<Key>,
    turned: Set<Key>,
    /// The names that are not turned.
    kept: Set<Key>,
    /// Larger expressions are turned.
    large: usize,
}

/// What two expressions have in common, like `General.Kind.join`.
fn same(a: Option<Type>, b: Option<Type>) -> Result<Option<Type>> {
    use Type::Set;
    Ok(match (a, b) {
        (None, t) | (t, None) => t,
        (Some(Set(None)), Some(Set(t))) | (Some(Set(t)), Some(Set(None))) => Some(Set(t)),
        (Some(Set(Some(a))), Some(Set(Some(b)))) => {
            ensure!(
                a.len() == b.len(),
                "the members of a set have equally many parts"
            );
            let columns = a.into_iter().zip(b).map(|(a, b)| same(a, b));
            Some(Set(Some(collect(columns)?)))
        }
        (a, b) => {
            ensure!(
                a == b,
                r#"numbers, truth values, labels and sets do not mix. "x" is a label, and ["var", "x"] the value of a name"#
            );
            a
        }
    })
}

impl Reader {
    fn typed(&mut self, e: &V, wanted: Type, depth: usize) -> Result<Expr> {
        let (found, e) = self.expr(e, depth)?;
        let word = match wanted {
            Type::Number => "a number",
            Type::Truth => "a condition",
            Type::Label => "a label",
            Type::Set(_) => "a set",
        };
        ensure!(same(found, Some(wanted)).is_ok(), "expected {word}");
        Ok(e)
    }

    /// Expressions with a common type.
    fn all(&mut self, xs: &[V], depth: usize) -> Result<(Option<Type>, Vec<Expr>)> {
        let mut kind = None;
        let xs = xs.iter().map(|x| {
            let (t, x) = self.expr(x, depth)?;
            kind = same(kind.take(), t)?;
            Ok(x)
        });
        let xs = collect(xs)?;
        Ok((kind, xs))
    }

    /// Sets with common columns.
    fn sets(&mut self, xs: &[V], depth: usize) -> Result<(Option<Type>, Vec<Expr>)> {
        let (kind, xs) = self.all(xs, depth + 1)?;
        ensure!(matches!(kind, None | Some(Type::Set(_))), "expected a set");
        Ok((same(kind, Some(Type::Set(None)))?, xs))
    }

    /// The parts of a member of a set.
    fn parts(&mut self, xs: &[V], depth: usize) -> Result<(Option<Type>, Vec<Expr>)> {
        let mut columns = vec![];
        let xs = xs.iter().map(|x| {
            let (t, x) = self.expr(x, depth)?;
            ensure!(
                !matches!(t, Some(Type::Set(_))),
                "the members of a set are no sets"
            );
            columns.push(t);
            Ok(x)
        });
        let xs = collect(xs)?;
        Ok((Some(Type::Set(Some(columns))), xs))
    }

    /// A set that is written out.
    fn members(&mut self, xs: &[V], depth: usize) -> Result<(Option<Type>, Expr)> {
        let mut kind = Some(Type::Set(None));
        let xs = xs.iter().map(|x| {
            let (t, x) = match op(x) {
                Ok(("tuple", parts)) => {
                    self.nodes += 1;
                    ensure!(parts.len() > 1, "a tuple has two or more parts");
                    let (t, parts) = self.parts(parts, depth + 2)?;
                    (t, Expr::Apply("tuple".into(), parts))
                }
                _ => {
                    let (t, mut one) = self.parts(std::slice::from_ref(x), depth + 1)?;
                    (t, one.remove(0))
                }
            };
            kind = same(kind.take(), t)?;
            Ok(x)
        });
        let xs = collect(xs)?;
        Ok((kind, Expr::Apply("set".into(), xs)))
    }

    fn expr(&mut self, e: &V, depth: usize) -> Result<(Option<Type>, Expr)> {
        self.nodes += 1;
        ensure!(
            depth <= DEPTH && self.nodes <= NODES,
            "the question is too large"
        );
        if !e.is_array() {
            let v = Atom::of(e)?;
            return Ok((v.kind(), Expr::Atom(v)));
        }
        let (tag, args) = op(e).context(EXPRESSION)?;
        if let Some(q) = given::asked(e) {
            return self.answer(e, q);
        }
        if args.first().is_some_and(V::is_object) {
            return self.inner(tag, args, depth);
        }
        if let ("var", [name]) = (tag, args) {
            let known = self.known(string(name)?)?;
            return Ok((known.kind.clone(), Expr::Name(known.place)));
        }
        if tag == "table" {
            return self.table(args, depth);
        }
        if tag == "set" {
            return self.members(args, depth);
        }
        if fractions::known(tag) {
            let call = self.call(e)?;
            if call.names.is_empty() {
                self.fixed = self.fixed.saturating_add(search::weight(e));
                let xs = search::results(e)?;
                let [x] = xs.as_slice() else {
                    bail!(
                        "{tag} has {} results. Let a name range over {{\"from\": [\"{tag}\", …]}}",
                        xs.len()
                    )
                };
                return Ok((Some(Type::Number), Expr::Atom(x.clone())));
            }
            return Ok((Some(Type::Number), Expr::Result(call)));
        }
        ensure!(
            !matches!((tag, args), ("div" | "mod", [_, d]) if *d == j!(0)),
            "a division by zero has no value"
        );
        let (kind, xs) = match (tag, args) {
            ("add" | "mul", [_, _, ..])
            | ("sub" | "div" | "mod" | "pow" | "min" | "max", [_, _])
            | ("neg" | "abs" | "floor", [_]) => {
                (Some(Type::Number), self.each(args, Type::Number, depth)?)
            }
            ("le" | "lt" | "ge" | "gt", [_, _]) => {
                (Some(Type::Truth), self.each(args, Type::Number, depth)?)
            }
            ("and" | "or", [_, _, ..]) | ("implies", [_, _]) | ("not", [_]) => {
                (Some(Type::Truth), self.each(args, Type::Truth, depth)?)
            }
            ("eq" | "ne", [_, _]) | ("distinct", [_, _, ..]) => {
                (Some(Type::Truth), self.all(args, depth + 1)?.1)
            }
            ("if", [c, a, b]) => {
                let c = self.typed(c, Type::Truth, depth + 1)?;
                let (ta, a) = self.expr(a, depth + 1)?;
                let (tb, b) = self.expr(b, depth + 1)?;
                (same(ta, tb)?, vec![c, a, b])
            }
            ("when", [c, a]) => {
                let c = self.typed(c, Type::Truth, depth + 1)?;
                let (t, a) = self.expr(a, depth + 1)?;
                (t, vec![c, a])
            }
            ("in", [parts @ .., s]) if !parts.is_empty() => {
                let (member, mut xs) = self.parts(parts, depth + 1)?;
                let (t, s) = self.expr(s, depth + 1)?;
                ensure!(matches!(t, None | Some(Type::Set(_))), "expected a set");
                same(member, t)?;
                xs.push(s);
                (Some(Type::Truth), xs)
            }
            ("size", [_]) => (Some(Type::Number), self.sets(args, depth)?.1),
            ("subset", [_, _]) => (Some(Type::Truth), self.sets(args, depth)?.1),
            ("union" | "intersection", [_, _, ..]) | ("difference", [_, _]) => {
                self.sets(args, depth)?
            }
            ("tuple", _) => bail!(TUPLE),
            _ => bail!(
                "there is no operator {tag} with {} arguments. The operators are {}, answer and the families of the dictionary. {QUESTIONS}",
                args.len(),
                OPERATORS.join(", ")
            ),
        };
        Ok((kind, Expr::Apply(tag.to_owned(), xs)))
    }

    fn each(&mut self, xs: &[V], wanted: Type, depth: usize) -> Result<Vec<Expr>> {
        collect(xs.iter().map(|x| self.typed(x, wanted.clone(), depth + 1)))
    }

    fn known(&self, name: &str) -> Result<&Known> {
        self.scope
            .iter()
            .find(|known| known.name == name)
            .with_context(|| format!("${name} has no values here"))
    }

    fn table(&mut self, args: &[V], depth: usize) -> Result<(Option<Type>, Expr)> {
        let [cols, rows] = args else {
            bail!("expected columns and rows")
        };
        let cols = array(cols)?;
        ensure!(!cols.is_empty(), "expected a column");
        let cols = collect(cols.iter().map(|x| self.expr(x, depth + 1)))?;
        let mut allowed = vec![];
        for row in array(rows)? {
            let row = collect(array(row)?.iter().map(Atom::of))?;
            ensure!(row.len() == cols.len(), "a row of another length");
            for (x, (t, _)) in row.iter().zip(&cols) {
                same(x.kind(), t.clone())?;
            }
            self.nodes += row.len();
            allowed.push(row);
        }
        ensure!(self.nodes <= NODES, "the question is too large");
        let cols = cols.into_iter().map(|(_, x)| x).collect();
        Ok((Some(Type::Truth), Expr::Table(cols, allowed)))
    }

    fn call(&mut self, family: &V) -> Result<Call> {
        let tag = op(family)?.0;
        ensure!(fractions::known(tag), "there is no family {tag}");
        self.families.insert(tag.to_owned());
        let call = self.uses(family)?;
        if !call.names.is_empty() {
            self.guess(&call);
            self.open.push((family.clone(), call.sample.clone()));
        }
        Ok(call)
    }

    /// The names that a family or a question of the dictionary uses.
    fn uses(&self, e: &V) -> Result<Call> {
        let mut names = Set::new();
        mentions(e, &mut names);
        let names = names.into_iter().map(|n| {
            let known = self.known(n)?;
            ensure!(
                matches!(known.kind, None | Some(Type::Number)),
                "{} takes numbers, and ${n} is no number",
                op(e)?.0
            );
            Ok((n.to_owned(), known.place))
        });
        Ok(Call {
            family: e.clone(),
            names: collect(names)?,
            sample: Sample::default(),
        })
    }

    /// The answer to a question of the dictionary.
    fn answer(&mut self, e: &V, q: &V) -> Result<(Option<Type>, Expr)> {
        let kind = given::kind(q)?;
        let call = self.uses(e)?;
        if call.names.is_empty() {
            given::model(q).with_context(|| format!("in answer({})", spaced(q)))?;
        }
        self.guess(&call);
        self.open.push((e.clone(), call.sample.clone()));
        Ok((Some(kind), Expr::Answer(call)))
    }

    /// Try some values of the names until the family can read its arguments.
    fn guess(&self, call: &Call) {
        let small = [1, 2, 3, 0, 5, -1].map(Atom::integer);
        for i in 0..16 {
            let values = call.names.iter().enumerate().map(|(j, (n, _))| {
                let own = self.known(n).map_or(&[][..], |known| &known.values);
                // The same place for each name first, then different places.
                let xs = if i % 2 == 0 || own.is_empty() {
                    &small[..]
                } else {
                    own
                };
                (n.clone(), xs[(i / 2 + i / 8 * j) % xs.len()].clone())
            });
            let sample: Vec<_> = values.collect();
            if call.readable(&sample) {
                _ = call.sample.set(sample);
                return;
            }
        }
    }

    fn inner(&mut self, tag: &str, args: &[V], depth: usize) -> Result<(Option<Type>, Expr)> {
        let (domains, rule, body) = match args {
            [d, rule] if COUNTING.contains(&tag) => (d, rule, &[][..]),
            [d, rule, body @ ..]
                if body.len() == 1 && OBSERVING.contains(&tag)
                    || !body.is_empty() && tag == "set" =>
            {
                (d, rule, body)
            }
            _ => bail!(
                "there is no question {tag} with {} parts. {QUESTIONS}",
                args.len()
            ),
        };
        let names: Vec<_> = obj(domains)?.keys().map(String::as_str).collect();
        let (outside, around) = (self.scope.len(), self.around.len());
        ensure!(!names.is_empty(), "expected a name");
        let plan = self.plan(&names, domains, rule, depth + 1)?;
        let (kind, body) = match tag {
            "set" => self.parts(body, depth + 1)?,
            "unique" => self.all(body, depth + 1)?,
            _ => {
                let kind = match tag {
                    "exists" | "prove" => Type::Truth,
                    _ => Type::Number,
                };
                (Some(kind.clone()), self.each(body, kind, depth)?)
            }
        };
        self.scope.truncate(outside);
        self.around.truncate(around);
        Ok((kind, Expr::Ask(tag.to_owned(), plan, body)))
    }

    /// Read the values of the names, first those that depend on none of the
    /// others, then the parts of the rule.
    fn plan(&mut self, names: &[&str], domains: &V, rule: &V, depth: usize) -> Result<Plan> {
        let mut waiting = vec![];
        for &name in names {
            ensure!(
                name.is_ascii() && variable(name).is_ok(),
                "a name has up to 32 ASCII letters, digits or _ and no digit at first"
            );
            ensure!(
                self.around.iter().all(|known| known != name),
                "${name} is already a name here"
            );
            let mut needs = Set::new();
            mentions(&domains[name], &mut needs);
            waiting.push((name, self.around.len() + waiting.len(), needs));
        }
        self.around.extend(names.iter().map(|n| (*n).to_owned()));
        ensure!(self.around.len() <= NAMES, "too many names");
        let mut items = vec![];
        let mut sizes = Map::new();
        while !waiting.is_empty() {
            let ready = |needs: &Set<&str>| waiting.iter().all(|(n, ..)| !needs.contains(n));
            let i = waiting
                .iter()
                .position(|(.., needs)| ready(needs))
                .with_context(|| {
                    let names = waiting.iter().map(|(n, ..)| format!("${n}"));
                    let names = names.collect::<Vec<_>>().join(", ");
                    format!("the values depend on each other in a circle: {names}")
                })?;
            let (name, place, needs) = waiting.remove(i);
            let (kind, values) = self
                .values(&domains[name], depth)
                .with_context(|| format!("the values of ${name}"))?;
            let needs = needs.iter().filter_map(|n| self.known(n).ok());
            let needs = needs.fold(0, |out, known| out | 1 << known.place);
            self.scope.push(Known {
                name: name.to_owned(),
                place,
                kind,
                values: values.constants(),
            });
            let key = (name.to_owned(), domains[name].to_string());
            if matches!(values, Values::Range(..)) {
                self.ranges.insert(key.clone());
            }
            if let Some(e) = values.definition() {
                self.definitions.insert(key.clone());
                let size = e.size(&sizes);
                if size > self.large {
                    self.turned.insert(key.clone());
                }
                if !self.turned.contains(&key) {
                    sizes.insert(place, size);
                }
            }
            let turned = self.turned.contains(&key);
            if !turned {
                self.kept.insert(key.clone());
            }
            items.push(Item {
                key,
                place,
                needs,
                values,
                turned,
            });
        }
        items.sort_by_key(|item| item.place);
        let mut parts = vec![];
        split(rule, &mut parts);
        let parts = collect(parts.into_iter().map(|e| {
            let test = self.typed(e, Type::Truth, depth + 1)?;
            Ok(Part {
                places: test.places(),
                asks: test.asks(),
                test,
            })
        }))?;
        let direct = items.iter().all(|i| !i.wide() && i.values.sure())
            && parts.iter().all(|p| p.test.sure());
        Ok(Plan {
            items,
            parts,
            direct,
            names: self.around.clone(),
        })
    }

    fn values(&mut self, d: &V, depth: usize) -> Result<(Option<Type>, Values)> {
        if let Some(xs) = d.as_array() {
            for (i, x) in xs.iter().enumerate() {
                ensure!(!xs[..i].contains(x), "duplicate domain value");
            }
            let (kind, xs) = self.all(xs, depth + 1)?;
            return Ok((kind, Values::List(xs)));
        }
        if has(d, "subset") {
            fields(d, &["subset"])?;
            let (mut columns, mut axes) = (vec![], vec![]);
            for axis in array(&d["subset"]).context(SUBSET)? {
                let endless = matches!(axis.as_str(), Some("integer" | "rational"));
                ensure!(axis.is_array() || axis.is_object() || endless, SUBSET);
                let (kind, values) = self.values(axis, depth + 1)?;
                ensure!(
                    values.listed(),
                    "the members of a set need a list of values, and {axis} has no end"
                );
                ensure!(
                    !matches!(kind, Some(Type::Set(_))),
                    "the members of a set are no sets"
                );
                columns.push(kind);
                axes.push(values);
            }
            ensure!(!axes.is_empty(), "expected the values of the members");
            return Ok((Some(Type::Set(Some(columns))), Values::Subset(axes)));
        }
        if has(d, "in") {
            fields(d, &["in"])?;
            let (kind, s) = self.expr(&d["in"], depth + 1)?;
            let kind = match kind {
                None | Some(Type::Set(None)) => None,
                Some(Type::Set(Some(mut columns))) => {
                    ensure!(
                        columns.len() == 1,
                        "a name takes single values, and the members of this set are tuples"
                    );
                    columns.remove(0)
                }
                _ => bail!("expected a set"),
            };
            return Ok((kind, Values::In(Box::new(s))));
        }
        let values = match d.as_str() {
            Some("integer") => Values::Integers,
            Some("rational") => Values::Rationals,
            Some(_) => bail!(DOMAIN),
            None if has(d, "from") => {
                fields(d, &["from"])?;
                let call = self.call(&d["from"])?;
                if call.names.is_empty() {
                    // The search may never come to this family, but Lean reads it.
                    fractions::check(&call.family)?;
                }
                Values::From(call)
            }
            None => {
                ensure!(has(d, "range"), DOMAIN);
                fields(d, &["range"])?;
                let [a, b] = array(&d["range"])? else {
                    bail!("expected inclusive endpoints")
                };
                let a = self.typed(a, Type::Number, depth + 1)?;
                let b = self.typed(b, Type::Number, depth + 1)?;
                Values::Range(Box::new(a), Box::new(b))
            }
        };
        Ok((Some(Type::Number), values))
    }
}

/// Whether a question uses words that only this language has.
pub(crate) fn wanted(p: &V) -> bool {
    // An object that is no parameter of a template belongs to this language.
    fn inside(x: &V) -> bool {
        x.is_object() && index(x).is_none()
    }
    fn new(e: &V) -> bool {
        match op(e) {
            // A column can be a label.
            Ok(("table", [cols, _])) => array(cols).is_ok_and(|cols| cols.iter().any(new)),
            Ok((tag, args)) => {
                matches!(tag, "div" | "pow" | "neg" | "floor" | "when")
                    || SETS.contains(&tag)
                    || fractions::known(tag)
                    || args.iter().any(|x| inside(x) || new(x))
            }
            _ => false,
        }
    }
    let Some(domains) = p.get("domains").and_then(V::as_object) else {
        return false;
    };
    ["where", "cost", "claim"].iter().any(|k| new(&p[k]))
        || domains.values().any(|d| match d {
            V::Array(xs) => xs.iter().any(V::is_array),
            V::Object(o) => {
                inside(d) && !o.contains_key("range")
                    || array(&d["range"]).is_ok_and(|r| r.iter().any(V::is_array))
            }
            _ => matches!(d.as_str(), Some("integer" | "rational")),
        })
}

/// The question as a model. `define` writes its Lean text.
pub(crate) fn model(p: &V) -> Result<Model> {
    let q = Question::new(p)?;
    search::samples(p, &q)?;
    // A certificate takes only the answers that its own search needs.
    q.given.forget();
    Ok(whole(q))
}

fn whole(q: Question) -> Model {
    Model {
        kind: Kind::General,
        rational: None,
        sets: None,
        volume: 1,
        axes: vec![],
        vars: Map::new(),
        stmt: "reference.problem".into(),
        defs: String::new(),
        general: Some(q),
    }
}
