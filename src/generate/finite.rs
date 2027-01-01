//! Compile validated finite expressions once onto a typed `Val` stack (`i128` fast path).
//! Eliminates per-op `serde_json` decimal-string parsing/formatting inside search loops
//! (Perf-Canon Law 8 & Law 9) and materializes JSON objects only for returned witnesses.
use super::*;
use std::collections::HashSet;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Val {
    Int(i128),
    Big(Z),
    Bool(bool),
    Label(String),
}

impl Val {
    fn from_json(v: &V) -> Result<Self> {
        if let Some(b) = v.as_bool() {
            return Ok(Self::Bool(b));
        }
        if let Some(s) = v.as_str() {
            return Ok(Self::Label(s.to_owned()));
        }
        let z = int(v)?;
        Ok(match z.to_i128() {
            Some(i) => Self::Int(i),
            None => Self::Big(z),
        })
    }

    fn as_bool(&self) -> bool {
        matches!(self, Self::Bool(true))
    }

    fn to_bigint(&self) -> Result<Z> {
        match self {
            Self::Int(i) => Ok(Z::from(*i)),
            Self::Big(z) => Ok(z.clone()),
            _ => bail!("expected integer value"),
        }
    }

    fn from_bigint(z: Z) -> Self {
        match z.to_i128() {
            Some(i) => Self::Int(i),
            None => Self::Big(z),
        }
    }

    fn cmp_int(&self, other: &Self) -> Result<std::cmp::Ordering> {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => Ok(a.cmp(b)),
            _ => Ok(self.to_bigint()?.cmp(&other.to_bigint()?)),
        }
    }
}

#[derive(Clone, Copy)]
enum Op {
    If,
    And,
    Or,
    Not,
    Implies,
    Distinct,
    Add,
    Mul,
    Abs,
    Eq,
    Ne,
    Gt,
    Lt,
    Ge,
    Le,
    Sub,
    Mod,
    Min,
    Max,
}

impl Op {
    fn parse(name: &str) -> Result<Self> {
        Ok(match name {
            "if" => Self::If,
            "and" => Self::And,
            "or" => Self::Or,
            "not" => Self::Not,
            "implies" => Self::Implies,
            "distinct" => Self::Distinct,
            "add" => Self::Add,
            "mul" => Self::Mul,
            "abs" => Self::Abs,
            "eq" | "iff" => Self::Eq,
            "ne" | "xor" => Self::Ne,
            "gt" => Self::Gt,
            "lt" => Self::Lt,
            "ge" => Self::Ge,
            "le" => Self::Le,
            "sub" => Self::Sub,
            "mod" => Self::Mod,
            "min" => Self::Min,
            "max" => Self::Max,
            _ => bail!("unknown expression"),
        })
    }
}

fn apply_val(op: Op, xs: &[Val]) -> Result<Val> {
    Ok(match op {
        Op::If => xs[if xs[0].as_bool() { 1 } else { 2 }].clone(),
        Op::And => Val::Bool(xs.iter().all(Val::as_bool)),
        Op::Or => Val::Bool(xs.iter().any(Val::as_bool)),
        Op::Not => Val::Bool(!xs[0].as_bool()),
        Op::Implies => Val::Bool(!xs[0].as_bool() || xs[1].as_bool()),
        Op::Distinct => Val::Bool(xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x))),
        Op::Eq => Val::Bool(xs[0] == xs[1]),
        Op::Ne => Val::Bool(xs[0] != xs[1]),
        Op::Abs => match &xs[0] {
            Val::Int(a) => match a.checked_abs() {
                Some(v) => Val::Int(v),
                None => Val::Big(Z::from(*a).abs()),
            },
            _ => Val::from_bigint(xs[0].to_bigint()?.abs()),
        },
        Op::Add => {
            let mut sum: Option<i128> = Some(0);
            for x in xs {
                match (sum, x) {
                    (Some(s), Val::Int(a)) => sum = s.checked_add(*a),
                    _ => {
                        sum = None;
                        break;
                    }
                }
            }
            match sum {
                Some(s) => Val::Int(s),
                None => {
                    let mut total = Z::zero();
                    for x in xs {
                        total += x.to_bigint()?;
                    }
                    Val::from_bigint(total)
                }
            }
        }
        Op::Mul => {
            let mut prod: Option<i128> = Some(1);
            for x in xs {
                match (prod, x) {
                    (Some(p), Val::Int(a)) => prod = p.checked_mul(*a),
                    _ => {
                        prod = None;
                        break;
                    }
                }
            }
            match prod {
                Some(p) => Val::Int(p),
                None => {
                    let mut total = Z::one();
                    for x in xs {
                        total *= x.to_bigint()?;
                    }
                    Val::from_bigint(total)
                }
            }
        }
        Op::Sub => match (&xs[0], &xs[1]) {
            (Val::Int(a), Val::Int(b)) => match a.checked_sub(*b) {
                Some(v) => Val::Int(v),
                None => Val::from_bigint(Z::from(*a) - Z::from(*b)),
            },
            _ => Val::from_bigint(xs[0].to_bigint()? - xs[1].to_bigint()?),
        },
        Op::Mod => match (&xs[0], &xs[1]) {
            (Val::Int(a), Val::Int(b)) if *b != 0 && !(*a == i128::MIN && *b == -1) => {
                let r = a % b;
                Val::Int(if r != 0 && (r < 0) != (*b < 0) {
                    r + b
                } else {
                    r
                })
            }
            _ => Val::from_bigint(xs[0].to_bigint()?.mod_floor(&xs[1].to_bigint()?)),
        },
        Op::Gt => Val::Bool(xs[0].cmp_int(&xs[1])?.is_gt()),
        Op::Lt => Val::Bool(xs[0].cmp_int(&xs[1])?.is_lt()),
        Op::Ge => Val::Bool(xs[0].cmp_int(&xs[1])?.is_ge()),
        Op::Le => Val::Bool(xs[0].cmp_int(&xs[1])?.is_le()),
        Op::Min => {
            if xs[0].cmp_int(&xs[1])?.is_le() {
                xs[0].clone()
            } else {
                xs[1].clone()
            }
        }
        Op::Max => {
            if xs[0].cmp_int(&xs[1])?.is_ge() {
                xs[0].clone()
            } else {
                xs[1].clone()
            }
        }
    })
}

enum Instruction {
    Literal(Val),
    Axis(usize),
    Table(HashSet<Vec<Val>>, usize),
    Apply(Op, usize),
}

struct Program {
    code: Vec<Instruction>,
    depth: usize,
    stack: Vec<Val>,
}

impl Program {
    fn new(e: &V, m: &Model) -> Result<Self> {
        let mut plan = Self {
            code: vec![],
            depth: 0,
            stack: vec![],
        };
        plan.compile(e, m)?;
        Ok(plan)
    }

    fn compile(&mut self, e: &V, m: &Model) -> Result<()> {
        if !e.is_array() {
            self.code.push(Instruction::Literal(Val::from_json(e)?));
            return Ok(());
        }
        let (tag, args) = op(e)?;
        let step = match (tag, args) {
            ("var", [x]) => {
                let i = m
                    .axes
                    .iter()
                    .position(|(k, _)| k == x)
                    .context("missing coordinate")?;
                self.depth = self.depth.max(i + 1);
                Instruction::Axis(i)
            }
            ("table", [cols, rows]) => {
                let cols = array(cols)?;
                for col in cols {
                    self.compile(col, m)?;
                }
                let mut allowed = HashSet::new();
                for r in array(rows)? {
                    let vals = collect(array(r)?.iter().map(Val::from_json))?;
                    allowed.insert(vals);
                }
                Instruction::Table(allowed, cols.len())
            }
            _ => {
                for arg in args {
                    self.compile(arg, m)?;
                }
                Instruction::Apply(Op::parse(tag)?, args.len())
            }
        };
        self.code.push(step);
        Ok(())
    }

    fn run(&mut self, row: &[&Val]) -> Result<Val> {
        let stack = &mut self.stack;
        stack.clear();
        for step in &self.code {
            let v = match step {
                Instruction::Literal(v) => v.clone(),
                Instruction::Axis(i) => row[*i].clone(),
                Instruction::Table(rows, n) => {
                    let start = stack.len() - n;
                    let hit = rows.contains(&stack[start..]);
                    stack.truncate(start);
                    Val::Bool(hit)
                }
                Instruction::Apply(op, n) => {
                    let start = stack.len() - n;
                    let result = apply_val(*op, &stack[start..])?;
                    stack.truncate(start);
                    result
                }
            };
            stack.push(v);
        }
        Ok(stack.pop().unwrap())
    }
}

fn object(m: &Model, indices: &[usize]) -> V {
    V::Object(
        m.axes
            .iter()
            .zip(indices)
            .map(|((k, axis), &idx)| (k.clone(), axis[idx].clone()))
            .collect(),
    )
}

fn flatten_and<'a>(e: &'a V, out: &mut Vec<&'a V>) -> Result<()> {
    if e.is_array() && e[0] == "and" {
        for child in op(e)?.1 {
            flatten_and(child, out)?;
        }
    } else {
        out.push(e);
    }
    Ok(())
}

// Check each conjunct as soon as its last input becomes available. Rejecting
// a prefix skips its whole suffix without changing the order of the survivors.
fn visit(
    e: &V,
    m: &Model,
    mut accept: impl FnMut(&[usize], &[&Val]) -> Result<bool>,
) -> Result<()> {
    fn walk<'a>(
        axes: &'a [Vec<Val>],
        indices: &mut Vec<usize>,
        row: &mut Vec<&'a Val>,
        tests: &mut [Vec<Program>],
        accept: &mut impl FnMut(&[usize], &[&Val]) -> Result<bool>,
    ) -> Result<bool> {
        for test in &mut tests[row.len()] {
            if !test.run(row)?.as_bool() {
                return Ok(false);
            }
        }
        let Some(axis) = axes.get(row.len()) else {
            return accept(indices, row);
        };
        for (idx, x) in axis.iter().enumerate() {
            indices.push(idx);
            row.push(x);
            if walk(axes, indices, row, tests, accept)? {
                return Ok(true);
            }
            row.pop();
            indices.pop();
        }
        Ok(false)
    }
    let typed_axes: Vec<Vec<Val>> = collect(
        m.axes
            .iter()
            .map(|(_, xs)| collect(xs.iter().map(Val::from_json))),
    )?;
    let mut tests = (0..=m.axes.len()).map(|_| vec![]).collect::<Vec<_>>();
    let mut terms = vec![];
    flatten_and(e, &mut terms)?;
    for term in terms {
        let test = Program::new(term, m)?;
        tests[test.depth].push(test);
    }
    walk(
        &typed_axes,
        &mut Vec::with_capacity(m.axes.len()),
        &mut Vec::with_capacity(m.axes.len()),
        &mut tests,
        &mut accept,
    )?;
    Ok(())
}

pub(super) fn support(e: &V, m: &Model) -> Result<Option<V>> {
    let mut first = None;
    visit(e, m, |indices, _| {
        first = Some(object(m, indices));
        Ok(true)
    })?;
    Ok(first)
}

pub(super) fn search(p: &V, m: &Model, q: &str) -> Result<V> {
    if m.kind == Kind::Rational {
        let xs = m.rational.as_ref().unwrap().values()?;
        let first = xs.first().map(fractions::Fraction::pair);
        let other = match q {
            "prove-le" => {
                let bound = fractions::eval(&p["bound"])?;
                xs.iter().find(|x| bound.as_ref().is_none_or(|b| *x > b))
            }
            "min" => xs.iter().min(),
            "max" => xs.iter().max(),
            "unique" | "classify" => xs.get(1),
            _ => None,
        }
        .map(fractions::Fraction::pair);
        let all = if q == "all" {
            xs.iter().map(fractions::Fraction::pair).collect()
        } else {
            vec![]
        };
        return issue(p, q, first, other, xs.len(), all);
    }
    let mut cost = p.get("cost").map(|e| Program::new(e, m)).transpose()?;
    let mut claim = p.get("claim").map(|e| Program::new(e, m)).transpose()?;
    let (mut first, mut other, mut best) = (None, None, None::<Val>);
    let mut count = 0;
    let mut all = vec![];
    visit(&p["where"], m, |indices, row| {
        count += 1;
        if count == 1 {
            first = Some(object(m, indices));
        }
        if q == "one" {
            return Ok(true);
        }
        if count == 2 && matches!(q, "unique" | "classify") {
            other = Some(object(m, indices));
            return Ok(true);
        }
        if q == "all" {
            all.push(object(m, indices));
        }
        if let Some(cost) = &mut cost {
            let v = cost.run(row)?;
            let better = match &best {
                None => true,
                Some(b) => {
                    let ord = v.cmp_int(b)?;
                    if q == "min" { ord.is_lt() } else { ord.is_gt() }
                }
            };
            if better {
                best = Some(v);
                other = Some(object(m, indices));
            }
        }
        if let Some(claim) = &mut claim
            && !claim.run(row)?.as_bool()
        {
            other = Some(object(m, indices));
            return Ok(true);
        }
        Ok(false)
    })?;
    issue(p, q, first, other, count, all)
}

pub(crate) fn issue(
    p: &V,
    q: &str,
    first: Option<V>,
    other: Option<V>,
    count: usize,
    all: Vec<V>,
) -> Result<V> {
    let out = Proposal::new(p, first.clone());
    Ok(match q {
        "one" | "unique" | "min" | "max" if count == 0 => out.refute(j!(["empty"])),
        "one" => out.issue(
            first.clone().unwrap(),
            j!(["member"]),
            j!(["exists", first]),
        ),
        "unique" if count > 1 => out.refute(j!(["two", first, other])),
        "unique" => out.issue(first.unwrap(), j!(["member"]), j!(["unique"])),
        "count" => out.total(j!(count), j!(["count"])),
        "all" => out.total(
            V::Array(all),
            if count > limits::LIST {
                j!(["blocks", limits::LIST])
            } else {
                j!(["extensional"])
            },
        ),
        "classify" => match count {
            0 => out.total(j!("empty"), j!(["empty"])),
            1 => out.total(j!("singleton"), j!(["unique"])),
            _ => out.total(j!("boundedMany"), j!(["two", first, other])),
        },
        "min" | "max" => out.issue(
            other.clone().unwrap(),
            j!(["optimal"]),
            j!(["optimum", other]),
        ),
        _ if other.is_some() => out.refute(j!(["counterexample", other])),
        _ => out.issue(j!(true), j!(["universal"]), j!(["universal"])),
    })
}

#[test]
fn streamed_rows_agree_with_enumeration() -> Result<()> {
    let rule = j!([
        "and",
        ["gt", ["var", "a"], -1],
        [
            "table",
            [["mod", ["var", "a"], 2], ["var", "b"]],
            [[1, "red"], [0, "blue"]]
        ],
        ["implies", ["var", "c"], ["eq", ["var", "b"], "blue"]]
    ]);
    let mut p = j!({"domains":{"a":{"range":[-3,4]},"b":["red","blue"],"c":[false,true]},"where":rule,"ask":"all"});
    let m = Model::new(&p, false)?;
    let expected = cartesian(&m.axes)
        .into_iter()
        .filter(|row| evaluate(&rule, row).unwrap() == true)
        .collect::<Vec<_>>();
    assert_eq!(search(&p, &m, "all")?["answer"], j!(expected));
    assert_eq!(support(&rule, &m)?.as_ref(), expected.first());
    p["ask"] = j!("min");
    p["cost"] = j!(["if", ["var", "c"], ["sub", 0, ["var", "a"]], 42]);
    let best = expected
        .iter()
        .min_by_key(|r| int(&evaluate(&p["cost"], r).unwrap()).unwrap())
        .unwrap();
    assert_eq!(generate::propose(&p)?["answer"], *best);
    p["domains"]["b"] = j!([]);
    p["where"] = j!(true);
    p["ask"] = j!("count");
    p.as_object_mut().unwrap().shift_remove("cost");
    assert_eq!(generate::propose(&p)?["answer"], 0);
    Ok(())
}
