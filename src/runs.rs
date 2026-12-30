//! Processes with a reserve. The candidate solver repeats the calculation of
//! `Problema.Runs`: it keeps the best known way to every node. A way with more
//! steps than there are nodes contains a circuit that can be repeated forever.
//! It also counts the work, because both kernels have to do the same.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str = "Choose $x from the distinct defined results for the runs of a process with a reserve, which is a nonnegative integer. step(a,b,t,g) leads from node a to node b. It needs a reserve of at least t, takes t away and then adds g. A run takes one step after another and may choose any step that is possible. endless(s,n) is 1 if some run from node s with the reserve n never ends and 0 if every run ends. least(s) is the least reserve from which some run from node s never ends. It is undefined if there is none. A negative amount in a step makes every result undefined, and a negative reserve only its own.";
pub(crate) const OPERATORS: &[&str] = &["runs", "steps", "step", "endless", "least"];

/// The table entries that one calculation may read. A certificate repeats the
/// calculation up to ten times. Lean and Nanoda then need about 25 seconds each.
/// This is enough for `least` with ten nodes, twenty steps and amounts up to
/// 10^6: 25 tests of at most 11 rounds, each with at most 319 entries.
const WORK: usize = 88_000;
/// The table entries that take about as long as an ordinary family.
const ORDINARY: usize = 1 << 9;

/// Two nodes and two amounts. An amount can be a parameter of a template.
pub(crate) struct Step<'a> {
    pub source: i128,
    pub target: i128,
    pub take: &'a V,
    pub give: &'a V,
}

pub(crate) enum Query<'a> {
    Endless(i128, &'a V),
    Least(i128),
}

fn node(v: &V) -> Result<i128> {
    ensure!(
        index(v).is_none(),
        "a proof for all integers needs numbers as nodes, not parameters"
    );
    let wrong = || {
        format!(
            "{} is not a node. Nodes are integers from 0 to 10^30",
            spaced(v)
        )
    };
    small(v)
        .ok()
        .filter(|n| !n.is_negative())
        .with_context(wrong)
}

pub(crate) fn input(e: &V) -> Result<(Vec<Step<'_>>, Vec<Query<'_>>)> {
    let ("runs", [steps, qs @ ..]) = op(e)? else {
        bail!("expected a list of steps and queries")
    };
    let ("steps", steps) = op(steps)? else {
        bail!("expected a list of steps")
    };
    ensure!(steps.len() <= 128, "at most 128 steps");
    ensure!((1..=16).contains(&qs.len()), "expected 1 to 16 queries");
    let steps = collect(steps.iter().map(|s| {
        let ("step", [source, target, take, give]) = op(s)? else {
            bail!("expected a step with two nodes and the amounts that it takes and gives")
        };
        integer(take)?;
        integer(give)?;
        Ok(Step {
            source: node(source)?,
            target: node(target)?,
            take,
            give,
        })
    }))?;
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("endless", [s, n]) => {
                integer(n)?;
                Query::Endless(node(s)?, n)
            }
            ("least", [s]) => Query::Least(node(s)?),
            _ => bail!("expected endless with a node and a reserve, or least with a node"),
        })
    }))?;
    Ok((steps, queries))
}

pub(crate) fn raw(e: &V) -> Result<String> {
    let (steps, queries) = input(e)?;
    let steps = collect(steps.iter().map(|s| {
        Ok(format!(
            "Runs.step {} {} {} {}",
            s.source,
            s.target,
            number(s.take)?,
            number(s.give)?
        ))
    }))?;
    let queries = collect(queries.iter().map(|q| {
        Ok(match q {
            Query::Endless(s, n) => format!(".endless {s} (Runs.amount {})", number(n)?),
            Query::Least(s) => format!(".least {s}"),
        })
    }))?;
    Ok(format!(
        "(Runs.solve [{}] [{}])",
        steps.join(", "),
        queries.join(", ")
    ))
}

// Read the question a second time, without the validated steps and queries.
pub(crate) fn reading(e: &V) -> Result<String> {
    let atom = reference::atom;
    let (name, args) = op(e)?;
    let (steps, queries) = args.split_first().context("missing steps")?;
    ensure!(name == "runs" && steps[0] == "steps", "invalid process");
    let mut rows = vec![];
    for s in &array(steps)?[1..] {
        let [_, a, b, t, g] = array(s)? else {
            bail!("invalid step")
        };
        let (a, b, t, g) = (int(a)?, int(b)?, atom(t)?, atom(g)?);
        rows.push(format!("(Runs.step {a} {b} {t} {g})"));
    }
    let mut asked = vec![];
    for q in queries {
        asked.push(match string(&q[0])? {
            "endless" => {
                let (s, n) = (int(&q[1])?, atom(&q[2])?);
                format!("(Runs.Query.endless {s} (Runs.amount {n}))")
            }
            "least" => format!("(Runs.Query.least {})", int(&q[1])?),
            _ => bail!("invalid query"),
        });
    }
    Ok(format!(
        "(Runs.reading [{}] [{}])",
        rows.join(", "),
        asked.join(", ")
    ))
}

/// The steps as numbers, and the work so far.
struct Net {
    steps: Vec<[i128; 4]>,
    /// How many nodes a step leaves.
    nodes: i128,
    work: usize,
}

impl Net {
    // An amount below zero makes every result undefined.
    fn new(steps: &[Step]) -> Result<Option<Self>> {
        let steps = collect(
            steps
                .iter()
                .map(|s| Ok([s.source, s.target, small(s.take)?, small(s.give)?])),
        )?;
        let sources: Set<_> = steps.iter().map(|s| s[0]).collect();
        let defined = steps.iter().all(|s| s[2] >= 0 && s[3] >= 0);
        Ok(defined.then_some(Self {
            steps,
            nodes: sources.len() as i128,
            work: 0,
        }))
    }

    // The position of a node in the table. The kernels read it from the front.
    fn find(&mut self, table: &[(i128, i128)], node: i128) -> Option<usize> {
        let found = table.iter().position(|x| x.0 == node);
        self.work += found.map_or(table.len(), |i| i + 1);
        found
    }

    // The value unit * n + k says that k steps lead to the reserve n.
    fn endless(&mut self, node: i128, reserve: i128) -> Result<bool> {
        let unit = self.nodes + 2;
        let mut table = vec![(node, unit * reserve)];
        for _ in 0..=self.nodes {
            let mut changed = false;
            for i in 0..self.steps.len() {
                let [source, target, take, give] = self.steps[i];
                let Some(from) = self.find(&table, source) else {
                    continue;
                };
                let value = table[from].1 - unit * take;
                if value < 0 {
                    continue;
                }
                let value = value + unit * give + 1;
                match self.find(&table, target) {
                    Some(to) if value <= table[to].1 => continue,
                    Some(to) => table[to].1 = value,
                    None => table.push((target, value)),
                }
                if value % unit > self.nodes {
                    return Ok(true);
                }
                changed = true;
            }
            ensure!(
                self.work <= WORK,
                "Lean and Nanoda would need too long for these runs. List the steps in the order \
                 in which a run takes them, ask for fewer results, or use fewer steps or smaller \
                 amounts"
            );
            if !changed {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Halve the numbers below nodes * (the largest amount that a step takes).
    fn least(&mut self, node: i128) -> Result<Option<i128>> {
        let largest = self.steps.iter().map(|s| s[2]).max().unwrap_or(0);
        let digits = (self.nodes * largest).checked_ilog2().unwrap_or(0) + 1;
        if !self.endless(node, (1 << digits) - 1)? {
            return Ok(None);
        }
        let mut least = 0;
        for digit in (0..digits).rev() {
            let next = least + (1 << digit);
            if !self.endless(node, next - 1)? {
                least = next;
            }
        }
        Ok(Some(least))
    }
}

/// The results, and the table entries that the calculation reads.
fn solve(e: &V) -> Result<(Vec<Option<i128>>, usize)> {
    let (steps, queries) = input(e)?;
    let Some(mut net) = Net::new(&steps)? else {
        return Ok((vec![None; queries.len()], 0));
    };
    let results = collect(queries.iter().map(|q| match *q {
        Query::Endless(node, n) => match small(n)? {
            n if n < 0 => Ok(None),
            n => Ok(Some(net.endless(node, n)?.into())),
        },
        Query::Least(node) => net.least(node),
    }))?;
    Ok((results, net.work))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let scalar = |n: i128| Fraction(n.into(), Z::one());
    Ok(solve(e)?.0.into_iter().map(|n| n.map(scalar)).collect())
}

pub(crate) fn check_size(e: &V) -> Result<()> {
    solve(e).map(|_| ())
}

/// The work in units of an ordinary family.
pub(crate) fn cost(e: &V) -> usize {
    solve(e).map_or(1, |(_, work)| 1 + work / ORDINARY)
}

#[cfg(test)]
mod tests;
