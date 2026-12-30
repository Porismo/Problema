//! The least reserve of a process as one expression. A shortest way into a
//! circuit that can be repeated visits no node twice until it comes back to
//! one of them. The expression goes through all of these ways. The receiver
//! finds out which circuits lose and which way needs least.
use super::*;
use crate::runs::{Query, Step, input};

/// Nietslov reads an expression with at most this many open parentheses.
const LEVELS: usize = 24;

struct Net {
    /// Source, target, take and give of the steps on which a run can go on.
    steps: Vec<(i128, i128, Z, Z)>,
    bytes: usize,
    /// Definitions of the parts, if one expression has too many levels.
    names: Option<serde_json::Map<String, V>>,
}

impl Net {
    // An amount below zero makes every result undefined.
    fn new(steps: &[Step], named: bool) -> Result<Option<Self>> {
        let mut steps = collect(
            steps
                .iter()
                .map(|s| Ok((s.source, s.target, int(s.take)?, int(s.give)?))),
        )?;
        if steps.iter().any(|s| s.2.is_negative() || s.3.is_negative()) {
            return Ok(None);
        }
        // A step to a node that no step leaves is the end of every run.
        loop {
            let sources: Set<_> = steps.iter().map(|s| s.0).collect();
            let before = steps.len();
            steps.retain(|s| sources.contains(&s.1));
            if steps.len() == before {
                return Ok(Some(Self {
                    steps,
                    bytes: 0,
                    names: named.then(Default::default),
                }));
            }
        }
    }

    /// The reserve that a run needs at the node after the steps in `way`. The
    /// `price` of every lost unit is so high that only a circuit without a
    /// loss counts. There is no expression if no step leaves the node.
    fn need(&mut self, price: &Z, way: &mut Vec<usize>, node: i128) -> Result<Option<String>> {
        let mut options = vec![];
        for i in 0..self.steps.len() {
            if self.steps[i].0 != node {
                continue;
            }
            way.push(i);
            let (_, target, take, give) = self.steps[i].clone();
            let circuit = way.iter().position(|&j| self.steps[j].0 == target);
            let option = if let Some(start) = circuit {
                let lost = way[start..].iter().map(|&j| {
                    let (_, _, take, give) = &self.steps[j];
                    format!("({take}-{give})")
                });
                format!("({take}+{price}*max(0,{}))", sum(lost.collect()))
            } else {
                let rest = self.need(price, way, target)?.context("missing step")?;
                format!("(max({rest}+{take}-{give},{take}))")
            };
            way.pop();
            self.bytes += option.len();
            ensure!(
                self.bytes < 1_900_000,
                "too many ways through the steps for a declaration"
            );
            options.push(option);
        }
        let need = match options.len() {
            0 | 1 => options.pop(),
            _ => Some(format!("(min({}))", options.join(","))),
        };
        Ok(need.map(|need| self.name(need)))
    }

    fn name(&mut self, part: String) -> String {
        let Some(names) = &mut self.names else {
            return part;
        };
        let name = format!("w{}", names.len());
        names.insert(name.clone(), j!({"value":part}));
        name
    }
}

/// How many parentheses are open at one time.
fn levels(e: &str) -> usize {
    let (mut open, mut most) = (0usize, 0);
    for c in e.chars() {
        match c {
            '(' => open += 1,
            ')' => open -= 1,
            _ => (),
        }
        most = most.max(open);
    }
    most
}

pub(super) fn runs(e: &V) -> Result<Factors> {
    let out = declare(e, false)?;
    // Nietslov solves more declarations without names than with them.
    if out.factors.iter().all(|f| levels(&f.residual) <= LEVELS) {
        return Ok(out);
    }
    declare(e, true)
}

fn declare(e: &V, named: bool) -> Result<Factors> {
    let (steps, queries) = input(e)?;
    let Some(mut net) = Net::new(&steps, named)? else {
        return Ok(Factors::default());
    };
    // More than a way without a loss can need, and more than it can win back.
    let more = Z::one() + net.steps.iter().map(|s| &s.2).sum::<Z>();
    let price = &more + net.steps.iter().map(|s| &s.3).sum::<Z>();
    let mut out = vec![];
    for q in queries {
        match q {
            Query::Endless(node, n) => {
                let n = int(n)?;
                if n.is_negative() {
                    continue;
                }
                let need = net.need(&(&price + &n), &mut vec![], node)?;
                let test = need.map_or("0".into(), |need| compare("ge", &lit(&n), &need));
                out.push(format!("(x-{test})"));
            }
            Query::Least(node) => {
                // If every circuit loses, the factor is 1 and has no solution.
                if let Some(need) = net.need(&price, &mut vec![], node)? {
                    let defined = compare("gt", &lit(&more), &need);
                    out.push(format!("({defined}*(x-1-{need})+1)"));
                }
            }
        }
    }
    let mut out = Factors::from(out);
    out.definitions = net.names.unwrap_or_default();
    Ok(out)
}
