//! Walks in a graph whose moves have costs. For every node and every number of moves the untrusted
//! evaluator keeps how many walks there are and which of them cost the least and the most. It never
//! lists the walks.
use super::*;
use fractions::Fraction;
use std::cmp::Ordering;

pub const WORDING: &str = "Choose $x from the distinct defined results about the walks in a graph. Each move names its source, its target and its cost. After the end nodes come the start and the number of moves of a walk. A walk leads from the start to an end node, and each of its moves starts where the one before it ended. Its cost is the sum of their costs. Moves and walks are numbered from zero, and walks are in dictionary order of the numbers of their moves. Count gives the number of walks. Least and greatest give the extreme costs, cheapest and dearest the number of the first walk with such a cost. cost(r) gives the cost of walk r. step(r,i) gives the number in the list of the move that walk r makes after i moves. Every cost must be defined.";
pub const OPERATORS: &[&str] = &[
    "walks", "moves", "move", "ends", "count", "least", "greatest", "cheapest", "dearest", "cost",
    "step",
];

const LISTED: usize = 256;
const QUERIES: usize = 64;
const VISITS: usize = 1 << 16;
/// The size of a node, of the number of walks from a node, of the number of a walk or move, and of a
/// cost over the common denominator.
const BITS: u64 = 4096;

/// The parts of a question. The numbers can still be parameters.
pub struct Question<'a> {
    moves: Vec<[&'a V; 3]>,
    ends: &'a [V],
    start: &'a V,
    steps: &'a V,
    pub queries: &'a [V],
}

pub fn question(e: &V) -> Result<Question<'_>> {
    let ("walks", [moves, ends, start, steps, queries @ ..]) = op(e)? else {
        bail!("expected moves, end nodes, a start, the number of moves of a walk and queries")
    };
    let (("moves", moves), ("ends", ends)) = (op(moves)?, op(ends)?) else {
        bail!("expected a list of moves and then a list of end nodes")
    };
    let moves = collect(moves.iter().map(|m| match op(m)? {
        ("move", [source, target, cost]) => Ok([source, target, cost]),
        _ => bail!("expected a move with a source, a target and a cost"),
    }))?;
    Ok(Question {
        moves,
        ends,
        start,
        steps,
        queries,
    })
}

impl Question<'_> {
    /// About how many entries of a list Lean visits. For each graph it compares all nodes with all
    /// moves and end nodes. For each step it goes through all nodes and moves, once to count the
    /// walks and with the work of two for the least and for the greatest cost. A query about the
    /// greatest cost also turns all prices round. A walk that a query names then leads through the
    /// moves from one node after the other. A query for one of its moves passes the moves before it.
    fn visits(&self, steps: &Z) -> Z {
        let asks = |tags: &[&str]| self.queries.iter().any(|q| tags.iter().any(|t| q[0] == *t));
        let named = |q: &&V| matches!(q[0].as_str(), Some("cost" | "step"));
        let named: Set<_> = (self.queries.iter().filter(named))
            .map(|q| q[1].to_string())
            .collect();
        let least = usize::from(asks(&["least", "cheapest"]));
        let greatest = usize::from(asks(&["greatest", "dearest"]));
        let count = usize::from(asks(&["count", "cost", "step"]));
        let targets = self.moves.iter().map(|m| m[1]);
        let nodes: Set<_> = targets.chain([self.start]).map(V::to_string).collect();
        let mut leaving = Map::new();
        for [source, _, _] in &self.moves {
            *leaving.entry(source.to_string()).or_insert(0) += 1;
        }
        let most = leaving.values().max().unwrap_or(&0);
        let (nodes, moves) = (nodes.len(), self.moves.len());
        let graph = nodes * (3 * moves + self.ends.len());
        let step = (count + 2 * least + 2 * greatest) * (nodes + moves) + named.len() * most;
        let steps = steps.clone().max(Z::zero());
        let before = |q: &V| int(&q[2]).map_or(Z::zero(), |i| i.max(Z::zero()).min(steps.clone()));
        let asked = self.queries.iter().filter(|q| q[0] == "step");
        let passed: Z = asked.map(before).sum();
        let dear = |q: &&V| matches!(q[0].as_str(), Some("greatest" | "dearest"));
        let turned = self.queries.iter().filter(dear).count() * (nodes + moves);
        steps * step + graph + turned + passed
    }

    /// Refuse a question that would keep Lean busy for too long. A proof for all values of a
    /// parameter visits nothing.
    fn check(&self) -> Result<()> {
        ensure!(self.moves.len() <= LISTED, "at most {LISTED} listed moves");
        ensure!(self.ends.len() <= LISTED, "at most {LISTED} end nodes");
        ensure!(
            (1..=QUERIES).contains(&self.queries.len()),
            "expected 1 to {QUERIES} queries"
        );
        if index(self.steps).is_none() {
            let visits = self.visits(&int(self.steps)?);
            ensure!(
                visits <= Z::from(VISITS),
                "too much work: {visits} visits of nodes and moves, and at most {VISITS} are \
                 allowed. Use fewer steps, nodes, moves or queries"
            );
        }
        Ok(())
    }
}

/// Measured: 250 visits take each kernel about 20 ms and 4 MB. That is less than an ordinary
/// question takes, but a question of the general language can add up a thousand of these units.
pub fn cost(e: &V) -> usize {
    let visits = question(e).and_then(|q| Ok(q.visits(&int(q.steps)?)));
    let visits = visits.map_or(0, |v| v.to_usize().unwrap_or(usize::MAX));
    visits.div_ceil(250).max(1)
}

/// An integer or a parameter for Lean.
fn whole(v: &V, what: &str) -> Result<String> {
    if let Some(i) = index(v) {
        return Ok(format!("_p{i}"));
    }
    let n = int(v).with_context(|| format!("{what} is no integer"))?;
    ensure!(n.bits() <= BITS, "{what} is too large");
    Ok(format!("({n} : Int)"))
}

/// A query for Lean. `number` prints an integer.
fn query(q: &V, number: impl Fn(&V, &str) -> Result<String>) -> Result<String> {
    Ok(match op(q)? {
        (tag @ ("count" | "least" | "greatest" | "cheapest" | "dearest"), []) => {
            format!(".{tag}")
        }
        ("cost", [walk]) => format!("(.cost {})", number(walk, "the number of a walk")?),
        ("step", [walk, step]) => format!(
            "(.step {} {})",
            number(walk, "the number of a walk")?,
            number(step, "the number of a step")?
        ),
        _ => bail!(
            "expected count, least, greatest, cheapest, dearest, cost with a walk, or step with \
             a walk and the number of the step"
        ),
    })
}

pub fn raw(e: &V) -> Result<String> {
    let q = question(e)?;
    let mut size = 0;
    let moves = collect(q.moves.iter().map(|[source, target, cost]| {
        let mut n = 0;
        let cost = fractions::term(cost, 1, &mut n)?;
        size += n;
        ensure!(size <= 4 * LISTED, "the costs of the moves are too long");
        let (source, target) = (whole(source, "a node")?, whole(target, "a node")?);
        Ok(format!("⟨{source}, {target}, {cost}.eval⟩"))
    }))?;
    let ends = collect(q.ends.iter().map(|v| whole(v, "a node")))?;
    let start = whole(q.start, "the start")?;
    let steps = whole(q.steps, "the number of moves of a walk")?;
    let queries = collect(q.queries.iter().map(|v| query(v, whole)))?;
    q.check()?;
    Ok(format!(
        "(Walks.solve [{}] [{}] {start} {steps} [{}])",
        moves.join(", "),
        ends.join(", "),
        queries.join(", ")
    ))
}

pub fn reading(e: &V) -> Result<String> {
    let q = question(e)?;
    let moves = collect(q.moves.iter().map(|[source, target, cost]| {
        Ok(format!(
            "⟨{}, {}, {}⟩",
            reference::atom(source)?,
            reference::atom(target)?,
            reference::fraction(cost)?
        ))
    }))?;
    let ends = collect(q.ends.iter().map(reference::atom))?;
    let queries = collect(
        q.queries
            .iter()
            .map(|v| query(v, |n, _| reference::atom(n))),
    )?;
    Ok(format!(
        "(Walks.reading [{}] [{}] {} {} [{}])",
        moves.join(", "),
        ends.join(", "),
        reference::atom(q.start)?,
        reference::atom(q.steps)?,
        queries.join(", ")
    ))
}

/// A move with its place in the list, the place of its target among the nodes of the graph, and
/// its cost as a multiple of the unit.
pub struct Edge {
    pub position: usize,
    pub target: usize,
    pub cost: Z,
}

/// Whether a walk can end here, and the moves that start here.
pub struct Node {
    pub end: bool,
    pub edges: Vec<Edge>,
}

/// The nodes that a walk can reach. The first one is the start. The unit is one divided by the
/// common denominator of all costs.
pub struct Graph {
    pub nodes: Vec<Node>,
    /// No walk has a negative number of moves.
    pub steps: Option<usize>,
    pub denominator: Z,
}

/// The graph of a question. There is none if the cost of a move is undefined.
pub fn graph(e: &V) -> Result<Option<Graph>> {
    let q = question(e)?;
    let mut costs = vec![];
    for [_, _, cost] in &q.moves {
        match fractions::eval(cost)? {
            Some(cost) => costs.push(cost),
            None => return Ok(None),
        }
    }
    let mut denominator = Z::one();
    for c in &costs {
        denominator = denominator.lcm(&c.1);
        ensure!(
            denominator.bits() <= BITS,
            "the common denominator of the costs is too large"
        );
    }
    let mut names = vec![int(q.start)?];
    let mut index: std::collections::HashMap<Z, usize> =
        std::collections::HashMap::from([(names[0].clone(), 0)]);
    for [_, target, _] in &q.moves {
        let target = int(target)?;
        if !index.contains_key(&target) {
            let id = names.len();
            index.insert(target.clone(), id);
            names.push(target);
        }
    }
    let ends: std::collections::HashSet<Z> = collect(q.ends.iter().map(int))?.into_iter().collect();
    let node = |n: &Z| Node {
        end: ends.contains(n),
        edges: vec![],
    };
    let mut nodes: Vec<_> = names.iter().map(node).collect();
    for (position, ([source, target, _], cost)) in q.moves.iter().zip(costs).enumerate() {
        // No walk reaches a source that is neither the start nor a target.
        let s = int(source)?;
        let t = int(target)?;
        if let (Some(&source), Some(&target)) = (index.get(&s), index.get(&t)) {
            let cost = cost.0 * (&denominator / cost.1);
            ensure!(cost.bits() <= BITS, "the cost of a move is too large");
            nodes[source].edges.push(Edge {
                position,
                target,
                cost,
            });
        }
    }
    let steps = int(q.steps)?;
    Ok(Some(Graph {
        nodes,
        steps: match steps.is_negative() {
            true => None,
            false => Some(steps.to_usize().context("too many moves")?),
        },
        denominator,
    }))
}

/// What is known about the walks from one node with a fixed number of moves.
#[derive(Clone, Default)]
pub struct Walks {
    pub count: Z,
    /// The least cost and the number of the first walk that has it.
    pub least: Option<(Z, Z)>,
    /// The greatest cost and the number of the first walk that has it.
    pub greatest: Option<(Z, Z)>,
}

impl Walks {
    /// Add the walks that begin with a move, behind the others.
    fn add(&mut self, edge: &Edge, rest: &Walks) {
        for (best, other, better) in [
            (&mut self.least, &rest.least, Ordering::Less),
            (&mut self.greatest, &rest.greatest, Ordering::Greater),
        ] {
            let Some((cost, number)) = other else {
                continue;
            };
            let cost = cost + &edge.cost;
            if best.as_ref().is_none_or(|(c, _)| cost.cmp(c) == better) {
                *best = Some((cost, number + &self.count));
            }
        }
        self.count += &rest.count;
    }
}

/// One move of a walk. The exporter also needs the node where it starts, and the number of the rest
/// of the walk among all that start there and have as many moves.
pub struct Step<'a> {
    #[allow(dead_code)]
    pub node: usize,
    #[allow(dead_code)]
    pub number: Z,
    pub edge: &'a Edge,
}

impl Graph {
    /// A table for every number of moves from 0 to that of the question. It has one entry for each
    /// node.
    pub fn tables(&self) -> Result<Vec<Vec<Walks>>> {
        let Some(steps) = self.steps else {
            return Ok(vec![]);
        };
        let rest = |node: &Node| match node.end {
            true => Walks {
                count: Z::one(),
                least: Some((Z::zero(), Z::zero())),
                greatest: Some((Z::zero(), Z::zero())),
            },
            false => Walks::default(),
        };
        let mut tables = vec![self.nodes.iter().map(rest).collect::<Vec<_>>()];
        for i in 0..steps {
            let last = &tables[i];
            let next = self.nodes.iter().map(|node| {
                let mut all = Walks::default();
                for edge in &node.edges {
                    all.add(edge, &last[edge.target]);
                }
                ensure!(
                    all.count.bits() <= BITS,
                    "too many walks: their number has more than {BITS} bits. Use fewer steps or \
                     moves"
                );
                Ok(all)
            });
            tables.push(collect(next)?);
        }
        Ok(tables)
    }

    /// Compute only the final table using two ping-pong buffers (O(V) memory)
    /// when no query needs intermediate step tables for walk unranking.
    pub fn final_walks(&self) -> Result<Walks> {
        let Some(steps) = self.steps else {
            return Ok(Walks::default());
        };
        let mut prev: Vec<Walks> = self
            .nodes
            .iter()
            .map(|node| match node.end {
                true => Walks {
                    count: Z::one(),
                    least: Some((Z::zero(), Z::zero())),
                    greatest: Some((Z::zero(), Z::zero())),
                },
                false => Walks::default(),
            })
            .collect();
        let mut next: Vec<Walks> = vec![Walks::default(); self.nodes.len()];
        for _ in 0..steps {
            for (slot, node) in next.iter_mut().zip(&self.nodes) {
                let mut all = Walks::default();
                for edge in &node.edges {
                    all.add(edge, &prev[edge.target]);
                }
                ensure!(
                    all.count.bits() <= BITS,
                    "too many walks: their number has more than {BITS} bits. Use fewer steps or \
                     moves"
                );
                *slot = all;
            }
            std::mem::swap(&mut prev, &mut next);
        }
        Ok(prev.into_iter().next().unwrap_or_default())
    }

    /// The steps of the walk with this number, if there is one. The walks with the same beginning
    /// follow each other, so the counts of the moves before it say which move is next.
    pub fn find(&self, tables: &[Vec<Walks>], number: &Z) -> Option<Vec<Step<'_>>> {
        let (all, rest) = tables.split_last()?;
        if number.is_negative() || *number >= all[0].count {
            return None;
        }
        let (mut node, mut number) = (0, number.clone());
        let mut walk = vec![];
        for table in rest.iter().rev() {
            let mut left = number.clone();
            let edge = self.nodes[node].edges.iter().find(|e| {
                let count = &table[e.target].count;
                let here = left < *count;
                if !here {
                    left -= count;
                }
                here
            })?;
            walk.push(Step { node, number, edge });
            (node, number) = (edge.target, left);
        }
        Some(walk)
    }
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let Some(graph) = graph(e)? else {
        return Ok(vec![]);
    };
    let q_parsed = question(e)?;
    let needs_tables = q_parsed
        .queries
        .iter()
        .any(|q| matches!(op(q), Ok(("cost" | "step", _))));
    let tables = if needs_tables {
        Some(graph.tables()?)
    } else {
        None
    };
    let all = match &tables {
        Some(t) => t.last().map(|r| r[0].clone()).unwrap_or_default(),
        None => graph.final_walks()?,
    };
    let cost = |n: Z| Fraction::new(n, graph.denominator.clone());
    let whole = |n: Z| Some(Fraction(n, Z::one()));
    let mut walk_cache: Map<Z, Option<(Vec<usize>, Z)>> = Map::new();
    let mut out = Vec::with_capacity(q_parsed.queries.len());
    for q in q_parsed.queries {
        let val = match op(q)? {
            ("count", _) => whole(all.count.clone()),
            ("least", _) => all.least.clone().and_then(|(n, _)| cost(n)),
            ("greatest", _) => all.greatest.clone().and_then(|(n, _)| cost(n)),
            ("cheapest", _) => all.least.clone().and_then(|(_, i)| whole(i)),
            ("dearest", _) => all.greatest.clone().and_then(|(_, i)| whole(i)),
            ("cost", [r]) => {
                let rank = int(r)?;
                let entry = walk_cache.entry(rank.clone()).or_insert_with(|| {
                    graph.find(tables.as_deref().unwrap(), &rank).map(|w| {
                        let total: Z = w.iter().map(|s| &s.edge.cost).sum();
                        let pos: Vec<usize> = w.into_iter().map(|s| s.edge.position).collect();
                        (pos, total)
                    })
                });
                entry.as_ref().and_then(|(_, total)| cost(total.clone()))
            }
            ("step", [r, i]) => {
                let rank = int(r)?;
                let place = int(i)?.to_usize();
                let entry = walk_cache.entry(rank.clone()).or_insert_with(|| {
                    graph.find(tables.as_deref().unwrap(), &rank).map(|w| {
                        let total: Z = w.iter().map(|s| &s.edge.cost).sum();
                        let pos: Vec<usize> = w.into_iter().map(|s| s.edge.position).collect();
                        (pos, total)
                    })
                });
                entry
                    .as_ref()
                    .and_then(|(pos, _)| pos.get(place?).copied())
                    .and_then(|position| whole(position.into()))
            }
            _ => bail!("unknown query about walks"),
        };
        out.push(val);
    }
    Ok(out)
}

pub fn check_size(e: &V) -> Result<()> {
    if let Some(graph) = graph(e)? {
        graph.final_walks()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::{certify, example, reject_lean};

    /// Numbers that look random and are the same in every run.
    struct Draw(u64);
    impl Draw {
        fn below(&mut self, n: u64) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (self.0 >> 33) % n
        }
    }

    /// A small graph: its moves with their costs in sixths, its end nodes, the start and the steps.
    type Small = (Vec<(i64, i64, i64)>, Vec<i64>, i64, u32);

    fn small(draw: &mut Draw) -> Small {
        let nodes = 1 + draw.below(3);
        let node = |draw: &mut Draw| 2 * draw.below(nodes) as i64 - 1;
        let moves = (0..draw.below(8))
            .map(|_| (node(draw), node(draw), draw.below(13) as i64 - 6))
            .collect();
        let ends = (0..draw.below(4)).map(|_| node(draw)).collect();
        (moves, ends, node(draw), draw.below(5) as u32)
    }

    /// All walks in order: try every list of positions.
    fn listed((moves, ends, start, steps): &Small) -> Vec<(Vec<usize>, i64)> {
        let walk = |code: usize| {
            let digit = |i| code / moves.len().pow(i) % moves.len();
            let walk: Vec<_> = (0..*steps).rev().map(digit).collect();
            let (mut node, mut cost) = (*start, 0);
            for &position in &walk {
                let (source, target, more) = moves[position];
                if source != node {
                    return None;
                }
                (node, cost) = (target, cost + more);
            }
            ends.contains(&node).then_some((walk, cost))
        };
        (0..moves.len().pow(*steps)).filter_map(walk).collect()
    }

    fn asked((moves, ends, start, steps): &Small, queries: &[V]) -> V {
        let moves = moves
            .iter()
            .map(|(a, b, c)| j!(["move", a, b, ["div", c, 6]]));
        let moves: Vec<_> = [j!("moves")].into_iter().chain(moves).collect();
        let ends: Vec<_> = [j!("ends")]
            .into_iter()
            .chain(ends.iter().map(|n| j!(n)))
            .collect();
        let mut e = vec![j!("walks"), j!(moves), j!(ends), j!(start), j!(steps)];
        e.extend_from_slice(queries);
        j!(e)
    }

    #[test]
    fn direct_enumeration() -> Result<()> {
        let mut draw = Draw(1);
        let mut inhabited = 0;
        for _ in 0..3000 {
            let graph = small(&mut draw);
            let walks = listed(&graph);
            let whole = |n: usize| Some(Fraction(n.into(), Z::one()));
            let cost = |n: i64| Fraction::new(n.into(), 6.into());
            let least = walks.iter().map(|w| w.1).min();
            let greatest = walks.iter().map(|w| w.1).max();
            let first = |cost| walks.iter().position(|w| Some(w.1) == cost).and_then(whole);
            let mut queries = vec![
                (j!(["count"]), whole(walks.len())),
                (j!(["least"]), least.and_then(cost)),
                (j!(["greatest"]), greatest.and_then(cost)),
                (j!(["cheapest"]), first(least)),
                (j!(["dearest"]), first(greatest)),
                (j!(["cost", -1]), None),
                (j!(["step", -1, 0]), None),
            ];
            for r in [0, 1, walks.len() / 2, walks.len().max(1) - 1, walks.len()] {
                let walk = walks.get(r);
                queries.push((j!(["cost", r]), walk.and_then(|w| cost(w.1))));
                queries.push((j!(["step", r, -1]), None));
                for i in 0..=graph.3 as usize {
                    let step = walk.and_then(|w| whole(*w.0.get(i)?));
                    queries.push((j!(["step", r, i]), step));
                }
            }
            inhabited += usize::from(walks.len() > 1);
            let (queries, expected): (Vec<_>, Vec<_>) = queries.into_iter().unzip();
            let e = asked(&graph, &queries);
            raw(&e)?;
            check_size(&e)?;
            assert_eq!(values(&e)?, expected, "{e}");
        }
        assert!(inhabited > 800, "{inhabited}");
        Ok(())
    }

    #[test]
    fn certificates() -> Result<()> {
        let grid = family::expand(&example("walks"))?;
        let mut route = array(&example("general/routing")["domains"]["m"]["from"])?[..5].to_vec();
        let rank = value(Z::from(10).pow(19));
        for q in ["count", "least", "greatest", "cheapest", "dearest"] {
            route.push(j!([q]));
        }
        route.extend([
            j!(["cost", rank]),
            j!(["step", rank, 4]),
            j!(["step", rank, 64]),
        ]);
        let mut undefined = grid[0]["where"].clone();
        undefined[1][1][3] = j!(["div", 1, 0]);
        let mut backwards = grid[0]["where"].clone();
        backwards[4] = j!(-1);
        let mut ps = vec![
            grid[2].clone(),
            grid[17].clone(),
            grid[18].clone(),
            grid[23].clone(),
            j!({"where":route,"ask":"all"}),
            j!({"where":undefined,"ask":"count"}),
            j!({"where":backwards,"ask":"all"}),
        ];
        let mut draw = Draw(2);
        let queries = [
            ["count"],
            ["least"],
            ["greatest"],
            ["cheapest"],
            ["dearest"],
        ];
        let queries: Vec<_> = (queries.iter().map(|q| j!(q)))
            .chain([j!(["cost", 2]), j!(["step", 2, 1])])
            .collect();
        let several = std::iter::repeat_with(|| small(&mut draw)).filter(|g| listed(g).len() > 2);
        let several = several.map(|g| j!({"where":asked(&g, &queries),"ask":"all"}));
        ps.extend(several.take(25));
        let bs = certify(ps.clone())?;
        assert_eq!(bs[0]["answer"], j!([[0, 1]]));
        assert_eq!(bs[1]["refutation"], j!(["two", [3, 1], [2, 1]]));
        assert_eq!(
            bs[2]["answer"],
            j!([[3, 1], [2, 1], [0, 1], [15, 2], [1, 1]])
        );
        assert_eq!(bs[3]["answer"], true);
        let half = 1u64 << 63;
        assert_eq!(
            bs[4]["answer"],
            j!([
                [value(Z::from(half) * 2), 1],
                [64, 1],
                [571, 1],
                [0, 1],
                [half, 1],
                [435, 1],
                [4, 1]
            ])
        );
        assert_eq!(bs[5]["answer"], 0);
        assert_eq!(bs[6]["answer"], j!([[0, 1]]));

        // The least cost is 1. Walks 0 and 1 have the greatest cost, and walk 0 is the first.
        for answer in [
            j!([[3, 1], [2, 1], [0, 1], [15, 2], [1, 2]]),
            j!([[3, 1], [2, 1], [15, 2], [1, 1]]),
        ] {
            let mut forged = bs[2].clone();
            forged["answer"] = answer;
            let c = verify::prepare(&ps[2], forged, Judgment::Validity, 0)?;
            reject_lean(&c.code, &c.targets);
        }
        let c = verify::prepare(&ps[2], bs[2].clone(), Judgment::Fidelity, 0)?;
        for (right, wrong) in [
            ("(4 : Int) [.count", "(3 : Int) [.count"),
            ("[(1 : Int)] (0 : Int)", "[(0 : Int)] (0 : Int)"),
            ("⟨(1 : Int), (0 : Int),", "⟨(1 : Int), (1 : Int),"),
            (".cheapest, .dearest,", ".dearest, .cheapest,"),
        ] {
            let code = c.code.replacen(right, wrong, 1);
            assert_ne!(code, c.code);
            reject_lean(&code, &c.targets);
        }
        Ok(())
    }

    #[test]
    fn names_in_every_place() -> Result<()> {
        let v = |name: &str| j!(["var", name]);
        let moves = j!([
            "moves",
            ["move", v("a"), v("b"), v("c")],
            ["move", 0, 1, 3],
            ["move", 1, 1, v("c")]
        ]);
        let ask = |q: V| j!({"from":["walks",moves,["ends",v("e")],v("s"),v("k"),q]});
        let (cost, step) = (ask(j!(["cost", v("r")])), ask(j!(["step", v("r"), v("i")])));
        let (half, bit) = (j!(["div", 1, 2]), j!({"range":[0,1]}));
        let domains = j!({"a":bit,"b":bit,"c":[half,-2],"e":bit,"s":bit,"k":{"range":[0,2]},
            "r":bit,"i":bit,"x":cost,"y":step});
        // The answers are in the order of the names: `s` changes first and `a` last.
        let mut rows = vec![];
        for mut code in 0..384 {
            let [s, r, k, i, e, c, b, a] = [2, 2, 3, 2, 2, 2, 2, 2].map(|n| {
                let digit = code % n;
                code /= n;
                digit
            });
            let price = [3, -12][c as usize];
            let moves = vec![(a, b, price), (0, 1, 18), (1, 1, price)];
            let walks = listed(&(moves, vec![e], s, k as u32));
            let Some((walk, sum)) = walks.get(r as usize) else {
                continue;
            };
            let Some(y) = walk.get(i as usize) else {
                continue;
            };
            let number = |sixths: i64| match Fraction::new(sixths.into(), 6.into()).unwrap() {
                Fraction(n, d) if d.is_one() => value(&n),
                Fraction(n, d) => j!(["div", value(&n), value(&d)]),
            };
            let (c, x) = (number(price), number(*sum));
            rows.push(j!({"a":a,"b":b,"c":c,"e":e,"s":s,"k":k,"r":r,"i":i,"x":x,"y":y}));
        }
        assert_eq!(rows.len(), 88);
        let done = certify(vec![j!({"domains":domains,"where":true,"ask":"all"})])?;
        assert_eq!(done[0]["answer"], j!(rows));
        Ok(())
    }

    #[test]
    fn invalid_inputs_and_resource_limits() -> Result<()> {
        let count = [j!(["count"])];
        let line = |cost: i64, steps| (vec![(0, 0, cost)], vec![0], 0, steps);
        let good = asked(&line(3, 2), &count);
        raw(&good)?;
        let changed = |at: &[usize], v: V| {
            let mut e = good.clone();
            *at.iter().fold(&mut e, |e, i| &mut e[*i]) = v;
            e
        };
        let long = |tag: &str, item: V, n: usize| {
            let items = std::iter::once(j!(tag)).chain(std::iter::repeat_n(item, n));
            V::Array(items.collect())
        };
        let large = value(Z::from(2).pow(4096));
        let sum = j!(["add", ["add", 1, 2], 3]);
        for (e, message) in [
            (
                j!(["walks", ["moves"]]),
                "expected moves, end nodes, a start",
            ),
            (changed(&[1], j!(["ends", 0])), "expected a list of moves"),
            (changed(&[2], j!(["moves"])), "expected a list of moves"),
            (
                changed(&[1, 1], j!(["move", 0, 0])),
                "expected a move with a source",
            ),
            (
                changed(&[1, 1, 1], j!(["div", 1, 2])),
                "a node is no integer",
            ),
            (changed(&[1, 1, 2], large.clone()), "a node is too large"),
            (changed(&[2, 1], j!("0")), "a node is no integer"),
            (changed(&[3], j!(true)), "the start is no integer"),
            (
                changed(&[4], j!(["neg", 1])),
                "the number of moves of a walk is no integer",
            ),
            (changed(&[5], j!(["median"])), "expected count, least"),
            (changed(&[5], j!(["count", 1])), "expected count, least"),
            (changed(&[5], j!(["cost"])), "expected count, least"),
            (changed(&[5], j!(["step", 0])), "expected count, least"),
            (
                changed(&[5], j!(["cost", large])),
                "the number of a walk is too large",
            ),
            (
                changed(&[5], j!(["step", 0, null])),
                "the number of a step is no integer",
            ),
            (asked(&line(3, 2), &[]), "expected 1 to 64 queries"),
            (
                asked(&line(3, 2), &vec![j!(["count"]); 65]),
                "expected 1 to 64 queries",
            ),
            (
                changed(&[1], long("moves", j!(["move", 0, 0, 1]), 257)),
                "at most 256 listed moves",
            ),
            (
                changed(&[2], long("ends", j!(0), 257)),
                "at most 256 end nodes",
            ),
            (
                changed(&[1], long("moves", j!(["move", 0, 0, sum]), 256)),
                "the costs of the moves are too long",
            ),
            (
                asked(&line(3, 32767), &count),
                "too much work: 65538 visits",
            ),
            (changed(&[4], value(Z::from(2).pow(200))), "too much work"),
            // Every query passes the moves before the one that it asks for.
            (
                asked(&line(3, 10_000), &vec![j!(["step", 0, 9_999]); 64]),
                "too much work: 669940 visits",
            ),
        ] {
            let error = raw(&e).unwrap_err().to_string();
            assert!(error.contains(message), "{message}: {error}");
            assert!(model::Model::new(&j!({"ask":"one","where":e}), false).is_err());
        }

        // The deepest walk that is allowed, and the largest numbers.
        let deepest = asked(&line(3, 32766), &count);
        raw(&deepest)?;
        assert_eq!((cost(&good), cost(&deepest)), (1, 263));
        let last = value(Z::from(2).pow(4096) - 1);
        raw(&changed(&[5], j!(["cost", last])))?;
        // A parameter has no size yet.
        raw(&changed(&[4], param(0)))?;
        reading(&changed(&[4], param(0)))?;

        // Fifty denominators of 30 digits have a common one with more than 4096 bits.
        let mut e = good.clone();
        let costs = (0..50).map(|i| j!(["move", 0, 0, ["div", 1, 10i128.pow(29) + i]]));
        e[1].as_array_mut().unwrap().extend(costs);
        raw(&e)?;
        let error = check_size(&e).unwrap_err().to_string();
        assert!(error.contains("common denominator"), "{error}");

        // Every step doubles the number of walks.
        let double = |steps| asked(&(vec![(0, 0, 1), (0, 0, 2)], vec![0], 0, steps), &count);
        check_size(&double(4095))?;
        let error = check_size(&double(4096)).unwrap_err().to_string();
        assert!(error.contains("too many walks"), "{error}");
        Ok(())
    }
}
