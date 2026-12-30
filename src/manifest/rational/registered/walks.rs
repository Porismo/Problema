//! Walks as a recursion over their first moves: a fact about the walks from a node follows from
//! facts about its targets with one move less. Nietslov reads the first few moves in this form, and
//! all moves of a short walk. The facts about the others are composed here, like the powers of a
//! recurrence.
use super::*;
use crate::walks::{Edge, Graph, Step, Walks, graph, question};

/// A fact about the walks from a node. `Cheapest` is a key: how much more the walk costs than the
/// same number of cheapest moves, times the base, plus the number of the walk. So the least key
/// belongs to the first walk with the least cost. `Dearest` counts down from the dearest move.
#[derive(Clone, Copy)]
enum Fact {
    Count,
    Least,
    Greatest,
    Cheapest,
    Dearest,
}
use Fact::*;

struct Recursion<'a> {
    graph: &'a Graph,
    tables: &'a [Vec<Walks>],
    /// How many of the last moves are composed here.
    composed: usize,
    /// The least and the greatest cost of a move.
    range: (Z, Z),
    /// More than the number of any walk.
    base: Z,
    definitions: serde_json::Map<String, V>,
}

impl<'a> Recursion<'a> {
    /// What some moves with this cost add to a fact.
    fn price(&self, fact: Fact, moves: usize, cost: &Z) -> Z {
        let (low, high) = &self.range;
        match fact {
            Count => Z::zero(),
            Least | Greatest => cost.clone(),
            Cheapest => (cost - low * moves) * &self.base,
            Dearest => (high * moves - cost) * &self.base,
        }
    }

    fn number(&self, fact: Fact, moves: usize, node: usize) -> Z {
        let walks = &self.tables[moves][node];
        let best = match fact {
            Count => return walks.count.clone(),
            Least | Cheapest => &walks.least,
            Greatest | Dearest => &walks.greatest,
        };
        let (cost, number) = best.clone().unwrap_or_default();
        let price = self.price(fact, moves, &cost);
        match fact {
            Cheapest | Dearest => price + number,
            _ => price,
        }
    }

    /// The name of a fact. Its definition uses the facts for one move less.
    fn name(&mut self, fact: Fact, moves: usize, node: usize) -> String {
        let letter = match fact {
            Count => 'n',
            Least => 'l',
            Greatest => 'g',
            Cheapest => 'c',
            Dearest => 'd',
        };
        let name = format!("{letter}{moves}s{node}");
        if self.definitions.contains_key(&name) {
            return name;
        }
        let mut terms = vec![];
        let mut facts = vec![];
        for edge in self.open(moves - 1, node) {
            facts.push((fact, edge.target));
            let price = self.price(fact, 1, &edge.cost);
            terms.push(self.sum(price, &facts, moves - 1));
            facts.pop();
            // Walks that begin with this move come before the walks that begin with a later one.
            if matches!(fact, Cheapest | Dearest) {
                facts.push((Count, edge.target));
            }
        }
        let value = match fact {
            Count => balanced_sum(&terms),
            Greatest => extreme("max", &terms),
            _ => extreme("min", &terms),
        };
        self.definitions.insert(name.clone(), j!({"value":value}));
        name
    }

    /// The sum of a number and of facts for this many moves.
    fn sum(&mut self, mut number: Z, facts: &[(Fact, usize)], moves: usize) -> String {
        let mut terms = vec![];
        for &(fact, node) in facts {
            if moves > self.composed {
                terms.push(self.name(fact, moves, node));
            } else {
                number += self.number(fact, moves, node);
            }
        }
        if terms.is_empty() || !number.is_zero() {
            terms.insert(0, coefficient(&number));
        }
        sum(terms)
    }

    /// The moves from a node after which a walk can still end after `rest` more moves.
    fn open(&self, rest: usize, node: usize) -> Vec<&'a Edge> {
        let table = &self.tables[rest];
        let edges = self.graph.nodes[node].edges.iter();
        edges.filter(|e| !table[e.target].count.is_zero()).collect()
    }

    /// What `value` gives for the move that a walk makes in a step. The walk passes a move if
    /// there are not more walks than its number that begin with this move or an earlier one.
    fn choose(&mut self, step: &Step, rest: usize, value: impl Fn(&Edge) -> Z) -> String {
        let edges = self.open(rest, step.node);
        let mut terms = vec![coefficient(&value(edges[0]))];
        let mut passed = vec![];
        for pair in edges.windows(2) {
            passed.push((Count, pair[0].target));
            let more = value(pair[1]) - value(pair[0]);
            if !more.is_zero() {
                let (more, number) = (coefficient(&more), coefficient(&(&step.number + 1)));
                let passed = self.sum(Z::zero(), &passed, rest);
                terms.push(format!("({more}*min(1,max(0,{number}-({passed}))))"));
            }
        }
        balanced_sum(&terms)
    }

    fn answer(&mut self, query: &V) -> Result<Q> {
        let (tag, numbers) = op(query)?;
        let Some(all) = self.tables.last().map(|t| &t[0]) else {
            // No walk has a negative number of moves.
            return Ok(match tag {
                "count" => expression("0".into()),
                _ => undefined(),
            });
        };
        if tag != "count" && all.count.is_zero() {
            return Ok(undefined());
        }
        let moves = self.tables.len() - 1;
        let (base, unit) = (
            coefficient(&self.base),
            coefficient(&self.graph.denominator),
        );
        let mut fact = |fact| self.sum(Z::zero(), &[(fact, 0)], moves);
        Ok(match (tag, numbers) {
            ("count", _) => expression(fact(Count)),
            ("least", _) => Q(format!("({})", fact(Least)), unit),
            ("greatest", _) => Q(format!("({})", fact(Greatest)), unit),
            ("cheapest", _) => expression(format!("mod({},{base})", fact(Cheapest))),
            ("dearest", _) => expression(format!("mod({},{base})", fact(Dearest))),
            ("cost", [walk]) => {
                let Some(steps) = self.graph.find(self.tables, &int(walk)?) else {
                    return Ok(undefined());
                };
                let (first, last) = steps.split_at(moves - self.composed);
                let mut terms = vec![];
                for (i, step) in first.iter().enumerate() {
                    let cost = self.choose(step, moves - 1 - i, |e| e.cost.clone());
                    terms.push(format!("({cost})"));
                }
                let rest: Z = last.iter().map(|s| &s.edge.cost).sum();
                terms.push(coefficient(&rest));
                Q(format!("({})", sum(terms)), unit)
            }
            ("step", [walk, i]) => {
                let steps = self.graph.find(self.tables, &int(walk)?);
                let steps = steps.unwrap_or_default();
                let Some(i) = int(i)?.to_usize().filter(|i| *i < steps.len()) else {
                    return Ok(undefined());
                };
                expression(self.choose(&steps[i], moves - 1 - i, |e| e.position.into()))
            }
            _ => bail!("unknown query about walks"),
        })
    }
}

/// The least or the greatest of some numbers. Long lists are split into groups.
fn extreme(choose: &str, terms: &[String]) -> String {
    if terms.len() <= 8 {
        return format!("{choose}({})", terms.join(","));
    }
    let parts = terms.chunks(terms.len().div_ceil(4));
    let parts: Vec<_> = parts.map(|t| format!("({})", extreme(choose, t))).collect();
    extreme(choose, &parts)
}

pub(super) fn walks(e: &V) -> Result<Factors> {
    let Some(graph) = graph(e)? else {
        return Ok(Factors::default());
    };
    let tables = graph.tables()?;
    let queries = question(e)?.queries;
    let steps = tables.len().saturating_sub(1);
    let most = graph.nodes.iter().map(|n| n.edges.len()).max();
    let most = most.unwrap_or(0).max(1);
    let costs = graph.nodes.iter().flat_map(|n| &n.edges).map(|e| &e.cost);
    let low = costs.clone().min().cloned().unwrap_or_default();
    let high = costs.max().cloned().unwrap_or_default();
    let digits = Z::from(most).pow(steps.try_into()?).to_string().len();
    let base = Z::from(10).pow(digits.try_into()?);
    let longest = (&base * (&high - &low) * steps).to_string().len();
    // Nietslov holds at most 48 numbers, names and open parentheses at one time. A query takes 4 of
    // them, and a key as many as there are in its definition.
    let levels = 47usize.saturating_sub(4 * queries.len()) / (1 + most * (most + 3) / 2);
    // It evaluates at most 256 groups and functions. A node needs up to 12 of them for each move,
    // and more if numbers have more than 48 digits.
    let levels = levels.min(20 / (graph.nodes.len() * (1 + longest / 48)));
    let mut recursion = Recursion {
        graph: &graph,
        tables: &tables,
        composed: steps.saturating_sub(levels.max(1)),
        range: (low, high),
        base,
        definitions: Default::default(),
    };
    let answers = collect(queries.iter().map(|q| recursion.answer(q)))?;
    let mut out = Factors::from(image_factors(answers)?);
    out.definitions = recursion.definitions;
    Ok(out)
}
