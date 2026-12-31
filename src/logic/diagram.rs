//! Reduced ordered decision diagrams. 0 and 1 are terminals. Each application
//! and each residual subproblem is proved once, independent of incoming paths.
use super::*;
use std::collections::HashMap;
use std::fmt::Write;

macro_rules! emit {
    ($d:expr, $($arg:tt)*) => {
        if $d.prove { write!(&mut $d.code, $($arg)*).unwrap() }
    };
}
macro_rules! explain {
    ($d:expr, $($arg:tt)*) => {
        if $d.prove { format!($($arg)*) } else { String::new() }
    };
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Node {
    bit: usize,
    low: Id,
    high: Id,
}

#[derive(Clone)]
struct Stats {
    count: Z,
    best: Option<Z>,
    high: bool,
}

#[inline]
fn pack3(a: usize, b: usize, c: usize) -> u64 {
    ((a as u64) << 32) | ((b as u64) << 16) | (c as u64)
}

#[inline]
fn pack2(a: usize, b: usize) -> u64 {
    ((a as u64) << 32) | (b as u64)
}

pub(super) struct Diagram {
    pub names: Vec<String>,
    layout: Option<sets::Layout>,
    nodes: Vec<Node>,
    unique: HashMap<u64, Id>,
    applications: HashMap<u64, (Id, usize)>,
    cache: HashMap<u64, Stats>,
    weights: Vec<Z>,
    neg: bool,
    optimize: bool,
    pub root: Id,
    pub violation: Option<Id>,
    pub code: String,
    prove: bool,
    positions: Vec<usize>,
    permuted: bool,
}

const BUDGET: usize = 8192;

#[derive(Debug)]
pub struct DiagramLimit(&'static str);

impl std::fmt::Display for DiagramLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "diagram {} limit exceeded", self.0)
    }
}

impl std::error::Error for DiagramLimit {}

impl Diagram {
    fn fork(&mut self, bit: usize, low: Id, high: Id) -> Result<Id> {
        if low == high {
            return Ok(low);
        }
        let key = pack3(bit, low, high);
        if let Some(&id) = self.unique.get(&key) {
            return Ok(id);
        }
        ensure!(self.nodes.len() < BUDGET, DiagramLimit("node"));
        let id = self.nodes.len() + 2;
        self.nodes.push(Node { bit, low, high });
        self.unique.insert(key, id);
        emit!(self, "def d{id} := Logic.fork {bit} d{low} d{high}\n");
        Ok(id)
    }
    fn node(&self, id: Id) -> Option<Node> {
        id.checked_sub(2).map(|k| self.nodes[k])
    }
    fn children(&self, id: Id, bit: usize) -> (Id, Id, String) {
        if let Some(n) = self.node(id).filter(|n| n.bit == bit) {
            (n.low, n.high, explain!(self, "rfl"))
        } else {
            (id, id, explain!(self, "(Logic.skip {bit} d{id})"))
        }
    }
    fn apply(&mut self, args: [Id; 3]) -> Result<(Id, usize)> {
        let [p, a, b] = args;
        let key = pack3(p, a, b);
        if let Some(&hit) = self.applications.get(&key) {
            return Ok(hit);
        }
        let (r, proof) = if p == 0 {
            (b, explain!(self, "Logic.selectFalse d{a} d{b}"))
        } else if p == 1 {
            (a, explain!(self, "Logic.selectTrue d{a} d{b}"))
        } else if a == b {
            (a, explain!(self, "Logic.same d{p} d{a}"))
        } else if a == 1 && b == 0 {
            (p, explain!(self, "Logic.identity d{p}"))
        } else if let Some(Node {
            bit,
            low: 0,
            high: 1,
        }) = self.node(p)
            && limits::ordered_split(
                bit,
                self.node(b).map(|n| n.bit),
                self.node(a).map(|n| n.bit),
            )
        {
            (
                self.fork(bit, b, a)?,
                explain!(self, "Logic.selectBit {bit} d{a} d{b}"),
            )
        } else {
            let i = args
                .iter()
                .filter_map(|&id| self.node(id).map(|n| n.bit))
                .max()
                .unwrap();
            let [(p0, p1, hp), (a0, a1, ha), (b0, b1, hb)] = args.map(|v| self.children(v, i));
            let (l, lo) = self.apply([p0, a0, b0])?;
            let (h, hi) = self.apply([p1, a1, b1])?;
            let r = self.fork(i, l, h)?;
            let (_, _, hr) = self.children(r, i);
            (
                r,
                explain!(
                    self,
                    "@Logic.distribute {i} d{p} d{a} d{b} d{r} d{l} d{h} d{p0} d{p1} d{a0} d{a1} d{b0} d{b1} {hp} {ha} {hb} a{lo} a{hi} {hr}"
                ),
            )
        };
        let idx = self.applications.len();
        ensure!(idx < BUDGET, DiagramLimit("application"));
        emit!(
            self,
            "theorem a{idx} : Logic.mux d{p} d{a} d{b} = d{r} := {proof}\n"
        );
        self.applications.insert(key, (r, idx));
        Ok((r, idx))
    }

    // Proposal and support search never allocate Lean proof strings.
    pub fn build(p: &V) -> Result<Self> {
        Self::construct(p, false)
    }

    pub fn certified(p: &V) -> Result<Self> {
        Self::construct(p, true)
    }

    fn construct(p: &V, prove: bool) -> Result<Self> {
        let sets = layout(p)?;
        let prog = Program::new_with_layout(p, sets.as_ref())?;
        let plan = schedule::Schedule::new(p, &prog);
        let rename = if plan.permuted() { "renameBits " } else { "" };
        let ws = if has(p, "cost") {
            let public = weights_with_layout(p, sets.as_ref())?;
            collect(plan.positions.iter().map(|&i| int(&public[i])))?
        } else {
            vec![]
        };
        let mut d = Self {
            names: prog.names,
            layout: sets,
            nodes: vec![],
            unique: HashMap::new(),
            applications: HashMap::new(),
            cache: HashMap::new(),
            weights: ws,
            neg: p["ask"] == "max",
            optimize: has(p, "cost"),
            root: 0,
            violation: None,
            code: String::new(),
            prove,
            positions: plan.positions.clone(),
            permuted: plan.permuted(),
        };
        if prove {
            d.code = plan.declarations();
            d.code += "def d0 := Logic.const false\ndef d1 := Logic.const true\n";
        }
        let mut ids = vec![0; prog.gates.len()];
        for (i, g) in prog.gates.into_iter().enumerate() {
            if !plan.order.is_empty() && i <= prog.root && prog.root - i < plan.terms.len() - 1 {
                // Omit the old fold, keeping all its input gates.
                if i == prog.root {
                    ids[i] = d.conjunction(&plan, &ids, rename, i)?;
                }
                continue;
            }
            let (id, proof) = match g {
                Gate::Literal(b) | Gate::Guard(_, Some(b)) => (usize::from(b), explain!(d, "rfl")),
                Gate::Guard(_, None) => bail!("symbolic guard in concrete diagram"),
                Gate::Bit(bit) => {
                    let bit = plan.bits[bit];
                    (d.fork(bit, 0, 1)?, explain!(d, "Logic.bit {bit}"))
                }
                Gate::If(x, y, z) => {
                    let (r, t) = d.apply([ids[x], ids[y], ids[z]])?;
                    (r, explain!(d, "Logic.combine e{x} e{y} e{z} a{t}"))
                }
            };
            ids[i] = id;
            emit!(d, "theorem e{i} : {rename}_g{i} = d{id} := {proof}\n");
        }
        d.root = ids[prog.root];
        d.violation = prog.violation.map(|i| ids[i]);
        emit!(
            d,
            "theorem reduced : {rename}rule = d{} := e{}\n",
            d.root,
            prog.root
        );
        if let Some(i) = prog.violation {
            emit!(
                d,
                "theorem bad : {rename}(Logic.mux rule (Logic.mux assertion d0 d1) d0) = d{} := e{i}\n",
                ids[i]
            );
        }
        Ok(d)
    }

    fn conjunction(
        &mut self,
        plan: &schedule::Schedule,
        ids: &[Id],
        rename: &str,
        root: Id,
    ) -> Result<Id> {
        let mut terms = plan.order.iter().rev().map(|&i| plan.terms[i]);
        let last = terms.next().unwrap();
        let mut id = ids[last];
        emit!(
            self,
            "def c0 := {rename}_g{last}\ntheorem ce0 : c0 = d{id} := e{last}\n"
        );
        for (i, x) in terms.enumerate() {
            let (r, t) = self.apply([ids[x], id, 0])?;
            let j = i + 1;
            emit!(
                self,
                "def c{j} := Logic.mux ({rename}_g{x}) c{i} d0\ntheorem ce{j} : c{j} = d{r} := Logic.combine e{x} ce{i} e0 a{t}\n"
            );
            id = r;
        }
        if self.prove {
            let gs = plan
                .terms
                .iter()
                .map(|g| format!("{rename}_g{g}"))
                .collect::<Vec<_>>()
                .join(", ");
            // Select from the remaining gates, leaving the last one in place.
            let j = plan.terms.len() - 1;
            let mut remaining = (0..plan.terms.len()).collect::<Vec<_>>();
            let mut picks = vec![];
            for id in &plan.order[..j] {
                let pos = remaining.binary_search(id).unwrap();
                remaining.remove(pos);
                picks.push(pos);
            }
            emit!(
                self,
                "theorem e{root} : {rename}_g{root} = d{id} := (Logic.schedule [{gs}] {picks:?}).trans ce{j}\n"
            );
        }
        Ok(id)
    }

    // Work on (remaining bits, node), since a shared node can be reached
    // after different numbers of skipped variables.
    fn stats(&mut self, n: usize, id: Id) -> Result<Stats> {
        let key = pack2(n, id);
        if let Some(s) = self.cache.get(&key) {
            return Ok(s.clone());
        }
        let next = self.node(id).map_or(0, |node| node.bit + 1);
        if (!self.optimize || id == 0) && n > next {
            let base = self.stats(next, id)?;
            let s = n - next;
            let count = &base.count << s;
            emit!(
                self,
                "theorem t{n}_{id} : Logic.Tally {n} d{id} {count} := @Logic.skipTally {s} {next} {} d{id} t{next}_{id}\n",
                base.count
            );
            let result = Stats {
                count,
                best: None,
                high: false,
            };
            ensure!(self.cache.len() < BUDGET, DiagramLimit("proof"));
            self.cache.insert(key, result.clone());
            return Ok(result);
        }
        let result = if n == 0 {
            ensure!(id <= 1, "unordered diagram");
            let leaf = if id == 0 { "zero" } else { "unit" };
            emit!(
                self,
                "theorem t0_{id} : Logic.Tally 0 d{id} {id} := Logic.{leaf}\n"
            );
            if self.prove && self.optimize && id == 1 {
                emit!(
                    self,
                    "theorem b0_1 : Logic.Bound 0 d1 w0 {} 0 := Logic.bottom _ _\n",
                    self.neg
                );
            }
            Stats {
                count: Z::from(id),
                best: (self.optimize && id == 1).then(Z::zero),
                high: false,
            }
        } else {
            let i = n - 1;
            let (l, h, split) = self.children(id, i);
            let low = self.stats(i, l)?;
            let high = if l == h {
                low.clone()
            } else {
                self.stats(i, h)?
            };
            let count = &low.count + &high.count;
            emit!(
                self,
                "theorem t{n}_{id} : Logic.Tally {n} d{id} {count} := @Logic.split {i} d{id} d{l} d{h} {} {} {split} t{i}_{l} t{i}_{h}\n",
                low.count,
                high.count
            );
            let mut weight = self
                .weights
                .get(self.names.len() - n)
                .cloned()
                .unwrap_or_default();
            if self.neg {
                weight = -weight;
            }
            let right = high.best.as_ref().map(|x| x + &weight);
            let take = limits::choose_high(low.best.as_ref(), right.as_ref());
            let best = if take { right } else { low.best.clone() };
            if let Some(z) = &best
                && self.prove
                && self.optimize
            {
                let neg = self.neg;
                let branch = |v: &Option<Z>, d: Id, fallback: Z| match v {
                    Some(c) => (c.clone(), format!("b{i}_{d}")),
                    None => (
                        fallback.clone(),
                        format!("(Logic.impossible {i} w{i} {neg} ({fallback}))"),
                    ),
                };
                let (u, lo) = branch(&low.best, l, z.clone());
                let (v, hi) = branch(&high.best, h, z - &weight);
                emit!(
                    self,
                    "theorem b{n}_{id} : Logic.Bound {n} d{id} w{n} {neg} ({z}) := @Logic.bound {i} d{id} d{l} d{h} w{n} {neg} ({z}) ({u}) ({v}) {split} {lo} {hi} (by decide) (by decide)\n"
                );
            }
            Stats {
                count,
                best,
                high: take,
            }
        };
        ensure!(self.cache.len() < BUDGET, DiagramLimit("proof"));
        self.cache.insert(key, result.clone());
        Ok(result)
    }

    pub fn solve(&mut self) -> Result<Z> {
        let n = self.names.len();
        if self.prove && self.optimize {
            if self.permuted {
                let ws = self
                    .weights
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                emit!(self, "def w{n} : List Int := [{ws}]\n");
            } else {
                emit!(self, "def w{n} := weights\n");
            }
            for i in (0..n).rev() {
                emit!(self, "def w{i} := w{}.tail\n", i + 1);
            }
        }
        let root = self.root;
        let s = self.stats(n, root)?;
        self.tally("tally", "rule", "reduced", root, &s.count);
        if let Some(v) = self.violation {
            let c = self.stats(n, v)?.count;
            self.tally(
                "violations",
                "(Logic.mux rule (Logic.mux assertion d0 d1) d0)",
                "bad",
                v,
                &c,
            );
        }
        if let Some(best) = s.best
            && self.prove
            && self.optimize
        {
            let neg = self.neg;
            if self.permuted {
                emit!(
                    self,
                    "theorem costEq (x : Logic.Bits {n}) : Logic.score {n} weights x = Logic.score {n} w{n} (coords.forward x) := by\n  simp only [Logic.score, weights, w{n}, coords, List.headD, List.tail_cons]\n  ac_rfl\n\
                    theorem lower : Logic.Bound {n} rule weights {neg} ({best}) := Logic.Order.bound coords w{n} (coords.agree reduced) costEq b{n}_{root}\n"
                );
            } else {
                emit!(
                    self,
                    "theorem lower : Logic.Bound {n} rule weights {neg} ({best}) := Eq.mpr (congrArg (fun p => Logic.Bound {n} p weights {neg} ({best})) reduced) b{n}_{root}\n"
                );
            }
        }
        Ok(s.count)
    }

    fn tally(&mut self, name: &str, rule: &str, eq: &str, id: Id, count: &Z) {
        if self.permuted {
            let n = self.names.len();
            emit!(
                self,
                "theorem {name} : Logic.Tally {n} {rule} {count} := Logic.Order.tally coords (coords.agree {eq}) t{n}_{id}\n"
            );
        } else {
            let n = self.names.len();
            emit!(
                self,
                "theorem {name} : Logic.Tally {n} {rule} {count} := Eq.mpr (congrArg (fun p => Logic.Tally {n} p {count}) {eq}) t{n}_{id}\n"
            );
        }
    }

    // Expand only satisfying rows, including both values of skipped bits.
    // The independently checked arithmetic count bounds the table.
    pub fn rows(&self, limit: usize) -> Result<Vec<V>> {
        let layout = self.layout.as_ref().context("missing grid")?;
        fn visit(
            d: &Diagram,
            layout: &sets::Layout,
            id: Id,
            i: usize,
            mask: u128,
            out: &mut Vec<V>,
            limit: usize,
        ) -> Result<()> {
            if id == 0 {
                return Ok(());
            }
            ensure!(out.len() < limit, "too many satisfying rows");
            if i == d.names.len() {
                out.push(layout.decode_bits(mask));
                return Ok(());
            }
            let (lo, hi, _) = d.children(id, d.names.len() - 1 - i);
            let bit = 1u128 << d.positions[i];
            visit(d, layout, lo, i + 1, mask, out, limit)?;
            visit(d, layout, hi, i + 1, mask | bit, out, limit)?;
            Ok(())
        }
        let mut rows = vec![];
        visit(self, layout, self.root, 0, 0, &mut rows, limit)?;
        Ok(rows)
    }

    pub fn row(&self, mut id: Id, best: bool) -> Option<V> {
        if id == 0 {
            return None;
        }
        if let Some(l) = &self.layout {
            let mut mask = 0u128;
            for (i, &position) in self.positions.iter().enumerate() {
                let n = self.names.len() - i;
                let (lo, hi, _) = self.children(id, n - 1);
                let b = if best {
                    self.cache[&pack2(n, id)].high
                } else {
                    lo == 0
                };
                if b {
                    mask |= 1u128 << position;
                }
                id = if b { hi } else { lo };
            }
            return Some(l.decode_bits(mask));
        }
        let mut bits = vec![false; self.names.len()];
        for (i, &position) in self.positions.iter().enumerate() {
            let n = self.names.len() - i;
            let (l, h, _) = self.children(id, n - 1);
            let b = if best {
                self.cache[&pack2(n, id)].high
            } else {
                l == 0
            };
            bits[position] = b;
            id = if b { h } else { l };
        }
        Some(V::Object(
            self.names
                .iter()
                .cloned()
                .zip(bits.into_iter().map(V::Bool))
                .collect(),
        ))
    }

    // Serialize only reachable nodes in low-before-high postorder.
    pub fn answer(&self) -> V {
        fn visit(d: &Diagram, id: Id, ids: &mut Map<Id, Id>, nodes: &mut Vec<V>) -> Id {
            if let Some(&v) = ids.get(&id) {
                return v;
            }
            let Some(node) = d.node(id) else { return id };
            let l = visit(d, node.low, ids, nodes);
            let h = visit(d, node.high, ids, nodes);
            let k = nodes.len() + 2;
            let i = d.positions[d.names.len() - 1 - node.bit];
            let name = d
                .layout
                .as_ref()
                .map_or_else(|| j!(d.names[i]), |s| s.labels[i].clone());
            nodes.push(j!([name, l, h]));
            ids.insert(id, k);
            k
        }
        let mut nodes = vec![];
        let root = visit(self, self.root, &mut Map::new(), &mut nodes);
        j!({"root":root,"nodes":nodes})
    }
}
