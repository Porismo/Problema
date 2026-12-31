//! Answers as values. `["answer", {…}]` stands for the answer to another
//! question. That question gets a certificate of its own, and Lean takes the
//! answer from there, as `Problema/Answers.lean` explains.
use super::search::{Settled, Stop};
use super::*;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;
use std::time::{Duration, Instant};
use verify::Judgment;

/// The number of certificates that one question can use.
const GIVEN: usize = 32;
/// The number of questions that a search can look at.
const TRIES: usize = 256;
/// The time that the searches for their answers can take in all. Each has limits
/// of its own, which differ from form to form.
const TIME: Duration = Duration::from_secs(300);

/// The question in `["answer", {…}]`.
pub(super) fn asked(e: &V) -> Option<&V> {
    match op(e) {
        Ok(("answer", [q])) if q.is_object() => Some(q),
        _ => None,
    }
}

/// The names around a question that it uses as `"$n"`.
pub(super) fn pointers<'a>(q: &'a V, out: &mut Set<&'a str>) {
    match q {
        V::String(s) => out.extend(s.strip_prefix('$')),
        V::Array(xs) => xs.iter().for_each(|x| pointers(x, out)),
        V::Object(o) => o.values().for_each(|x| pointers(x, out)),
        _ => (),
    }
}

/// Write the values of the names into a question. Only integers fit.
fn point(q: &V, values: &[(String, Atom)]) -> Option<V> {
    Some(match q {
        V::String(s) if s.starts_with('$') => match &values.iter().find(|(n, _)| *n == s[1..])?.1 {
            Atom::Number(q) if q.1.is_one() => value(&q.0),
            _ => return None,
        },
        V::Array(xs) => V::Array(xs.iter().map(|x| point(x, values)).collect::<Option<_>>()?),
        V::Object(o) => {
            let xs = o.iter().map(|(k, x)| Some((k.clone(), point(x, values)?)));
            V::Object(xs.collect::<Option<_>>()?)
        }
        _ => q.clone(),
    })
}

/// What the answer to a question is.
pub(super) fn kind(q: &V) -> Result<Type> {
    Ok(match q["ask"].as_str() {
        Some("count" | "min" | "max") => Type::Number,
        Some("prove" | "prove-le") => Type::Truth,
        Some("classify") => Type::Label,
        _ => bail!(
            "an expression can use the answer to a question that asks \"count\", \"min\", \"max\", \"classify\", \"prove\" or \"prove-le\""
        ),
    })
}

/// Compile a question of the dictionary. Lean has to find the same one in its text.
pub(super) fn model(q: &V) -> Result<Model> {
    ensure!(q.to_string().is_ascii(), "expected ASCII names and labels");
    ensure!(
        !wanted(q),
        "a question in this language belongs in brackets, such as [\"count\", {{names}}, rule]"
    );
    let m = Model::new(q, false)?;
    ensure!(
        m.kind != Kind::General,
        "a question in this language belongs in brackets, such as [\"count\", {{names}}, rule]"
    );
    ensure!(
        reference::topic(q).is_some(),
        "Lean has no reading for this family"
    );
    Ok(m)
}

/// Whether a question has a meaning for some values of the names.
pub(super) fn readable(q: &V, values: &[(String, Atom)]) -> bool {
    point(q, values).is_some_and(|q| model(&q).is_ok())
}

/// Why a question cannot be read with 1 for each name around it.
pub(super) fn flaw(q: &V) -> String {
    let mut names = Set::new();
    pointers(q, &mut names);
    let ones: Vec<_> = names
        .into_iter()
        .map(|n| (n.to_owned(), Atom::integer(1)))
        .collect();
    point(q, &ones)
        .and_then(|q| model(&q).err())
        .map_or_else(String::new, |e| format!("{e:#}"))
}

/// The cost of the solution `x`.
fn cost(p: &V, x: &V) -> Result<Fraction> {
    if has(p, "sets") {
        return integer_cost(&logic::sets::Layout::new(p)?.observe(p, x)?["cost"]);
    }
    if has(p, "booleans") {
        let ("weights", ws) = op(&p["cost"])? else {
            bail!("expected weights")
        };
        let names = array(&p["booleans"])?.iter().map(string);
        let mut sum = Z::zero();
        for (name, w) in collect(names)?.into_iter().zip(ws) {
            if x[name] == true {
                sum += int(w)?;
            }
        }
        return Ok(Fraction(sum, Z::one()));
    }
    if has(p, "cost") {
        return integer_cost(&generate::evaluate(&p["cost"], x)?);
    }
    // An integer, or an exact result as a pair.
    if x.is_array() {
        Fraction::read(x)
    } else {
        integer_cost(x)
    }
}

fn integer_cost(x: &V) -> Result<Fraction> {
    Ok(Fraction(int(x)?, Z::one()))
}

/// The answer that a certificate states, if it is a value, and the Lean lemma
/// about it.
fn answer(b: &V) -> Result<(Option<Atom>, &'static str)> {
    let p = &b["problem"];
    let ask = string(&p["ask"])?;
    ensure!(!has(b, "counterexample"), "expected an answer");
    if has(b, "refutation") {
        return Ok(match ask {
            "prove" | "prove-le" => (Some(Atom::Truth(false)), "disprove"),
            "min" => (None, "unbounded"),
            "max" => (None, "unlimited"),
            _ => bail!("expected an answer"),
        });
    }
    let a = &b["answer"];
    Ok(match ask {
        "count" if a == "infinite" => (None, "countless"),
        "count" => (Some(Atom::integer(int(a)?)), "count"),
        "prove" | "prove-le" => (Some(Atom::Truth(true)), "prove"),
        "classify" => (Some(Atom::of(a)?), "classify"),
        "min" => (Some(Atom::Number(cost(p, a)?)), "min"),
        "max" => (Some(Atom::Number(cost(p, a)?)), "max"),
        _ => bail!("expected an answer"),
    })
}

/// A certificate with the text of its question, or why there is none.
#[derive(Debug)]
struct Certificate {
    question: String,
    bundle: std::result::Result<V, String>,
}

impl Certificate {
    /// Search for a certificate.
    fn new(p: &V, question: String) -> Self {
        let find = || {
            let bundle = generate::candidate(p, &model(p)?)?;
            answer(&bundle)?;
            Ok(bundle)
        };
        let bundle = find().map_err(|e: anyhow::Error| format!("in answer({}): {e:#}", spaced(p)));
        Self { question, bundle }
    }
}

/// An expression that needed an answer for these values of the names in it.
#[derive(Debug, PartialEq)]
struct Use {
    question: V,
    names: Vec<(String, Atom)>,
    certificate: usize,
}

/// The certificates that a question needs. Several searches can share them.
#[derive(Debug, Default)]
pub(crate) struct Given {
    certificates: Rc<RefCell<Vec<Certificate>>>,
    by_text: Rc<RefCell<HashMap<String, usize>>>,
    /// The time that the searches for them took.
    pub(super) spent: Rc<Cell<Duration>>,
    /// The number of certificates in a submission. They come first.
    submitted: Cell<usize>,
    uses: RefCell<Vec<Use>>,
}

impl Given {
    /// The same certificates, not used yet.
    pub(super) fn share(&self) -> Self {
        Self {
            certificates: self.certificates.clone(),
            by_text: self.by_text.clone(),
            spent: self.spent.clone(),
            ..Self::default()
        }
    }

    pub(super) fn forget(&self) {
        self.back(0);
    }

    /// The place to which `back` can return.
    pub(super) fn mark(&self) -> usize {
        self.uses.borrow().len()
    }

    /// Forget the uses since `mark`. Lean does not repeat that search.
    pub(super) fn back(&self, mark: usize) {
        self.uses.borrow_mut().truncate(mark);
    }

    /// Take the certificates of a submission. Lean checks them again.
    pub(super) fn submit(&self, bundles: &V) -> Result<()> {
        let bundles = array(bundles)?;
        ensure!(bundles.len() <= GIVEN, "too many given answers");
        let mut out = vec![];
        let mut index = HashMap::with_capacity(bundles.len());
        for b in bundles {
            ensure!(
                !has(b, "provenance"),
                "only the whole certificate has a provenance"
            );
            model(&b["problem"])?;
            answer(b)?;
            let question = b["problem"].to_string();
            index.entry(question.clone()).or_insert(out.len());
            out.push(Certificate {
                question,
                bundle: Ok(b.clone()),
            });
        }
        self.submitted.set(out.len());
        *self.certificates.borrow_mut() = out;
        *self.by_text.borrow_mut() = index;
        self.forget();
        Ok(())
    }

    /// The answer to a question for some values of the names. The first time,
    /// this searches for a certificate. Without one, nothing is settled.
    pub(super) fn answer(&self, q: &V, values: &[(String, Atom)]) -> Settled<Option<Atom>> {
        let Some(filled) = point(q, values) else {
            let q = spaced(q);
            let why = format!("in answer({q}): each \"$n\" stands for an integer");
            return Err(Stop::Open(why));
        };
        let text = filled.to_string();
        let mut certificates = self.certificates.borrow_mut();
        let mut by_text = self.by_text.borrow_mut();
        // The fields of a submitted question can stand in any order.
        let other = |(i, c): (usize, &Certificate)| {
            i < self.submitted.get()
                && c.bundle.as_ref().is_ok_and(|b| b["problem"] == filled)
                && !self.uses.borrow().iter().any(|u| u.certificate == i)
        };
        let place = by_text.get(&text).copied();
        let place = match place.or_else(|| certificates.iter().enumerate().position(other)) {
            Some(i) => {
                let c = &mut certificates[i];
                if let Ok(b) = &mut c.bundle
                    && c.question != text
                {
                    b["problem"] = filled;
                    c.question = text.clone();
                    by_text.insert(text, i);
                }
                i
            }
            None if self.spent.get() > TIME => {
                let e = anyhow::anyhow!(
                    "the answers to {} other questions took more than five minutes to find",
                    certificates.len()
                );
                return Err(Stop::Fail(e));
            }
            None if certificates.len() < TRIES => {
                let start = Instant::now();
                let idx = certificates.len();
                certificates.push(Certificate::new(&filled, text.clone()));
                by_text.insert(text, idx);
                self.spent.set(self.spent.get() + start.elapsed());
                idx
            }
            None => {
                let e = anyhow::anyhow!("this takes the answers to more than {TRIES} questions");
                return Err(Stop::Fail(e));
            }
        };
        let value = match &certificates[place].bundle {
            Ok(bundle) => answer(bundle)?.0,
            Err(why) => return Err(Stop::Open(why.clone())),
        };
        let new = Use {
            question: q.clone(),
            names: values.to_vec(),
            certificate: place,
        };
        let mut uses = self.uses.borrow_mut();
        if !uses.contains(&new) {
            uses.push(new);
        }
        Ok(value)
    }

    /// The Lean text of the certificates that were used or submitted and of the
    /// answers that they prove. Also the names of these answers, the nested
    /// theorem targets to replay in Nanoda, and the certificates.
    pub(super) fn code(&self) -> Result<(String, Vec<String>, Vec<String>, V)> {
        let certificates = self.certificates.borrow();
        let uses = self.uses.borrow();
        let needed: Vec<_> = (0..certificates.len())
            .filter(|i| *i < self.submitted.get() || uses.iter().any(|u| u.certificate == *i))
            .collect();
        ensure!(
            needed.len() <= GIVEN,
            "this takes the answers to more than {GIVEN} questions"
        );
        let bundle = |i: usize| {
            certificates[i]
                .bundle
                .as_ref()
                .map_err(|e| anyhow::anyhow!(e.clone()))
        };
        let (mut code, mut facts, mut targets, mut bundles) =
            (String::new(), vec![], vec![], vec![]);
        for (k, i) in needed.iter().enumerate() {
            let bundle = bundle(*i)?.clone();
            let case = verify::prepare(&bundle["problem"].clone(), bundle, Judgment::All, k)?;
            code += &case.code;
            targets.extend(case.targets);
            targets.extend(case.extra_targets);
            bundles.push(case.bundle);
        }
        for (j, u) in uses.iter().enumerate() {
            let k = needed.iter().position(|i| *i == u.certificate).unwrap();
            let c = &certificates[u.certificate];
            let (value, lemma) = answer(bundle(u.certificate)?)?;
            let refuted = has(bundle(u.certificate)?, "refutation");
            let proof = if refuted {
                format!("(General.Fact.refuted Case{k}.refused.2)")
            } else {
                format!("(General.Fact.valid Case{k}.released.2.1)")
            };
            let proof = match (&value, lemma) {
                (Some(v), "min" | "max") => format!(
                    "(General.Answers.{lemma} (v := {}) {proof} (by decide +kernel))",
                    proof::atom(v)
                ),
                // Lean knows which of the three it is.
                (_, "classify") => format!(
                    "(by first | exact .classify {proof} | exact .classifySize {proof} | exact .classifyInt {proof})"
                ),
                _ => format!("(General.Answers.{lemma} {proof})"),
            };
            code += &format!(
                "noncomputable def given{j} : General.Fact := {} {} {} {} Case{k}.stated {proof}\n",
                if value.is_some() { "fact%" } else { "nothing%" },
                reference::literal(&u.question.to_string()),
                proof::cells(&u.names),
                reference::literal(&c.question),
            );
            facts.push(format!("given{j}"));
        }
        Ok((code, facts, targets, V::Array(bundles)))
    }
}
