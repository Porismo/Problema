//! The controlled English of a general question, as in `Problema/Phrase.lean`.
//! Lean reads the text again and compares the two questions.
use super::*;
use language::INFIX;

/// What holds for every question.
const FIRST: &str = "Choose a value for each name. A name takes each value once and leaves out what has no value. An expression has no value if a part that it needs has none. One part can decide \"and\", \"or\" or \"implies\". Then the other parts need no value. A condition without a value does not hold.";
/// What a reader has to know about an operator. `least` stands for a question
/// about a least or a greatest value, `range` for the values `a..b`, `subsets`
/// and `members` for all subsets of something and the members of a set.
const NOTES: [(&str, &str); 14] = [
    ("div", "A division by 0 has no value."),
    (
        "mod",
        "A remainder, mod, is at least 0. It needs integers and a divisor other than 0.",
    ),
    (
        "pow",
        "A power needs an integer as its exponent. 0 to the power 0 is 1, and 0 has no negative powers.",
    ),
    (
        "when",
        "when(c, e) is e if c is true. Otherwise it has no value.",
    ),
    (
        "least",
        "A least or a greatest value leaves out what has no value.",
    ),
    (
        "set",
        "A set has each of its members once, in no particular order. It has no value if one of its members has none.",
    ),
    (
        "in",
        "in(e, s) is true if e is a member of s. With more parts before s, their tuple is the member.",
    ),
    ("size", "size(s) is the number of members of s."),
    (
        "subset",
        "subset(s, t) is true if every member of s is a member of t.",
    ),
    (
        "difference",
        "difference(s, t) has the members of s that are no members of t.",
    ),
    (
        "subsets",
        "The subsets of A are all sets with members from A, also the empty set. A x B stands for the tuples with one part from A and one from B.",
    ),
    (
        "members",
        "A name that ranges over the members of a set without a value has no values.",
    ),
    (
        "range",
        "a..b stands for the integers from a to b. It is empty if a or b has no value.",
    ),
    (
        "answer",
        "answer(...) is the answer to a question: a number, a truth value or the class \"empty\", \"singleton\", \"boundedMany\" or \"unbounded\" of its solutions. If the question says Minimize or Maximize, the answer is the least or the greatest value itself, not the solution that has it. In the question, \"$n\" in quotation marks stands for the integer that $n takes outside the question. The answer has no value if infinitely many solutions are counted, if there is no least or greatest value or if the question has no meaning.",
    ),
];
const RESULTS: &str = "As a value, a family is its only result. Without exactly one result it has no value. If one of its arguments does not suit it, a family has no results at all.";
const LAWS: [(&str, &str); 9] = [
    ("count", "the number of "),
    ("exists", "there is "),
    ("prove", "every "),
    ("sum", "the sum of "),
    ("product", "the product of "),
    ("min", "the least value of "),
    ("max", "the greatest value of "),
    ("unique", "the value of "),
    ("set", "the set of "),
];

pub(crate) fn begins(text: &str) -> bool {
    text.starts_with(FIRST)
}

fn over(tag: &str) -> &'static str {
    if tag == "unique" {
        " at the only "
    } else {
        " over "
    }
}

fn given(rule: &V) -> Result<String> {
    Ok(if *rule == true {
        String::new()
    } else {
        format!(" with {}", expr(rule)?)
    })
}

fn list(xs: &[V], separator: &str) -> Result<String> {
    Ok(collect(xs.iter().map(expr))?.join(separator))
}

fn names(domains: &V) -> Result<String> {
    let xs = obj(domains)?
        .iter()
        .map(|(n, d)| Ok(format!("${n} in {}", values(d)?)));
    Ok(collect(xs)?.join(", "))
}

/// The text of an expression. A question of the dictionary stands in it as JSON.
fn expr(e: &V) -> Result<String> {
    if !e.is_array() {
        return Ok(spaced(e));
    }
    let (tag, args) = op(e)?;
    Ok(match (tag, args) {
        (_, [d, rule]) if d.is_object() => {
            format!("({}{}{})", law(tag)?, names(d)?, given(rule)?)
        }
        ("prove", [d, rule, e]) if d.is_object() => format!(
            "({}{}{} satisfies {})",
            law(tag)?,
            names(d)?,
            given(rule)?,
            expr(e)?
        ),
        (_, [d, rule, es @ ..]) if d.is_object() => format!(
            "({}{}{}{}{})",
            law(tag)?,
            match es {
                [e] => expr(e)?,
                _ => format!("tuple({})", list(es, ", ")?),
            },
            over(tag),
            names(d)?,
            given(rule)?
        ),
        ("var", [n]) => format!("${}", string(n)?),
        ("table", [cols, rows]) => {
            format!("allowed([{}], {})", list(array(cols)?, ", ")?, spaced(rows))
        }
        _ => match INFIX.iter().find(|(k, _)| *k == tag) {
            Some((_, s)) => format!("({})", list(args, &format!(" {s} "))?),
            None => format!("{tag}({})", list(args, ", ")?),
        },
    })
}

fn law(tag: &str) -> Result<&'static str> {
    let found = LAWS.iter().find(|(k, _)| *k == tag);
    Ok(found.context("unknown question in brackets")?.1)
}

fn values(d: &V) -> Result<String> {
    Ok(match d {
        V::Array(xs) => format!("[{}]", list(xs, ", ")?),
        V::String(s) if s == "integer" => "the integers".into(),
        V::String(s) if s == "rational" => "the rational numbers".into(),
        _ if has(d, "from") => format!("the results of {}", expr(&d["from"])?),
        _ if has(d, "in") => format!("the members of {}", expr(&d["in"])?),
        _ if has(d, "subset") => {
            let axes = array(&d["subset"])?.iter().map(values);
            format!("the subsets of {}", collect(axes)?.join(" x "))
        }
        _ => list(array(&d["range"])?, "..")?,
    })
}

/// The numbers that are compared one after another.
fn costs(cost: &V) -> &[V] {
    match op(cost) {
        Ok(("tuple", xs)) => xs,
        _ => std::slice::from_ref(cost),
    }
}

/// The operators in an expression that has a note about them.
fn operators<'a>(e: &'a V, out: &mut Set<&'a str>) {
    match op(e) {
        Ok(("var", _)) | Err(_) => (),
        Ok((tag, _)) if given::asked(e).is_some() => _ = out.insert(tag),
        Ok((tag, [d, rest @ ..])) if d.is_object() => {
            match tag {
                "min" | "max" => _ = out.insert("least"),
                "set" => _ = out.insert(tag),
                _ => (),
            }
            d.as_object()
                .unwrap()
                .values()
                .for_each(|d| domain_operators(d, out));
            rest.iter().for_each(|x| operators(x, out));
        }
        Ok(("table", [cols, _])) => cols
            .as_array()
            .into_iter()
            .flatten()
            .for_each(|x| operators(x, out)),
        Ok((tag, _)) if fractions::known(tag) => (),
        Ok((tag, args)) => {
            out.insert(tag);
            args.iter().for_each(|x| operators(x, out));
        }
    }
}

fn domain_operators<'a>(d: &'a V, out: &mut Set<&'a str>) {
    if let Some(axes) = d["subset"].as_array() {
        out.insert("subsets");
        return axes.iter().for_each(|d| domain_operators(d, out));
    }
    if has(d, "in") {
        out.insert("members");
        return operators(&d["in"], out);
    }
    if has(d, "range") {
        out.insert("range");
    }
    let xs = d.as_array().or_else(|| d["range"].as_array());
    xs.into_iter().flatten().for_each(|x| operators(x, out));
}

/// The families and the questions of the dictionary in an expression, from left
/// to right.
fn calls<'a>(e: &'a V, out: &mut Vec<&'a V>) {
    match op(e) {
        Ok(("var", _)) | Err(_) => (),
        Ok(_) if given::asked(e).is_some() => out.push(e),
        Ok((_, [d, rest @ ..])) if d.is_object() => {
            let domains = d.as_object().unwrap().values();
            domains.for_each(|d| domain_calls(d, out));
            rest.iter().for_each(|x| calls(x, out));
        }
        Ok(("table", [cols, _])) => cols
            .as_array()
            .into_iter()
            .flatten()
            .for_each(|x| calls(x, out)),
        Ok((tag, _)) if fractions::known(tag) => out.push(e),
        Ok((_, args)) => args.iter().for_each(|x| calls(x, out)),
    }
}

fn domain_calls<'a>(d: &'a V, out: &mut Vec<&'a V>) {
    match d {
        V::Array(xs) => xs.iter().for_each(|x| calls(x, out)),
        _ if has(d, "from") => out.push(&d["from"]),
        _ if has(d, "in") => calls(&d["in"], out),
        _ if has(d, "subset") => {
            let axes = d["subset"].as_array().into_iter().flatten();
            axes.for_each(|d| domain_calls(d, out));
        }
        V::Object(o) => o
            .values()
            .filter_map(V::as_array)
            .flatten()
            .for_each(|x| calls(x, out)),
        _ => (),
    }
}

/// A question of the dictionary for its text. An end of a range such as `"$n"`
/// keeps its quotation marks, because `$n` alone is a name of the question.
fn marked(q: &V) -> V {
    let mut q = q.clone();
    let domains = q.get_mut("domains").and_then(V::as_object_mut);
    for d in domains.into_iter().flat_map(|o| o.values_mut()) {
        let ends = d.get_mut("range").and_then(V::as_array_mut);
        for end in ends.into_iter().flatten().filter(|end| end.is_string()) {
            *end = V::String(end.to_string());
        }
    }
    q
}

/// The text of a valid general question.
pub(crate) fn write(p: &V) -> Result<String> {
    let mut lines = vec![FIRST.to_owned()];
    let domains = sorted(&p["domains"])?;
    let mut found = Set::new();
    domains
        .iter()
        .for_each(|n| domain_operators(&p["domains"][*n], &mut found));
    let costs_and_claim = ["cost", "claim"].iter().filter(|k| has(p, k));
    for e in costs_and_claim
        .flat_map(|k| costs(&p[*k]))
        .chain([&p["where"]])
    {
        operators(e, &mut found);
    }
    lines.extend(
        NOTES
            .iter()
            .filter(|(tag, _)| found.contains(tag))
            .map(|(_, note)| (*note).to_owned()),
    );
    let mut used = vec![];
    domains
        .iter()
        .for_each(|n| domain_calls(&p["domains"][*n], &mut used));
    calls(&p["where"], &mut used);
    if has(p, "cost") {
        costs(&p["cost"]).iter().for_each(|x| calls(x, &mut used));
    }
    if has(p, "claim") {
        calls(&p["claim"], &mut used);
    }
    let mut seen = Set::new();
    let (questions, used): (Vec<_>, Vec<_>) =
        used.into_iter().partition(|e| given::asked(e).is_some());
    for e in used {
        let line = fragments::form(e)
            .context("a family without a description")?
            .wording;
        if seen.insert(line) {
            let results = format!("The results of {}(...) are ", op(e)?.0);
            lines.push(
                line.replace("Choose $x from ", &results)
                    .replace("$x", "the result"),
            );
        }
    }
    if !seen.is_empty() {
        lines.push(RESULTS.into());
    }
    let mut seen = Set::new();
    for q in questions.into_iter().filter_map(given::asked) {
        let text = language::wording(&marked(q))?.replace('\n', "\n  ");
        let text = format!("answer({}) answers this question:\n  {text}", spaced(q));
        if seen.insert(text.clone()) {
            lines.push(text);
        }
    }
    for name in domains {
        lines.push(format!(
            "Let ${name} range over {}.",
            values(&p["domains"][name])?
        ));
    }
    lines.push(format!("Require {}.", expr(&p["where"])?));
    lines.push(match string(&p["ask"])? {
        q @ ("min" | "max") => {
            let xs = costs(&p["cost"]);
            format!(
                "{} {} over the solutions where {} defined.",
                if q == "min" { "Minimize" } else { "Maximize" },
                list(xs, ", then ")?,
                if xs.len() > 1 { "they are" } else { "it is" }
            )
        }
        "prove" => format!("Prove {} for every solution.", expr(&p["claim"])?),
        q => language::question(q)?.into(),
    });
    Ok(lines.join("\n"))
}

struct Text<'a>(&'a str);

fn letter(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

impl<'a> Text<'a> {
    fn eat(&mut self, s: &str) -> bool {
        match self.0.strip_prefix(s) {
            Some(rest) => {
                self.0 = rest;
                true
            }
            None => false,
        }
    }

    fn need(&mut self, s: &str) -> Result<()> {
        let near: String = self.0.chars().take(24).collect();
        ensure!(self.eat(s), "expected {s:?} before {near:?}");
        Ok(())
    }

    fn take(&mut self, keep: impl Fn(char) -> bool) -> &'a str {
        let end = self.0.find(|c| !keep(c)).unwrap_or(self.0.len());
        let (word, rest) = self.0.split_at(end);
        self.0 = rest;
        word
    }

    /// Items up to the closing bracket.
    fn items(
        &mut self,
        separator: &str,
        close: &str,
        mut item: impl FnMut(&mut Self) -> Result<V>,
    ) -> Result<Vec<V>> {
        let mut out = vec![];
        while !self.eat(close) {
            if !out.is_empty() {
                self.need(separator)?;
            }
            out.push(item(self)?);
        }
        Ok(out)
    }

    fn json(&mut self, depth: usize) -> Result<V> {
        ensure!(depth <= DEPTH, "wording too deep");
        if self.eat("[") {
            return Ok(V::Array(self.items(", ", "]", |t| t.json(depth + 1))?));
        }
        if self.eat("{") {
            let mut out = j!({});
            while !self.eat("}") {
                if out != j!({}) {
                    self.need(", ")?;
                }
                let key = self.json(depth + 1)?;
                let key = string(&key)?;
                ensure!(!has(&out, key), "repeated name");
                self.need(": ")?;
                out[key] = self.json(depth + 1)?;
            }
            return Ok(out);
        }
        let start = self.0;
        if self.eat("\"") {
            loop {
                self.take(|c| c != '"' && c != '\\');
                if self.eat("\"") {
                    break;
                }
                self.need("\\")?;
                let next = self.0.chars().next().context("unclosed string")?;
                self.0 = &self.0[next.len_utf8()..];
            }
        } else {
            self.eat("-");
            self.take(|c| c.is_ascii_alphanumeric());
        }
        decode(&start[..start.len() - self.0.len()])
    }

    fn expr(&mut self, depth: usize) -> Result<V> {
        ensure!(depth <= DEPTH, "wording too deep");
        if self.eat("$") {
            return Ok(j!(["var", self.take(letter)]));
        }
        if self.eat("(") {
            for (tag, words) in LAWS {
                if self.eat(words) {
                    return self.inner(tag, depth);
                }
            }
            let first = self.expr(depth + 1)?;
            let (tag, symbol) = INFIX
                .iter()
                .map(|(tag, s)| (tag, format!(" {s} ")))
                .find(|(_, s)| self.0.starts_with(s.as_str()))
                .context("expected an operator")?;
            let mut xs = vec![j!(tag), first];
            while !self.eat(")") {
                self.need(&symbol)?;
                xs.push(self.expr(depth + 1)?);
            }
            return Ok(V::Array(xs));
        }
        let word: &str = self.0;
        let end = word.find(|c: char| !c.is_ascii_lowercase());
        let word = &word[..end.unwrap_or(word.len())];
        if word.is_empty() || !self.0[word.len()..].starts_with('(') {
            return self.json(depth);
        }
        self.0 = &self.0[word.len() + 1..];
        if word == "allowed" {
            self.need("[")?;
            let cols = self.items(", ", "]", |t| t.expr(depth + 1))?;
            self.need(", ")?;
            let rows = self.json(depth + 1)?;
            self.need(")")?;
            return Ok(j!(["table", cols, rows]));
        }
        let mut xs = vec![j!(word)];
        xs.extend(self.items(", ", ")", |t| t.expr(depth + 1))?);
        Ok(V::Array(xs))
    }

    fn inner(&mut self, tag: &str, depth: usize) -> Result<V> {
        let plain = tag == "prove" || COUNTING.contains(&tag);
        let mut body = vec![];
        if !plain {
            let e = self.expr(depth + 1)?;
            // The tuple of several expressions.
            body = costs(&e).to_vec();
            self.need(over(tag))?;
        }
        let mut domains = j!({});
        self.need("$")?;
        loop {
            let name = self.take(letter);
            self.need(" in ")?;
            ensure!(!has(&domains, name), "repeated variable");
            domains[name] = self.values(depth + 1)?;
            if !self.eat(", $") {
                break;
            }
        }
        let rule = if self.eat(" with ") {
            self.expr(depth + 1)?
        } else {
            j!(true)
        };
        if tag == "prove" {
            self.need(" satisfies ")?;
            body = vec![self.expr(depth + 1)?];
        }
        self.need(")")?;
        let mut xs = vec![j!(tag), domains, rule];
        xs.extend(body);
        Ok(V::Array(xs))
    }

    fn values(&mut self, depth: usize) -> Result<V> {
        if self.eat("the integers") {
            return Ok(j!("integer"));
        }
        if self.eat("the rational numbers") {
            return Ok(j!("rational"));
        }
        if self.eat("the results of ") {
            return Ok(j!({"from": self.expr(depth)?}));
        }
        if self.eat("the members of ") {
            return Ok(j!({"in": self.expr(depth)?}));
        }
        if self.eat("the subsets of ") {
            ensure!(depth <= DEPTH, "wording too deep");
            let mut axes = vec![self.values(depth + 1)?];
            while self.eat(" x ") {
                axes.push(self.values(depth + 1)?);
            }
            return Ok(j!({"subset": axes}));
        }
        if self.eat("[") {
            return Ok(V::Array(self.items(", ", "]", |t| t.expr(depth))?));
        }
        let a = self.expr(depth)?;
        self.need("..")?;
        Ok(j!({"range": [a, self.expr(depth)?]}))
    }
}

/// Read a text. It has to be exactly what `write` gives for the question.
pub(crate) fn parse(text: &str) -> Result<V> {
    let p = read(text)?;
    ensure!(language::render(&p)? == text, "noncanonical wording");
    Ok(p)
}

pub(super) fn read(text: &str) -> Result<V> {
    ensure!(text.len() <= 4 * limits::BYTES, "wording too large");
    let mut p = j!({"domains": {}});
    let mut rest = Text(text);
    rest.need(FIRST)?;
    rest.need("\n")?;
    while !rest.eat("Require ") {
        if rest.eat("Let $") {
            let name = rest.take(letter);
            rest.need(" range over ")?;
            ensure!(!has(&p["domains"], name), "repeated variable");
            p["domains"][name] = rest.values(1)?;
            rest.need(".\n")?;
        } else {
            // A line about an operator or a family. `write` repeats it for the
            // comparison.
            rest.0 = rest.0.split_once('\n').context("missing rule")?.1;
        }
    }
    p["where"] = rest.expr(1)?;
    rest.need(".\n")?;
    let line = rest.0;
    if rest.eat("Minimize ") || rest.eat("Maximize ") {
        p["ask"] = j!(if line.starts_with("Min") {
            "min"
        } else {
            "max"
        });
        let mut xs = vec![rest.expr(1)?];
        while rest.eat(", then ") {
            xs.push(rest.expr(1)?);
        }
        p["cost"] = if xs.len() == 1 {
            xs.remove(0)
        } else {
            xs.insert(0, j!("tuple"));
            V::Array(xs)
        };
    } else if rest.eat("Prove ") {
        p["ask"] = j!("prove");
        p["claim"] = rest.expr(1)?;
    } else {
        p["ask"] = j!(language::asked(line)?);
    }
    Ok(p)
}

/// Whether a text is the statement of a question.
pub(crate) fn check(p: &V, text: &str) -> Result<()> {
    ensure!(
        write(p)? == text && read(text)? == *p,
        "the statement asks another question"
    );
    Ok(())
}
