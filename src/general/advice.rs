//! The short forms are narrower than the general language. If one of them
//! refuses a question, look for a question of this language that asks the same.
use super::*;

/// What a short condition on one integer says about `x`. An expression with
/// names stays as it is.
fn long(e: &V, x: &V) -> Option<V> {
    if !e.is_array() {
        return Some(e.clone());
    }
    let all = |xs: &[V]| -> Option<Vec<V>> { xs.iter().map(|e| long(e, x)).collect() };
    Some(match op(e).ok()? {
        ("free", []) => j!(true),
        ("le", [a, b]) if a.is_number() && b.is_number() => j!(["le", ["mul", a, x], b]),
        ("except", [a, b]) => j!(["and", long(a, x)?, ["not", long(b, x)?]]),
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
        _ => e.clone(),
    })
}

/// The same question with a name for each unknown.
fn named(p: &V) -> Option<V> {
    let x = || j!(["var", "x"]);
    let mut out = j!({"domains":null,"where":p["where"]});
    let names = |names: &V, values: V| -> Option<V> {
        let name = |n: &V| Some((n.as_str()?.to_owned(), values.clone()));
        let names = names.as_array()?.iter().map(name);
        Some(V::Object(names.collect::<Option<_>>()?))
    };
    out["domains"] = if let Some(xs) = p.get("integers") {
        names(xs, j!("integer"))?
    } else if let Some(xs) = p.get("booleans") {
        names(xs, j!([false, true]))?
    } else if has(p, "domains") || has(p, "sets") {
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
    for (k, v) in p.as_object()? {
        if !matches!(k.as_str(), "where" | "integers" | "booleans") {
            out[k] = v.clone();
        }
    }
    if let (Some("prove-le"), Some(bound)) = (p["ask"].as_str(), p.get("bound")) {
        out["ask"] = j!("prove");
        out["claim"] = j!(["le", x(), bound]);
        out.as_object_mut()?.remove("bound");
    }
    Some(out)
}

/// Say what to ask instead of a refused question, if there is such a question.
pub(crate) fn advised<T>(p: &V, result: Result<T>) -> Result<T> {
    result.map_err(|e| match named(p).filter(|q| Question::new(q).is_ok()) {
        Some(q) => e.context(format!("this form is too narrow. Ask {q} instead")),
        None => e,
    })
}
