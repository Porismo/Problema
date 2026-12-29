//! The short forms are narrower than the general language. If one of them
//! refuses a question, look for a question of this language that asks the same.
use super::*;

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
        let first = parts.iter().position(|e| family(&e))?;
        let others = parts.iter().enumerate().filter(|(i, _)| *i != first);
        let mut rest: Vec<_> = others
            .map(|(_, e)| match family(&e) {
                true => j!(["exists", {"y":{"from":e}}, ["eq", x(), ["var", "y"]]]),
                false => e.clone(),
            })
            .collect();
        out["where"] = match rest.len() {
            0 => j!(true),
            1 => rest.remove(0),
            _ => {
                rest.insert(0, j!("and"));
                V::Array(rest)
            }
        };
        j!({"x":{"from":parts[first]}})
    };
    for (k, v) in p.as_object()? {
        if !matches!(k.as_str(), "where" | "integers" | "booleans") {
            out[k] = v.clone();
        }
    }
    Some(out)
}

/// What to ask instead, if there is such a question.
pub(crate) fn advice(p: &V) -> Option<String> {
    let q = named(p)?;
    Question::new(&q).ok()?;
    Some(format!("this form is too narrow. Ask {q} instead"))
}
