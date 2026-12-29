//! Listed rational expressions. Each one gives its own value, or none.
use super::*;
use fractions::Fraction;

pub(crate) const WORDING: &str =
    "Choose $x from the distinct defined rational values. Division by zero gives no value.";
pub(crate) const OPERATORS: &[&str] = &["values"];

pub(crate) fn raw(e: &V) -> Result<String> {
    let ("values", xs) = op(e)? else {
        bail!("expected rational values")
    };
    ensure!(xs.len() <= 64, "at most 64 candidate values");
    let mut n = 0;
    let ts = collect(xs.iter().map(|x| fractions::term(x, 1, &mut n)))?.join(", ");
    Ok(format!(
        "(([{ts}] : List Fraction.Term).map Fraction.Term.eval)"
    ))
}

pub(crate) fn reading(e: &V) -> Result<String> {
    let xs = collect(op(e)?.1.iter().map(reference::fraction))?.join(", ");
    Ok(format!("([{xs}] : List (Option Rat))"))
}

pub(crate) fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    collect(op(e)?.1.iter().map(fractions::eval))
}
