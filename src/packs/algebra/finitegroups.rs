//! Finite Cayley tables. Candidates close under products, while Lean
//! computes components of an undirected Cayley graph.
use super::*;
use fractions::Fraction;

pub const WORDING: &str = "Choose $x from distinct defined element labels, sizes and indicators (1 if true, 0 if false) of finite groups. Cayley tables use zero-based row and column labels. Only isgroup returns a value for a nongroup. Each element or map entry must be a defined label. Kernels and images require a homomorphism.";
pub const OPERATORS: &[&str] = &[
    "finitegroups",
    "cayley",
    "row",
    "isgroup",
    "identity",
    "abelian",
    "center",
    "elements",
    "subgroup",
    "generated",
    "generatedsize",
    "map",
    "homomorphism",
    "kernel",
    "image",
];

fn rows(v: &V) -> Result<&[V]> {
    let ("cayley", rows) = op(v)? else {
        bail!("expected a Cayley table")
    };
    let n = rows.len();
    ensure!(n <= 8, "at most eight rows");
    for row in rows {
        let ("row", cells) = op(row)? else {
            bail!("expected a multiplication row")
        };
        ensure!(cells.len() == n, "expected a square multiplication table");
        ensure!(
            cells
                .iter()
                .all(|x| x.as_u64().is_some_and(|i| i < n as u64)),
            "expected fixed table entries from zero through order minus one"
        );
    }
    Ok(rows)
}

fn rule(e: &V) -> Result<(&V, &[V])> {
    let ("finitegroups", [g, qs @ ..]) = op(e)? else {
        bail!("expected a multiplication table and group queries")
    };
    ensure!(qs.len() <= 8, "at most eight group queries");
    Ok((g, qs))
}

fn column<'a>(v: &'a V, name: &str, n: usize) -> Result<&'a [V]> {
    let (tag, xs) = op(v)?;
    ensure!(tag == name, "expected {name}");
    if name == "map" {
        ensure!(xs.len() == n, "one image per source element");
    } else {
        ensure!(xs.len() <= 8, "at most eight element labels");
    }
    Ok(xs)
}

pub fn table(v: &V) -> Result<Vec<Vec<usize>>> {
    collect(rows(v)?.iter().map(|r| {
        collect(
            op(r)?
                .1
                .iter()
                .map(|x| Ok(x.as_u64().context("expected a label")? as usize)),
        )
    }))
}

pub fn raw(e: &V) -> Result<String> {
    fn compile(v: &V) -> Result<(usize, String)> {
        let a = table(v)?;
        let n = a.len();
        let rs = a
            .iter()
            .map(|r| format!("List.get ({r:?} : List (Fin {n}))"))
            .collect::<Vec<_>>()
            .join(", ");
        Ok((n, format!("(List.get ([{rs}] : List (Fin {n} → Fin {n})))")))
    }
    let (g, qs) = rule(e)?;
    let (n, src) = compile(g)?;
    let mut nodes = 0;
    let mut terms = |v, tag| -> Result<String> {
        let ts = collect(
            column(v, tag, n)?
                .iter()
                .map(|x| fractions::term(x, 1, &mut nodes)),
        )?;
        Ok(format!(
            "(([{}] : List Fraction.Term).map Fraction.Term.eval)",
            ts.join(", ")
        ))
    };
    let mut queries = vec![];
    for q in qs {
        queries.push(match op(q)? {
            ("identity", []) => ".unit".into(),
            (tag @ ("isgroup" | "abelian" | "center"), []) => format!(".{tag}"),
            (tag @ ("subgroup" | "generated" | "generatedsize"), [a]) => {
                format!("(.{tag} (Group.elements {}))", terms(a, "elements")?)
            }
            (tag @ ("homomorphism" | "kernel" | "image"), [t, f]) => {
                let (m, dst) = compile(t)?;
                format!(
                    "(.morphism .{tag} {m} {dst} (Group.mapping {}))",
                    terms(f, "map")?
                )
            }
            _ => bail!("invalid group query"),
        });
    }
    Ok(format!("(Group.solve {n} {src} [{}])", queries.join(", ")))
}

// Read the displayed row and column at their original coordinates,
// interpreting the rational columns without the compiled term language.
pub fn reading(e: &V) -> Result<String> {
    fn operation(v: &V) -> Result<(usize, String)> {
        let rs = rows(v)?;
        let n = rs.len();
        let mut functions = vec![];
        for r in rs {
            let entries = op(r)?
                .1
                .iter()
                .map(V::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            functions.push(format!("(fun j => List.get [{entries}] j)"));
        }
        Ok((
            n,
            format!(
                "(fun x y => List.get ([{}] : List (Fin {n} → Fin {n})) x y)",
                functions.join(", ")
            ),
        ))
    }
    let (g, qs) = rule(e)?;
    let (n, src) = operation(g)?;
    let mut readings = vec![];
    for q in qs {
        readings.push(match op(q)? {
            ("isgroup", []) => ".isgroup".into(),
            ("identity", []) => ".unit".into(),
            ("abelian", []) => ".abelian".into(),
            ("center", []) => ".center".into(),
            (tag @ ("generated" | "generatedsize" | "subgroup"), [a]) => {
                column(a, "elements", n)?;
                format!(
                    "(.{tag} (Group.elements {}))",
                    reference::column(a, "elements")?
                )
            }
            (tag @ ("image" | "kernel" | "homomorphism"), [t, f]) => {
                let (m, dst) = operation(t)?;
                column(f, "map", n)?;
                format!(
                    "(.morphism .{tag} {m} {dst} (Group.mapping {}))",
                    reference::column(f, "map")?
                )
            }
            _ => bail!("invalid group query"),
        });
    }
    Ok(format!(
        "(Group.reading {n} {src} [{}])",
        readings.join(", ")
    ))
}

// Test for a unital associative Latin square. Every element then
// has left and right inverses, and associativity makes them equal.
pub fn identity(g: &[Vec<usize>]) -> Option<usize> {
    let n = g.len();
    let e = (0..n).find(|&e| (0..n).all(|x| g[e][x] == x && g[x][e] == x))?;
    for x in 0..n {
        let mut row = Set::new();
        let mut col = Set::new();
        for y in 0..n {
            if !row.insert(g[x][y])
                || !col.insert(g[y][x])
                || (0..n).any(|z| g[g[x][y]][z] != g[x][g[y][z]])
            {
                return None;
            }
        }
    }
    Some(e)
}

pub fn labels(xs: &[V], n: usize) -> Result<Option<Vec<usize>>> {
    let mut a = vec![];
    for x in xs {
        let Some(Fraction(num, den)) = fractions::eval(x)? else {
            return Ok(None);
        };
        let Some(i) = num.to_usize().filter(|&i| i < n && den.is_one()) else {
            return Ok(None);
        };
        a.push(i);
    }
    Ok(Some(a))
}

fn generate_mask(g: &[Vec<usize>], e: usize, init: u64) -> u64 {
    let mut mask = init | (1u64 << e);
    loop {
        let old = mask;
        let mut xs = old;
        while xs != 0 {
            let x = xs.trailing_zeros() as usize;
            xs &= xs - 1;
            let mut ys = old;
            while ys != 0 {
                let y = ys.trailing_zeros() as usize;
                ys &= ys - 1;
                mask |= 1u64 << g[x][y];
            }
        }
        if mask == old {
            return mask;
        }
    }
}

fn scalar(i: usize) -> Option<Fraction> {
    Some(Fraction(Z::from(i), Z::one()))
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let (source, qs) = rule(e)?;
    let g = table(source)?;
    let n = g.len();
    let unit = identity(&g);
    let mut out = vec![];
    for q in qs {
        let (tag, args) = op(q)?;
        if let ("isgroup", []) = (tag, args) {
            out.push(scalar(usize::from(unit.is_some())));
            continue;
        }
        let Some(e) = unit else { continue };
        match (tag, args) {
            ("identity", []) => out.push(scalar(e)),
            ("abelian" | "center", []) => {
                let center = (0..n).filter(|&x| (0..n).all(|y| g[x][y] == g[y][x]));
                if tag == "center" {
                    out.extend(center.map(scalar));
                } else {
                    out.push(scalar(usize::from(center.count() == n)));
                }
            }
            ("generated" | "generatedsize" | "subgroup", [a]) => {
                let Some(xs) = labels(column(a, "elements", n)?, n)? else {
                    if tag != "generated" {
                        out.push(None);
                    }
                    continue;
                };
                let s_mask = xs.into_iter().fold(0u64, |m, x| m | (1u64 << x));
                if tag == "subgroup" {
                    let mut closed = s_mask & (1u64 << e) != 0;
                    if closed {
                        let mut x_bits = s_mask;
                        'check: while x_bits != 0 {
                            let x = x_bits.trailing_zeros() as usize;
                            x_bits &= x_bits - 1;
                            let mut has_inv = false;
                            let mut y_bits = s_mask;
                            while y_bits != 0 {
                                let y = y_bits.trailing_zeros() as usize;
                                y_bits &= y_bits - 1;
                                let p = g[x][y];
                                if s_mask & (1u64 << p) == 0 {
                                    closed = false;
                                    break 'check;
                                }
                                if p == e {
                                    has_inv = true;
                                }
                            }
                            if !has_inv {
                                closed = false;
                                break;
                            }
                        }
                    }
                    out.push(scalar(usize::from(closed)));
                } else {
                    let mut subgroup = generate_mask(&g, e, s_mask);
                    if tag == "generated" {
                        while subgroup != 0 {
                            let i = subgroup.trailing_zeros() as usize;
                            subgroup &= subgroup - 1;
                            out.push(scalar(i));
                        }
                    } else {
                        out.push(scalar(subgroup.count_ones() as usize));
                    }
                }
            }
            ("homomorphism" | "kernel" | "image", [target, map]) => {
                let t = table(target)?;
                let Some(u) = identity(&t) else { continue };
                let Some(f) = labels(column(map, "map", n)?, t.len())? else {
                    continue;
                };
                let valid =
                    f[e] == u && (0..n).all(|x| (0..n).all(|y| f[g[x][y]] == t[f[x]][f[y]]));
                if tag == "homomorphism" {
                    out.push(scalar(usize::from(valid)));
                } else if valid && tag == "kernel" {
                    out.extend((0..n).filter(|&x| f[x] == u).map(scalar));
                } else if valid {
                    let mut img = f.into_iter().fold(0u64, |m, y| m | (1u64 << y));
                    while img != 0 {
                        let i = img.trailing_zeros() as usize;
                        img &= img - 1;
                        out.push(scalar(i));
                    }
                }
            }
            _ => bail!("invalid group query"),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests;
