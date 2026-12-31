//! Orthogonal solids. Rust counts occupied cells and exposed faces on a
//! compressed grid. Lean checks signed box volumes and common endpoints.
use super::*;
use fractions::Fraction;

pub const WORDING: &str = "Choose $x from distinct defined volumes, surface areas and containment indicators (1 if true, 0 if false). A box lists the lower corner then the upper corner in xyz order. Lower faces are included and upper faces excluded. Surface counts cavity walls and omits internal seams. Each query requires every coordinate to be defined.";
pub const OPERATORS: &[&str] = &["solids", "box", "volume", "surface", "contains"];

fn coordinates(xs: &[V], nodes: &mut usize) -> Result<String> {
    Ok(collect(
        xs.iter()
            .map(|x| Ok(format!("{}.eval", fractions::term(x, 1, nodes)?))),
    )?
    .join(" "))
}

// Track the number of signed terms without materializing the expansion.
// Charge products for meets and pairs for squared jumps before replay.
fn shape(e: &V, depth: usize, nodes: &mut usize, boxes: &mut usize) -> Result<(String, usize)> {
    ensure!(depth <= 8, "solid nested too deeply");
    Ok(match op(e)? {
        ("box", xs) if xs.len() == 6 => {
            *boxes += 1;
            ensure!(*boxes <= 8, "at most eight boxes per solid");
            (format!("(Solid.box {})", coordinates(xs, nodes)?), 1)
        }
        (tag @ ("union" | "intersection" | "difference"), [a, b]) => {
            let (left, m) = shape(a, depth + 1, nodes, boxes)?;
            let (right, n) = shape(b, depth + 1, nodes, boxes)?;
            let terms = match tag {
                "union" => m + n + m * n,
                "difference" => m + m * n,
                _ => m * n,
            };
            (format!("(Solid.combine .{tag} {left} {right})"), terms)
        }
        _ => bail!("expected a box or a binary solid operation"),
    })
}

pub fn raw(e: &V) -> Result<String> {
    let ("solids", qs) = op(e)? else {
        bail!("expected solid queries")
    };
    ensure!(qs.len() <= 16, "at most sixteen solid queries");
    let (mut nodes, mut work) = (0, 0);
    let mut queries = vec![];
    for q in qs {
        let (tag, [s, args @ ..]) = op(q)? else {
            bail!("missing solid")
        };
        let (body, n) = shape(s, 1, &mut nodes, &mut 0)?;
        work += if tag == "surface" { n * n } else { n };
        ensure!(work <= 128, "signed box expansion too large");
        queries.push(match (tag, args) {
            ("volume" | "surface", []) => format!("(.{tag} {body})"),
            ("contains", [_, _, _]) => format!(
                "(.contains {body} (Solid.point {}))",
                coordinates(args, &mut nodes)?
            ),
            _ => bail!("invalid solid query"),
        });
    }
    Ok(format!("(Solid.solve [{}])", queries.join(", ")))
}

// Reconstruct the reference expression directly from the decoded wording.
pub fn reading(e: &V) -> Result<String> {
    use reference::fraction;
    fn region(e: &V) -> Result<String> {
        Ok(match op(e)? {
            ("box", [x, y, z, u, v, w]) => format!(
                "(Solid.box {} {} {} {} {} {})",
                fraction(x)?,
                fraction(y)?,
                fraction(z)?,
                fraction(u)?,
                fraction(v)?,
                fraction(w)?
            ),
            ("union", [s, t]) => format!("(Solid.combine .union {} {})", region(s)?, region(t)?),
            ("intersection", [s, t]) => format!(
                "(Solid.combine .intersection {} {})",
                region(s)?,
                region(t)?
            ),
            ("difference", [s, t]) => {
                format!("(Solid.combine .difference {} {})", region(s)?, region(t)?)
            }
            _ => bail!("invalid solid expression"),
        })
    }
    let ("solids", qs) = op(e)? else {
        bail!("missing solid queries")
    };
    let queries = collect(qs.iter().map(|q| {
        Ok(match op(q)? {
            ("volume", [s]) => format!("(.volume {})", region(s)?),
            ("surface", [s]) => format!("(.surface {})", region(s)?),
            ("contains", [s, x, y, z]) => format!(
                "(.contains {} (Solid.point {} {} {}))",
                region(s)?,
                fraction(x)?,
                fraction(y)?,
                fraction(z)?
            ),
            _ => bail!("unknown solid query"),
        })
    }))?;
    Ok(format!("(Solid.reading [{}])", queries.join(", ")))
}

pub enum Shape {
    Block(Box<[Fraction; 6]>),
    Union(Box<Self>, Box<Self>),
    Intersection(Box<Self>, Box<Self>),
    Difference(Box<Self>, Box<Self>),
}

impl Shape {
    pub fn build(e: &V, cuts: &mut [Vec<Fraction>; 3]) -> Result<Option<Self>> {
        let (tag, args) = op(e)?;
        let result = match (tag, args) {
            ("box", [_, _, _, _, _, _]) => {
                let Some(xs) = args
                    .iter()
                    .map(fractions::eval)
                    .collect::<Result<Option<Vec<_>>>>()?
                else {
                    return Ok(None);
                };
                for (i, x) in xs.iter().enumerate() {
                    cuts[i % 3].push(x.clone());
                }
                Self::Block(
                    xs.into_boxed_slice()
                        .try_into()
                        .map_err(|_| anyhow::anyhow!("invalid box"))?,
                )
            }
            ("union" | "intersection" | "difference", [a, b]) => {
                let (Some(a), Some(b)) = (Self::build(a, cuts)?, Self::build(b, cuts)?) else {
                    return Ok(None);
                };
                let combine = match tag {
                    "union" => Self::Union,
                    "intersection" => Self::Intersection,
                    _ => Self::Difference,
                };
                combine(Box::new(a), Box::new(b))
            }
            _ => bail!("unknown solid"),
        };
        Ok(Some(result))
    }

    pub fn contains(&self, p: [&Fraction; 3]) -> bool {
        match self {
            Self::Block(b) => (0..3).all(|i| &b[i] <= p[i] && p[i] < &b[i + 3]),
            Self::Union(s, t) => s.contains(p) || t.contains(p),
            Self::Intersection(s, t) => s.contains(p) && t.contains(p),
            Self::Difference(s, t) => s.contains(p) && !t.contains(p),
        }
    }

    fn rasterize(&self, cuts: &[Vec<Fraction>; 3], nx: usize, ny: usize, nz: usize) -> Vec<bool> {
        let total = nx * ny * nz;
        match self {
            Self::Block(b) => {
                let mut grid = vec![false; total];
                let rx =
                    cuts[0].partition_point(|c| c < &b[0])..cuts[0].partition_point(|c| c < &b[3]);
                let ry =
                    cuts[1].partition_point(|c| c < &b[1])..cuts[1].partition_point(|c| c < &b[4]);
                let rz =
                    cuts[2].partition_point(|c| c < &b[2])..cuts[2].partition_point(|c| c < &b[5]);
                for i in rx {
                    for j in ry.clone() {
                        let base = (i * ny + j) * nz;
                        for k in rz.clone() {
                            grid[base + k] = true;
                        }
                    }
                }
                grid
            }
            Self::Union(s, t) => {
                let mut a = s.rasterize(cuts, nx, ny, nz);
                let b = t.rasterize(cuts, nx, ny, nz);
                for (x, y) in a.iter_mut().zip(b) {
                    *x |= y;
                }
                a
            }
            Self::Intersection(s, t) => {
                let mut a = s.rasterize(cuts, nx, ny, nz);
                let b = t.rasterize(cuts, nx, ny, nz);
                for (x, y) in a.iter_mut().zip(b) {
                    *x &= y;
                }
                a
            }
            Self::Difference(s, t) => {
                let mut a = s.rasterize(cuts, nx, ny, nz);
                let b = t.rasterize(cuts, nx, ny, nz);
                for (x, y) in a.iter_mut().zip(b) {
                    *x &= !y;
                }
                a
            }
        }
    }

    // Clear denominators independently on each axis. Rasterize block index
    // ranges once (zero Fraction comparisons in the 3D loop) and factor the
    // volume/surface sums to O(N^2) BigInt multiplications.
    fn measure(&self, mut cuts: [Vec<Fraction>; 3], surface: bool) -> Result<Option<Fraction>> {
        for xs in &mut cuts {
            xs.sort();
            xs.dedup();
        }
        let den = cuts
            .each_ref()
            .map(|xs| xs.iter().fold(Z::one(), |d, x| d.lcm(&x.1)));
        let [dx, dy, dz] = std::array::from_fn(|i| {
            let scale = |x: &Fraction| &x.0 * (&den[i] / &x.1);
            cuts[i]
                .windows(2)
                .map(|p| scale(&p[1]) - scale(&p[0]))
                .collect::<Vec<_>>()
        });
        let (nx, ny, nz) = (dx.len(), dy.len(), dz.len());
        let occupied = self.rasterize(&cuts, nx, ny, nz);
        let total = if !surface {
            let mut vol = Z::zero();
            for (i, x) in dx.iter().enumerate() {
                let mut slice = Z::zero();
                for (j, y) in dy.iter().enumerate() {
                    let base = (i * ny + j) * nz;
                    let mut strip = Z::zero();
                    for (k, z) in dz.iter().enumerate() {
                        if occupied[base + k] {
                            strip += z;
                        }
                    }
                    if !strip.is_zero() {
                        slice += y * strip;
                    }
                }
                if !slice.is_zero() {
                    vol += x * slice;
                }
            }
            vol
        } else {
            let stride_x = ny * nz;
            let (mut ax, mut ay, mut az) = (Z::zero(), Z::zero(), Z::zero());
            for (i, x_len) in dx.iter().enumerate() {
                let mut y_strip_total = Z::zero();
                let mut z_strip_total = Z::zero();
                for (j, y_len) in dy.iter().enumerate() {
                    let base = i * stride_x + j * nz;
                    let mut x_z = Z::zero();
                    let mut y_z = Z::zero();
                    let mut z_count = 0usize;
                    for (k, z_len) in dz.iter().enumerate() {
                        let idx = base + k;
                        if !occupied[idx] {
                            continue;
                        }
                        if i == 0 || !occupied[idx - stride_x] {
                            x_z += z_len;
                        }
                        if j == 0 || !occupied[idx - nz] {
                            y_z += z_len;
                        }
                        if k == 0 || !occupied[idx - 1] {
                            z_count += 1;
                        }
                    }
                    if !x_z.is_zero() {
                        ax += y_len * x_z;
                    }
                    if !y_z.is_zero() {
                        y_strip_total += y_z;
                    }
                    if z_count > 0 {
                        z_strip_total += y_len * z_count;
                    }
                }
                if !y_strip_total.is_zero() {
                    ay += x_len * y_strip_total;
                }
                if !z_strip_total.is_zero() {
                    az += x_len * z_strip_total;
                }
            }
            (ax * &den[0] + ay * &den[1] + az * &den[2]) * 2
        };
        let v = Fraction::new(total, den.into_iter().product()).context("invalid solid scale")?;
        ensure!(
            v.0.bits() <= 8192 && v.1.bits() <= 8192,
            "solid measure too large"
        );
        Ok(Some(v))
    }
}

pub fn values(e: &V) -> Result<Vec<Option<Fraction>>> {
    let ("solids", qs) = op(e)? else {
        bail!("expected solid queries")
    };
    collect(qs.iter().map(|q| {
        let (tag, [expr, args @ ..]) = op(q)? else {
            bail!("missing solid")
        };
        let mut cuts = Default::default();
        let Some(s) = Shape::build(expr, &mut cuts)? else {
            return Ok(None);
        };
        match (tag, args) {
            ("volume" | "surface", []) => s.measure(cuts, tag == "surface"),
            ("contains", [x, y, z]) => {
                let (Some(a), Some(b), Some(c)) = (
                    fractions::eval(x)?,
                    fractions::eval(y)?,
                    fractions::eval(z)?,
                ) else {
                    return Ok(None);
                };
                Ok(Some(Fraction(
                    (s.contains([&a, &b, &c]) as u8).into(),
                    Z::one(),
                )))
            }
            _ => bail!("invalid solid query"),
        }
    }))
}

#[cfg(test)]
mod tests;
