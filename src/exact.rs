//! Exact fields: the rationals, the residues modulo a prime, and either of
//! these with a root of a monic irreducible polynomial adjoined. This
//! arithmetic only proposes answers. Lean proves the irreducibility and
//! recomputes every result.
//!
//! Applies Perf-Canon Law 1 (`O(log k)` binary powering), Law 3 (distinct-degree
//! factorization in `u64`), Law 4 (3-base deterministic Miller–Rabin + Gauss's Lemma
//! integrality screening), Law 6 (hoisted Lagrange basis), Law 8 (`u64` modular
//! arithmetic for `p < 2^31`), and Law 11 (bounded intermediate bit-lengths).
use super::*;
use fractions::Fraction;

const PRIME_LIMIT: u64 = (1 << 31) - 1;
const DEGREE_LIMIT: usize = 8;
// Lean tries every monic factor up to half the degree modulo p.
const SEARCH_LIMIT: u64 = 1000;
const TUPLE_LIMIT: usize = 128;
const NODE_LIMIT: usize = 1024;
const COEFFICIENT_LIMIT: i64 = 1_000_000;
const VALUE_LIMIT: u64 = 10_000;
const BIT_LIMIT: u64 = 8192;

#[derive(Clone, Debug, PartialEq)]
pub enum Base {
    Rationals,
    Modulo(Z),
}

#[derive(Clone, Debug)]
pub enum Evidence {
    Modulo(u64),
    Values(Vec<i64>),
}

/// A prime field, or a simple extension of one by a root of
/// x^d + m[d-1] x^(d-1) + … + m[0].
#[derive(Clone, Debug)]
pub struct Field {
    pub base: Base,
    pub modulus: Option<Vec<Z>>,
    pub evidence: Vec<Evidence>,
    monic_cache: Vec<Fraction>,
    mod_u64: Option<(u64, Vec<u64>)>,
}

pub type Elem = Vec<Fraction>;

fn zero() -> Fraction {
    Fraction(Z::zero(), Z::one())
}

fn whole(n: Z) -> Fraction {
    Fraction(n, Z::one())
}

// --- `u64` modular arithmetic fast path (`p < 2^31`, zero BigInt allocations) ---

#[inline]
fn add_mod(a: u64, b: u64, p: u64) -> u64 {
    let s = a + b;
    if s >= p { s - p } else { s }
}

#[inline]
fn sub_mod(a: u64, b: u64, p: u64) -> u64 {
    if a >= b { a - b } else { a + p - b }
}

#[inline]
fn mul_mod(a: u64, b: u64, p: u64) -> u64 {
    ((u128::from(a) * u128::from(b)) % u128::from(p)) as u64
}

fn pow_mod(mut base: u64, mut exp: u64, p: u64) -> u64 {
    let mut acc = 1u64 % p;
    base %= p;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_mod(acc, base, p);
        }
        exp >>= 1;
        if exp > 0 {
            base = mul_mod(base, base, p);
        }
    }
    acc
}

fn inv_mod(a: u64, p: u64) -> Option<u64> {
    let a = a % p;
    if a == 0 {
        return None;
    }
    let (mut t, mut new_t) = (0i64, 1i64);
    let (mut r, mut new_r) = (p as i64, a as i64);
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    if r != 1 {
        return None;
    }
    Some(if t < 0 {
        (t + p as i64) as u64
    } else {
        t as u64
    })
}

fn z_to_mod(z: &Z, p: u64) -> u64 {
    z.mod_floor(&Z::from(p)).to_u64().unwrap()
}

fn frac_to_mod(x: &Fraction, p: u64) -> u64 {
    let num = z_to_mod(&x.0, p);
    if x.1.is_one() {
        num
    } else {
        let den = z_to_mod(&x.1, p);
        mul_mod(num, inv_mod(den, p).unwrap_or(0), p)
    }
}

fn trim_mod(mut f: Vec<u64>) -> Vec<u64> {
    while f.last() == Some(&0) {
        f.pop();
    }
    f
}

fn poly_mul_mod(f: &[u64], g: &[u64], p: u64) -> Vec<u64> {
    if f.is_empty() || g.is_empty() {
        return vec![];
    }
    let mut out = vec![0u64; f.len() + g.len() - 1];
    for (i, &a) in f.iter().enumerate() {
        if a == 0 {
            continue;
        }
        for (j, &c) in g.iter().enumerate() {
            if c != 0 {
                out[i + j] = add_mod(out[i + j], mul_mod(a, c, p), p);
            }
        }
    }
    trim_mod(out)
}

fn poly_sub_mod(f: &[u64], g: &[u64], p: u64) -> Vec<u64> {
    let n = f.len().max(g.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let a = f.get(i).copied().unwrap_or(0);
        let b = g.get(i).copied().unwrap_or(0);
        out.push(sub_mod(a, b, p));
    }
    trim_mod(out)
}

fn poly_divmod_mod(f: &[u64], g: &[u64], p: u64) -> (Vec<u64>, Vec<u64>) {
    let mut r = trim_mod(f.to_vec());
    let gl = g.len();
    let lead_inv = inv_mod(*g.last().unwrap(), p).unwrap();
    let mut q = vec![0u64; r.len().saturating_sub(gl - 1).max(1)];
    while r.len() >= gl {
        let k = r.len() - gl;
        let c = mul_mod(*r.last().unwrap(), lead_inv, p);
        q[k] = c;
        for (i, &a) in g.iter().enumerate() {
            if a != 0 {
                r[k + i] = sub_mod(r[k + i], mul_mod(c, a, p), p);
            }
        }
        while r.last() == Some(&0) {
            r.pop();
        }
    }
    (trim_mod(q), r)
}

fn poly_gcd_mod(mut a: Vec<u64>, mut b: Vec<u64>, p: u64) -> Vec<u64> {
    a = trim_mod(a);
    b = trim_mod(b);
    while !b.is_empty() {
        let (_, r) = poly_divmod_mod(&a, &b, p);
        a = b;
        b = r;
    }
    if let Some(&lead) = a.last() {
        let inv = inv_mod(lead, p).unwrap();
        for c in &mut a {
            *c = mul_mod(*c, inv, p);
        }
    }
    a
}

fn poly_powmod_mod(mut base: Vec<u64>, mut exp: u64, modulus: &[u64], p: u64) -> Vec<u64> {
    let mut acc = vec![1u64];
    base = poly_divmod_mod(&base, modulus, p).1;
    while exp > 0 {
        if exp & 1 == 1 {
            let prod = poly_mul_mod(&acc, &base, p);
            acc = poly_divmod_mod(&prod, modulus, p).1;
        }
        exp >>= 1;
        if exp > 0 {
            let sq = poly_mul_mod(&base, &base, p);
            base = poly_divmod_mod(&sq, modulus, p).1;
        }
    }
    acc
}

/// Distinct-degree factorization over `F_p` (`p < 2^31`, `deg(f) <= 8`).
/// Returns a bitmask where bit `e` is 1 iff `f` has a monic factor of degree `e` over `F_p`.
fn factor_degree_mask_mod(monic_f: &[u64], p: u64) -> u16 {
    let mut f = trim_mod(monic_f.to_vec());
    let orig_deg = f.len().saturating_sub(1);
    let mut reachable: u16 = 1; // degree 0 always reachable
    let mut h = vec![0u64, 1u64]; // x mod f
    if f.len() <= 2 {
        return 1 | (1u16 << orig_deg);
    }
    for k in 1..=orig_deg / 2 {
        if f.len().saturating_sub(1) < 2 * k {
            break;
        }
        // Advance h <- h^p mod f, so h = x^{p^k} mod f.
        h = poly_powmod_mod(h, p, &f, p);
        loop {
            let diff = poly_sub_mod(&h, &[0, 1], p);
            let g = poly_gcd_mod(f.clone(), diff, p);
            let dg = g.len().saturating_sub(1);
            if dg == 0 {
                break;
            }
            let mult = dg / k;
            for _ in 0..mult {
                reachable |= reachable << k;
            }
            f = poly_divmod_mod(&f, &g, p).0;
            if f.len() <= 1 {
                return reachable;
            }
            h = poly_divmod_mod(&h, &f, p).1;
        }
    }
    let rem_deg = f.len().saturating_sub(1);
    if rem_deg > 0 {
        reachable |= reachable << rem_deg;
    }
    reachable
}

impl Base {
    fn p_u64(&self) -> Option<u64> {
        match self {
            Base::Rationals => None,
            Base::Modulo(p) => p.to_u64(),
        }
    }
    fn int(&self, n: &Z) -> Fraction {
        match self.p_u64() {
            Some(p) => whole(Z::from(z_to_mod(n, p))),
            None => whole(n.clone()),
        }
    }
    fn add(&self, a: &Fraction, b: &Fraction) -> Fraction {
        if let Some(p) = self.p_u64() {
            return whole(Z::from(add_mod(frac_to_mod(a, p), frac_to_mod(b, p), p)));
        }
        if a.0.is_zero() {
            return b.clone();
        }
        if b.0.is_zero() {
            return a.clone();
        }
        if a.1 == b.1 {
            return Fraction::new(&a.0 + &b.0, a.1.clone()).unwrap();
        }
        Fraction::new(&a.0 * &b.1 + &b.0 * &a.1, &a.1 * &b.1).unwrap()
    }
    fn neg(&self, a: &Fraction) -> Fraction {
        if let Some(p) = self.p_u64() {
            let v = frac_to_mod(a, p);
            return whole(Z::from(if v == 0 { 0 } else { p - v }));
        }
        Fraction(-&a.0, a.1.clone())
    }
    fn sub(&self, a: &Fraction, b: &Fraction) -> Fraction {
        if let Some(p) = self.p_u64() {
            return whole(Z::from(sub_mod(frac_to_mod(a, p), frac_to_mod(b, p), p)));
        }
        if b.0.is_zero() {
            return a.clone();
        }
        if a.0.is_zero() {
            return self.neg(b);
        }
        if a.1 == b.1 {
            return Fraction::new(&a.0 - &b.0, a.1.clone()).unwrap();
        }
        Fraction::new(&a.0 * &b.1 - &b.0 * &a.1, &a.1 * &b.1).unwrap()
    }
    fn mul(&self, a: &Fraction, b: &Fraction) -> Fraction {
        if let Some(p) = self.p_u64() {
            return whole(Z::from(mul_mod(frac_to_mod(a, p), frac_to_mod(b, p), p)));
        }
        if a.0.is_zero() || b.0.is_zero() {
            return zero();
        }
        Fraction::new(&a.0 * &b.0, &a.1 * &b.1).unwrap()
    }
    fn inv(&self, a: &Fraction) -> Option<Fraction> {
        if a.0.is_zero() {
            return None;
        }
        Some(match self.p_u64() {
            Some(p) => whole(Z::from(inv_mod(frac_to_mod(a, p), p)?)),
            None => Fraction::new(a.1.clone(), a.0.clone()).unwrap(),
        })
    }
}

// Polynomials over the base, lowest coefficient first, without trailing zeros.
fn trim(mut f: Vec<Fraction>) -> Vec<Fraction> {
    while f.last().is_some_and(|c| c.0.is_zero()) {
        f.pop();
    }
    f
}

fn divmod(b: &Base, f: &[Fraction], g: &[Fraction]) -> (Vec<Fraction>, Vec<Fraction>) {
    let mut r = trim(f.to_vec());
    let gl = g.len();
    let lead = b.inv(g.last().unwrap()).unwrap();
    let mut q = vec![zero(); r.len().saturating_sub(gl - 1).max(1)];
    while r.len() >= gl {
        let k = r.len() - gl;
        let c = b.mul(r.last().unwrap(), &lead);
        for (i, a) in g.iter().enumerate() {
            if !a.0.is_zero() {
                r[k + i] = b.sub(&r[k + i], &b.mul(&c, a));
            }
        }
        q[k] = c;
        while r.last().is_some_and(|x| x.0.is_zero()) {
            r.pop();
        }
    }
    (trim(q), r)
}

fn poly_mul(b: &Base, f: &[Fraction], g: &[Fraction]) -> Vec<Fraction> {
    if f.is_empty() || g.is_empty() {
        return vec![];
    }
    let mut out = vec![zero(); f.len() + g.len() - 1];
    for (i, a) in f.iter().enumerate() {
        if a.0.is_zero() {
            continue;
        }
        for (j, c) in g.iter().enumerate() {
            if !c.0.is_zero() {
                out[i + j] = b.add(&out[i + j], &b.mul(a, c));
            }
        }
    }
    trim(out)
}

fn poly_sub(b: &Base, f: &[Fraction], g: &[Fraction]) -> Vec<Fraction> {
    let n = f.len().max(g.len());
    let at = |h: &[Fraction], i: usize| h.get(i).cloned().unwrap_or_else(zero);
    trim((0..n).map(|i| b.sub(&at(f, i), &at(g, i))).collect())
}

impl Field {
    fn build(base: Base, modulus: Option<Vec<Z>>, evidence: Vec<Evidence>) -> Self {
        let monic_cache = match &modulus {
            Some(m) => {
                let mut v: Vec<Fraction> = m.iter().map(|c| base.int(c)).collect();
                v.push(whole(Z::one()));
                v
            }
            None => vec![],
        };
        let mod_u64 = base.p_u64().map(|p| {
            let m = match &modulus {
                Some(cs) => {
                    let mut v: Vec<u64> = cs.iter().map(|c| z_to_mod(c, p)).collect();
                    v.push(1);
                    v
                }
                None => vec![],
            };
            (p, m)
        });
        Self {
            base,
            modulus,
            evidence,
            monic_cache,
            mod_u64,
        }
    }

    pub fn degree(&self) -> usize {
        self.modulus.as_ref().map_or(1, Vec::len)
    }

    fn pad(&self, mut f: Vec<Fraction>) -> Elem {
        f.resize(self.degree(), zero());
        f
    }

    fn pad_mod(&self, mut f: Vec<u64>) -> Elem {
        f.resize(self.degree(), 0);
        f.into_iter().map(|c| whole(Z::from(c))).collect()
    }

    pub fn int(&self, n: &Z) -> Elem {
        self.pad(vec![self.base.int(n)])
    }

    pub fn root(&self) -> Option<Elem> {
        let m = self.modulus.as_ref()?;
        Some(if m.len() == 1 {
            vec![self.base.neg(&self.base.int(&m[0]))]
        } else {
            self.pad(vec![zero(), whole(Z::one())])
        })
    }

    pub fn is_zero(&self, a: &Elem) -> bool {
        a.iter().all(|c| c.0.is_zero())
    }

    pub fn add(&self, a: &Elem, c: &Elem) -> Elem {
        a.iter().zip(c).map(|(x, y)| self.base.add(x, y)).collect()
    }

    pub fn neg(&self, a: &Elem) -> Elem {
        a.iter().map(|x| self.base.neg(x)).collect()
    }

    pub fn sub(&self, a: &Elem, c: &Elem) -> Elem {
        a.iter().zip(c).map(|(x, y)| self.base.sub(x, y)).collect()
    }

    pub fn mul(&self, a: &Elem, c: &Elem) -> Elem {
        if self.modulus.is_none() {
            return vec![self.base.mul(&a[0], &c[0])];
        }
        if let Some((p, ref monic)) = self.mod_u64 {
            let av: Vec<u64> = a.iter().map(|x| frac_to_mod(x, p)).collect();
            let cv: Vec<u64> = c.iter().map(|x| frac_to_mod(x, p)).collect();
            let prod = poly_mul_mod(&av, &cv, p);
            let (_, r) = poly_divmod_mod(&prod, monic, p);
            return self.pad_mod(r);
        }
        let product = poly_mul(&self.base, a, c);
        let (_, r) = divmod(&self.base, &product, &self.monic_cache);
        self.pad(r)
    }

    pub fn inv(&self, a: &Elem) -> Option<Elem> {
        if self.is_zero(a) {
            return None;
        }
        if self.modulus.is_none() {
            return Some(vec![self.base.inv(&a[0])?]);
        }
        if let Some((p, ref monic)) = self.mod_u64 {
            let mut r0 = monic.clone();
            let mut r1 = trim_mod(a.iter().map(|x| frac_to_mod(x, p)).collect());
            let (mut s0, mut s1) = (vec![], vec![1u64]);
            while r1.len() > 1 {
                let (q, r) = poly_divmod_mod(&r0, &r1, p);
                let qs = poly_mul_mod(&q, &s1, p);
                let s = poly_sub_mod(&s0, &qs, p);
                (r0, r1, s0, s1) = (r1, r, s1, s);
            }
            let c = inv_mod(*r1.first()?, p)?;
            let inv: Vec<u64> = s1.into_iter().map(|x| mul_mod(x, c, p)).collect();
            return Some(self.pad_mod(inv));
        }
        // Extended Euclid: s·a ≡ g (mod m) with g a nonzero constant.
        let b = &self.base;
        let (mut r0, mut r1) = (self.monic_cache.clone(), trim(a.clone()));
        let (mut s0, mut s1) = (vec![], vec![whole(Z::one())]);
        while r1.len() > 1 {
            let (q, r) = divmod(b, &r0, &r1);
            let s = poly_sub(b, &s0, &poly_mul(b, &q, &s1));
            (r0, r1, s0, s1) = (r1, r, s1, s);
        }
        let c = b.inv(r1.first()?)?;
        Some(self.pad(s1.iter().map(|x| b.mul(x, &c)).collect()))
    }

    pub fn div(&self, a: &Elem, c: &Elem) -> Option<Elem> {
        Some(self.mul(a, &self.inv(c)?))
    }

    /// `O(log k)` binary exponentiation (`Law 1`).
    pub fn pow(&self, a: &Elem, mut k: u32) -> Elem {
        let mut out = self.int(&Z::one());
        if k == 0 {
            return out;
        }
        let mut base = a.clone();
        while k > 0 {
            if k & 1 == 1 {
                out = self.mul(&out, &base);
            }
            k >>= 1;
            if k > 0 {
                base = self.mul(&base, &base);
            }
        }
        out
    }

    fn checked_elem(&self, e: &Elem) -> Result<()> {
        if self.mod_u64.is_some() {
            return Ok(());
        }
        for c in e {
            ensure!(
                c.0.bits() <= BIT_LIMIT && c.1.bits() <= BIT_LIMIT,
                "field value too large"
            );
        }
        Ok(())
    }

    fn pow_checked(&self, a: &Elem, mut k: u32) -> Result<Elem> {
        let mut out = self.int(&Z::one());
        if k == 0 {
            return Ok(out);
        }
        let mut base = a.clone();
        while k > 0 {
            if k & 1 == 1 {
                out = self.mul(&out, &base);
                self.checked_elem(&out)?;
            }
            k >>= 1;
            if k > 0 {
                base = self.mul(&base, &base);
                self.checked_elem(&base)?;
            }
        }
        Ok(out)
    }
}

/// Deterministic 3-base Miller–Rabin primality test (100% exact for all `p < 4,759,123,141`).
fn prime(p: u64) -> bool {
    if p < 2 {
        return false;
    }
    for small in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if p == small {
            return true;
        }
        if p.is_multiple_of(small) {
            return false;
        }
    }
    let mut d = p - 1;
    let s = d.trailing_zeros();
    d >>= s;
    for a in [2u64, 7, 61] {
        if a >= p {
            continue;
        }
        let mut x = pow_mod(a, d, p);
        if x == 1 || x == p - 1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = mul_mod(x, x, p);
            if x == p - 1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

pub fn coefficient(v: &V) -> Result<Z> {
    let n = small(v)?;
    ensure!(
        n.abs() <= COEFFICIENT_LIMIT as i128,
        "polynomial coefficients are limited to ±10^6"
    );
    Ok(Z::from(n))
}

fn modulus(v: &V) -> Result<u64> {
    let p = small(v)?;
    ensure!(
        (2..=PRIME_LIMIT as i128).contains(&p) && prime(p as u64),
        "expected a prime modulus below 2^31"
    );
    Ok(p as u64)
}

fn divides_int_monic(g_int: &[Z], monic_f: &[Z]) -> bool {
    let mut r = monic_f.to_vec();
    let gl = g_int.len(); // monic g: last entry is 1
    while r.len() >= gl {
        let k = r.len() - gl;
        let c = r.last().unwrap().clone();
        if !c.is_zero() {
            for (i, a) in g_int.iter().enumerate() {
                if !a.is_zero() {
                    r[k + i] -= &c * a;
                }
            }
        }
        while r.last().is_some_and(Z::is_zero) {
            r.pop();
        }
    }
    r.is_empty()
}

fn value(f: &[Z], t: i64) -> Z {
    f.iter().rev().fold(Z::one(), |acc, c| acc * Z::from(t) + c)
}

fn divisors(n: &Z) -> Option<Vec<Z>> {
    let n = n.abs().to_u64()?;
    let mut out = Vec::new();
    let mut d = 1u64;
    while d * d <= n {
        if n.is_multiple_of(d) {
            let z = Z::from(d);
            out.push(z.clone());
            out.push(-z);
            let q = n / d;
            if q != d {
                let zq = Z::from(q);
                out.push(zq.clone());
                out.push(-zq);
            }
        }
        d += 1;
    }
    Some(out)
}

/// Precomputed Lagrange basis polynomials for points `ts` (`e <= 4`), hoisted ONCE outside
/// the Kronecker divisor-tuple loop (`Law 6`).
struct LagrangeBasis {
    e: usize,
    basis: Vec<Vec<Fraction>>,
    t_pows: Vec<Z>,
}

impl LagrangeBasis {
    fn new(ts: &[i64]) -> Option<Self> {
        let e = ts.len();
        let mut basis = Vec::with_capacity(e);
        let mut t_pows = Vec::with_capacity(e);
        for (i, &ti) in ts.iter().enumerate() {
            t_pows.push(Z::from(ti).pow(e as u32));
            let mut poly = vec![1i128];
            let mut den = 1i128;
            for (j, &tj) in ts.iter().enumerate() {
                if i == j {
                    continue;
                }
                let diff = i128::from(ti) - i128::from(tj);
                if diff == 0 {
                    return None;
                }
                den = den.checked_mul(diff)?;
                let mut next = vec![0i128; poly.len() + 1];
                for (k, &c) in poly.iter().enumerate() {
                    next[k] = next[k].checked_sub(c.checked_mul(i128::from(tj))?)?;
                    next[k + 1] = next[k + 1].checked_add(c)?;
                }
                poly = next;
            }
            let row: Vec<Fraction> = poly
                .into_iter()
                .map(|c| Fraction::new(Z::from(c), Z::from(den)).unwrap())
                .collect();
            basis.push(row);
        }
        Some(Self { e, basis, t_pows })
    }

    /// Interpolate the monic degree-`e` polynomial for values `vs`, returning `Some(int_coeffs)`
    /// ONLY if all coefficients are exact integers (Gauss's Lemma filter, `Law 4`).
    fn interpolate_int(&self, vs: &[Z]) -> Option<Vec<Z>> {
        let b = Base::Rationals;
        let mut coeffs = vec![zero(); self.e];
        for ((l_i, v_i), tp) in self.basis.iter().zip(vs).zip(&self.t_pows) {
            let w = whole(v_i - tp);
            if w.0.is_zero() {
                continue;
            }
            for (dst, lc) in coeffs.iter_mut().zip(l_i) {
                if !lc.0.is_zero() {
                    *dst = b.add(dst, &b.mul(&w, lc));
                }
            }
        }
        // Gauss's Lemma: any monic rational factor of a monic integer polynomial is integral.
        if !coeffs.iter().all(|c| c.1.is_one()) {
            return None;
        }
        let mut out: Vec<Z> = coeffs.into_iter().map(|c| c.0).collect();
        out.push(Z::one());
        Some(out)
    }
}

// Refute every monic factor of degree e of the integer polynomial m.
fn refute(m: &[Z], e: usize) -> Result<Evidence> {
    let monic: Vec<Z> = m.iter().cloned().chain([Z::one()]).collect();
    for q in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] {
        if q.pow(e as u32) > SEARCH_LIMIT / 4 {
            break;
        }
        let f_mod: Vec<u64> = monic.iter().map(|c| z_to_mod(c, q)).collect();
        let mask = factor_degree_mask_mod(&f_mod, q);
        if (mask >> e) & 1 == 0 {
            return Ok(Evidence::Modulo(q));
        }
    }
    // Kronecker: points with few divisors keep the search small.
    let mut points: Vec<(usize, i64, Vec<Z>)> = vec![];
    for t in (0..40).map(|k| if k % 2 == 0 { k / 2 } else { -(k + 1) / 2 }) {
        let v = value(m, t);
        if v.is_zero() {
            bail!("the polynomial is not irreducible over the rationals");
        }
        if v.abs() <= Z::from(VALUE_LIMIT) {
            let divs = divisors(&v).unwrap();
            points.push((divs.len(), t, divs));
        }
    }
    points.sort_by_key(|&(len, t, _)| (len, t));
    ensure!(
        points.len() >= e,
        "no small points for the irreducibility search"
    );
    let chosen = &points[..e];
    let ts: Vec<i64> = chosen.iter().map(|&(_, t, _)| t).collect();
    let lists: Vec<&[Z]> = chosen.iter().map(|(_, _, ds)| ds.as_slice()).collect();
    let total = lists.iter().try_fold(1usize, |n, l| n.checked_mul(l.len()));
    ensure!(
        total.is_some_and(|n| n <= TUPLE_LIMIT),
        "the irreducibility search is too large"
    );
    let lagrange = LagrangeBasis::new(&ts).context("duplicate Kronecker points")?;
    let mut choice = vec![0; e];
    let mut vs = vec![Z::zero(); e];
    loop {
        for (i, (&idx, l)) in choice.iter().zip(&lists).enumerate() {
            vs[i] = l[idx].clone();
        }
        if let Some(g) = lagrange.interpolate_int(&vs) {
            ensure!(
                !divides_int_monic(&g, &monic),
                "the polynomial is not irreducible over the rationals"
            );
        }
        let Some(k) = (0..e).find(|&k| choice[k] + 1 < lists[k].len()) else {
            break;
        };
        choice[k] += 1;
        choice[..k].fill(0);
    }
    Ok(Evidence::Values(ts))
}

pub fn field(v: &V) -> Result<Field> {
    Ok(match op(v)? {
        ("rationals", []) => Field::build(Base::Rationals, None, vec![]),
        ("modulo", [p]) => Field::build(Base::Modulo(Z::from(modulus(p)?)), None, vec![]),
        ("adjoin", [base, cs @ ..]) => {
            let base = field(base)?;
            ensure!(
                base.modulus.is_none(),
                "adjoin to the rationals or a prime field"
            );
            ensure!(
                (1..=DEGREE_LIMIT).contains(&cs.len()),
                "expected a monic polynomial of degree 1 to 8"
            );
            let m = collect(cs.iter().map(coefficient))?;
            let mut evidence = vec![];
            match &base.base {
                Base::Rationals => {
                    for e in 1..=m.len() / 2 {
                        evidence.push(refute(&m, e)?);
                    }
                }
                Base::Modulo(p) => {
                    let p = p.to_u64().unwrap();
                    let work = (1..=m.len() / 2)
                        .try_fold(0u64, |n, e| n.checked_add(p.checked_pow(e as u32)?));
                    ensure!(
                        work.is_some_and(|n| n <= SEARCH_LIMIT),
                        "the irreducibility search is too large"
                    );
                    let mut f_mod: Vec<u64> = m.iter().map(|c| z_to_mod(c, p)).collect();
                    f_mod.push(1);
                    let mask = factor_degree_mask_mod(&f_mod, p);
                    for e in 1..=m.len() / 2 {
                        ensure!(
                            (mask >> e) & 1 == 0,
                            "the polynomial is not irreducible modulo {p}"
                        );
                    }
                }
            }
            Field::build(base.base, Some(m), evidence)
        }
        _ => bail!("expected rationals, modulo or adjoin"),
    })
}

pub fn evidence(ev: &[Evidence]) -> String {
    let items: Vec<String> = ev
        .iter()
        .map(|e| match e {
            Evidence::Modulo(q) => format!(".modulo {q}"),
            Evidence::Values(ts) => format!(
                ".values [{}]",
                ts.iter().map(i64::to_string).collect::<Vec<_>>().join(", ")
            ),
        })
        .collect();
    format!("[{}]", items.join(", "))
}

pub fn integers(m: &[Z]) -> String {
    format!(
        "[{}]",
        m.iter().map(Z::to_string).collect::<Vec<_>>().join(", ")
    )
}

/// The Lean field, with its primality or irreducibility proof.
pub fn lean(f: &Field) -> String {
    let prime = |p: &Z| format!("(Number.modulo {p} (Prime.of_test (by decide +kernel)))");
    match (&f.base, &f.modulus) {
        (Base::Rationals, None) => "Number.rationals".into(),
        (Base::Modulo(p), None) => prime(p),
        (Base::Rationals, Some(m)) => format!(
            "(Number.adjoin Number.rationals ({}.map (Extension.Hom.integers Rat).map) \
             (Extension.certify_sound {} {} (by decide +kernel)))",
            integers(m),
            integers(m),
            evidence(&f.evidence)
        ),
        (Base::Modulo(p), Some(m)) => {
            let rs: Vec<Z> = m.iter().map(|c| c.mod_floor(p)).collect();
            format!(
                "(Number.adjoin {} {} ((Extension.finite_iff (all := List.finRange {p}) \
                 List.mem_finRange _).mp (by decide +kernel)))",
                prime(p),
                integers(&rs)
            )
        }
    }
}

/// Scalars in the field: integers, the root and the field operations.
pub fn eval(f: &Field, v: &V) -> Result<Option<Elem>> {
    if !v.is_array() {
        return Ok(Some(f.int(&Z::from(small(v)?))));
    }
    Ok(match op(v)? {
        ("root", []) => f.root(),
        ("neg", [a]) => eval(f, a)?.map(|x| f.neg(&x)),
        ("pow", [a, k]) => {
            let k = power(k)?;
            match eval(f, a)? {
                Some(x) => Some(f.pow_checked(&x, k)?),
                None => None,
            }
        }
        (name @ ("add" | "sub" | "mul" | "div"), [a, b]) => {
            let (Some(x), Some(y)) = (eval(f, a)?, eval(f, b)?) else {
                return Ok(None);
            };
            let res = match name {
                "add" => Some(f.add(&x, &y)),
                "sub" => Some(f.sub(&x, &y)),
                "mul" => Some(f.mul(&x, &y)),
                _ => f.div(&x, &y),
            };
            if let Some(ref e) = res {
                f.checked_elem(e)?;
            }
            res
        }
        _ => bail!("invalid field scalar"),
    })
}

pub fn power(k: &V) -> Result<u32> {
    let k = small(k)?;
    ensure!((0..=64).contains(&k), "powers are limited to 0..64");
    Ok(k as u32)
}

/// The candidate's term, counted towards the size limit.
pub fn term(v: &V, nodes: &mut usize) -> Result<String> {
    *nodes += 1;
    ensure!(*nodes <= NODE_LIMIT, "field expressions too large");
    if !v.is_array() {
        return Ok(format!("(Number.Term.int {})", number(v)?));
    }
    Ok(match op(v)? {
        ("root", []) => "Number.Term.root".into(),
        ("neg", [a]) => format!("(Number.Term.neg {})", term(a, nodes)?),
        ("pow", [a, k]) => format!("(Number.Term.pow {} {})", term(a, nodes)?, power(k)?),
        (name @ ("add" | "sub" | "mul" | "div"), [a, b]) => {
            format!(
                "(Number.Term.{name} {} {})",
                term(a, nodes)?,
                term(b, nodes)?
            )
        }
        _ => bail!("invalid field scalar"),
    })
}

/// The meaning of a scalar, written directly as partial field operations
/// on the field K, independently of the candidate's term.
pub fn meaning(v: &V) -> Result<String> {
    if !v.is_array() {
        return Ok(format!(
            "(some ((Lean.Grind.Ring.intCast.intCast {} : K.carrier)))",
            number(v)?
        ));
    }
    Ok(match op(v)? {
        ("root", []) => "K.root".into(),
        ("neg", [a]) => format!("({}.map fun x => -x)", meaning(a)?),
        ("pow", [a, k]) => format!("({}.map fun x => x ^ ({} : Nat))", meaning(a)?, power(k)?),
        ("div", [a, b]) => format!(
            "({}.bind fun x => {}.bind fun y => if y = 0 then none else some (x / y))",
            meaning(a)?,
            meaning(b)?
        ),
        (name @ ("add" | "sub" | "mul"), [a, b]) => {
            let sign = match name {
                "add" => "+",
                "sub" => "-",
                _ => "*",
            };
            format!(
                "({}.bind fun x => {}.map fun y => x {sign} y)",
                meaning(a)?,
                meaning(b)?
            )
        }
        _ => bail!("invalid field scalar"),
    })
}

#[cfg(test)]
mod tests;
