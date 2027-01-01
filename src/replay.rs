//! The only proof release boundary. No user-provided Lean source or target
//! names are accepted by the public API.
//!
//! Each verification batch compiles once (without importing `Lean.Elab.Command`),
//! then streams `leanexport` stdout directly into `nanoda_bin` stdin in 64 KiB
//! chunks while a compact flat-vector DAG axiom checker scans the NDJSON lines
//! in flight (zero intermediate disk I/O and full subprocess overlap).
use super::*;
use std::collections::HashMap;
use std::fs::File;
use std::io::{Read, Seek, Write};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};
use wait_timeout::ChildExt;

pub const HEADER: &str = "import Problema.Runtime\nopen Problema\nset_option autoImplicit false\n";

/// Build a minimal Lean module header for a batch of imports.
pub fn header_for(imports: &[&str]) -> String {
    let mut out = String::new();
    for m in imports {
        out += "import ";
        out += m;
        out.push('\n');
    }
    out += "open Problema\nset_option autoImplicit false\n";
    out
}

fn empty_file() -> Result<File> {
    tempfile::tempfile().map_err(Into::into)
}

fn read_error_detail(stdout: &mut File, stderr: &mut File) -> Result<String> {
    stdout.rewind()?;
    stderr.rewind()?;
    let mut detail = vec![];
    stderr.take(4000).read_to_end(&mut detail)?;
    if detail.is_empty() {
        stdout.take(4000).read_to_end(&mut detail)?;
    }
    Ok(String::from_utf8_lossy(&detail).into_owned())
}

fn wait_with_deadline(
    child: &mut Child,
    name: &str,
    deadline: Instant,
) -> Result<std::process::ExitStatus> {
    let left = deadline.saturating_duration_since(Instant::now());
    let Some(status) = child.wait_timeout(left)? else {
        let _ = child.kill();
        let _ = child.wait();
        bail!("{name:?} timed out");
    };
    Ok(status)
}

fn run_file(cmd: &mut Command, stdin: File) -> Result<File> {
    let mut stdout = tempfile::tempfile()?;
    let mut stderr = tempfile::tempfile()?;
    let mut child = cmd
        .stdin(stdin)
        .stdout(stdout.try_clone()?)
        .stderr(stderr.try_clone()?)
        .spawn()
        .with_context(|| format!("starting {:?}", cmd.get_program()))?;
    let deadline = Instant::now() + Duration::from_secs(90);
    let status = wait_with_deadline(&mut child, &cmd.get_program().to_string_lossy(), deadline)?;
    stdout.rewind()?;
    stderr.rewind()?;
    if !status.success() || stderr.metadata()?.len() != 0 {
        let detail = read_error_detail(&mut stdout, &mut stderr)?;
        bail!("{:?} failed: {detail}", cmd.get_program());
    }
    Ok(stdout)
}

/// Compact bitset of exported axioms: inline `u64` fast path (zero allocation
/// for up to 64 axioms), spilling to `Vec<u64>` only if needed.
#[derive(Clone, Default)]
struct AxiomSet {
    lo: u64,
    hi: Vec<u64>,
}

impl AxiomSet {
    fn set(&mut self, bit: usize) {
        if bit < 64 {
            self.lo |= 1u64 << bit;
        } else {
            let idx = (bit - 64) / 64;
            if self.hi.len() <= idx {
                self.hi.resize(idx + 1, 0);
            }
            self.hi[idx] |= 1u64 << ((bit - 64) % 64);
        }
    }

    fn union_hi(&mut self, hi: &[u64]) -> bool {
        if hi.is_empty() {
            return false;
        }
        if self.hi.len() < hi.len() {
            self.hi.resize(hi.len(), 0);
        }
        let mut changed = false;
        for (dst, &src) in self.hi.iter_mut().zip(hi) {
            let old = *dst;
            *dst |= src;
            changed |= *dst != old;
        }
        changed
    }

    fn collect_names(&self, axioms: &[String]) -> Vec<String> {
        let mut out = Vec::new();
        let mut bits = self.lo;
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            if let Some(name) = axioms.get(b) {
                out.push(name.clone());
            }
            bits &= bits - 1;
        }
        for (word_idx, &word) in self.hi.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let b = 64 + word_idx * 64 + bits.trailing_zeros() as usize;
                if let Some(name) = axioms.get(b) {
                    out.push(name.clone());
                }
                bits &= bits - 1;
            }
        }
        out.sort();
        out
    }
}

/// Minimal zero-allocation JSON scanner for `leanexport` NDJSON lines.
struct JsonScan<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> JsonScan<'a> {
    fn new(b: &'a [u8]) -> Self {
        Self { b, i: 0 }
    }
    #[inline]
    fn ws(&mut self) {
        while self.i < self.b.len() && self.b[self.i].is_ascii_whitespace() {
            self.i += 1;
        }
    }
    #[inline]
    fn peek(&mut self) -> Option<u8> {
        self.ws();
        self.b.get(self.i).copied()
    }
    #[inline]
    fn eat(&mut self, ch: u8) -> Result<()> {
        self.ws();
        ensure!(
            self.b.get(self.i) == Some(&ch),
            "malformed export JSON: expected {:?}",
            ch as char
        );
        self.i += 1;
        Ok(())
    }
    #[inline]
    fn read_u64(&mut self) -> Result<u64> {
        self.ws();
        let start = self.i;
        let mut v = 0u64;
        while self.i < self.b.len() && self.b[self.i].is_ascii_digit() {
            v = v
                .checked_mul(10)
                .and_then(|x| x.checked_add(u64::from(self.b[self.i] - b'0')))
                .context("export integer overflow")?;
            self.i += 1;
        }
        ensure!(self.i > start, "expected integer in export JSON");
        Ok(v)
    }
    #[inline]
    fn read_usize(&mut self) -> Result<usize> {
        usize::try_from(self.read_u64()?).context("export index out of range")
    }
    #[inline]
    fn read_str_raw(&mut self) -> Result<(&'a str, bool)> {
        self.eat(b'"')?;
        let start = self.i;
        let mut escaped = false;
        while self.i < self.b.len() {
            let c = self.b[self.i];
            if c == b'"' {
                let slice = std::str::from_utf8(&self.b[start..self.i])?;
                self.i += 1;
                return Ok((slice, escaped));
            }
            if c == b'\\' {
                escaped = true;
                self.i += 2;
                ensure!(self.i <= self.b.len(), "truncated escape in export JSON");
            } else {
                self.i += 1;
            }
        }
        bail!("unterminated string in export JSON")
    }
    fn read_str(&mut self) -> Result<String> {
        let start_quote = {
            self.ws();
            self.i
        };
        let (raw, escaped) = self.read_str_raw()?;
        if !escaped {
            Ok(raw.to_owned())
        } else {
            let full = std::str::from_utf8(&self.b[start_quote..self.i])?;
            Ok(serde_json::from_str::<String>(full)?)
        }
    }
    fn skip_value(&mut self) -> Result<()> {
        match self.peek().context("unexpected EOF in export JSON")? {
            b'"' => {
                let _ = self.read_str_raw()?;
            }
            b'{' => {
                self.i += 1;
                if self.peek() == Some(b'}') {
                    self.i += 1;
                    return Ok(());
                }
                loop {
                    let _ = self.read_str_raw()?;
                    self.eat(b':')?;
                    self.skip_value()?;
                    match self.peek() {
                        Some(b',') => self.i += 1,
                        Some(b'}') => {
                            self.i += 1;
                            break;
                        }
                        _ => bail!("malformed object in export JSON"),
                    }
                }
            }
            b'[' => {
                self.i += 1;
                if self.peek() == Some(b']') {
                    self.i += 1;
                    return Ok(());
                }
                loop {
                    self.skip_value()?;
                    match self.peek() {
                        Some(b',') => self.i += 1,
                        Some(b']') => {
                            self.i += 1;
                            break;
                        }
                        _ => bail!("malformed array in export JSON"),
                    }
                }
            }
            _ => {
                while self.i < self.b.len()
                    && !matches!(
                        self.b[self.i],
                        b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n'
                    )
                {
                    self.i += 1;
                }
            }
        }
        Ok(())
    }
    fn for_object_fields(
        &mut self,
        mut f: impl FnMut(&str, &mut Self) -> Result<()>,
    ) -> Result<()> {
        self.eat(b'{')?;
        if self.peek() == Some(b'}') {
            self.i += 1;
            return Ok(());
        }
        loop {
            let (key, escaped) = self.read_str_raw()?;
            ensure!(!escaped, "unexpected escaped key in export JSON");
            self.eat(b':')?;
            f(key, self)?;
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    break;
                }
                _ => bail!("malformed object in export JSON"),
            }
        }
        Ok(())
    }
}

#[inline]
fn ensure_slot<T: Default>(v: &mut Vec<T>, idx: usize) {
    if v.len() <= idx {
        v.resize_with(idx + 1, T::default);
    }
}

#[inline]
fn parse_usize_at(b: &[u8], i: &mut usize) -> Option<usize> {
    let start = *i;
    let mut v = 0usize;
    while *i < b.len() && b[*i].is_ascii_digit() {
        v = v.checked_mul(10)?.checked_add(usize::from(b[*i] - b'0'))?;
        *i += 1;
    }
    (*i > start).then_some(v)
}

#[inline]
fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

/// Streaming single-pass NDJSON axiom DAG collector.
/// Stores 8 bytes per expression node in `expr_lo`, spilling overflow axioms
/// (> 64) and rare forward constant references to sparse maps (0 bytes in the
/// common case).
struct ExportParser {
    seen_meta: bool,
    names: Vec<Option<String>>,
    axioms: Vec<String>,
    const_defined: Vec<bool>,
    const_lo: Vec<u64>,
    const_hi: HashMap<usize, Vec<u64>>,
    expr_lo: Vec<u64>,
    expr_hi: HashMap<usize, Vec<u64>>,
    expr_pending: HashMap<usize, Vec<usize>>,
    pending_edges: Vec<(usize, usize)>,
    target_set: HashMap<String, Option<usize>>,
}

impl ExportParser {
    fn new(targets: &[String]) -> Self {
        let mut names = Vec::with_capacity(4096);
        names.push(Some(String::new()));
        Self {
            seen_meta: false,
            names,
            axioms: Vec::new(),
            const_defined: Vec::with_capacity(4096),
            const_lo: Vec::with_capacity(4096),
            const_hi: HashMap::new(),
            expr_lo: Vec::with_capacity(65536),
            expr_hi: HashMap::new(),
            expr_pending: HashMap::new(),
            pending_edges: Vec::new(),
            target_set: targets.iter().map(|t| (t.clone(), None)).collect(),
        }
    }

    #[inline]
    fn set_expr_simple(&mut self, ie: usize, lo: u64) {
        if ie == self.expr_lo.len() {
            self.expr_lo.push(lo);
        } else {
            ensure_slot(&mut self.expr_lo, ie);
            self.expr_lo[ie] = lo;
        }
    }

    fn set_expr_full(&mut self, ie: usize, mask: AxiomSet, pending: Vec<usize>) {
        self.set_expr_simple(ie, mask.lo);
        if !mask.hi.is_empty() {
            self.expr_hi.insert(ie, mask.hi);
        } else if !self.expr_hi.is_empty() {
            self.expr_hi.remove(&ie);
        }
        if !pending.is_empty() {
            self.expr_pending.insert(ie, pending);
        } else if !self.expr_pending.is_empty() {
            self.expr_pending.remove(&ie);
        }
    }

    fn add_const_dep(&self, cid: usize, mask: &mut AxiomSet, pending: &mut Vec<usize>) {
        if self.const_defined.get(cid).copied().unwrap_or(false) {
            mask.lo |= self.const_lo[cid];
            if let Some(hi) = self.const_hi.get(&cid) {
                mask.union_hi(hi);
            }
        } else if !pending.contains(&cid) {
            pending.push(cid);
        }
    }

    fn add_expr_dep(
        &self,
        eid: usize,
        mask: &mut AxiomSet,
        pending: &mut Vec<usize>,
    ) -> Result<()> {
        let lo = *self
            .expr_lo
            .get(eid)
            .context("missing expression in export")?;
        mask.lo |= lo;
        if let Some(hi) = self.expr_hi.get(&eid) {
            mask.union_hi(hi);
        }
        if let Some(p) = self.expr_pending.get(&eid) {
            for &dep in p {
                if !pending.contains(&dep) {
                    pending.push(dep);
                }
            }
        }
        Ok(())
    }

    fn record_const(&mut self, cid: usize, mask: &AxiomSet) {
        ensure_slot(&mut self.const_defined, cid);
        ensure_slot(&mut self.const_lo, cid);
        self.const_defined[cid] = true;
        self.const_lo[cid] |= mask.lo;
        if !mask.hi.is_empty() {
            let entry = self.const_hi.entry(cid).or_default();
            if entry.len() < mask.hi.len() {
                entry.resize(mask.hi.len(), 0);
            }
            for (d, &s) in entry.iter_mut().zip(&mask.hi) {
                *d |= s;
            }
        }
    }

    /// Ultra-fast zero-allocation path for canonical `leanexport` hot records
    /// (`il`, `app`, `const`, `bvar`, `forallE`, `ie`+`lam`/`sort`/`natVal`/`strVal`)
    /// when no >64-axiom overflow or pending forward refs exist.
    #[inline]
    fn try_fast_line(&mut self, b: &[u8]) -> Option<Result<()>> {
        if b.starts_with(b"{\"il\":") {
            return Some(Ok(()));
        }
        if !self.expr_hi.is_empty() || !self.expr_pending.is_empty() || !self.const_hi.is_empty() {
            return None;
        }
        // {"app":{"arg":A,"fn":F},"ie":ID}
        if let Some(rest) = b.strip_prefix(b"{\"app\":{\"arg\":") {
            let mut i = 0;
            let arg = parse_usize_at(rest, &mut i)?;
            if !rest[i..].starts_with(b",\"fn\":") {
                return None;
            }
            i += 6;
            let fn_id = parse_usize_at(rest, &mut i)?;
            if !rest[i..].starts_with(b"},\"ie\":") {
                return None;
            }
            i += 7;
            let ie = parse_usize_at(rest, &mut i)?;
            if rest.get(i..) != Some(b"}") {
                return None;
            }
            let (Some(&ma), Some(&mf)) = (self.expr_lo.get(arg), self.expr_lo.get(fn_id)) else {
                return Some(Err(anyhow::anyhow!("missing expression in export")));
            };
            self.set_expr_simple(ie, ma | mf);
            return Some(Ok(()));
        }
        // {"const":{"name":C,"us":[...]},"ie":ID}
        if let Some(rest) = b.strip_prefix(b"{\"const\":{\"name\":") {
            let mut i = 0;
            let cid = parse_usize_at(rest, &mut i)?;
            if !self.const_defined.get(cid).copied().unwrap_or(false) {
                return None;
            }
            let ie_pos = find_bytes(&rest[i..], b"},\"ie\":")?;
            let mut j = i + ie_pos + 7;
            let ie = parse_usize_at(rest, &mut j)?;
            if rest.get(j..) != Some(b"}") {
                return None;
            }
            let m = self.const_lo[cid];
            self.set_expr_simple(ie, m);
            return Some(Ok(()));
        }
        // {"bvar":K,"ie":ID}
        if let Some(rest) = b.strip_prefix(b"{\"bvar\":") {
            let ie_pos = find_bytes(rest, b",\"ie\":")?;
            let mut j = ie_pos + 6;
            let ie = parse_usize_at(rest, &mut j)?;
            if rest.get(j..) != Some(b"}") {
                return None;
            }
            self.set_expr_simple(ie, 0);
            return Some(Ok(()));
        }
        // {"forallE":{"binderInfo":"...","body":B,"name":N,"type":T},"ie":ID}
        if let Some(rest) = b.strip_prefix(b"{\"forallE\":") {
            let b_pos = find_bytes(rest, b"\"body\":")?;
            let mut j = b_pos + 7;
            let body = parse_usize_at(rest, &mut j)?;
            let t_pos = find_bytes(&rest[j..], b"\"type\":")?;
            let mut k = j + t_pos + 7;
            let ty = parse_usize_at(rest, &mut k)?;
            if !rest[k..].starts_with(b"},\"ie\":") {
                return None;
            }
            k += 7;
            let ie = parse_usize_at(rest, &mut k)?;
            if rest.get(k..) != Some(b"}") {
                return None;
            }
            let (Some(&mb), Some(&mt)) = (self.expr_lo.get(body), self.expr_lo.get(ty)) else {
                return Some(Err(anyhow::anyhow!("missing expression in export")));
            };
            self.set_expr_simple(ie, mb | mt);
            return Some(Ok(()));
        }
        // {"ie":ID,"lam":...} or {"ie":ID,"sort":...}
        if let Some(rest) = b.strip_prefix(b"{\"ie\":") {
            let mut i = 0;
            let ie = parse_usize_at(rest, &mut i)?;
            let tail = &rest[i..];
            if tail.starts_with(b",\"sort\":")
                || tail.starts_with(b",\"natVal\":")
                || tail.starts_with(b",\"strVal\":")
            {
                self.set_expr_simple(ie, 0);
                return Some(Ok(()));
            }
            if let Some(lam) = tail.strip_prefix(b",\"lam\":{") {
                let b_pos = find_bytes(lam, b"\"body\":")?;
                let mut j = b_pos + 7;
                let body = parse_usize_at(lam, &mut j)?;
                let t_pos = find_bytes(&lam[j..], b"\"type\":")?;
                let mut k = j + t_pos + 7;
                let ty = parse_usize_at(lam, &mut k)?;
                if lam.get(k..) != Some(b"}}") {
                    return None;
                }
                let (Some(&mb), Some(&mt)) = (self.expr_lo.get(body), self.expr_lo.get(ty)) else {
                    return Some(Err(anyhow::anyhow!("missing expression in export")));
                };
                self.set_expr_simple(ie, mb | mt);
                return Some(Ok(()));
            }
        }
        None
    }

    fn feed_line(&mut self, raw: &[u8], expected_lean: &V) -> Result<()> {
        let mut start = 0;
        let mut end = raw.len();
        while start < end && raw[start].is_ascii_whitespace() {
            start += 1;
        }
        while end > start && raw[end - 1].is_ascii_whitespace() {
            end -= 1;
        }
        if start == end {
            return Ok(());
        }
        let b = &raw[start..end];
        if !self.seen_meta {
            self.seen_meta = true;
            let meta: V = serde_json::from_slice(b)?;
            ensure!(
                &meta["meta"]["lean"] == expected_lean,
                "export metadata disagrees with Lean"
            );
            return Ok(());
        }
        if let Some(res) = self.try_fast_line(b) {
            return res;
        }
        // Rare structured records: fall back to serde_json for full fidelity.
        if b.starts_with(b"{\"inductive\":")
            || b.starts_with(b"{\"rec\":")
            || find_bytes(b, b"\"inductive\":").is_some()
            || find_bytes(b, b"\"rec\":").is_some()
        {
            let item: V = serde_json::from_slice(b)?;
            let mut decl_cids = Vec::new();
            let mut mask = AxiomSet::default();
            let mut pending = Vec::new();
            if let Some(ind) = item.get("inductive") {
                for key in ["types", "ctors", "recs"] {
                    for entry in ind[key].as_array().into_iter().flatten() {
                        let cid =
                            entry["name"].as_u64().context("invalid inductive name")? as usize;
                        decl_cids.push(cid);
                        let tid =
                            entry["type"].as_u64().context("invalid inductive type")? as usize;
                        self.add_expr_dep(tid, &mut mask, &mut pending)?;
                        if let Some(rules) = entry.get("rules").and_then(V::as_array) {
                            for rule in rules {
                                let rhs =
                                    rule["rhs"].as_u64().context("invalid recursor rule")? as usize;
                                self.add_expr_dep(rhs, &mut mask, &mut pending)?;
                            }
                        }
                    }
                }
            }
            if let Some(rec) = item.get("rec") {
                let cid = rec["name"].as_u64().context("invalid rec name")? as usize;
                decl_cids.push(cid);
                let tid = rec["type"].as_u64().context("invalid rec type")? as usize;
                self.add_expr_dep(tid, &mut mask, &mut pending)?;
                if let Some(rules) = rec.get("rules").and_then(V::as_array) {
                    for rule in rules {
                        let rhs = rule["rhs"].as_u64().context("invalid rec rule")? as usize;
                        self.add_expr_dep(rhs, &mut mask, &mut pending)?;
                    }
                }
            }
            pending.retain(|cid| !decl_cids.contains(cid));
            let mut unresolved = Vec::new();
            for cid in pending {
                if self.const_defined.get(cid).copied().unwrap_or(false) {
                    mask.lo |= self.const_lo[cid];
                    if let Some(hi) = self.const_hi.get(&cid) {
                        mask.union_hi(hi);
                    }
                } else {
                    unresolved.push(cid);
                }
            }
            for &cid in &decl_cids {
                self.record_const(cid, &mask);
                for &dep in &unresolved {
                    self.pending_edges.push((cid, dep));
                }
            }
            return Ok(());
        }
        if find_bytes(b, b"\"mdata\":").is_some() {
            let item: V = serde_json::from_slice(b)?;
            let ie = item["ie"].as_u64().context("missing mdata ie")? as usize;
            let inner = item["mdata"]["expr"]
                .as_u64()
                .context("missing mdata expr")? as usize;
            let mut mask = AxiomSet::default();
            let mut pending = Vec::new();
            self.add_expr_dep(inner, &mut mask, &mut pending)?;
            self.set_expr_full(ie, mask, pending);
            return Ok(());
        }

        let mut scan = JsonScan::new(b);
        let mut id_in: Option<usize> = None;
        let mut id_ie: Option<usize> = None;
        let mut is_il = false;
        let mut name_str: Option<(usize, String)> = None;
        let mut name_num: Option<(usize, u64)> = None;
        let mut expr_tag: Option<&'static str> = None;
        let mut expr_refs: [Option<usize>; 3] = [None; 3];
        let mut expr_const: Option<usize> = None;
        let mut decl_tag: Option<&'static str> = None;
        let mut decl_name: Option<usize> = None;
        let mut decl_type: Option<usize> = None;
        let mut decl_val: Option<usize> = None;

        scan.for_object_fields(|k, s| {
            match k {
                "in" => id_in = Some(s.read_usize()?),
                "ie" => id_ie = Some(s.read_usize()?),
                "il" => {
                    is_il = true;
                    s.skip_value()?;
                }
                "str" => {
                    let (mut pre, mut val) = (None, None);
                    s.for_object_fields(|fk, fs| {
                        match fk {
                            "pre" => pre = Some(fs.read_usize()?),
                            "str" => val = Some(fs.read_str()?),
                            _ => fs.skip_value()?,
                        }
                        Ok(())
                    })?;
                    name_str = Some((
                        pre.context("missing str pre")?,
                        val.context("missing str value")?,
                    ));
                }
                "num" => {
                    let (mut pre, mut val) = (None, None);
                    s.for_object_fields(|fk, fs| {
                        match fk {
                            "pre" => pre = Some(fs.read_usize()?),
                            "i" => val = Some(fs.read_u64()?),
                            _ => fs.skip_value()?,
                        }
                        Ok(())
                    })?;
                    name_num = Some((
                        pre.context("missing num pre")?,
                        val.context("missing num value")?,
                    ));
                }
                "bvar" | "sort" | "natVal" | "strVal" => {
                    expr_tag = Some("leaf");
                    s.skip_value()?;
                }
                "const" => {
                    expr_tag = Some("const");
                    s.for_object_fields(|fk, fs| {
                        if fk == "name" {
                            expr_const = Some(fs.read_usize()?);
                        } else {
                            fs.skip_value()?;
                        }
                        Ok(())
                    })?;
                }
                "app" => {
                    expr_tag = Some("app");
                    s.for_object_fields(|fk, fs| {
                        match fk {
                            "fn" => expr_refs[0] = Some(fs.read_usize()?),
                            "arg" => expr_refs[1] = Some(fs.read_usize()?),
                            _ => fs.skip_value()?,
                        }
                        Ok(())
                    })?;
                }
                "lam" | "forallE" => {
                    expr_tag = Some("binder");
                    s.for_object_fields(|fk, fs| {
                        match fk {
                            "type" => expr_refs[0] = Some(fs.read_usize()?),
                            "body" => expr_refs[1] = Some(fs.read_usize()?),
                            _ => fs.skip_value()?,
                        }
                        Ok(())
                    })?;
                }
                "letE" => {
                    expr_tag = Some("letE");
                    s.for_object_fields(|fk, fs| {
                        match fk {
                            "type" => expr_refs[0] = Some(fs.read_usize()?),
                            "value" => expr_refs[1] = Some(fs.read_usize()?),
                            "body" => expr_refs[2] = Some(fs.read_usize()?),
                            _ => fs.skip_value()?,
                        }
                        Ok(())
                    })?;
                }
                "proj" => {
                    expr_tag = Some("proj");
                    s.for_object_fields(|fk, fs| {
                        match fk {
                            "typeName" => expr_const = Some(fs.read_usize()?),
                            "struct" => expr_refs[0] = Some(fs.read_usize()?),
                            _ => fs.skip_value()?,
                        }
                        Ok(())
                    })?;
                }
                "thm" | "def" | "opaque" | "axiom" | "quot" => {
                    decl_tag = Some(match k {
                        "thm" => "thm",
                        "def" => "def",
                        "opaque" => "opaque",
                        "axiom" => "axiom",
                        _ => "quot",
                    });
                    s.for_object_fields(|fk, fs| {
                        match fk {
                            "name" => decl_name = Some(fs.read_usize()?),
                            "type" => decl_type = Some(fs.read_usize()?),
                            "value" => decl_val = Some(fs.read_usize()?),
                            _ => fs.skip_value()?,
                        }
                        Ok(())
                    })?;
                }
                _ => s.skip_value()?,
            }
            Ok(())
        })?;

        if is_il {
            return Ok(());
        }
        if let Some(idx) = id_in {
            ensure_slot(&mut self.names, idx);
            if let Some((pre, seg)) = name_str {
                if let Some(Some(prefix)) = self.names.get(pre) {
                    let full = if prefix.is_empty() {
                        seg
                    } else {
                        format!("{prefix}.{seg}")
                    };
                    self.names[idx] = Some(full);
                }
            } else if let Some((pre, num)) = name_num
                && let Some(Some(prefix)) = self.names.get(pre)
            {
                let full = if prefix.is_empty() {
                    num.to_string()
                } else {
                    format!("{prefix}.{num}")
                };
                self.names[idx] = Some(full);
            }
            return Ok(());
        }
        if let Some(ie) = id_ie {
            let tag = expr_tag.context("unknown export expression record")?;
            let mut mask = AxiomSet::default();
            let mut pending = Vec::new();
            match tag {
                "leaf" => (),
                "const" => {
                    let cid = expr_const.context("missing const name")?;
                    self.add_const_dep(cid, &mut mask, &mut pending);
                }
                "app" | "binder" => {
                    self.add_expr_dep(
                        expr_refs[0].context("missing expr child 0")?,
                        &mut mask,
                        &mut pending,
                    )?;
                    self.add_expr_dep(
                        expr_refs[1].context("missing expr child 1")?,
                        &mut mask,
                        &mut pending,
                    )?;
                }
                "letE" => {
                    for r in expr_refs {
                        self.add_expr_dep(
                            r.context("missing letE child")?,
                            &mut mask,
                            &mut pending,
                        )?;
                    }
                }
                "proj" => {
                    let cid = expr_const.context("missing proj typeName")?;
                    self.add_const_dep(cid, &mut mask, &mut pending);
                    self.add_expr_dep(
                        expr_refs[0].context("missing proj struct")?,
                        &mut mask,
                        &mut pending,
                    )?;
                }
                _ => bail!("unknown export expression kind"),
            }
            self.set_expr_full(ie, mask, pending);
            return Ok(());
        }
        if let Some(tag) = decl_tag {
            let cid = decl_name.context("missing declaration name")?;
            let mut mask = AxiomSet::default();
            let mut pending = Vec::new();
            if tag == "axiom" {
                let ax_name = self
                    .names
                    .get(cid)
                    .and_then(Option::as_ref)
                    .context("unnamed axiom")?
                    .clone();
                let bit = self.axioms.len();
                self.axioms.push(ax_name);
                mask.set(bit);
            }
            let tid = decl_type.context("missing declaration type")?;
            self.add_expr_dep(tid, &mut mask, &mut pending)?;
            if matches!(tag, "thm" | "def" | "opaque") {
                let vid = decl_val.context("missing declaration value")?;
                self.add_expr_dep(vid, &mut mask, &mut pending)?;
            }
            self.record_const(cid, &mask);
            for dep in pending {
                if dep == cid {
                    continue;
                }
                if self.const_defined.get(dep).copied().unwrap_or(false) {
                    let dep_lo = self.const_lo[dep];
                    self.const_lo[cid] |= dep_lo;
                    if let Some(hi) = self.const_hi.get(&dep).cloned() {
                        let entry = self.const_hi.entry(cid).or_default();
                        if entry.len() < hi.len() {
                            entry.resize(hi.len(), 0);
                        }
                        for (d, s) in entry.iter_mut().zip(hi) {
                            *d |= s;
                        }
                    }
                } else {
                    self.pending_edges.push((cid, dep));
                }
            }
            if tag == "thm"
                && let Some(Some(name)) = self.names.get(cid)
                && let Some(slot) = self.target_set.get_mut(name.as_str())
            {
                *slot = Some(cid);
            }
            return Ok(());
        }
        bail!("unknown export record");
    }

    fn finish(mut self, lean: &V, targets: &[String]) -> Result<V> {
        ensure!(self.seen_meta, "empty proof export");
        if !self.pending_edges.is_empty() {
            let mut changed = true;
            while changed {
                changed = false;
                for &(dst, src) in &self.pending_edges {
                    if src < self.const_lo.len() && dst < self.const_lo.len() {
                        let old = self.const_lo[dst];
                        self.const_lo[dst] |= self.const_lo[src];
                        if self.const_lo[dst] != old {
                            changed = true;
                        }
                        if let Some(src_hi) = self.const_hi.get(&src).cloned() {
                            let entry = self.const_hi.entry(dst).or_default();
                            if entry.len() < src_hi.len() {
                                entry.resize(src_hi.len(), 0);
                            }
                            for (d, s) in entry.iter_mut().zip(src_hi) {
                                let o = *d;
                                *d |= s;
                                if *d != o {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut sorted_targets: Vec<&String> = targets.iter().collect();
        sorted_targets.sort();
        let mut report_axioms = serde_json::Map::new();
        for target in sorted_targets {
            let cid = self
                .target_set
                .get(target.as_str())
                .copied()
                .flatten()
                .context("incomplete proof export")?;
            let mask = AxiomSet {
                lo: self.const_lo[cid],
                hi: self.const_hi.get(&cid).cloned().unwrap_or_default(),
            };
            let deps = mask.collect_names(&self.axioms);
            report_axioms.insert(target.clone(), j!(deps));
        }
        Ok(j!({"lean": lean, "axioms": V::Object(report_axioms)}))
    }
}

#[cfg(test)]
fn parse_export<R: Read>(mut reader: R, lean: &V, targets: &[String]) -> Result<V> {
    let mut parser = ExportParser::new(targets);
    let mut buf = Vec::new();
    reader.read_to_end(&mut buf)?;
    for line in buf.split(|&b| b == b'\n') {
        parser.feed_line(line, lean)?;
    }
    parser.finish(lean, targets)
}

fn release(
    module: &str,
    targets: &[String],
    extra: Option<&Path>,
    source: Option<&str>,
) -> Result<V> {
    library::get()?
        .with(|lean, root, lean_meta| replay(lean, root, lean_meta, module, targets, extra, source))
}

fn replay(
    lean: &Path,
    root: &Path,
    lean_meta: &V,
    module: &str,
    targets: &[String],
    extra: Option<&Path>,
    source: Option<&str>,
) -> Result<V> {
    let set: Set<_> = targets.iter().map(String::as_str).collect();
    ensure!(
        !set.is_empty() && set.len() == targets.len(),
        "empty or duplicate proof targets"
    );
    ensure!(
        set.iter()
            .copied()
            .chain([module])
            .all(|s| s.split('.').all(identifier)),
        "invalid proof name"
    );
    // Lean's own modules come first, so no other folder can replace one.
    let own = lean.join("lib/lean");
    let base = root.join(library::MODULES);
    let path = std::env::join_paths([Some(own.as_path()), extra, Some(&base)].iter().flatten())?;
    let tool = |name: &str| {
        let mut cmd = Command::new(lean.join("bin").join(name));
        // The exporter would ask the first `lean` in PATH for its folder.
        cmd.env("LEAN_SYSROOT", lean);
        cmd.env("LEAN_PATH", &path).current_dir(root);
        cmd
    };
    if let (Some(dir), Some(src)) = (extra, source) {
        let file = dir.join(format!("{module}.lean"));
        std::fs::write(&file, src)?;
        let _ = run_file(
            tool("lean")
                .args(["-DwarningAsError=true", "-R"])
                .arg(dir)
                .arg("-o")
                .arg(file.with_extension("olean"))
                .arg(&file),
            empty_file()?,
        )?;
    }

    // Stream `leanexport` stdout directly into `nanoda_bin` stdin while scanning
    // complete NDJSON lines in memory: zero temp-file I/O and overlapped execution.
    let mut exp_stderr = tempfile::tempfile()?;
    let mut exp_cmd = tool("leanexport");
    exp_cmd.args([module, "--"]).args(targets);
    let exp_name = exp_cmd.get_program().to_string_lossy().into_owned();
    let mut exp_child = exp_cmd
        .stdin(empty_file()?)
        .stdout(Stdio::piped())
        .stderr(exp_stderr.try_clone()?)
        .spawn()
        .with_context(|| format!("starting {exp_name:?}"))?;

    let mut nan_stdout = tempfile::tempfile()?;
    let mut nan_stderr = tempfile::tempfile()?;
    let mut nan_cmd = tool("nanoda_bin");
    nan_cmd.arg("nanoda.json");
    let nan_name = nan_cmd.get_program().to_string_lossy().into_owned();
    let mut nan_child = match nan_cmd
        .stdin(Stdio::piped())
        .stdout(nan_stdout.try_clone()?)
        .stderr(nan_stderr.try_clone()?)
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            let _ = exp_child.kill();
            let _ = exp_child.wait();
            return Err(e).with_context(|| format!("starting {nan_name:?}"));
        }
    };

    let deadline = Instant::now() + Duration::from_secs(90);
    let mut exp_out = exp_child.stdout.take().expect("piped leanexport stdout");
    let mut nan_in = Some(nan_child.stdin.take().expect("piped nanoda stdin"));
    let mut parser = ExportParser::new(targets);
    let mut parse_err: Option<anyhow::Error> = None;
    let mut nanoda_broken = false;
    let mut chunk = [0u8; 64 * 1024];
    let mut line_buf = Vec::with_capacity(4096);

    loop {
        let n = exp_out.read(&mut chunk)?;
        if n == 0 {
            break;
        }
        let data = &chunk[..n];
        if let Some(stdin) = nan_in.as_mut()
            && let Err(e) = stdin.write_all(data)
        {
            if e.kind() == std::io::ErrorKind::BrokenPipe {
                nanoda_broken = true;
                nan_in = None;
                let _ = exp_child.kill();
                break;
            }
            let _ = exp_child.kill();
            let _ = nan_child.kill();
            let _ = exp_child.wait();
            let _ = nan_child.wait();
            return Err(e.into());
        }
        if parse_err.is_none() {
            let mut slice = data;
            while let Some(pos) = slice.iter().position(|&c| c == b'\n') {
                if line_buf.is_empty() {
                    if let Err(e) = parser.feed_line(&slice[..pos], lean_meta) {
                        parse_err = Some(e);
                        break;
                    }
                } else {
                    line_buf.extend_from_slice(&slice[..pos]);
                    if let Err(e) = parser.feed_line(&line_buf, lean_meta) {
                        parse_err = Some(e);
                        line_buf.clear();
                        break;
                    }
                    line_buf.clear();
                }
                slice = &slice[pos + 1..];
            }
            if parse_err.is_none() && !slice.is_empty() {
                line_buf.extend_from_slice(slice);
            }
        }
    }
    if !nanoda_broken
        && parse_err.is_none()
        && !line_buf.is_empty()
        && let Err(e) = parser.feed_line(&line_buf, lean_meta)
    {
        parse_err = Some(e);
    }
    drop(nan_in);
    drop(exp_out);

    let exp_status = wait_with_deadline(&mut exp_child, &exp_name, deadline)?;
    let nan_status = wait_with_deadline(&mut nan_child, &nan_name, deadline)?;

    if !nanoda_broken && (!exp_status.success() || exp_stderr.metadata()?.len() != 0) {
        let mut dummy = empty_file()?;
        let detail = read_error_detail(&mut dummy, &mut exp_stderr)?;
        bail!("{exp_name:?} failed: {detail}");
    }
    if !nan_status.success() || nan_stderr.metadata()?.len() != 0 {
        let detail = read_error_detail(&mut nan_stdout, &mut nan_stderr)?;
        bail!("{nan_name:?} failed: {detail}");
    }
    if let Some(e) = parse_err {
        return Err(e);
    }
    nan_stdout.rewind()?;
    let mut receipt = String::new();
    nan_stdout.read_to_string(&mut receipt)?;
    let success = receipt.lines().any(|s| {
        s.split_once("Checked ")
            .and_then(|(_, s)| s.split_once(" declarations with no errors"))
            .is_some_and(|(n, _)| n.parse::<u64>().is_ok_and(|v| v > 0))
    });
    ensure!(success, "missing external kernel confirmation");
    parser.finish(lean_meta, targets)
}

pub fn check(source: &str, targets: &[String]) -> Result<V> {
    let temp = tempfile::tempdir()?;
    release("Submission", targets, Some(temp.path()), Some(source))
}

#[cfg(test)]
pub fn independent(module: &str, targets: &[String], extra: Option<&Path>) -> Result<V> {
    release(module, targets, extra, None)
}

#[test]
fn live_and_imported_dependencies_agree() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = Some(tmp.path());
    let names = ["Example.direct".into(), "Example.ext".into()];
    let source = "namespace Example\ntheorem direct : True := True.intro\ntheorem ext (p q : Prop) (h : p ↔ q) : p = q := propext h\nend Example\n";
    let report = release("Submission", &names, dir, Some(source))?;
    assert_eq!(report, independent("Submission", &names, dir)?);
    assert_eq!(report["axioms"][&names[0]], j!([]));
    assert_eq!(report["axioms"][&names[1]], j!(["propext"]));
    assert!(check("theorem missing : False := by sorry", &["missing".into()]).is_err());
    assert!(check(source, &["Example.absent".into()]).is_err());
    Ok(())
}

pub fn emit(path: Option<&Path>, mut source: String, targets: &[String]) -> Result<()> {
    if let Some(path) = path {
        for target in targets {
            source += &format!("#print axioms {target}\n");
        }
        write_new(path, &source)?;
    }
    Ok(())
}

#[test]
fn export_must_agree_on_targets_and_axioms() {
    let data = br#"{"meta":{"lean":1}}
{"in":1,"str":{"pre":0,"str":"direct"}}
{"in":2,"str":{"pre":0,"str":"propext"}}
{"in":3,"str":{"pre":0,"str":"ext"}}
{"ie":0,"sort":0}
{"axiom":{"name":2,"type":0}}
{"const":{"name":2,"us":[]},"ie":1}
{"thm":{"name":1,"type":0,"value":0}}
{"thm":{"name":3,"type":0,"value":1}}"#;
    let targets = ["direct".to_owned(), "ext".to_owned()];
    let report = parse_export(&data[..], &j!(1), &targets).unwrap();
    assert_eq!(report["axioms"]["direct"], j!([]));
    assert_eq!(report["axioms"]["ext"], j!(["propext"]));
    assert!(parse_export(&data[..], &j!(2), &targets).is_err());
    assert!(parse_export(&data[..], &j!(1), &["absent".into()]).is_err());
    // Unnamed axiom fails closed.
    let bad_ax = br#"{"meta":{"lean":1}}
{"ie":0,"sort":0}
{"axiom":{"name":99,"type":0}}"#;
    assert!(parse_export(&bad_ax[..], &j!(1), &["direct".into()]).is_err());
}
