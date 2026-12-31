//! Open registry for mathematical families and Lean theory extensions.
//!
//! Built-in domain packs (enabled via Cargo features) and downstream crates both
//! plug into Problema through [`FamilySpec`] and [`LeanExtension`].
use crate::error::Error;
use crate::fractions::Fraction;
use anyhow::{Result, ensure};
use serde_json::Value as V;
use std::sync::{OnceLock, RwLock};

/// One wording/proof form of a registered family.
#[derive(Clone, Copy, Debug)]
pub struct FormSpec {
    /// ASCII opening line used by the controlled English statement.
    pub wording: &'static str,
    /// Lean attribute/option preamble emitted before the family reference.
    pub options: &'static str,
    /// Equivalence theorem replacing the noncomputable reading by the solver.
    pub exact: Option<&'static str>,
    /// Lean proof term establishing fidelity between reading and compiled model.
    pub fidelity: &'static str,
}

/// Complete specification of a finite rational problem family.
///
/// Downstream crates can register custom families via [`register_family`] alongside
/// their Lean theory sources via [`register_lean_extension`].
#[derive(Clone, Copy)]
pub struct FamilySpec {
    /// Leading JSON operator tag naming this family (e.g. `"linsolve"`).
    pub tag: &'static str,
    /// Supported wording/proof forms; [`Self::form`] selects an index into this slice.
    pub forms: &'static [FormSpec],
    pub form: fn(&V) -> usize,
    /// All operator names introduced by this family.
    pub operators: &'static [&'static str],
    /// Lower a validated question into the computable Lean solver expression.
    pub raw: fn(&V) -> Result<String>,
    /// Lower a validated question into the independent Lean reference reading.
    pub reading: fn(&V) -> Result<String>,
    /// Untrusted Rust evaluator returning the partial rational results.
    pub values: fn(&V) -> Result<Vec<Option<Fraction>>>,
    /// Optional size/resource guard checked before search.
    pub check_size: Option<fn(&V) -> Result<()>>,
    /// Whether `Problema.dictionary` in Lean includes a topic named `tag`.
    pub stated: bool,
    /// Relative Lean + Nanoda work units of one check (1 = ordinary family).
    pub cost: fn(&V) -> usize,
}

/// Additional Lean 4 source files and dictionary/library entries supplied by an
/// external crate.
#[derive(Clone, Debug)]
pub struct LeanExtension {
    /// Relative file paths under the Lean root paired with UTF-8 source bytes.
    pub sources: &'static [(&'static str, &'static [u8])],
    /// Lean module names to import (e.g. `"Problema.MyTheory"`).
    pub imports: &'static [&'static str],
    /// `(topic_word, reading_fn)` entries added to `Problema.dictionary`.
    pub topics: &'static [(&'static str, &'static str)],
    /// `(word, reading_fn, solver_ns)` entries registered in `Problema.General.Library`.
    pub registrations: &'static [(&'static str, &'static str, &'static str)],
}

static EXTRA_FAMILIES: OnceLock<RwLock<Vec<&'static FamilySpec>>> = OnceLock::new();
static EXTRA_LEAN: OnceLock<RwLock<Vec<LeanExtension>>> = OnceLock::new();

fn family_store() -> &'static RwLock<Vec<&'static FamilySpec>> {
    EXTRA_FAMILIES.get_or_init(|| RwLock::new(Vec::new()))
}

fn lean_store() -> &'static RwLock<Vec<LeanExtension>> {
    EXTRA_LEAN.get_or_init(|| RwLock::new(Vec::new()))
}

/// Register a custom finite rational family at runtime.
///
/// Must be called before certifying questions that use `spec.tag`.
pub fn register_family(spec: &'static FamilySpec) -> std::result::Result<(), Error> {
    register_family_inner(spec).map_err(Error::from)
}

fn register_family_inner(spec: &'static FamilySpec) -> Result<()> {
    ensure!(!spec.tag.is_empty(), "family tag must not be empty");
    ensure!(
        !spec.forms.is_empty(),
        "family `{}` must declare at least one form",
        spec.tag
    );
    for f in spec.forms {
        ensure!(
            f.wording.is_ascii(),
            "family `{}` opening wording must be ASCII",
            spec.tag
        );
    }
    ensure!(
        crate::fragments::builtin_named(spec.tag).is_none(),
        "family `{}` is already registered as a built-in family",
        spec.tag
    );
    let mut guard = family_store()
        .write()
        .map_err(|_| anyhow::anyhow!("family registry lock poisoned"))?;
    ensure!(
        !guard.iter().any(|f| f.tag == spec.tag),
        "family `{}` is already registered",
        spec.tag
    );
    guard.push(spec);
    Ok(())
}

/// Register additional Lean 4 modules and dictionary/library entries for custom
/// families. Must be called before the first Lean/Nanoda verification in a process.
pub fn register_lean_extension(ext: LeanExtension) -> std::result::Result<(), Error> {
    register_lean_inner(ext).map_err(Error::from)
}

fn register_lean_inner(ext: LeanExtension) -> Result<()> {
    ensure!(
        !crate::library::is_initialized(),
        "cannot register Lean extensions after the Lean library has been initialized"
    );
    for (path, _) in ext.sources {
        ensure!(
            !path.is_empty() && !path.starts_with('/') && !path.contains(".."),
            "invalid Lean extension source path `{path}`"
        );
    }
    let mut guard = lean_store()
        .write()
        .map_err(|_| anyhow::anyhow!("Lean extension registry lock poisoned"))?;
    guard.push(ext);
    Ok(())
}

/// Every currently active family (enabled built-in packs plus registered extensions).
pub fn families() -> Vec<&'static FamilySpec> {
    let mut out: Vec<&'static FamilySpec> = crate::fragments::FAMILIES.iter().collect();
    if let Some(store) = EXTRA_FAMILIES.get()
        && let Ok(guard) = store.read()
    {
        out.extend(guard.iter().copied());
    }
    out
}

/// Look up an active family by its leading operator tag.
pub fn find(tag: &str) -> Option<&'static FamilySpec> {
    if let Some(f) = crate::fragments::builtin_named(tag) {
        return Some(f);
    }
    EXTRA_FAMILIES
        .get()
        .and_then(|store| store.read().ok())
        .and_then(|guard| guard.iter().copied().find(|f| f.tag == tag))
}

pub(crate) fn lean_extensions() -> Vec<LeanExtension> {
    EXTRA_LEAN
        .get()
        .and_then(|store| store.read().ok())
        .map(|g| g.clone())
        .unwrap_or_default()
}
