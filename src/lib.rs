//! Generate and independently certify mathematical problems with Lean 4 and Nanoda.
//!
//! All public release paths replay proofs through Lean and an independent external
//! type checker (`nanoda_bin`) with strict axiom checking (`Quot.sound`,
//! `Classical.choice`, `propext`).
//!
//! # Feature Architecture
//!
//! - **Generic core (`default-features = false`)**: wire format, proof replay,
//!   controlled-English fidelity, parameterized families, exact rational
//!   arithmetic, finite-domain/integer/logic models, the General language, and
//!   the open [`registry`] for custom domain extensions.
//! - **Reusable math packs (`math`, on by default)**: granular domain packs
//!   `algebra`, `analysis`, `geometry`, `topology`, `probability`, and
//!   `combinatorics`.
//! - **Opt-in templates (`templates` / `full`)**: graph walks, reserve
//!   processes, inductive rules, and Horn theories.
//! - **CLI (`cli`, on by default)**: gates `clap` and the `problema` binary so
//!   library-only callers do not pull CLI dependencies.
#![forbid(unsafe_code)]

mod arithmetic;
mod diagnostics;
pub mod error;
#[cfg(feature = "algebra")]
#[doc(hidden)]
pub mod exact;
pub mod family;
#[doc(hidden)]
pub mod fractions;
#[doc(hidden)]
pub mod fragments;
mod general;
#[doc(hidden)]
pub mod generate;
pub mod language;
#[doc(hidden)]
pub mod library;
#[doc(hidden)]
pub mod limits;
#[doc(hidden)]
pub mod linear;
#[doc(hidden)]
pub mod logic;
#[doc(hidden)]
pub mod model;
#[doc(hidden)]
pub mod packs;
#[doc(hidden)]
pub mod ratios;
#[doc(hidden)]
pub mod reference;
pub mod reformulation;
pub mod registry;
#[doc(hidden)]
pub mod replay;
#[doc(hidden)]
pub mod systems;
#[doc(hidden)]
pub mod unions;
mod values;
#[doc(hidden)]
pub mod verify;
#[doc(hidden)]
pub mod wire;

pub use diagnostics::{audit, compare};
pub use error::{Error, ErrorKind};
pub use serde_json::Value;
pub use verify::{Check, Judgment, Outcome, generate, verify};
pub use wire::{parse_json, read};

use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Value as V, json as j};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
use std::path::Path;
use wire::*;

#[cfg(test)]
mod tests;
