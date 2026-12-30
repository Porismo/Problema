//! Generate and independently certify mathematical problems.
//! All public release paths replay proofs in Lean and Nanoda.
//!
//! The feature `manifest`, on by default, adds declarations for other solvers.
//! The feature `measure` adds the coverage standard.
#![forbid(unsafe_code)]
mod arithmetic;
pub mod compression;
mod diagnostics;
mod exact;
pub mod family;
mod fractions;
mod fragments;
mod general;
mod generate;
pub mod language;
mod library;
mod limits;
mod linear;
mod logic;
#[cfg(feature = "manifest")]
mod manifest;
mod model;
pub mod orbits;
mod ratios;
mod reference;
pub mod reformulation;
pub mod relate;
mod replay;
#[cfg(feature = "measure")]
pub mod standard;
mod systems;
mod unions;
mod verify;
mod wire;

// Finite rational families registered in fragments.rs.
mod approach;
mod compactness;
mod components;
mod conjectures;
mod continuity;
mod convergence;
mod coordinate;
mod counting;
mod derivatives;
mod distribution;
mod divisors;
mod equations;
mod estimation;
mod evolution;
mod extensions;
mod factors;
mod fieldsolve;
mod finitegroups;
mod generating;
mod homeomorphism;
mod induction;
mod inference;
mod integrals;
mod linsolve;
mod matrices;
mod measure;
mod moments;
mod nonlinear;
mod ode;
mod pde;
mod piecewise;
mod plane;
mod polynomial;
mod polyroots;
mod polysys;
mod probabilities;
mod projections;
mod quantified;
mod radicals;
mod recurrence;
mod regions;
mod regression;
mod ringpoly;
mod rings;
mod rotations;
mod runs;
mod signs;
mod solids;
mod spectrum;
mod subspaces;
mod summation;
mod symmetry;
mod topology;
mod triangles;
mod trigpoly;
mod values;
mod walks;

pub use diagnostics::{audit, compare};
#[cfg(feature = "manifest")]
pub use manifest::{manifest, manifest_answer, manifest_parts, manifest_parts_answer};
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
