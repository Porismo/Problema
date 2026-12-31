//! Optional, feature-gated mathematical domain packs.
//!
//! Each pack groups related finite rational theories and registers them into
//! the open [`crate::registry`] when enabled.

#[cfg(feature = "algebra")]
pub mod algebra;
#[cfg(feature = "analysis")]
pub mod analysis;
#[cfg(feature = "combinatorics")]
pub mod combinatorics;
#[cfg(feature = "geometry")]
pub mod geometry;
#[cfg(feature = "probability")]
pub mod probability;
#[cfg(feature = "templates")]
pub mod templates;
#[cfg(feature = "topology")]
pub mod topology;
