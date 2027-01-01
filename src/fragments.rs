//! Built-in finite rational families and dynamic lookup through [`crate::registry`].
//!
//! Each enabled domain pack registers its families here using the same
//! [`registry::FamilySpec`] schema available to downstream crates.
use super::*;
pub use registry::{FamilySpec as Family, FormSpec as Form};

// Keep elaboration from expanding the original problem before rewriting it
// with the equivalence theorem. Kernel decisions evaluate the compiled form.
// All proof names come from this closed list, never from input text.
#[allow(unused_macros)]
macro_rules! form {
    ($wording:expr, $namespace:ident) => {
        Form {
            wording: $wording,
            options: concat!(
                "attribute [local irreducible] ",
                stringify!($namespace),
                ".solve ",
                stringify!($namespace),
                ".reading\n"
            ),
            exact: Some(concat!(stringify!($namespace), ".exact")),
            fidelity: concat!(
                "by simp only [reference, ",
                stringify!($namespace),
                ".exact]; exact ⟨rfl, rfl, rfl, rfl⟩"
            ),
        }
    };
}

macro_rules! family {
    ($tag:ident, $module:path, $namespace:ident, $check:expr $(, $cost:expr)?) => {
        family!($tag, $module, [form!(<$module>::WORDING, $namespace)], $check $(, $cost)?)
    };
    ($tag:ident, $module:path, $forms:expr, $check:expr) => {
        family!($tag, $module, $forms, $check, |_| 1)
    };
    ($tag:ident, $module:path, $forms:expr, $check:expr, $cost:expr) => {{
        use $module as _m;
        Family {
            tag: stringify!($tag),
            forms: &$forms,
            form: |_| 0,
            operators: _m::OPERATORS,
            raw: _m::raw,
            reading: _m::reading,
            values: _m::values,
            check_size: $check,
            stated: true,
            cost: $cost,
        }
    }};
}

// Built-in families enabled by the active Cargo features, in Lean dictionary order.
pub const FAMILIES: &[Family] = &[
    family!(
        values,
        crate::values,
        [Form {
            wording: crate::values::WORDING,
            options: "",
            exact: None,
            fidelity: "⟨rfl, rfl, rfl, rfl⟩",
        }],
        None
    ),
    // --- algebra ---
    #[cfg(feature = "algebra")]
    family!(
        linsolve,
        crate::packs::algebra::linsolve,
        [form!(
            crate::packs::algebra::linsolve::WORDING,
            LinearSystem
        )],
        Some(crate::packs::algebra::linsolve::check_size)
    ),
    #[cfg(feature = "algebra")]
    family!(
        fieldsolve,
        crate::packs::algebra::fieldsolve,
        [form!(
            crate::packs::algebra::fieldsolve::WORDING,
            FieldSystem
        )],
        Some(crate::packs::algebra::fieldsolve::check_size),
        adjoined
    ),
    #[cfg(feature = "algebra")]
    family!(
        subspaces,
        crate::packs::algebra::subspaces,
        [form!(crate::packs::algebra::subspaces::WORDING, Subspace)],
        Some(crate::packs::algebra::subspaces::check_size)
    ),
    #[cfg(feature = "algebra")]
    family!(
        spectrum,
        crate::packs::algebra::spectrum,
        [form!(crate::packs::algebra::spectrum::WORDING, Spectrum)],
        None
    ),
    #[cfg(feature = "algebra")]
    family!(
        factors,
        crate::packs::algebra::factors,
        [form!(crate::packs::algebra::factors::WORDING, Factors)],
        Some(crate::packs::algebra::factors::check_size)
    ),
    #[cfg(feature = "algebra")]
    family!(
        polyroots,
        crate::packs::algebra::polyroots,
        [form!(
            crate::packs::algebra::polyroots::WORDING,
            PolynomialRoot
        )],
        Some(crate::packs::algebra::polyroots::check_size)
    ),
    #[cfg(feature = "algebra")]
    family!(
        matrices,
        crate::packs::algebra::matrices,
        [form!(crate::packs::algebra::matrices::WORDING, Matrix)],
        Some(crate::packs::algebra::matrices::check_size)
    ),
    #[cfg(feature = "algebra")]
    family!(
        polynomial,
        crate::packs::algebra::polynomial,
        [form!(
            crate::packs::algebra::polynomial::WORDING,
            Polynomial
        )],
        None
    ),
    #[cfg(feature = "algebra")]
    family!(
        ringpoly,
        crate::packs::algebra::ringpoly,
        [form!(
            crate::packs::algebra::ringpoly::WORDING,
            RingPolynomial
        )],
        Some(crate::packs::algebra::ringpoly::check_size),
        adjoined
    ),
    #[cfg(feature = "algebra")]
    family!(
        equations,
        crate::packs::algebra::equations,
        [form!(crate::packs::algebra::equations::WORDING, Equation)],
        Some(crate::packs::algebra::equations::check_size)
    ),
    #[cfg(feature = "algebra")]
    family!(
        polysys,
        crate::packs::algebra::polysys,
        [form!(crate::packs::algebra::polysys::WORDING, PolySystem)],
        Some(crate::packs::algebra::polysys::check_size)
    ),
    #[cfg(feature = "algebra")]
    family!(
        radicals,
        crate::packs::algebra::radicals,
        [form!(crate::packs::algebra::radicals::WORDING, Radical)],
        None
    ),
    #[cfg(feature = "algebra")]
    family!(
        finitegroups,
        crate::packs::algebra::finitegroups,
        [form!(crate::packs::algebra::finitegroups::WORDING, Group)],
        None
    ),
    #[cfg(feature = "algebra")]
    family!(
        rings,
        crate::packs::algebra::rings,
        [form!(crate::packs::algebra::rings::WORDING, Ring)],
        None
    ),
    #[cfg(feature = "algebra")]
    family!(
        extensions,
        crate::packs::algebra::extensions,
        [form!(crate::packs::algebra::extensions::WORDING, Field)],
        None
    ),
    #[cfg(feature = "algebra")]
    family!(
        symmetry,
        crate::packs::algebra::symmetry,
        [form!(crate::packs::algebra::symmetry::WORDING, Symmetry)],
        Some(crate::packs::algebra::symmetry::check_size)
    ),
    #[cfg(feature = "algebra")]
    family!(
        trigpoly,
        crate::packs::algebra::trigpoly,
        [form!(
            crate::packs::algebra::trigpoly::WORDING,
            TrigIdentity
        )],
        None
    ),
    #[cfg(feature = "algebra")]
    family!(
        divisors,
        crate::packs::algebra::divisors,
        [form!(crate::packs::algebra::divisors::WORDING, Divisors)],
        None
    ),
    #[cfg(feature = "algebra")]
    family!(
        nonlinear,
        crate::packs::algebra::nonlinear,
        [form!(crate::packs::algebra::nonlinear::WORDING, Nonlinear)],
        None
    ),
    // --- analysis ---
    #[cfg(feature = "analysis")]
    family!(
        summation,
        crate::packs::analysis::summation,
        [form!(crate::packs::analysis::summation::WORDING, Summation)],
        None
    ),
    #[cfg(feature = "analysis")]
    family!(
        recurrence,
        crate::packs::analysis::recurrence,
        [form!(
            crate::packs::analysis::recurrence::WORDING,
            Recurrence
        )],
        Some(crate::packs::analysis::recurrence::check_size)
    ),
    #[cfg(feature = "analysis")]
    family!(
        generating,
        crate::packs::analysis::generating,
        [form!(
            crate::packs::analysis::generating::WORDING,
            Generating
        )],
        Some(crate::packs::analysis::generating::check_size)
    ),
    // --- combinatorics (counting) ---
    #[cfg(feature = "combinatorics")]
    family!(
        counting,
        crate::packs::combinatorics::counting,
        [form!(
            crate::packs::combinatorics::counting::WORDING,
            Counting
        )],
        None
    ),
    // --- analysis (calculus, DEs, regions) ---
    #[cfg(feature = "analysis")]
    family!(
        approach,
        crate::packs::analysis::approach,
        [form!(
            crate::packs::analysis::approach::WORDING,
            FunctionLimit
        )],
        None
    ),
    #[cfg(feature = "analysis")]
    family!(
        continuity,
        crate::packs::analysis::continuity,
        [form!(
            crate::packs::analysis::continuity::WORDING,
            Continuous
        )],
        None
    ),
    #[cfg(feature = "analysis")]
    family!(
        derivatives,
        crate::packs::analysis::derivatives,
        [form!(
            crate::packs::analysis::derivatives::WORDING,
            Derivative
        )],
        Some(crate::packs::analysis::derivatives::check_size)
    ),
    #[cfg(feature = "analysis")]
    family!(
        integrals,
        crate::packs::analysis::integrals,
        [form!(crate::packs::analysis::integrals::WORDING, Integral)],
        None
    ),
    #[cfg(feature = "analysis")]
    family!(
        convergence,
        crate::packs::analysis::convergence,
        [form!(
            crate::packs::analysis::convergence::WORDING,
            Convergence
        )],
        None
    ),
    #[cfg(feature = "analysis")]
    family!(
        ode,
        crate::packs::analysis::ode,
        [form!(crate::packs::analysis::ode::WORDING, ODE)],
        Some(crate::packs::analysis::ode::check_size)
    ),
    #[cfg(feature = "analysis")]
    family!(
        pde,
        crate::packs::analysis::pde,
        [form!(crate::packs::analysis::pde::WORDING, PDE)],
        Some(crate::packs::analysis::pde::check_size)
    ),
    #[cfg(feature = "analysis")]
    family!(
        evolution,
        crate::packs::analysis::evolution,
        [form!(crate::packs::analysis::evolution::WORDING, Evolution)],
        Some(crate::packs::analysis::evolution::check_size)
    ),
    #[cfg(feature = "analysis")]
    family!(
        signs,
        crate::packs::analysis::signs,
        [form!(crate::packs::analysis::signs::WORDING, SignChart)],
        None
    ),
    #[cfg(feature = "analysis")]
    family!(
        piecewise,
        crate::packs::analysis::piecewise,
        [form!(crate::packs::analysis::piecewise::WORDING, Piecewise)],
        None
    ),
    #[cfg(feature = "analysis")]
    family!(
        regions,
        crate::packs::analysis::regions,
        [form!(
            crate::packs::analysis::regions::WORDING,
            IntegerRegion
        )],
        None
    ),
    #[cfg(feature = "analysis")]
    family!(
        projections,
        crate::packs::analysis::projections,
        [form!(
            crate::packs::analysis::projections::WORDING,
            IntProjection
        )],
        None
    ),
    // --- topology ---
    #[cfg(feature = "topology")]
    family!(
        compactness,
        crate::packs::topology::compactness,
        [form!(crate::packs::topology::compactness::WORDING, Compact)],
        None
    ),
    #[cfg(feature = "topology")]
    family!(
        topology,
        crate::packs::topology::topology,
        [form!(crate::packs::topology::topology::WORDING, Topology)],
        None
    ),
    #[cfg(feature = "topology")]
    family!(
        components,
        crate::packs::topology::components,
        [form!(
            crate::packs::topology::components::WORDING,
            Connected
        )],
        None
    ),
    #[cfg(feature = "topology")]
    family!(
        homeomorphism,
        crate::packs::topology::homeomorphism,
        [form!(
            crate::packs::topology::homeomorphism::WORDING,
            Homeomorphism
        )],
        None
    ),
    #[cfg(feature = "topology")]
    family!(
        measure,
        crate::packs::topology::measure,
        [form!(crate::packs::topology::measure::WORDING, Measure)],
        None
    ),
    // --- geometry ---
    #[cfg(feature = "geometry")]
    family!(
        coordinate,
        crate::packs::geometry::coordinate,
        [form!(
            crate::packs::geometry::coordinate::WORDING,
            Coordinate
        )],
        None
    ),
    #[cfg(feature = "geometry")]
    family!(
        plane,
        crate::packs::geometry::plane,
        [form!(crate::packs::geometry::plane::WORDING, Plane)],
        None
    ),
    #[cfg(feature = "geometry")]
    family!(
        triangles,
        crate::packs::geometry::triangles,
        [form!(crate::packs::geometry::triangles::WORDING, Triangle)],
        None
    ),
    #[cfg(feature = "geometry")]
    family!(
        rotations,
        crate::packs::geometry::rotations,
        [form!(crate::packs::geometry::rotations::WORDING, Rotation)],
        Some(crate::packs::geometry::rotations::check_size)
    ),
    #[cfg(feature = "geometry")]
    family!(
        solids,
        crate::packs::geometry::solids,
        [form!(crate::packs::geometry::solids::WORDING, Solid)],
        None
    ),
    // --- probability ---
    #[cfg(feature = "probability")]
    family!(
        probabilities,
        crate::packs::probability::probabilities,
        [Form {
            options: "",
            exact: None,
            ..form!(
                crate::packs::probability::probabilities::WORDING,
                Probability
            )
        }],
        None
    ),
    #[cfg(feature = "probability")]
    family!(
        moments,
        crate::packs::probability::moments,
        [Form {
            options: "",
            exact: None,
            ..form!(crate::packs::probability::moments::WORDING, Moment)
        }],
        None
    ),
    #[cfg(feature = "probability")]
    Family {
        form: |e| usize::from(crate::packs::probability::regression::several(e)),
        ..family!(
            regression,
            crate::packs::probability::regression,
            [
                Form {
                    options: "",
                    exact: None,
                    ..form!(crate::packs::probability::regression::WORDING, Regression)
                },
                Form {
                    options: "",
                    ..form!(crate::packs::probability::regression::DESIGN, LeastSquares)
                },
            ],
            None
        )
    },
    #[cfg(feature = "probability")]
    family!(
        estimation,
        crate::packs::probability::estimation,
        [form!(
            crate::packs::probability::estimation::WORDING,
            Estimation
        )],
        None
    ),
    #[cfg(feature = "probability")]
    family!(
        inference,
        crate::packs::probability::inference,
        [form!(
            crate::packs::probability::inference::WORDING,
            Inference
        )],
        None
    ),
    #[cfg(feature = "probability")]
    family!(
        distribution,
        crate::packs::probability::distribution,
        [form!(
            crate::packs::probability::distribution::WORDING,
            Distribution
        )],
        None
    ),
    // --- combinatorics (quantified) ---
    #[cfg(feature = "combinatorics")]
    family!(
        quantified,
        crate::packs::combinatorics::quantified,
        [form!(
            crate::packs::combinatorics::quantified::WORDING,
            Quantified
        )],
        None
    ),
    // --- templates (opt-in) ---
    #[cfg(feature = "templates")]
    family!(
        induction,
        crate::packs::templates::induction,
        [form!(
            crate::packs::templates::induction::WORDING,
            Induction
        )],
        None
    ),
    #[cfg(feature = "templates")]
    family!(
        conjectures,
        crate::packs::templates::conjectures,
        [form!(
            crate::packs::templates::conjectures::WORDING,
            Conjecture
        )],
        None
    ),
    #[cfg(feature = "templates")]
    family!(
        walks,
        crate::packs::templates::walks,
        [Form {
            // Lean goes down the whole list of moves.
            options: "set_option maxRecDepth 8192\nattribute [local irreducible] Walks.solve Walks.reading\n",
            ..form!(crate::packs::templates::walks::WORDING, Walks)
        }],
        Some(crate::packs::templates::walks::check_size),
        crate::packs::templates::walks::cost
    ),
    #[cfg(feature = "templates")]
    family!(
        runs,
        crate::packs::templates::runs,
        [form!(crate::packs::templates::runs::WORDING, Runs)],
        Some(crate::packs::templates::runs::check_size),
        crate::packs::templates::runs::cost
    ),
];

/// Measured: a check over a ring with a root of a degree-d polynomial adjoined
/// costs Lean and Nanoda about d(d - 1) ordinary checks, 12 at degree 4 and 56
/// at degree 8. Roots added by `extend` cost little.
#[cfg(feature = "algebra")]
fn adjoined(e: &V) -> usize {
    fn degree(ring: &V) -> usize {
        match ring[0].as_str() {
            Some("adjoin") => ring
                .as_array()
                .map_or(1, |a| a.len().saturating_sub(2))
                .saturating_mul(degree(&ring[1])),
            Some("extend") => degree(&ring[1]),
            _ => 1,
        }
    }
    let d = degree(&e[1]);
    d.saturating_mul(d.saturating_sub(1)).max(1)
}

pub fn builtin_named(tag: &str) -> Option<&'static Family> {
    static INDEX: std::sync::OnceLock<std::collections::HashMap<&'static str, &'static Family>> =
        std::sync::OnceLock::new();
    let map = INDEX.get_or_init(|| FAMILIES.iter().map(|f| (f.tag, f)).collect());
    map.get(tag).copied()
}

pub fn find(e: &V) -> Option<&'static Family> {
    named(e[0].as_str()?)
}

/// The family with a name (built-in or dynamically registered).
pub fn named(tag: &str) -> Option<&'static Family> {
    registry::find(tag)
}

/// One Lean run holds questions whose costs add up to at most this. Expensive checks then run in
/// smaller groups, well inside the time limit of one process.
pub const RUN: usize = 3 * limits::BATCH;

/// The cost of a question, 1 if its check is an ordinary one. A question that costs more than a run
/// holds runs alone.
pub fn cost(p: &V) -> usize {
    find(&p["where"]).map_or(1, |f| (f.cost)(&p["where"]).min(RUN))
}

/// The form of a question, if its family is registered.
pub fn form(e: &V) -> Option<&'static Form> {
    find(e).map(|f| &f.forms[(f.form)(e)])
}

/// Whether a line opens the wording of a registered family.
pub fn opens(line: &str) -> bool {
    if FAMILIES
        .iter()
        .flat_map(|f| f.forms)
        .any(|f| f.wording == line)
    {
        return true;
    }
    registry::families()
        .into_iter()
        .skip(FAMILIES.len())
        .flat_map(|f| f.forms)
        .any(|f| f.wording == line)
}

#[cfg(all(test, feature = "algebra"))]
#[test]
fn adjoined_roots_set_the_cost_of_a_check() {
    let cost = |e: V| (find(&e).unwrap().cost)(&e);
    let field = |ring: V| j!(["fieldsolve", ring, ["part", 0], 1]);
    assert_eq!(cost(field(j!(["rationals"]))), 1);
    assert_eq!(cost(field(j!(["adjoin", ["modulo", 2], 1, 1]))), 2);
    assert_eq!(cost(field(j!(["adjoin", ["rationals"], 1, 0, 0, 0]))), 12);
    let tower = j!(["extend", ["extend", ["integers"], 1, 0], -2, 0]);
    assert_eq!(cost(j!(["ringpoly", tower, ["part", 3], 0])), 1);
    let degree8 = j!(["adjoin", ["modulo", 2], 1, 1, 0, 1, 1, 0, 0, 0]);
    assert_eq!(cost(j!(["ringpoly", degree8, ["part", 0], 1])), 56);
    assert_eq!(cost(j!(["linsolve", 1])), 1);
}

#[cfg(test)]
#[test]
fn registered_examples_roundtrip() -> Result<()> {
    let mut names = Set::new();
    let mut introductions = Set::new();
    for f in FAMILIES {
        assert!(names.insert(f.tag));
        assert!(f.operators.contains(&f.tag));
        for form in f.forms {
            assert!(introductions.insert(form.wording));
            // Lean reads letters beyond ASCII only on its slow path, so openings stay ASCII.
            assert!(
                form.wording.is_ascii(),
                "{} opening has letters beyond ASCII",
                f.tag
            );
        }
    }
    for f in FAMILIES {
        #[cfg_attr(not(feature = "probability"), allow(unused_mut))]
        let mut examples = vec![tests::example(match f.tag {
            "values" => "fractions",
            "probabilities" => "events",
            tag => tag,
        })];
        #[cfg(feature = "probability")]
        if f.tag == "regression" {
            // The example has one predictor. A list of predictors is the other form.
            let mut design = examples[0].clone();
            design["where"] = tests::as_design(&design["where"]);
            examples.push(design);
        }
        let mut used = Set::new();
        for example in examples {
            assert_eq!(example["where"][0], f.tag);
            for p in family::expand(&example)? {
                let text = language::render(&p)?;
                assert_eq!(language::parse(&text)?, p);
                let wording = form(&p["where"]).unwrap().wording;
                used.insert(wording);
                for other in introductions.iter().filter(|w| **w != wording) {
                    assert!(language::parse(&text.replacen(wording, other, 1)).is_err());
                }
            }
        }
        assert_eq!(
            used.len(),
            f.forms.len(),
            "{} has a form without an example",
            f.tag
        );
    }
    Ok(())
}
