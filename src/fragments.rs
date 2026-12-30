//! Finite rational families share the eight question operators and the
//! release boundary. Registration requires a native manifest translation
//! while the feature `manifest` is on.
use super::*;

pub(crate) struct Family {
    pub tag: &'static str,
    /// A family can put its questions in several forms. `form` picks one.
    forms: &'static [Form],
    form: fn(&V) -> usize,
    pub operators: &'static [&'static str],
    #[cfg(feature = "manifest")]
    pub manifest: fn(&V, &mut V) -> Result<manifest::registered::Factors>,
    pub raw: fn(&V) -> Result<String>,
    pub reading: fn(&V) -> Result<String>,
    pub values: fn(&V) -> Result<Vec<Option<fractions::Fraction>>>,
    pub check_size: Option<fn(&V) -> Result<()>>,
    /// Whether `Problema.dictionary` in `Problema/Meaning.lean` has a topic
    /// named like the tag. Lean then reads both texts of a question itself, and
    /// its certificate carries `stated`. Other families are certified as well,
    /// and their status says that only Rust read the texts.
    pub stated: bool,
    /// Lean and Nanoda work of one check, counted in checks of an ordinary
    /// family. It limits how much one Lean run holds.
    pub cost: fn(&V) -> usize,
}

/// An opening line, and how Lean gets from the reading to the solver.
pub(crate) struct Form {
    pub wording: &'static str,
    pub options: &'static str,
    /// Set if the kernel cannot evaluate the reading. The `reference` is then
    /// `noncomputable`, and `compare` replaces the reading by the solver with
    /// this theorem.
    pub exact: Option<&'static str>,
    pub fidelity: &'static str,
}

// Keep elaboration from expanding the original problem before rewriting it
// with the equivalence theorem. Kernel decisions evaluate the compiled form.
// All proof names come from this closed list, never from input text.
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
    ($module:ident, $namespace:ident, $check:expr $(, $cost:expr)?) => {
        family!($module, [form!($module::WORDING, $namespace)], $check $(, $cost)?)
    };
    ($module:ident, $forms:expr, $check:expr) => {
        family!($module, $forms, $check, |_| 1)
    };
    ($module:ident, $forms:expr, $check:expr, $cost:expr) => {
        Family {
            tag: stringify!($module),
            forms: &$forms,
            form: |_| 0,
            operators: $module::OPERATORS,
            #[cfg(feature = "manifest")]
            manifest: |e, vars| manifest::registered::$module(e, vars).map(Into::into),
            raw: $module::raw,
            reading: $module::reading,
            values: $module::values,
            check_size: $check,
            stated: true,
            cost: $cost,
        }
    };
}

// In the order of the Lean dictionary.
pub(crate) const FAMILIES: &[Family] = &[
    family!(
        values,
        [Form {
            wording: values::WORDING,
            options: "",
            exact: None,
            fidelity: "⟨rfl, rfl, rfl, rfl⟩",
        }],
        None
    ),
    family!(linsolve, LinearSystem, Some(linsolve::check_size)),
    family!(
        fieldsolve,
        FieldSystem,
        Some(fieldsolve::check_size),
        adjoined
    ),
    family!(subspaces, Subspace, Some(subspaces::check_size)),
    family!(spectrum, Spectrum, None),
    family!(factors, Factors, Some(factors::check_size)),
    family!(polyroots, PolynomialRoot, Some(polyroots::check_size)),
    family!(matrices, Matrix, Some(matrices::check_size)),
    family!(polynomial, Polynomial, None),
    family!(
        ringpoly,
        RingPolynomial,
        Some(ringpoly::check_size),
        adjoined
    ),
    family!(equations, Equation, Some(equations::check_size)),
    family!(polysys, PolySystem, Some(polysys::check_size)),
    family!(radicals, Radical, None),
    family!(finitegroups, Group, None),
    family!(rings, Ring, None),
    family!(extensions, Field, None),
    family!(symmetry, Symmetry, Some(symmetry::check_size)),
    family!(trigpoly, TrigIdentity, None),
    family!(divisors, Divisors, None),
    family!(nonlinear, Nonlinear, None),
    family!(summation, Summation, None),
    family!(recurrence, Recurrence, Some(recurrence::check_size)),
    family!(generating, Generating, Some(generating::check_size)),
    family!(counting, Counting, None),
    family!(approach, FunctionLimit, None),
    family!(continuity, Continuous, None),
    family!(derivatives, Derivative, Some(derivatives::check_size)),
    family!(integrals, Integral, None),
    family!(convergence, Convergence, None),
    family!(ode, ODE, Some(ode::check_size)),
    family!(pde, PDE, Some(pde::check_size)),
    family!(evolution, Evolution, Some(evolution::check_size)),
    family!(signs, SignChart, None),
    family!(piecewise, Piecewise, None),
    family!(regions, IntegerRegion, None),
    family!(projections, IntProjection, None),
    family!(compactness, Compact, None),
    family!(topology, Topology, None),
    family!(components, Connected, None),
    family!(homeomorphism, Homeomorphism, None),
    family!(measure, Measure, None),
    family!(coordinate, Coordinate, None),
    family!(plane, Plane, None),
    family!(triangles, Triangle, None),
    family!(rotations, Rotation, Some(rotations::check_size)),
    family!(solids, Solid, None),
    family!(
        probabilities,
        [Form {
            options: "",
            exact: None,
            ..form!(probabilities::WORDING, Probability)
        }],
        None
    ),
    family!(
        moments,
        [Form {
            options: "",
            exact: None,
            ..form!(moments::WORDING, Moment)
        }],
        None
    ),
    Family {
        form: |e| usize::from(regression::several(e)),
        ..family!(
            regression,
            [
                Form {
                    options: "",
                    exact: None,
                    ..form!(regression::WORDING, Regression)
                },
                Form {
                    options: "",
                    ..form!(regression::DESIGN, LeastSquares)
                },
            ],
            None
        )
    },
    family!(estimation, Estimation, None),
    family!(inference, Inference, None),
    family!(distribution, Distribution, None),
    family!(quantified, Quantified, None),
    family!(induction, Induction, None),
    family!(conjectures, Conjecture, None),
    family!(
        walks,
        [Form {
            // Lean goes down the whole list of moves.
            options: "set_option maxRecDepth 8192\nattribute [local irreducible] Walks.solve Walks.reading\n",
            ..form!(walks::WORDING, Walks)
        }],
        Some(walks::check_size),
        walks::cost
    ),
    family!(runs, Runs, Some(runs::check_size), runs::cost),
];

/// Measured: a check over a ring with a root of a degree-d polynomial adjoined
/// costs Lean and Nanoda about d(d - 1) ordinary checks, 12 at degree 4 and 56
/// at degree 8. Roots added by `extend` cost little.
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

pub(crate) fn find(e: &V) -> Option<&'static Family> {
    named(e[0].as_str()?)
}

/// The family with a name.
pub(crate) fn named(tag: &str) -> Option<&'static Family> {
    FAMILIES.iter().find(|f| f.tag == tag)
}

/// One Lean run holds questions whose costs add up to at most this. Expensive checks then run in
/// smaller groups, well inside the time limit of one process.
pub(crate) const RUN: usize = 3 * limits::BATCH;

/// The cost of a question, 1 if its check is an ordinary one. A question that costs more than a run
/// holds runs alone.
pub(crate) fn cost(p: &V) -> usize {
    find(&p["where"]).map_or(1, |f| (f.cost)(&p["where"]).min(RUN))
}

/// The form of a question, if its family is registered.
pub(crate) fn form(e: &V) -> Option<&'static Form> {
    find(e).map(|f| &f.forms[(f.form)(e)])
}

/// Whether a line opens the wording of a registered family.
pub(crate) fn opens(line: &str) -> bool {
    FAMILIES
        .iter()
        .flat_map(|f| f.forms)
        .any(|f| f.wording == line)
}

#[cfg(test)]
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
        let mut examples = vec![tests::example(match f.tag {
            "values" => "fractions",
            "probabilities" => "events",
            tag => tag,
        })];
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
                #[cfg(feature = "manifest")]
                assert_eq!(manifest(&p)?["goal"], j!({"image": "x"}), "{}", f.tag);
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
