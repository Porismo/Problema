//! Embed the minimal Lean 4 library sources needed for the enabled Cargo features,
//! generating slim `Problema/Meaning.lean`, `Problema/Library.lean`, and
//! `Problema.lean` modules when a subset of domain packs is selected.
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::{env, fs};

/// Collect the Lean files in a folder. The tests in src/library.rs use this too.
pub fn modules(folder: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(folder).unwrap() {
        let entry = entry.unwrap();
        // An editor may keep a hidden file beside the one that is open.
        if entry.file_name().as_encoded_bytes().starts_with(b".") {
            continue;
        }
        let path = entry.path();
        if path.is_dir() {
            modules(&path, files);
        } else if path.extension().is_some_and(|x| x == "lean") {
            files.push(path);
        }
    }
}

fn feature(name: &str) -> bool {
    env::var_os(format!("CARGO_FEATURE_{}", name.to_ascii_uppercase())).is_some()
}

struct Pack {
    feature: &'static str,
    reading_import: &'static str,
    extra_imports: &'static [&'static str],
    /// `(topic_word, reading_expr, solver_namespaces)`
    families: &'static [(&'static str, &'static str, &'static str)],
}

const PACKS: &[Pack] = &[
    Pack {
        feature: "algebra",
        reading_import: "Problema.ReadingAlgebra",
        extra_imports: &[],
        families: &[
            ("linsolve", "Reading.linsolve", "LinearSystem"),
            ("fieldsolve", "Reading.fieldsolve", "FieldSystem"),
            ("subspaces", "Reading.subspaces", "Subspace"),
            ("spectrum", "Reading.spectrum", "Spectrum"),
            ("factors", "Reading.factors", "Factors"),
            ("polyroots", "Reading.polyroots", "PolynomialRoot"),
            ("matrices", "Reading.matrices", "Matrix"),
            ("polynomial", "Reading.polynomial", "Polynomial"),
            ("ringpoly", "Reading.ringpoly", "RingPolynomial"),
            ("equations", "Reading.equations", "Equation"),
            ("polysys", "Reading.polysys", "PolySystem"),
            ("radicals", "Reading.radicals", "Radical"),
            ("finitegroups", "Reading.finitegroups", "Group"),
            ("rings", "Reading.rings", "Ring"),
            ("extensions", "Reading.extensions", "Field"),
            ("symmetry", "Reading.symmetry", "Symmetry"),
            ("trigpoly", "Reading.trigpoly", "TrigIdentity"),
            ("divisors", "Reading.divisors", "Divisors"),
            ("nonlinear", "Reading.nonlinear", "Nonlinear"),
        ],
    },
    Pack {
        feature: "analysis",
        reading_import: "Problema.ReadingAnalysis",
        extra_imports: &[],
        families: &[
            ("summation", "Reading.summation", "Summation"),
            ("recurrence", "Reading.recurrence", "Recurrence"),
            ("generating", "Reading.generating", "Generating"),
            ("approach", "Reading.approach", "FunctionLimit"),
            ("continuity", "Reading.continuity", "Continuous"),
            ("derivatives", "Reading.derivatives", "Derivative"),
            ("integrals", "Reading.integrals", "Integral"),
            ("convergence", "Reading.convergence", "Convergence"),
            ("ode", "Reading.ode", "ODE"),
            ("pde", "Reading.pde", "PDE"),
            ("evolution", "Reading.evolution", "Evolution"),
            ("signs", "Reading.signs", "SignChart"),
            ("piecewise", "Reading.piecewise", "Piecewise"),
            ("regions", "Reading.regions", "IntegerRegion"),
            ("projections", "Reading.projections", "IntProjection"),
        ],
    },
    Pack {
        feature: "topology",
        reading_import: "Problema.ReadingTopology",
        extra_imports: &[],
        families: &[
            ("compactness", "Reading.compactness", "Compact"),
            ("topology", "Reading.topology", "Topology"),
            ("components", "Reading.components", "Connected"),
            ("homeomorphism", "Reading.homeomorphism", "Homeomorphism"),
            ("measure", "Reading.measure", "Measure"),
        ],
    },
    Pack {
        feature: "geometry",
        reading_import: "Problema.ReadingGeometry",
        extra_imports: &[],
        families: &[
            ("coordinate", "Reading.coordinate", "Coordinate"),
            ("plane", "Reading.plane", "Plane"),
            ("triangles", "Reading.triangles", "Triangle"),
            ("rotations", "Reading.rotations", "Rotation"),
            ("solids", "Reading.solids", "Solid"),
        ],
    },
    Pack {
        feature: "probability",
        reading_import: "Problema.ReadingChance",
        extra_imports: &["Problema.StandardChance"],
        families: &[
            ("probabilities", "Reading.probabilities", "Probability"),
            ("moments", "Reading.moments", "Moment"),
            (
                "regression",
                "Reading.regression",
                "LeastSquares, Regression",
            ),
            ("estimation", "Reading.estimation", "Estimation"),
            ("inference", "Reading.inference", "Inference"),
            ("distribution", "Reading.distribution", "Distribution"),
        ],
    },
    Pack {
        feature: "combinatorics",
        reading_import: "Problema.ReadingCombinatorics",
        extra_imports: &[],
        families: &[
            ("counting", "Reading.counting", "Counting"),
            ("quantified", "Reading.quantified", "Quantified"),
        ],
    },
    Pack {
        feature: "templates",
        reading_import: "Problema.ReadingTemplates",
        extra_imports: &["Problema.Length"],
        families: &[
            ("induction", "Reading.induction", "Induction"),
            ("conjectures", "Reading.conjectures", "Conjecture"),
            ("walks", "Reading.walks", "Walks"),
            ("runs", "Reading.runs", "Runs"),
        ],
    },
];

fn generate_meaning(active: &[&Pack]) -> String {
    let mut out = String::from(
        "import Problema.MeaningCore\nimport Problema.MeaningRatio\nimport Problema.MeaningSets\n",
    );
    for p in active {
        out += &format!("import {}\n", p.reading_import);
    }
    out += "/-!\nWhat a question means across all enabled domain packs.\n-/\n\n";
    out +=
        "noncomputable section\nnamespace Problema\nvariable [Parameters]\n\nnamespace Topic\n\n";
    let mut topic_names = vec![
        "integer", "ratio", "domains", "integers", "booleans", "sets", "values",
    ];
    for p in active {
        for &(tag, reading, _) in p.families {
            out += &format!("def {tag} : Topic := family w!\"{tag}\" {reading}\n");
            topic_names.push(tag);
        }
    }
    out += "\nend Topic\n\n/-- The whole dictionary. -/\ndef dictionary : List Topic := [\n  ";
    out += &topic_names
        .iter()
        .map(|t| format!(".{t}"))
        .collect::<Vec<_>>()
        .join(", ");
    out += "]\n\n/-- The words of the dictionary. -/\ndef Topic.words : List Nat := [\n  ";
    out += &topic_names
        .iter()
        .map(|t| format!("w!\"{t}\""))
        .collect::<Vec<_>>()
        .join(", ");
    out += "]\n\ntheorem Topic.words_eq : dictionary.map Topic.word = words := rfl\n\n";
    out +=
        "omit [Parameters] in\ntheorem Topic.words_distinct : words.Nodup := by decide +kernel\n\n";
    out += "/-- What a question means: the entry of its topic. -/\n";
    out += "def meaning (q : Statement) : Option Reference :=\n  (dictionary.find? fun t => t.word == q.topic).bind fun t => t.read q\n\n";
    out += "/-- A meaning under one topic is the meaning in the whole dictionary. -/\n";
    out += "theorem Topic.whole {t : Topic} (h : t ∈ dictionary) {q : Statement} {r : Reference}\n";
    out += "    (hr : t.meaning q = some r) : Problema.meaning q = some r := by\n";
    out +=
        "  unfold Topic.meaning at hr\n  split at hr\n  · next e =>\n    unfold Problema.meaning\n";
    out += "    rw [e, Topic.find dictionary (Topic.words_eq ▸ Topic.words_distinct) h]\n    exact hr\n  · contradiction\n\nend Problema\n";
    out
}

fn generate_library(root: &Path, active: &[&Pack]) -> String {
    let orig = fs::read_to_string(root.join("Problema/Library.lean")).unwrap();
    let split = orig.find("register values :=").unwrap();
    let mut out = orig[..split].to_owned();
    out += "register values := Reading.each Reading.fraction by\n";
    let mut names = vec!["values"];
    for p in active {
        for &(tag, reading, solver) in p.families {
            out += &format!("register {tag} := {reading} by {solver}\n");
            names.push(tag);
        }
    }
    out += "\n/-- Every family. -/\nnoncomputable def all : List Family := [\n  ";
    out += &names.join(", ");
    out += "]\n\nend Problema.General.Library\n";
    out
}

fn generate_runtime_lean(active: &[&Pack]) -> String {
    let mut imports = vec![
        "Problema.Core",
        "Problema.Evidence",
        "Problema.Linear",
        "Problema.Square",
        "Problema.Quadratic",
        "Problema.Power",
        "Problema.Unions",
        "Problema.Finite",
        "Problema.Fidelity",
        "Problema.Family",
        "Problema.IntegerFamily",
        "Problema.Reduction",
        "Problema.Rationals",
        "Problema.Encoding",
        "Problema.Residual",
        "Problema.Prices",
        "Problema.Arithmetic",
        "Problema.SetProof",
        "Problema.Reformulation",
        "Problema.MatchingCount",
        "Problema.DagCount",
        "Problema.WordCount",
        "Problema.StatedCore",
        "Problema.Stated",
        "Problema.Posed",
        "Problema.Answers",
    ];
    for p in active {
        imports.push(p.reading_import);
    }
    let mut out = String::new();
    for m in imports {
        out += &format!("import {m}\n");
    }
    out
}

fn generate_root_lean(active: &[&Pack]) -> String {
    let mut imports = vec![
        "Problema.Core",
        "Problema.Evidence",
        "Problema.Linear",
        "Problema.Square",
        "Problema.Limits",
        "Problema.Foundation",
        "Problema.Finite",
        "Problema.Fidelity",
        "Problema.Family",
        "Problema.IntegerFamily",
        "Problema.Reduction",
        "Problema.Rationals",
        "Problema.Standard",
        "Problema.Encoding",
        "Problema.Residual",
        "Problema.Prices",
        "Problema.Arithmetic",
        "Problema.SetProof",
        "Problema.Proportions",
        "Problema.Text",
        "Problema.Openings",
        "Problema.Wording",
        "Problema.WordingProof",
        "Problema.Print",
        "Problema.Question",
        "Problema.Reading",
        "Problema.ReadingNamed",
        "Problema.ReadingSets",
        "Problema.MeaningCore",
        "Problema.MeaningRatio",
        "Problema.MeaningSets",
        "Problema.Meaning",
        "Problema.StatedCore",
        "Problema.Stated",
        "Problema.Runtime",
        "Problema.General",
        "Problema.Walk",
        "Problema.Depends",
        "Problema.Interval",
        "Problema.Bounds",
        "Problema.Estimate",
        "Problema.Seek",
        "Problema.Observe",
        "Problema.Members",
        "Problema.Compute",
        "Problema.Values",
        "Problema.Verdict",
        "Problema.Kinds",
        "Problema.Library",
        "Problema.Phrase",
        "Problema.Posed",
        "Problema.Agree",
        "Problema.Answers",
    ];
    for p in active {
        imports.push(p.reading_import);
        imports.extend_from_slice(p.extra_imports);
    }
    let mut out = String::new();
    for m in imports {
        out += &format!("import {m}\n");
    }
    out
}

fn parse_problema_imports(src: &str) -> Vec<String> {
    let mut out = vec![];
    for line in src.lines() {
        if let Some(rest) = line.strip_prefix("import ") {
            let mod_name = rest.split_whitespace().next().unwrap_or("");
            if let Some(sub) = mod_name.strip_prefix("Problema.") {
                out.push(format!("Problema/{}.lean", sub.replace('.', "/")));
            }
        }
    }
    out
}

fn main() {
    let root = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());

    for name in [
        "Problema",
        "Problema.lean",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
        "nanoda.json",
    ] {
        println!("cargo::rerun-if-changed={}", root.join(name).display());
    }

    let active: Vec<&Pack> = PACKS.iter().filter(|p| feature(p.feature)).collect();
    let all_packs = active.len() == PACKS.len();

    // Synthesized overrides when compiling a subset of domain packs.
    let mut overrides: BTreeMap<String, String> = BTreeMap::new();
    if !all_packs {
        overrides.insert("Problema/Meaning.lean".into(), generate_meaning(&active));
        overrides.insert(
            "Problema/Library.lean".into(),
            generate_library(&root, &active),
        );
        overrides.insert(
            "Problema/Runtime.lean".into(),
            generate_runtime_lean(&active),
        );
        overrides.insert("Problema.lean".into(), generate_root_lean(&active));
    }

    // Compute exact transitive closure of `.lean` files reachable from `Problema.lean`.
    let mut reachable: BTreeSet<String> = BTreeSet::new();
    let mut queue = vec!["Problema.lean".to_owned()];
    while let Some(rel) = queue.pop() {
        if !reachable.insert(rel.clone()) {
            continue;
        }
        let text = if let Some(generated) = overrides.get(&rel) {
            generated.clone()
        } else {
            fs::read_to_string(root.join(&rel)).unwrap_or_else(|e| panic!("cannot read {rel}: {e}"))
        };
        for dep in parse_problema_imports(&text) {
            if !reachable.contains(&dep) {
                queue.push(dep);
            }
        }
    }

    let mut entries: Vec<(String, PathBuf)> = vec![];
    for name in [
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
        "nanoda.json",
    ] {
        entries.push((name.to_owned(), root.join(name)));
    }

    let gen_dir = out_dir.join("lean_gen");
    fs::create_dir_all(&gen_dir).unwrap();

    for rel in reachable {
        if let Some(generated) = overrides.get(&rel) {
            let dest = gen_dir.join(&rel);
            fs::create_dir_all(dest.parent().unwrap()).unwrap();
            fs::write(&dest, generated).unwrap();
            entries.push((rel, dest));
        } else {
            entries.push((rel.clone(), root.join(&rel)));
        }
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    // Deterministic SHA-256 hash names the cache folder across Rust versions.
    let mut hash = Sha256::new();
    let mut list = String::new();
    for (name, path) in &entries {
        let bytes = fs::read(path).unwrap();
        hash.update((name.len() as u64).to_le_bytes());
        hash.update(name.as_bytes());
        hash.update((bytes.len() as u64).to_le_bytes());
        hash.update(&bytes);
        list += &format!("({name:?}, include_bytes!({path:?})),\n");
    }
    let digest = hash.finalize();
    let hex: String = digest.iter().take(16).map(|b| format!("{b:02x}")).collect();
    let code = format!(
        "const ALL_PACKS: bool = {all_packs};\nconst HASH: &str = \"{hex}\";\nstatic SOURCES: &[(&str, &[u8])] = &[\n{list}];\n"
    );
    fs::write(out_dir.join("sources.rs"), code).unwrap();
}
