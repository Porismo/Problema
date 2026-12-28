use super::*;
use crate::tests::example;

#[test]
fn all_axis_shapes() {
    for width in 2..=limits::BATCH {
        for tail in 1..=limits::BATCH / width {
            let keys: Vec<_> = (0..limits::BATCH / (width * tail))
                .flat_map(|group| {
                    (0..width).flat_map(move |pos| (0..tail).map(move |end| (group, pos, end)))
                })
                .collect();
            for (i, &(x, y, z)) in keys.iter().enumerate() {
                for (j, &(a, b, c)) in keys.iter().enumerate() {
                    assert_eq!(limits::peers(i, j, width, tail), x == a && y < b && z == c);
                }
            }
        }
    }
}

#[test]
fn controlled_outcomes() -> Result<()> {
    let mut p = example("relate/count");
    p["family"]["parameters"] = j!({"z":[0,1],"n":[4,-1,1]});
    p["family"]["where"] = j!(["and", ["le", 0, "$n"], ["le", "$z", 0]]);
    for (outcome, edges) in [
        ("increase", j!([[1, 2], [4, 5]])),
        ("decrease", j!([[0, 1], [3, 4]])),
        ("same", j!([[0, 2], [3, 5]])),
        ("different", j!([[0, 1], [1, 2], [3, 4], [4, 5]])),
        ("any", j!([[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]])),
    ] {
        p["outcome"] = j!(outcome);
        let a = design(&p)?.answer;
        assert_eq!(a["pairs"], edges);
        assert_eq!(a["transfer"], j!([[0, 2], [3, 5]]));
        assert_eq!(a["boundaries"], j!([[0, 1], [1, 2], [3, 4], [4, 5]]));
    }
    let a = certify(&p, None, None)?;
    assert_eq!(
        a["answer"]["values"],
        j!(["infinite", 0, "infinite", "infinite", 0, "infinite"])
    );
    p["family"] = example("family");
    p["family"]["parameters"]["n"] = j!([-1, 0]);
    p["observe"] = j!("coverage");
    let a = certify(&p, None, None)?;
    let edges: Vec<_> = (0..8).map(|i| (i, i + 8)).collect();
    assert_eq!(a["answer"]["boundaries"], j!(edges));
    Ok(())
}

#[test]
fn invalid_designs() {
    for (path, value) in [
        ("/vary", j!("missing")),
        ("/pairs", j!("all ")),
        ("/observe", j!("answer")),
        ("/outcome", j!("any\n#check True")),
        ("/family/parameters/n", j!([0, 0])),
        ("/family/parameters/n", j!([1])),
        ("/family/questions", j!([])),
        ("/family/parameters/n", j!((0..33).collect::<Vec<_>>())),
        ("/family/questions/0/ask", j!("unique")),
        ("/family/parameters", j!({"n":[1,2],"x":[]})),
        ("/family/parameters", j!({"n":[1,2],"x":[0]})),
    ] {
        let mut p = example("relate/count");
        *p.pointer_mut(path).unwrap() = value;
        assert!(design(&p).is_err(), "{p}");
    }
    // A request that moved to Problema-research.
    let p = j!({"collatz":{"base":2,"bits":0,"modulus":1,"residue":0},"shared":1,"gap":1});
    assert!(design(&p).is_err());
}
