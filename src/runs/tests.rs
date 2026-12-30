use super::*;
use crate::tests::{certify, example, reject_lean};

fn process(steps: &[[i128; 4]], queries: impl IntoIterator<Item = V>) -> V {
    let mut e = j!(["runs", ["steps"]]);
    let list = e[1].as_array_mut().unwrap();
    list.extend(steps.iter().map(|[a, b, t, g]| j!(["step", a, b, t, g])));
    e.as_array_mut().unwrap().extend(queries);
    e
}

fn samples(mut state: u64) -> impl FnMut(usize) -> usize {
    move |n| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 33) as usize % n
    }
}

/// Up to eight steps with random nodes and amounts.
fn net(next: &mut impl FnMut(usize) -> usize, nodes: usize, most: usize) -> Vec<[i128; 4]> {
    let sizes = [nodes, nodes, most + 1, most + 1];
    let count = next(9);
    (0..count).map(|_| sizes.map(|n| next(n) as i128)).collect()
}

fn number(n: i128) -> Option<Fraction> {
    Some(Fraction(n.into(), Z::one()))
}

// Cut every reserve down to a bound that is larger than any run needs. That
// leaves finitely many states. Remove those without a next state until every
// state that is left has one. A run can then go on forever.
fn endless_states(steps: &[[i128; 4]], nodes: usize, bound: usize) -> Vec<Vec<bool>> {
    let mut left = vec![vec![true; bound + 1]; nodes];
    loop {
        let mut changed = false;
        for node in 0..nodes {
            for n in 0..=bound {
                let next = steps.iter().any(|&[a, b, t, g]| {
                    let reserve = n as i128 - t;
                    let cut = (reserve + g).min(bound as i128);
                    a == node as i128 && reserve >= 0 && left[b as usize][cut as usize]
                });
                if left[node][n] && !next {
                    left[node][n] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            return left;
        }
    }
}

#[test]
fn random_processes_against_all_states() -> Result<()> {
    let mut next = samples(11);
    let mut found = [0; 2];
    let scale = 10i128.pow(29);
    for _ in 0..1000 {
        let (nodes, most) = (1 + next(4), 1 + next(6));
        let steps = net(&mut next, nodes, most);
        let bound = 2 * nodes * most + 1;
        let left = endless_states(&steps, nodes, bound);
        for (node, left) in left.iter().enumerate() {
            let least = left.iter().position(|x| *x).map(|n| n as i128);
            found[usize::from(least.is_some())] += 1;
            let e = process(&steps, [j!(["least", node])]);
            assert_eq!(values(&e)?, [least.and_then(number)], "{e}");
            for from in (0..=bound).step_by(16) {
                let reserves = from..=bound.min(from + 15);
                let queries = reserves.clone().map(|n| j!(["endless", node, n]));
                let e = process(&steps, queries);
                let expected: Vec<_> = reserves.map(|n| number(left[n].into())).collect();
                assert_eq!(values(&e)?, expected, "{e}");
            }
            // Large amounts in the same proportion.
            let steps: Vec<_> = steps
                .iter()
                .map(|&[a, b, t, g]| [a, b, t * scale, g * scale])
                .collect();
            let e = process(&steps, [j!(["least", node])]);
            let expected = least.and_then(|n| number(n * scale));
            assert_eq!(values(&e)?, [expected], "{e}");
        }
    }
    assert!(found.iter().all(|n| *n > 500), "{found:?}");
    Ok(())
}

#[test]
fn amounts_below_zero_are_undefined() -> Result<()> {
    let both = || [j!(["endless", 0, 7]), j!(["least", 0])];
    let e = process(&[[0, 0, 2, 2]], both());
    assert_eq!(values(&e)?, [number(1), number(2)]);
    for step in [[1, 1, -1, 0], [1, 1, 0, -1]] {
        let e = process(&[[0, 0, 2, 2], step], both());
        assert_eq!(values(&e)?, [None, None]);
    }
    let queries = [j!(["endless", 0, -1]), j!(["least", 0]), j!(["least", 5])];
    let e = process(&[[0, 0, 2, 2]], queries);
    assert_eq!(values(&e)?, [None, number(2), None]);
    let e = process(&[], both());
    assert_eq!(values(&e)?, [number(0), None]);
    Ok(())
}

#[test]
fn invalid_inputs_and_limits() -> Result<()> {
    let least = || j!(["least", 0]);
    let step = || j!(["step", 0, 0, 1, 1]);
    let with = |step: V, query: V| j!(["runs", ["steps", step], query]);
    let mut wide = process(&[[0, 0, 1, 1]; 128], vec![least(); 16]);
    raw(&wide)?;
    wide.as_array_mut().unwrap().push(least());
    for (e, reason) in [
        (j!(["runs"]), "expected a list of steps and queries"),
        (j!(["runs", ["rules"], least()]), "expected a list of steps"),
        (process(&[], []), "expected 1 to 16 queries"),
        (wide, "expected 1 to 16 queries"),
        (
            process(&[[0, 0, 1, 1]; 129], [least()]),
            "at most 128 steps",
        ),
        (with(j!(["step", 0, 0, 1]), least()), "expected a step"),
        (with(j!(["edge", 0, 0, 1, 1]), least()), "expected a step"),
        (with(j!(["step", -1, 0, 1, 1]), least()), "-1 is not a node"),
        (
            with(j!(["step", 0, "b", 1, 1]), least()),
            "\"b\" is not a node",
        ),
        (
            with(j!(["step", 0, param(0), 1, 1]), least()),
            "not parameters",
        ),
        (
            with(j!(["step", 0, 0, ["div", 1, 2], 1]), least()),
            "expected integer",
        ),
        (
            with(j!(["step", 0, 0, 10i128.pow(30) + 1, 1]), least()),
            "10^30",
        ),
        (with(step(), j!(["endless", 0])), "expected endless"),
        (with(step(), j!(["endless", 0, "n"])), "expected integer"),
        (with(step(), j!(["least", 0, 1])), "expected endless"),
        (with(step(), j!(["least", -2])), "-2 is not a node"),
        (with(step(), j!(["most", 0])), "expected endless"),
    ] {
        let error = raw(&e).unwrap_err().to_string();
        assert!(error.contains(reason), "{e}: {error}");
    }
    let e = with(
        j!(["step", 0, 0, param(0), param(1)]),
        j!(["endless", 0, param(2)]),
    );
    assert_eq!(
        raw(&e)?,
        "(Runs.solve [Runs.step 0 0 _p0 _p1] [.endless 0 (Runs.amount _p2)])"
    );

    // Listed against the direction of the runs, each round finds one more node.
    let ring = |n: i128, most: i128| (0..n).rev().map(move |a| [a, (a + 1) % n, most, most]);
    let size = |e: &V| -> Result<usize> {
        Ok(model::Model::new(&j!({"ask":"one","where":e}), false)?.size())
    };
    let steps: Vec<_> = ring(3, 5).collect();
    let e = process(&steps, [least()]);
    assert_eq!(cost(&e), 1);
    size(&e)?;
    let steps: Vec<_> = ring(10, 10i128.pow(6)).collect();
    let e = process(&steps, [least()]);
    assert_eq!(cost(&e), 23);
    size(&e)?;
    let steps: Vec<_> = ring(21, 10i128.pow(6)).collect();
    let error = size(&process(&steps, [least()])).unwrap_err().to_string();
    assert!(error.contains("too long for these runs"), "{error}");
    // A search among processes with ten nodes and twenty steps found no more work.
    let most = 10i128.pow(6);
    let mut steps = vec![
        [0, 5, 0, most],
        [5, 3, 3, most],
        [3, 1, 0, 537_081],
        [1, 8, most, 181_101],
        [8, 7, most - 1, most - 2],
        [7, 9, 0, 143_838],
        [9, 4, 646_183, 1],
        [4, 6, most, most - 12],
        [6, 2, 422_113, 0],
    ];
    let circuits = [
        [239_154, 0],
        [1, 0],
        [548_146, 548_139],
        [792_703, 528_857],
        [495_917, 0],
        [349_828, 349_824],
        [127_776, 2],
        [560_364, 6],
        [7, 5],
        [0, 1],
    ];
    steps.extend(circuits.map(|[take, give]| [2, 2, take, give]));
    steps.push([0, 2, 0, most - 1]);
    let e = process(&steps, [least()]);
    assert_eq!(cost(&e), 166);
    size(&e)?;
    let steps: Vec<_> = ring(64, 10i128.pow(30)).rev().collect();
    size(&process(&steps, [j!(["endless", 0, 10i128.pow(30)])]))?;
    Ok(())
}

#[test]
fn certificates_and_false_answers() -> Result<()> {
    let grid = family::expand(&example("runs"))?;
    let ask = |e: &V, ask: &str| j!({"where":e,"ask":ask});
    // The circuit through both nodes comes back with exactly as much as before.
    let even = process(
        &[[0, 1, 4, 9], [1, 0, 5, 0]],
        [j!(["least", 0]), j!(["least", 1])],
    );
    // It loses one at every turn. No reserve lasts forever.
    let large = 10i128.pow(30);
    let losing = process(
        &[[0, 1, 4, 9], [1, 0, 6, 0]],
        [j!(["least", 1]), j!(["endless", 1, large])],
    );
    let undefined = process(&[[0, 0, 0, 0], [1, 1, 0, -1]], [j!(["least", 0])]);
    let negative = process(&[[0, 0, 0, 0]], [j!(["endless", 0, -1]), j!(["least", 0])]);
    let most = process(
        &[[0, 1, large, 0], [1, 2, large, 0], [2, 2, large, large]],
        [j!(["least", 0]), j!(["endless", 0, large])],
    );
    let ps = vec![
        grid[2].clone(),
        grid[10].clone(),
        grid[18].clone(),
        grid[1].clone(),
        grid[7].clone(),
        grid[15].clone(),
        ask(&even, "all"),
        ask(&losing, "unique"),
        ask(&undefined, "count"),
        ask(&negative, "unique"),
        ask(&most, "max"),
    ];
    let bs = certify(ps.clone())?;
    for (i, answer) in [
        (0, j!([[1, 1], [7, 1]])),
        (1, j!([[0, 1], [9, 1]])),
        (2, j!([[0, 1]])),
        (4, j!(true)),
        (6, j!([[4, 1], [9, 1]])),
        (7, j!([0, 1])),
        (8, j!(0)),
        (9, j!([0, 1])),
        (10, j!([3 * large, 1])),
    ] {
        assert_eq!(bs[i]["answer"], answer, "{}", ps[i]);
    }
    assert_eq!(bs[3]["refutation"][0], "two");
    assert_eq!(bs[5]["refutation"], j!(["counterexample", [9, 1]]));

    // One reserve too few, one too many, and a run that ends after all.
    for (i, wrong) in [
        (0, j!([[1, 1], [6, 1]])),
        (0, j!([[1, 1], [8, 1]])),
        (0, j!([[0, 1], [7, 1]])),
        (2, j!([[0, 1], [10, 1]])),
        (7, j!([1, 1])),
        (8, j!(1)),
        (10, j!([3 * large - 1, 1])),
    ] {
        let mut forged = bs[i].clone();
        forged["answer"] = wrong;
        let c = verify::prepare(&ps[i], forged, Judgment::Validity, 0)?;
        reject_lean(&c.code, &c.targets);
    }
    // A calculation for another process does not match the question.
    let c = verify::prepare(&ps[0], bs[0].clone(), Judgment::Fidelity, 0)?;
    for (from, to) in [
        ("Runs.step 0 1 (4 : Int)", "Runs.step 0 1 (3 : Int)"),
        ("Runs.step 0 0", "Runs.step 0 1"),
        (".endless 1 (Runs.amount (8 : Int))", ".least 1"),
    ] {
        let wrong = c.code.replacen(from, to, 1);
        assert_ne!(wrong, c.code, "{from}");
        reject_lean(&wrong, &c.targets);
    }
    Ok(())
}

#[cfg(feature = "manifest")]
#[test]
fn declarations_go_through_every_way() -> Result<()> {
    let declare =
        |e: V| -> Result<V> { Ok(manifest(&j!({"where":e,"ask":"all"}))?["constraints"].clone()) };
    let steps = [[0, 1, 4, 9], [1, 0, 5, 0], [1, 2, 1, 0]];
    let ways = |price: i128| format!("(max((5+{price}*max(0,(4-9)+(5-0)))+4-9,4))");
    let (least, endless) = (ways(19), ways(26));
    assert_eq!(
        declare(process(&steps, [j!(["least", 0])]))?,
        j!([format!("(min(1,max(0,10-{least}))*(x-1-{least})+1)=0")])
    );
    assert_eq!(
        declare(process(
            &steps,
            [j!(["endless", 0, 7]), j!(["endless", 2, 7])]
        ))?,
        j!([format!("(x-min(1,max(0,1+7-{endless})))*(x-0)=0")])
    );
    // Without a circuit there is no least reserve.
    let steps = [[0, 1, 4, 9], [0, 2, 0, 0]];
    let empty = j!(["0*x+1=0"]);
    assert_eq!(declare(process(&steps, [j!(["least", 0])]))?, empty);
    let steps = [[0, 0, 0, -1]];
    assert_eq!(declare(process(&steps, [j!(["endless", 0, 7])]))?, empty);
    // Four steps from every node to the next give 4^16 ways.
    let steps: Vec<_> = (0..64).map(|i| [i / 4, (i / 4 + 1) % 16, 1, 1]).collect();
    let error = declare(process(&steps, [j!(["least", 0])])).unwrap_err();
    assert!(error.to_string().contains("too many ways"), "{error}");
    Ok(())
}

#[cfg(feature = "manifest")]
#[test]
#[ignore = "needs NIETSLOV, the path of a Nietslov executable"]
fn nietslov_reads_processes_with_a_reserve() -> Result<()> {
    let published = family::expand(&example("runs"))?;
    assert_eq!(crate::tests::nietslov_agrees(&published)?, published.len());
    let mut next = samples(3);
    let mut ps = vec![];
    for i in 0..200 {
        let (nodes, most) = (1 + next(5), [3, 9, 1_000_000][i % 3]);
        let steps = net(&mut next, nodes, most);
        let (node, reserve) = (next(nodes), next(2 * most));
        let queries = [j!(["least", node]), j!(["endless", node, reserve])];
        let e = process(&steps, queries[i % 2..].iter().cloned());
        let ask = ["all", "count", "max", "one"][i % 4];
        ps.push(j!({"where":e,"ask":ask}));
    }
    let solved = crate::tests::nietslov_agrees(&ps)?;
    println!("Nietslov solves {solved} of {} processes", ps.len());
    assert!(solved >= ps.len() * 9 / 10);
    // It reads a long way too, but with names for its parts it does not solve all of them.
    let ring: Vec<_> = (0..64).map(|a| [a, (a + 1) % 64, 1, 1]).collect();
    let e = process(&ring, [j!(["least", 0]), j!(["endless", 0, 0])]);
    crate::tests::nietslov_agrees(&[j!({"where":e,"ask":"all"})])?;
    Ok(())
}
