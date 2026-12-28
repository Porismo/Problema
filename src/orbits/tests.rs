use super::*;

#[test]
fn every_two_control_graph_agrees_with_simple_cycles_and_price_enumeration() {
    // Each ordered pair is absent or has net change -1, 0 or +1.
    for code in 0..256 {
        let step = |i: usize| (code >> (2 * i)) & 3;
        let mut es = vec![];
        for i in 0..4 {
            if step(i) > 0 {
                es.push([i / 2, i % 2, 1, step(i) - 1]);
            }
        }
        let v = ranking::discover(&j!({"states":2,"start":0,"edges":es}))
            .unwrap()
            .answer;
        let second = step(1) > 0;
        let infinite =
            step(0) >= 2 || second && (step(3) >= 2 || (step(2) > 0 && step(2) + step(1) >= 4));
        assert_eq!(v["outcome"] == "infinite", infinite);
        if infinite {
            let mut x = v["reserve"].as_u64().unwrap();
            let mut i = 0;
            for part in ["stem", "loop", "loop"] {
                for e in v[part].as_array().unwrap() {
                    assert_eq!(e[0], i);
                    i = e[1].as_u64().unwrap();
                    x = x.checked_sub(e[2].as_u64().unwrap()).unwrap() + e[3].as_u64().unwrap();
                }
                assert_eq!(v["entry"][0], i);
                assert!(x >= v["entry"][1].as_u64().unwrap());
            }
        } else {
            let w = if second { 2 } else { 1 };
            let mut best = [usize::MAX; 2];
            for a in 0..=6 {
                for b in 0..=6 {
                    let t = [a, b];
                    if es
                        .iter()
                        .all(|&[i, j, c, g]| (i == 1 && !second) || w * g + t[j] < w * c + t[i])
                    {
                        best = [best[0].min(a), best[1].min(b)];
                    }
                }
            }
            assert_eq!(v["offsets"], j!(best));
        }
    }
}

#[test]
fn invalid_requests_are_not_proofs() {
    for q in [
        j!({"states":0,"start":0,"edges":[]}),
        j!({"states":2,"start":0,"edges":[[0,2,1,1]]}),
        j!({"states":2,"start":0,"edges":[[0,1,0,4294967296u64]]}),
        // Requests that moved to Problema-research.
        j!({"mul":3,"add":1,"word":"O"}),
        j!({"mul":3,"add":1,"seed":1,"budget":1}),
        j!({"bits":0,"base":2,"residue":0,"modulus":1,"odd_steps":6}),
    ] {
        assert!(ranking::discover(&q).is_err(), "{q}");
    }
}
