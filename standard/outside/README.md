# Problems that nobody here wrote

[Coverage standard](../README.md) · [Results](results.jsonl) · [Sampler](sample.py) · [Translator](translate.py) · [Certification](../../src/standard/outside.rs) · [Comparison](compare.py)

Every check of the [coverage standard](../README.md) was written for Problema.
This page tries Problema on questions that were not: DeepMind's
[Mathematics Dataset](https://github.com/google-deepmind/mathematics_dataset),
a generator of school mathematics worded in English, from arithmetic and
algebra to probability.

**Of 1,420 questions, Problema can state 1,355 (95%) and certifies an answer
to 1,298 (91%).** 1,297 of these answers equal the published one and none
differs from it. The remaining question has no single answer, which Problema
proves. Every wording becomes one question, and every answer has one
certificate.

## Result

| | Training | Extrapolation | All | Share |
| --- | ---: | ---: | ---: | ---: |
| Asked | 1,120 | 300 | 1,420 | 100% |
| Stated in Problema's language | 1,059 | 296 | 1,355 | 95.4% |
| Certified by Lean and Nanoda | 1,018 | 280 | 1,298 | 91.4% |
| Equal to the published answer | 1,017 | 280 | 1,297 | 91.3% |
| Different from it | 0 | 0 | 0 | 0% |
| Proved to have no single answer | 1 | 0 | 1 | 0.1% |

Of the 71 modules, 61 are certified completely and three not at all. The
[last section](#every-module) lists them.

- **This is the second run, with the same questions.** The
  [first one](https://github.com/Porismo/Problema/blob/a3fb81f1b3c8d8e9a648e413c1dfdfddf0a38991/standard/outside/README.md)
  stated 1,208 questions and certified 1,172. For 314 of these, a script joined
  the answer from several certificates, in a step that nobody proved. The
  [general language](../../docs/guide.md#the-general-language) made the
  difference. It came after the first run, whose gaps guided it, and two things
  were changed after a first look at these questions
  ([Corrections](#method)). So the numbers above are not those of a blind test.
- **Second opinion.** Nietslov solves 467 of the certified questions on its own,
  each with the same result, and leaves 18 open. The other 813 are stated in the
  general language, which the command `manifest` cannot translate for it. In the
  first run Nietslov solved 871 questions. Together the two runs have its
  agreement for 931.
- **What this does not show.** The set is school mathematics, and the sample
  draws evenly from its modules. A share of these questions is not a share of
  mathematics. The questions use exact values, distributions, linear systems,
  polynomials, their roots and derivatives, divisors, counts of finite sets, and
  conditions on named unknowns. Nothing here tests the other forms, such as
  logic, graphs, recurrences or differential equations. The translation is part
  of the test and [not part of the proof](#what-a-certificate-covers-here).

## What is missing

122 questions have no certificate. 65 of them cannot be stated, and 57 exceed a
limit.

| Missing | Questions | Detail |
| --- | ---: | --- |
| Roots and factors of polynomials | 48 | 24 ask for a factorization. All of them split into linear factors, so the rational roots with their multiplicities would be enough, and 14 fit the present root search. The other 24 exceed that search: 22 need more than 256 trial divisors and 2 more than 1,024 evaluation terms. These 2 pass once the common factor of the coefficients is cancelled. |
| Larger primes | 31 | The question asks whether a smaller number divides the given one, and Problema tries them one by one. That is enough to test numbers up to about 18,000, to list the prime factors of numbers up to about 9,000, and for larger ones with a small factor. The numbers here have up to 12 digits. |
| Square roots | 20 | 11 divide by a root and 8 need a square factor taken out of one, which the [radicals form](../../docs/guide.md#exact-quadratic-radicals) does not do. The form would do for the last one, but the translator has no rule for it. |
| Fractional powers of a variable | 20 | No form simplifies them. |
| Larger expressions | 2 | Two products of polynomials have too many terms before like ones are collected. |
| Computed exponents | 1 | The exponent has to be computed first. Exponents of a polynomial must be written out. |

## Badly posed questions

One question has no single answer. It rounds 12.5 to a whole number, and 12 and
13 are equally near. The set expects 13, because it rounds halves away from
zero without saying so.

Another 81 certified questions have a single answer only under a reading that
their wording leaves open. The readings were [fixed beforehand](#unclear-wording).

| Wording | Questions |
| --- | ---: |
| The next or general term of a listed sequence, without a rule | 40 |
| The “common denominator” of two fractions, without “least” | 23 |
| The unknown of an equation that has several roots | 11 |
| The minutes “between” two clock times on either side of midnight | 7 |

The results note the reading for 24 more equations, which exceed a limit.

## What it showed about Problema

Both runs found gaps that the [register](../../docs/coverage.md) did not list or
that the guide denied.

| Found | Now |
| --- | --- |
| Finite questions with ten to twelve variables never certified, although the guide promises twelve. | Fixed before the first run. |
| No question could use the answer of another: 55 questions could not be stated, and 314 answers were joined by a script. | A question can stand inside another, and [`answer`](../../docs/guide.md#the-answer-to-any-question) takes the certified answer to any question of the dictionary. |
| No form asked whether a number is prime or which primes divide it (80 questions). | A condition on named unknowns asks both. 49 of the 80 are certified. |
| Derivatives in several variables (13 questions). | One question asks for the derivative with every product of powers of the other variables. |

## Method

- **Set.** The generator at commit
  [427f450](https://github.com/google-deepmind/mathematics_dataset/tree/427f45075f84b8b9774950196ad63867ca20ffb3),
  Apache-2.0, used without changes. All 56 modules of its training split and
  all 15 of its extrapolation split take part.
- **Sample.** 20 questions from every module, 1,420 in all, with seed 20261224.
  A pilot of this size took 18 minutes on a busy laptop, which set the number.
- **Translation.** [One script](translate.py) turns the wording into Problema's
  JSON. It has a rule for each phrase and no exceptions for single questions.
  A rule reads notation, puts a definition in place of its name and collects
  like terms. It leaves the arithmetic uncomputed. Four steps rest on a fact that
  no certificate covers:
  - In 62 questions the coefficients of a derivative are taken from the
    derivatives at 0, by Taylor's formula.
  - In 40 questions the chance of a sequence of letters is the product of the
    chances of its letters.
  - In 40 questions about a listed sequence, the polynomial of least degree through
    $n$ terms is the only one of degree less than $n$.
  - In 20 questions the integer nearest to a root is found without the root. The
    powers of the integer minus and plus 1/2 lie on the two sides of the number.

  If no rule fits, or Problema has no form for the question, it counts as not
  stated. The script reads the wordings from a file that holds no published answer.
- **Certification.** Each question goes through the engine as it is. Lean
  checks the proof and Nanoda replays it. The certificates of the questions
  inside a question are part of it.
- **Comparison.** [Another script](compare.py) opens the published answers
  afterwards. Every disagreement and every refuted promise is then inspected by
  hand.
- **Second opinion.** The same questions go to
  [Nietslov](https://github.com/Porismo/Nietslov) as
  [manifests](../../docs/guide.md#manifest), in the build that CI pins. It
  solves them on its own.
- **Corrections.** The translator of the first run was developed on other
  seeds. The present one was rewritten for the general language, with 72
  examples of wordings, some of them published by the authors of the set. Then
  it met the 1,420 questions, first without proofs. Nine questions about common
  denominators, certified in the first run, had no answer. So their old rule
  came back, and the search now spends more work on an optimum before it gives
  up. It also goes through a long range only as far as it has to, which helps
  with composite numbers, and it may visit twice as many values as before. No rule
  was changed because of a published answer. A run with a new seed is still to be
  done.

### Unclear wording

Some wordings leave something open. These readings are fixed beforehand, and
the results mark the questions they decide.

| Wording | Reading |
| --- | --- |
| What is “next in” a sequence, without a rule | The polynomial of least degree through the listed terms |
| A “common denominator”, without “least” | The least one |
| Minutes “between” two clock times | From the first to the next occurrence of the second |
| “What is x” for an equation that is not linear | All rational roots |
| Rounding a number halfway between two multiples | No rule is added, so the promise of one answer is refuted |
| The “closest” of numbers that tie | No single answer |

### What a certificate covers here

A certificate covers the JSON question and its answer. It does not cover the
step from the wording to the JSON, which the comparison tests instead.

The comparison script changes only the notation of an answer. It writes a
polynomial from its coefficients, a list from the ranks of its items, a numeral
from its digits and a clock time from its numbers.

## Every module

Each module contributes 20 questions. Every certified answer equals the
published one, except for the refuted question in
`train/numbers__round_number_composed`.

| Module | Stated | Certified | Not covered |
| --- | ---: | ---: | --- |
| `train/algebra__polynomial_roots` | 10 | 2 | 10 factoring a polynomial, 4 root divisor search exceeds 256 trials, 2 root divisor search too large, 2 root evaluation exceeds 1024 terms |
| `train/algebra__polynomial_roots_composed` | 9 | 9 | 10 factoring a polynomial, 1 computed exponent |
| `train/arithmetic__simplify_surd` | 0 | 0 | 20 square roots |
| `train/numbers__is_prime` | 20 | 12 | 8 search too long |
| `train/numbers__is_prime_composed` | 20 | 17 | 3 search too long |
| `train/numbers__list_prime_factors` | 20 | 2 | 18 search too long |
| `train/numbers__list_prime_factors_composed` | 20 | 18 | 2 search too long |
| `train/polynomials__expand` | 20 | 18 | 2 polynomial expression too large |
| `train/polynomials__simplify_power` | 0 | 0 | 20 fractional powers |
| `extrapolate/algebra__polynomial_roots_big` | 16 | 0 | 8 root divisor search exceeds 256 trials, 8 root divisor search too large, 4 factoring a polynomial |

All 20 questions are certified in these modules of the training split:
`algebra__linear_1d`, `algebra__linear_1d_composed`, `algebra__linear_2d`,
`algebra__linear_2d_composed`, `algebra__sequence_next_term`,
`algebra__sequence_nth_term`, `arithmetic__add_or_sub`,
`arithmetic__add_or_sub_in_base`, `arithmetic__add_sub_multiple`,
`arithmetic__div`, `arithmetic__mixed`, `arithmetic__mul`,
`arithmetic__mul_div_multiple`, `arithmetic__nearest_integer_root`,
`calculus__differentiate`, `calculus__differentiate_composed`,
`comparison__closest`, `comparison__closest_composed`,
`comparison__kth_biggest`, `comparison__kth_biggest_composed`,
`comparison__pair`, `comparison__pair_composed`, `comparison__sort`,
`comparison__sort_composed`, `measurement__conversion`, `measurement__time`,
`numbers__base_conversion`, `numbers__div_remainder`,
`numbers__div_remainder_composed`, `numbers__gcd`, `numbers__gcd_composed`,
`numbers__is_factor`, `numbers__is_factor_composed`, `numbers__lcm`,
`numbers__lcm_composed`, `numbers__place_value`,
`numbers__place_value_composed`, `numbers__round_number`,
`numbers__round_number_composed`, `polynomials__add`,
`polynomials__coefficient_named`, `polynomials__collect`,
`polynomials__compose`, `polynomials__evaluate`,
`polynomials__evaluate_composed`, `probability__swr_p_level_set`,
`probability__swr_p_sequence`.

And in these of the extrapolation split:
`arithmetic__add_or_sub_big`, `arithmetic__add_sub_multiple_longer`,
`arithmetic__div_big`, `arithmetic__mixed_longer`, `arithmetic__mul_big`,
`arithmetic__mul_div_multiple_longer`, `comparison__closest_more`,
`comparison__kth_biggest_more`, `comparison__sort_more`,
`measurement__conversion`, `numbers__place_value_big`,
`numbers__round_number_big`, `probability__swr_p_level_set_more_samples`,
`probability__swr_p_sequence_more_samples`.

[results.jsonl](results.jsonl) has one line for each question: its identifier,
a hash of its wording, the question that Problema received, the status with
the answer or the reason, and how Nietslov's answers compare. The wording
itself stays in the generator.

## Reproduce

You need the [toolchain](../../README.md#install) of this repository, Python
3.9 and a build of Nietslov at the revision that
[CI pins](../../.github/workflows/check.yml). The run is not part of CI.

```sh
export OUTSIDE="$PWD/target/outside" NIETSLOV=/path/to/nietslov
git clone https://github.com/google-deepmind/mathematics_dataset "$OUTSIDE/generator"
git -C "$OUTSIDE/generator" checkout 427f45075f84b8b9774950196ad63867ca20ffb3
python3.9 -m venv "$OUTSIDE/venv"
"$OUTSIDE/venv/bin/pip" install absl-py==2.3.1 numpy==1.26.4 six==1.17.0 sympy==1.14.0

cd standard/outside
PYTHONHASHSEED=0 "$OUTSIDE/venv/bin/python" sample.py "$OUTSIDE/generator" 20261224 20 "$OUTSIDE"
python3 translate.py "$OUTSIDE/questions.jsonl" > "$OUTSIDE/stated.jsonl"
cargo test --locked --features measure --lib outside -- --ignored
python3 compare.py "$OUTSIDE"
```

The last command prints the counts for every module and writes
`target/outside/results.jsonl`. Drawing the questions took five minutes and the
certificates 14, on a busy laptop. The sampler gives the generator's entities a
repeatable order and seeds SymPy's own random numbers, so the same seed draws
the same questions.

The statements can be certified again without the generator. Copy
`results.jsonl` to `$OUTSIDE/stated.jsonl` and run only the `cargo test` line.
