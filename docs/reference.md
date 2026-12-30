# Problema reference

Commands, question types, exit codes and input limits.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

## Commands

Every command reads JSON files and prints its report. `problema COMMAND --help` lists the options of one command.

| Command | What it does | Options |
| --- | --- | --- |
| `generate PROBLEM` | Produce a verified answer or a checked refutation | `--require-coverage` |
| `verify PROBLEM [BUNDLE]` | Check a submission against an independently supplied problem | `--only`, `--intent`, `--require-coverage`, `--emit` |
| `language FILE` | Print the controlled statement, or read one back to JSON | `--parse` |
| `cover PROBLEM` | Check which branches and named probes are reachable | `--probes`, `--require-all`, `--emit` |
| `compare LEFT RIGHT` | Certify an assignment on which two readings differ | `--emit` |
| `family TEMPLATE` | Certify every row of a grid, or prove a family for all integers | `--symbolic`, `--check`, `--emit`, `--require-coverage` |
| `manifest FILE` | Export a declaration without solving it | `--family`, `--series`, `--count`, `--start`, `--formula`, `--parts`, `--answer` |
| `synthesize FORMULA` | Construct and certify a problem from a counting formula | |
| `reformulate PROBLEM` | Compare certified solution strategies | `--runs`, `--baseline` |
| `measure` | Replay the coverage standard, in a build with [the `measure` switch](#build-switches) | `--check`, `--write`, `--json`, `--summary` |

`--check FILE` replays an earlier report against the request before anything is released. `--emit FILE` writes the checked Lean source to a new path, and only on success. `--only` accepts `all`, `fidelity`, `coverage`, `coherence` or `validity`.

## Build switches

Two Cargo features choose what a build holds besides the core. Certificates are the same with every choice.

| Feature | Default | Adds |
| --- | --- | --- |
| `manifest` | On | The command `manifest`. In the library, `manifest`, `manifest_answer`, `manifest_parts`, `manifest_parts_answer`, `family::manifests` and `reformulation::manifest` |
| `measure` | Off | The command `measure`. In the library, the module `standard` |

`cargo build --locked --features measure` adds the coverage standard. The command `measure` reads and writes files of the checkout it was built in, so it needs that checkout. `cargo build --locked --no-default-features` builds the core alone.

## Question types

The `ask` field decides what a correct answer is.

| `ask` | A correct answer is |
| --- | --- |
| `one` | Any solution |
| `unique` | The solution, with proof that there is no other |
| `all` | The complete list or a description of the whole set |
| `count` | How many solutions there are |
| `min`, `max` | A solution that attains the extreme value of the objective |
| `classify` | The size class of the solution set |
| `prove` | A proof that the claim holds for every assignment |

For a single integer or rational value, `prove-le` with a `bound` asks for a proof that no solution exceeds it.

## Judgments

A full check reports each of these separately. [What each one establishes](guide.md) is explained at the top of the guide.

| Judgment | Refuted when |
| --- | --- |
| Fidelity | The formal question and the wording disagree |
| Coverage | It reports `inhabited` with a witness, or `empty` with a proof that no assignment exists. For `min` and `max`, an assignment whose cost has no value does not count |
| Coherence | The question promises something false, such as uniqueness |
| Validity | The answer does not meet the question's condition |

## Exit codes

| Code | Meaning |
| --- | --- |
| `0` | Every requested check was verified |
| `2` | A refutation was proved |
| `1` | Verification did not complete, so the question stays open |

## Input limits

| Input | Limit |
| --- | --- |
| File size | 64 KiB |
| Integers in the source | Magnitude at most 10³⁰ |
| Expression | 63 nodes, depth 12 |
| Explicit set | 32 entries |
| Grid | 512 rows, eight parameters |
| [General language](guide.md#the-general-language) | 1,024 nodes, depth 40, 32 names, 131,072 steps of the search, subsets of 15 members (13 with a condition), sets made from 4,096 values, numbers of 8,192 bits, 4,096 answers, 32 [certificates of other questions](guide.md#the-answer-to-any-question) |

Families state their own limits beside each example in the [guide](guide.md#find-a-task). The [coverage register](coverage.md) records what lies beyond them.

Lean and Nanoda have 90 seconds each for one certificate. The certificates of other questions belong to it and share this time. After five minutes, Problema starts no further search for them.

## Rust API

The [library](../src/lib.rs) takes the same JSON objects as the commands. Read files with `read` or `parse_json`, which reject duplicate keys and oversized data. `generate` and `verify` return checked results, and `refuted()` tells an answer from a refutation. For families, `expand` returns questions only, `certify` checks a grid and `prove` proves the universal statement. The guide has a [complete program](guide.md#run).
