# Replay log

## 27 December 2026

1. Confirmed the certXiv v2 baseline, public review rev-e7aea929d0f0 and TCB-2 snapshot. Matched the historical PDF hash, implementation, verifier and bibliography to the pinned sources. Checked the three chapters and signature implementation at their cited commit.
2. Tested the last-letter conjecture first against dense controls for 21,844 words. Proved it in `append_minimum`. Proved the position-based reference, difference basis, continuants, minima, root blocks, Simon reconstruction and restricted optional product. See [coverage](COVERAGE.md).
3. Proved the hash-map and tree invariant in `State.valid_run`, both scalar answers in `all_prefixes` and the node bounds in `State.run_cost`. Materialized all four entries of each cached product. The default build imports all proof modules.
4. Ran the following commands at the project root using Lean 4.34.0 and the locked dependencies. Build and kernel replay passed. The audit found 533 theorem declarations across 20 modules and resolved 112 mapped theorems. Only `propext`, `Classical.choice` and `Quot.sound` occurred. Both Python 3.12 checks passed with the counts in the README. The implementation’s optional self-test passed a further 669,924 prefix checks across 63 ordered Grams.

```sh
export LEAN_NUM_THREADS=2
lake build
lake env leanchecker --verbose WordLattice
python3.12 -B scripts/audit.py --verbose
(ulimit -v 524288; timeout 45s python3.12 -B verify_growth.py)
(ulimit -v 524288; timeout 45s python3.12 -B verify_word_lattice.py)
(ulimit -v 524288; timeout 45s python3.12 -B online_word_lattice.py --verify)
sha256sum --check paper/SHA256SUMS
```

The nine-page paper was built twice with the README commands and checked for missing references, layout and links. The hashes in [SHA256SUMS](paper/SHA256SUMS) cover the final source, bibliography and PDF.

Open boundaries include Python refinement, machine-level costs, hashing assumptions and bit complexity. The [workflow](.github/workflows/replay.yml) records remote status by commit. For a new checkout, follow [README](README.md) and check the run for the same SHA. Independent certXiv verification remains a separate future step for the author.
