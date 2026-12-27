# Online lattice geometry of words

**Pauli Rikula · Candidate for certXiv v3 · 27 December 2026**

[Manuscript (PDF)](paper/online-word-lattices.pdf) · [LaTeX](paper/online-word-lattices.tex) · [Bibliography](paper/references.bib) · [Proof coverage](COVERAGE.md) · [Review response](REVIEW.md) · [Changes](CHANGELOG.md) · [Replay log](PROGRESS.md)

For a word, put an edge from a to b when some occurrence of a strictly precedes an occurrence of b. Let M be the binary incidence matrix on the observed letters in first-occurrence order. This project verifies a streaming algorithm for the Gram matrix G = I + MMᵀ. A hash map holds column heights. A balanced tree stores ordered products and minima. The state retains neither the input history nor a dense Gram.

## What Lean proves

[WordLattice.all_prefixes](WordLattice/Correctness.lean) quantifies over every list and every natural prefix length. Folding the actual append function over that prefix returns the determinant of the independently defined integer Gram. The empty answer is (1, none). For a nonempty prefix the second answer bounds the energy of **every** nonzero integer vector from below and a nonzero vector attains it. The alphabet needs decidable equality and a hash function. No bound on length or alphabet size enters the proof.

[WordLattice.append_minimum](WordLattice/Review.lean) gives a simpler minimum-only algorithm. Test membership before the append. The squared first minimum is 1 for a new letter and 2 for a repeat. The determinant still requires updating the ordered product in this implementation.

[The coverage map](COVERAGE.md) lists hypotheses and declarations for Lemma 1, Theorems 1–4, root blocks, Simon reconstruction, the last-letter rule, dynamic execution, the cost model, examples and the restricted optional-factor product. The cost theorem counts constructed tree nodes and bounds the size of the current tree. Expected hashing costs, the conversion to unit-cost arithmetic and physical memory behavior are separate modeling assumptions. Bit complexity and formal refinement of the Python arrays remain open.

## Replay from the project root

Use Git, elan, Python 3.12 and a Linux shell with GNU coreutils. Start in a fresh checkout of the candidate. Network access is needed for fetching dependencies. The root [toolchain](lean-toolchain) selects Lean 4.34.0. [Lake](lakefile.toml) pins Mathlib at `5ed2965256430c3649e86755f9576b54eca72435`. Commit revisions for all nine packages are in [lake-manifest.json](lake-manifest.json). Keep that lockfile unchanged.

```sh
set -eo pipefail
export LEAN_NUM_THREADS=2
git rev-parse HEAD
lean --version
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' WordLattice/*.lean | sort -u)
lake build
lake env leanchecker --verbose WordLattice
python3.12 -B scripts/audit.py --verbose
sha256sum --check paper/SHA256SUMS
(ulimit -v 524288; timeout 45s python3.12 -B verify_word_lattice.py)
(ulimit -v 524288; timeout 45s python3.12 -B verify_growth.py)
```

[WordLattice.lean](WordLattice.lean) imports the complete proof graph. The cache step obtains the dependency closure of direct Mathlib imports. The build compiles the project. The toolchain's leanchecker then replays its modules. The [audit](scripts/audit.py) checks that the imported project modules exactly match all project Lean files. It reads private and auxiliary declarations from module data, rejects project axioms and checks the transitive axiom dependencies of every constant. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. Every fully qualified theorem in the map must occur in the compiled theorem inventory.

The [Replay workflow](.github/workflows/replay.yml) runs these checks on pushes and pull requests. Compare the full SHA printed above with the head SHA of the relevant [Actions run](https://github.com/kummahiih/online-word-lattice-lean/actions/workflows/replay.yml). Local results are recorded separately. A future independent certXiv replay is the target for TCB-0. The candidate has no assigned tier.

## Computational checks

Both root-level `verify_*.py` scripts run without arguments, third-party packages, network access or file writes. The limits above apply per script. They are supplemental tests of a separate implementation.

| Command with Python 3.12 | Coverage |
| --- | --- |
| `python3.12 -B verify_word_lattice.py` | All six displayed rows, 1,093 words, 6,015 nonempty prefix instances, 21 ordered Grams, 152 named classes, roots, 1,093 fixed-frame checks and 22 capacity checks. |
| `python3.12 -B verify_growth.py` | Dense controls on 21,844 nonempty words over four letters. Another 222 stream prefixes at three capacity requests give 666 checks through rank 33, including every cached interval, heights and padding. |
| `python3.12 -B online_word_lattice.py --verify` | Optional archived self-test, run separately from CI. It checks 669,924 prefixes across 63 ordered Grams. Without the flag the module prints the six example rows. |

## Build the paper

The LaTeX source contains its bibliography. The standalone BibTeX file supplies the same nine keys for reuse. Use pdfLaTeX with Latin Modern, microtype, AMS packages, booktabs, xcolor and hyperref. The recorded PDF used pdfTeX 1.40.26 (TeX Live 2025/dev, Debian). Other font or package versions can change the bytes.

```sh
(
  set -e
  cd paper
  export SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1 TZ=UTC
  pdflatex -interaction=nonstopmode -halt-on-error online-word-lattices.tex
  pdflatex -interaction=nonstopmode -halt-on-error online-word-lattices.tex
)
sha256sum --check paper/SHA256SUMS
```

## History and rights

[certXiv v2](https://certxiv.org/abs/certxiv:2612.00054v2) and [Zenodo preprint v3](https://doi.org/10.5281/zenodo.24988676) share the PDF with SHA-256 `1da2c39e9d00693bdc55b741187373af1258e2dec4d1204cf6703b28696243ce`. The [series DOI](https://doi.org/10.5281/zenodo.24938393) also refers to the historical deposits. No new DOI or publication is claimed.

The manuscript adapts [Pauli Rikula's LaTeX source](https://github.com/kummahiih/python-lattice-filtration-equations/blob/ac72f8572cce6e0aebb985dfd37b4bb2793d5b71/paper/online-word-lattices-v3.tex) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [TCB-2 Python snapshot](https://github.com/kummahiih/online-word-lattice-verification/tree/da1286352aacd66cb896fe2a86dc48ab40957958) supplies the unchanged implementation and original verifier. See [LICENSE.upstream](LICENSE.upstream) for the original MIT notice and [LICENSE](LICENSE) for this project's code. The paper discloses AI assistance. Automated replay does not constitute human peer review.
