# Response to the public review of certXiv v2

The [public review rev-e7aea929d0f0](https://certxiv.org/api/v1/papers/certxiv:2612.00054v2) raised four issues. Section numbers below refer to the [revised paper](paper/online-word-lattices.pdf).

## 1. Does the minimum need a tree?

No. Before formalizing the proposed rule, we tested it against independently computed dense minima for every nonempty word of length at most seven over four letters. Section 4 now proves the rule. A new letter leaves the final row with degree zero. On a repeat the final degree is positive. If it is one, the final unit vector has squared norm two. If it is at least two, at most m columns have positive height, so some smaller positive height is missing. The associated adjacent difference has squared norm two. The lower bound comes from Theorem 1.

[The Lean proof](WordLattice/Review.lean) connects a single membership lookup and the stored tree minimum to the same attained bound. Only the determinant needs the product tree in the combined implementation. The empty prefix has no first minimum.

## 2. What accounts for the improvement in determinant maintenance?

Section 5 compares the linear continuant scan with a balanced tree of ordered products. A change to the first diagonal entry can invalidate the scan from its first step. Associativity and the use of a tree for point updates are standard. The word-specific step is Theorem 4, which reduces one append to at most two diagonal edits. The paper compares the setting with [Frandsen, Miltersen and Skyum](https://doi.org/10.1145/256303.256309) and distinguishes their finite monoids from unbounded integer matrices. We make no priority claim. Lean bounds tree node constructions, including rebuilding. The paper explains the additional arithmetic and dictionary assumptions.

## 3. Where are the chapter and implementation references?

The following links point to the inspected revision. Section 8 records it explicitly.

| Source | Checked scope |
| --- | --- |
| [Chapter XXII, §2](https://github.com/kummahiih/python-lattice-filtration-equations/blob/18c7b6448d0f23710b1cfba343fd1c55dce3b1e6/doc/categorical-foundations.md#L42-L71) | Balanced composition and the role of the identity token. The broader interpretation is background. |
| [Chapter CXL, §§1, 5, 7–9](https://github.com/kummahiih/python-lattice-filtration-equations/blob/18c7b6448d0f23710b1cfba343fd1c55dce3b1e6/doc/optional-factor-lattices.md) | Optional products and their static lattice invariants. Section 7 proves the restricted product directly. |
| [Chapter CXLI, §§2–4](https://github.com/kummahiih/python-lattice-filtration-equations/blob/18c7b6448d0f23710b1cfba343fd1c55dce3b1e6/doc/simon-congruence.md#L40-L199) | Scattered pairs, degree signatures and the paired-Gram criterion. |
| [degree_signature, lines 116–133](https://github.com/kummahiih/python-lattice-filtration-equations/blob/18c7b6448d0f23710b1cfba343fd1c55dce3b1e6/src/lattice_filtration_equations/optional_factor_examples.py#L116-L133) | Two scans. The Python routine materializes a tuple, which can add linear input storage. Lean's reversal can also require linear storage. |

## 4. How do higher ranks behave?

Section 6 retains the original capacity checks and adds three deterministic streams with immediate and delayed repeats, descending returns, interleaved discoveries and mixed histories. [The additional verifier](verify_growth.py) checks 666 prefix/capacity combinations through rank 33, including six growth boundaries. Its controls derive the dense Gram from positions, use exact fraction-free elimination and recompute each interval independently. [The all-prefix theorem](WordLattice/Correctness.lean) has no rank or length limit. A proof relating the mutable Python arrays to the Lean state remains open.
