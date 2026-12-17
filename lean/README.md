# Lean proofs: finite-graph identities and deductions for the three-dimensional random-field Ising model

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum).

This folder proves in Lean 4, with Lean's mathematical library, selected finite-graph calculations of the paper and its deductions from the estimates of the critical three-dimensional Ising model. Proved outright, for the Ising model on any finite graph with arbitrary fields and pins: the properties of the oscillation `D(F,B)` used in Section 2 (independence of the fields on `B`, monotonicity by Holley's inequality, and equation (3)), the field derivative and the two-interval bound of Section 2.2, the single-site restoration identities, the steps of Lemma 3.2, the tanh representation and orthogonality of Section 4, the single-site identities of Theorems 5.5 and 5.6, Lemma 5.1 in full, and the probability and analysis lemmas of the proofs. Proved given a cited result or an estimate, each an explicit hypothesis: Lemma 3.2 itself (given the bound (14.12) of the critical-model paper), the scale choices (2), (14) and (27), Lemma 5.2(2), the removal of the cutoff in Theorems 5.4 and 5.5, the correlation-length limit (33), and the pressure limit (41) with its amplitude `(3−2Δ)/6 · q`. Every theorem uses only Lean's three standard axioms. Theorems 1.1–1.4 themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 42 distinct declarations across 42 mapped rows (6 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
