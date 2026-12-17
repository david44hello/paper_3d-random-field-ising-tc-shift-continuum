# Any Random Magnetic Field Lowers the 3D Ising Critical Temperature

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript ([`paper/3d_random_field_ising_tc_shift_continuum_v1.pdf`](paper/3d_random_field_ising_tc_shift_continuum_v1.pdf), `v1`), public LaTeX source ([`paper/3d_random_field_ising_tc_shift_continuum.tex`](paper/3d_random_field_ising_tc_shift_continuum.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Any Random Magnetic Field Lowers the 3D Ising Critical Temperature*.

## Summary

In three dimensions, a weak random magnetic field does not destroy the low-temperature ordered phase of the Ising ferromagnet, but its effect at and just below the pure critical temperature was open. We prove that independent random fields of any nonzero strength strictly lower the ordering temperature of the nearest-neighbour Ising model on the cubic lattice. For every nonconstant i.i.d. field law, with no symmetry, moment or smallness assumption, the disorder-averaged influence of the boundary decays exponentially, and the Gibbs measure is almost surely unique, throughout an open interval of inverse temperatures containing the pure critical point `β_c`. For symmetric unit-variance fields `h_i = ε g_i` with `ε` small, the same exponential decay holds for `0 ≤ β − β_c ≤ c ε²`. At `β_c` we identify the crossover scale `R(ε) = ε^(−2/(3−2Δ)+o(1))`, where `Δ` is the spin dimension of the critical three-dimensional Ising model: beyond a large multiple of this scale, the disorder-averaged boundary influence and both connected and disconnected correlations decay exponentially, while on a small fixed fraction of it the thermal and the disorder-induced block fluctuations stay of order one. We construct the infinite-volume three-dimensional continuum random-field Ising model as the universal joint scaling limit of the rescaled disorder and the random Gibbs measure. We also prove universal finite positive limits, in crossover units, for the connected and disconnected susceptibilities, both second-moment correlation lengths, the local overlap and the singular part of the quenched pressure; the pressure amplitude equals `(3 − 2Δ)/6` times the overlap amplitude. The proofs use the recent construction of the critical three-dimensional Ising field. Elementary steps of the proofs are verified in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/3d_random_field_ising_tc_shift_continuum_v1.pdf` | Frozen `v1` manuscript PDF (25 pages) |
| `paper/3d_random_field_ising_tc_shift_continuum.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`42` mapped declarations across `23` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`42` distinct mapped declarations across `42` mapped rows of `48` total rows: `31` unconditional + `11` conditional, `0` custom axioms, `0` cited axioms; infinite-volume and continuum results of Theorems `1.1–1.4` remain outside the formalization):** Selected finite-graph calculations and deductions from the estimates of the critical model are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`); the infinite-volume and continuum results of Theorems `1.1–1.4` remain outside the formalization. The proofs were checked with `lake comparator` using `nanoda 0.4.32`. Unconditional (`31` rows, using Lean's three standard axioms with no further hypotheses) formalizations cover the oscillation and monotonicity facts of Section `2.1`, the field-derivative, two-interval, restoration, and endpoint identities of Section `2`, the finite-graph steps of Lemma `3.2` and first-exit identities `(17)–(19)`, the `tanh` representation and orthogonality identities of Section `4`, Lemma `5.1` in full, and the single-site identities and probability/analysis lemmas of Section `5`. Conditional (`11` rows, each taking explicit hypotheses on cited results or critical-model estimates) formalizations cover Lemma `3.2` as printed given the ghost bound `(14.12)` of Huang, the scale choices `(2)`, `(14)`, and `(27)`, Lemma `5.2(2)`, the cutoff-removal deductions of Theorems `5.4–5.5`, and the deductions giving the correlation-length limits `(33)` and the pressure amplitude `(3 − 2Δ)/6 · q_*` of Theorem `1.5`. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
