# Any Random Magnetic Field Lowers the 3D Ising Critical Temperature

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/CSBFS.NPPOP  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25701083  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25349126  
**Hexagon Math:** https://hexagonmath.org/2612.03684

## Abstract

In three dimensions, a weak symmetric Gaussian random magnetic field preserves the low-temperature ordered phase of the Ising ferromagnet, while exponential decay at the pure critical temperature and a strict downward shift of the ordering threshold for fixed weak disorder remained open. We prove that any nonconstant i.i.d. real random field strictly lowers the ordering threshold of the nearest-neighbour Ising ferromagnet on Z^3. Without symmetry, moment, or smallness assumptions, for each beta in an open interval containing the pure critical point beta_c, the disorder-averaged boundary influence decays exponentially and the infinite-volume Gibbs measure is almost surely unique. For h_i = eps*g_i with g_i i.i.d., symmetric, and of unit variance, exponential decay holds (with decay constants that may depend on eps) for 0 < eps < eps_0 and 0 <= beta - beta_c <= c*eps^2 (c, eps_0 > 0 depending on the law of g_1). At beta_c, for these laws, we identify the crossover scale R(eps) = eps^(-2/(3-2*Delta)+o(1)) as eps -> 0 (Delta in (1/2, 3/4) the critical 3D Ising spin dimension), separating exponential screening above C*R(eps) from nonvanishing thermal and disorder-induced variances of normalized block spins at a small fixed fraction a*R(eps). On this scale we construct the universal infinite-volume 3D continuum random-field Ising model and prove universal finite positive limits, in crossover units, for the rescaled connected and disconnected susceptibilities, second-moment correlation lengths, local overlap, and singular quenched pressure deficit relative to the independent-spin pressure, whose amplitude equals (3 - 2*Delta)/6 times the overlap amplitude. The proofs use the recent construction of the critical three-dimensional Ising field.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/tree/main/lean — checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000018&version=1

Theorem, lemma, and equation numbers in the Lean summary below refer to version 3 of the paper (in version 4, Theorems 1.1–1.5, Proposition 4.1, Lemma 3.2, and Lemma 5.2 retain the same numbers; equation (33) of version 3 is equation (32) in version 4; Theorem 1.3 in version 4 also states the exponential decay bound of Lemma 5.2(2) and Theorem 1.5 includes the correlation-length limits; see Appendix A and `lean/WHAT_TO_READ.md` for the Huang version 1 / version 2 numbering concordance).

- **What is proved in Lean:** Theorems 1.1 to 1.5, Proposition 4.1, the exponential decay in Lemma 5.2(2), the crossover scale exponent of R(eps), and the correlation-length limits in equation (33) of version 3 are proved in Lean, with no step of this paper assumed and no custom Lean axioms. For equation (33), the compared Lean statement (`correlation_lengths`) says that the two positive limits exist and are the same for all symmetric unit-variance field laws, while the explicit values (A_M / (6 A_chi))^(1/2) stand in its proof. Theorem 1.1 of Ding, Song, and Sun is proved in Lean for finite graphs and finite fields.
- **Cited critical-Ising inputs (passed as theorem inputs, not formalized in Lean and not custom axioms):** Seven printed results of T. C. Huang on the critical 3D Ising model (`2612.02399v1` numbering; see Appendix A and `lean/WHAT_TO_READ.md` for `v2` equivalents): the convergence of the moments and the two-point function in Theorem 1.1, (4.20), (7.12), the upper bound in Theorem 14.4, Corollary 14.7, Theorem 15.2, and (15.9). Theorem 1.1 needs only (7.12) and Corollary 14.7.
- **Proof routes and what is not formalized:** The Lean proofs of Theorems 1.2, 1.4, and 1.5 follow another route than Sections 3 to 5 of the paper. Not formalized in Lean: the description of Q_t as a posterior law in Section 4 (Lean proves that the measurable map Q_t exists and is the same for all these laws of the fields), Lemma 3.2 for general finite graphs (Lean has it for sets of lattice sites separated by a layer), Lemmas 4.2 and 5.3, and both the inequality K_R^disc(x) <= q_R and the uniform integrability for test functions in Lemma 5.2(1). Section 6 (Discussion) in version 4 contains conjectures and open questions, not theorems.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000018&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-random-field-ising-tc-shift-continuum/

## Contents

- `paper/3d_random_field_ising_tc_shift_continuum_v4.pdf`: the paper (v4, 30 pages).
- `paper/3d_random_field_ising_tc_shift_continuum_v4.tex`: its LaTeX source.
- `paper/fig1_phase_diagram.pdf, paper/fig2_critical_crossover.pdf, paper/fig3_shell_geometry.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:10:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 02:04:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981385** (`2026-12-24 03:40:08 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 00:40:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981913** (`2026-12-28 01:01:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
