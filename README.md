# Any Random Magnetic Field Lowers the 3D Ising Critical Temperature

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/CSBFS.NPPOP  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25565878  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25349126  
**Hexagon Math:** https://hexagonmath.org/2612.03684

## Abstract

In three dimensions, a weak random magnetic field does not destroy the low-temperature ordered phase of the Ising ferromagnet, but its effect at and just below the pure critical temperature was open. We prove that independent random fields of any nonzero strength strictly lower the ordering temperature of the nearest-neighbour Ising model on the cubic lattice. For every nonconstant i.i.d. field law, with no symmetry, moment or smallness assumption, the disorder-averaged influence of the boundary decays exponentially, and the Gibbs measure is almost surely unique, throughout an open interval of inverse temperatures containing the pure critical point β_c. For symmetric unit-variance fields h_i = εg_i with ε small, the same exponential decay holds for 0 ≤ β − β_c ≤ cε². At β_c we identify the crossover scale R(ε) = ε^(−2/(3−2Δ)+o(1)), where Δ is the spin dimension of the critical three-dimensional Ising model: beyond a large multiple of this scale, the disorder-averaged boundary influence and both connected and disconnected correlations decay exponentially, while on a small fixed fraction of it the thermal and the disorder-induced block fluctuations stay of order one. We construct the infinite-volume three-dimensional continuum random-field Ising model as the universal joint scaling limit of the rescaled disorder and the random Gibbs measure. We also prove universal finite positive limits, in crossover units, for the connected and disconnected susceptibilities, both second-moment correlation lengths, the local overlap and the singular part of the quenched pressure; the pressure amplitude equals (3 − 2Δ)/6 times the overlap amplitude. The proofs use the recent construction of the critical three-dimensional Ising field.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/tree/v3/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000018&version=1). Theorems 1.1 to 1.5, Proposition 4.1, the decay in Lemma 5.2(2), the exponent of R(ε) and (33) are proved in Lean, with no step of this paper assumed. They are proved from seven results of [9] on the critical model, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): the convergence of the moments and the two-point function in Theorem 1.1, (4.20), (7.12), the upper bound in Theorem 14.4, Corollary 14.7, Theorem 15.2 and (15.9). Theorem 1.1 needs only (7.12) and Corollary 14.7. Theorem 1.1 of [7] is proved in Lean for finite graphs and finite fields. The Lean proofs of Theorems 1.2, 1.4 and 1.5 take another route than Sections 3 to 5. Not formalized: the description of Q_t as a posterior law in Section 4 (Lean proves that the measurable map Q_t exists and is the same for all these laws of the fields), Lemma 3.2 for general finite graphs (Lean has it for sets of lattice sites), Lemmas 4.2 and 5.3, and the uniform integrability for test functions in Lemma 5.2(1).

## Contents

- `paper/3d_random_field_ising_tc_shift_continuum_v3.pdf`: the paper (v3, 25 pages).
- `paper/3d_random_field_ising_tc_shift_continuum_v3.tex`: its LaTeX source.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
