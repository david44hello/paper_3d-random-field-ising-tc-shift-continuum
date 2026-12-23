# Any Random Magnetic Field Lowers the 3D Ising Critical Temperature

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/CSBFS.NPPOP  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25550287  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25349126  
**Preprint (Hexagon):** https://hexagonmath.org/2612.03684

This repository contains the manuscript, its LaTeX source, and the Lean 4 formalization (`lean/`, `comparator/`).

## Summary

In three dimensions, a weak random magnetic field does not destroy the low-temperature ordered phase of the Ising ferromagnet, but its effect at and just below the pure critical temperature was open. We prove that independent random fields of any nonzero strength strictly lower the ordering temperature of the nearest-neighbour Ising model on the cubic lattice. For every nonconstant i.i.d. field law, with no symmetry, moment or smallness assumption, the disorder-averaged influence of the boundary decays exponentially, and the Gibbs measure is almost surely unique, throughout an open interval of inverse temperatures containing the pure critical point `β_c`. For symmetric unit-variance fields `h_i = ε g_i` with `ε` small, the same exponential decay holds for `0 ≤ β − β_c ≤ c ε²`. At `β_c` we identify the crossover scale `R(ε) = ε^(−2/(3−2Δ)+o(1))`, where `Δ` is the spin dimension of the critical three-dimensional Ising model: beyond a large multiple of this scale, the disorder-averaged boundary influence and both connected and disconnected correlations decay exponentially, while on a small fixed fraction of it the thermal and the disorder-induced block fluctuations stay of order one. We construct the infinite-volume three-dimensional continuum random-field Ising model as the universal joint scaling limit of the rescaled disorder and the random Gibbs measure. We also prove universal finite positive limits, in crossover units, for the connected and disconnected susceptibilities, both second-moment correlation lengths, the local overlap and the singular part of the quenched pressure; the pressure amplitude equals `(3 − 2Δ)/6` times the overlap amplitude. The proofs use the recent construction of the critical three-dimensional Ising field.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/3d_random_field_ising_tc_shift_continuum_v2.pdf` | Manuscript PDF (`v2`, 25 pages) |
| `paper/3d_random_field_ising_tc_shift_continuum_v2.tex` | LaTeX source (`v2`) |
| `lean/` | Lean 4 formalization, statement by statement in `lean/CLAIM_MAP.tsv` |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 31 of 42 checked statements are proved unconditionally (monotonicity, field-derivative, and pinning facts for finite graphs in Section 2, steps in Section 3, the representation and orthogonality identities in Section 4, Lemma 5.1, and steps toward Lemma 5.3 and Theorems 5.4–5.6), and 11 (Lemma 3.2, Equations 2, 27, 33, 38, and 41, and steps of Section 2, Lemma 5.2, and Theorems 5.4 and 5.5) are proved from estimates for the critical model, cited from Ding, Song, and Sun and from Huang or proved by hand in this paper: scale bounds, regular variation of the normalization, the ghost bound, free-cube comparisons, and infinite-volume estimates in Sections 2–5, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1–1.5 and 5.4–5.6, Propositions 2.1, 3.1, and 4.1, and Lemmas 2.2, 2.3, 4.2, 5.2, and 5.3 are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:10:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
