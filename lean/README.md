<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000018](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000018&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-random-field-ising-tc-shift-continuum/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Any Random Magnetic Field Lowers the 3D Ising Critical Temperature

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-random-field-ising-tc-shift-continuum).

The model is the nearest-neighbour Ising model on $\mathbb{Z}^3$ in a random magnetic field: finite Gibbs weights on spins $\pm1$, and their infinite-volume Gibbs measures. $\beta_c$ is the critical coupling of the model without a field, and $1/2<\Delta<3/4$ is the spin dimension of the critical model. The folder proves the theorems of the introduction of the paper.

- **Theorem 1.1** (`theorem_1_1`, `random_field_lowers_critical_temperature`). Let the fields be independent with a common law that is not a point mass. For all $\beta$ near $\beta_c$ the mean influence of the boundary $\partial Q_r$ on the central spin decays exponentially in $r$, and for almost all fields there is exactly one Gibbs measure. Without a field there are at least two Gibbs measures for every $\beta>\beta_c$. In the random field there is almost surely only one for $\beta_c<\beta<\beta_c+\delta$.
- **Theorem 1.2** (`theorem_1_2`). For fields $\varepsilon g_x$ with a symmetric law of variance one and small $\varepsilon>0$ the same holds for $0\le\beta-\beta_c\le c\,\varepsilon^2$.
- **Theorem 1.3** (`theorem_1_3`, `disconnected_decay`, `crossover_scale_exponent`). At $\beta_c$ and for small $\varepsilon>0$ the field $\varepsilon g$ takes over at the scale $R(\varepsilon)$ with $\varepsilon=b_R/R^{3/2}$. Beyond a multiple of this scale the mean influence, the mean covariance and the mean product of two spin means decay exponentially. On a cube of radius $aR$, with a small fixed $a>0$ and $\varepsilon$ small enough for this $a$, the two variances of the block spin stay above a positive constant. The scale is $R(\varepsilon)=\varepsilon^{-2/(3-2\Delta)+o(1)}$.
- **Theorem 1.4** (`proposition_4_1`, `theorem_1_4`). For $\varepsilon_R R^{3/2}/b_R\to t\ge0$ the rescaled disorder and the random law of the rescaled spin field converge together, in law, in $H^{-2}_{\rm loc}(\mathbb{R}^3)\times\mathcal P(H^{-2}_{\rm loc}(\mathbb{R}^3))$. The limit is white noise $w$ together with $Q_t(w)$, where the measurable map $Q_t$ is the same for all these laws of the fields.
- **Theorem 1.5** (`theorem_1_5`, `correlation_lengths`). For $\varepsilon=b_R/R^{3/2}$ and $R\to\infty$ the two susceptibilities, the two second moments, the two correlation lengths and the overlap have positive limits in the units of the crossover, the same for all these laws. The singular part of the quenched pressure has the limit $\frac{3-2\Delta}{6}$ times the limit of the overlap.

**What is assumed.** Seven printed results of T. C. Huang on the critical model ([Hexagon 2612.02399v1](https://hexagonmath.org/2612.02399v1)) are hypotheses of the theorems that need them. None of them is about random fields. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them with their places and says which theorem uses which. No step of the paper itself is assumed, and no axiom is added.

All proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The one file with open proofs is `RandomFieldIsingChallenge.lean`. It states the ten compared theorems for an independent check with `lake comparator`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `RandomFieldIsingSolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RandomFieldIsingChallenge`. The comparator checks that file separately:

```bash
lake comparator --config=comparator.json
```

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
