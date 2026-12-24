# What to read

This guide explains what the Lean files prove about *Any Random Magnetic Field Lowers the 3D Ising Critical Temperature* and where to look.

## The short version

1. All definitions that the compared theorems use are in one file, `RandomFieldIsing/Definitions.lean`. Its only import is Mathlib. The theorems are in the folder `RandomFieldIsing/Paper`.
2. `RandomFieldIsingChallenge.lean` repeats the definitions and states the ten compared theorems with open proofs. To know what is claimed, read this one file. Lean checks the rest.
3. Theorems 1.1 to 1.5 and Proposition 4.1 are proved for the Ising model on $\mathbb{Z}^3$ itself, from seven printed results of T. C. Huang on the critical model. The next section lists them.
4. No step of the paper is a hypothesis, and there is no custom axiom.

## The seven inputs

All of them are printed in T. C. Huang, *Construction of the three-dimensional Ising conformal field theory*, [Hexagon 2612.02399v1](https://hexagonmath.org/2612.02399v1). The numbers in Lean are those of version 1. Version 2 of that preprint has other numbers, and they stand in the third column.

| Lean | Version 1 | Version 2 | Content |
| --- | --- | --- | --- |
| `ZeroFieldMoments` | Theorem 1.1, a part | Theorem 1.1 | All joint moments of the rescaled spin field on Schwartz functions converge, $1/2<\Delta<3/4$, and the two-point function of the limit is a positive constant times abs(x − y)^(−2Δ) |
| `PairAverageBound` | (4.20) | (3.9) | The pair function at maximum distance $r\ge1$ is comparable to the average $A_r$ |
| `AverageRatioBound` | (7.12) | (7.1) | Power bounds for the ratios $A_r/A_L$ with exponents between 1 and 3/2 |
| `PlusBoundaryBound` | Theorem 14.4, upper bound | Theorem 14.8, (14.18) | The mean of a central spin with plus boundary at distance $r\ge1$ is at most a constant times the square root of $A_r$ |
| `ConditionalOdds` | Corollary 14.7 with (14.19) | Corollary 14.10 with (14.21) | Bounds for the joint law of two separated sets of spins in finite free subgraphs with arbitrary given fields |
| `UniformSaturation` | Theorem 15.2, (15.4) | Theorem 14.9, (14.20), a stronger statement | A block with all spins plus and a block under a strong tilt look alike from the other side of a gap |
| `OscillationBound` | (15.9) | (15.3) | The effect of pinning a block, against pinning a larger one and against the covariance with its block spin, for given fields of finite support that vanish near the block |

| Theorem | Inputs |
| --- | --- |
| `theorem_1_1`, `random_field_lowers_critical_temperature` | `AverageRatioBound`, `ConditionalOdds` |
| `theorem_1_2` | `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`, `ConditionalOdds`, `UniformSaturation` |
| `theorem_1_3`, `disconnected_decay` | `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`, `ConditionalOdds`, `OscillationBound` |
| `crossover_scale_exponent` | `ZeroFieldMoments`, `PairAverageBound`, `AverageRatioBound` |
| `proposition_4_1`, `theorem_1_4` | `ZeroFieldMoments`, `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound` |
| `theorem_1_5`, `correlation_lengths` | `ZeroFieldMoments`, `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`, `ConditionalOdds`, `OscillationBound` |

None of the inputs is about random fields. The correlation inequalities that the paper cites are not hypotheses: the library proves the inequalities of Griffiths, of Griffiths, Hurst and Sherman (`Lattice/GHS`), and Theorem 1.1 of Ding, Song and Sun for finite graphs and finite fields (`Lattice/DingSongSun`). The inequality of Fortuin, Kasteleyn and Ginibre comes from Mathlib.

## The main theorems

| Paper | Lean | File in `RandomFieldIsing/Paper` |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | `Theorem11` |
| Section 1, first contribution: no coexistence for $\beta<\beta_c+\delta$ | `random_field_lowers_critical_temperature` | `Theorem11` |
| Theorem 1.2 | `theorem_1_2` | `Theorem12` |
| Theorem 1.3 | `theorem_1_3` | `Theorem13` |
| Abstract and Lemma 5.2 (2): the disconnected correlations | `disconnected_decay` | `DisconnectedDecay` |
| Section 1.1 and equation (27): the scale $R(\varepsilon)$ | `crossover_scale_exponent` | `CrossoverScale` |
| Proposition 4.1 | `proposition_4_1` | `Theorem14` |
| Theorem 1.4 | `theorem_1_4` | `Theorem14` |
| Theorem 1.5, that is Theorems 5.4 to 5.6 | `theorem_1_5` | `Theorem15` |
| Theorem 5.4, equation (33): the correlation lengths | `correlation_lengths` | `CorrelationLengths` |

`CLAIM_MAP.tsv` lists the numbered results of the paper with their Lean names, their inputs and their conditions.

## How the objects are defined

- **Critical coupling.** `criticalCoupling` is the infimum of the couplings $\beta\ge0$ at which the mean of the central spin with plus boundary stays away from zero as the box grows. If there were no such coupling, Lean would give 0. `AverageRatioBound` excludes this.
- **Gibbs measures.** `IsGibbsMeasure β g μ` is the equation of Dobrushin, Lanford and Ruelle in the fixed field $g$, for every finite box. `fieldLaw ν` is the law of independent fields with the law $\nu$, for a probability measure $\nu$.
- **Influence.** For $r\ge1$, `influence β g r` is the mean of the central spin when all spins of $\partial Q_r$ are plus, minus its mean when all of them are minus.
- **Scale.** For $R\ge1$, `criticalScale R` is $s_R$, the square root of the variance of the block spin with the profile $\exp(-|x|^2)$, `bScale` is $b_R=R^3/s_R$, and `crossoverStrength R` is $b_R/R^{3/2}$. A crossover scale of $\varepsilon$ is a solution $R\ge1$ of $\varepsilon=b_R/R^{3/2}$.
- **State.** `disorderedState ε g` is the limit of the Gibbs laws of free cubes in the field $\varepsilon g$ at $\beta_c$. By the first part of Theorem 1.3 it is the only Gibbs measure, for all fields.
- **Kernels.** `connectedKernel` and `disconnectedKernel` are the means over the fields of the covariance of two spins and of the product of their means. `correlationLength` is the second-moment length with the factor 6 of the paper.
- **Distributions.** `TestFn n` is the space of the smooth functions on $\mathbb{R}^3$ with support in the ball of radius $n$, with the norm $(\|\varphi\|^2+\|\Delta\varphi\|^2)^{1/2}$ of $L^2$ (`TestFn.norm_sq`). This norm is equivalent to the norm of $H^2$. `LocalDual` is the space of the linear functionals that are bounded for this norm on each ball, that is $H^{-2}_{\rm loc}(\mathbb{R}^3)$. `disorderField R g` and `spinField R σ` are the fields $W_R$ and $X_R$ for $R>0$, constant on the cells of mesh $1/R$, and `spinFieldLaw R ε g` is the random law of $X_R$.
- **White noise.** The law $W$ in Theorem 1.4 is given by its characteristic function $\exp(-\frac12\int\varphi^2)$.

## Where the Lean proof differs from the paper

1. **Theorem 1.1** follows Sections 2.2 to 2.4: a step function of the field as a test, a random shell, and an iteration on cubes of one fixed size.
2. **Theorem 1.2.** The paper differentiates in the coupling and uses the two-source inequality (16). In Lean four independent copies of the model give inequalities for pairs of spins (`Near/PairInequalities`), Lemma 3.2 is proved for sets of lattice sites (`Near/ShellRatio`), and a first exit argument compares the model at $\beta$ with the critical one in one finite box. All averages stay those of the critical model.
3. **Theorem 1.3** follows Sections 2.5 to 2.8. All bounds are first proved in finite boxes, with constants that do not depend on the box.
4. **Theorem 1.4.** The proof does not follow Section 4. No Wiener chaos, no Cameron–Martin argument and no posterior law occurs in it. The mean of $\exp(iX_R(\varphi))$ is a quotient of two multilinear polynomials in the disorder. Step functions turn it into a continuous function of $W_R(\chi_1),W_R(\chi_2),\dots$ for finitely many test functions, the same function for all laws. Tightness in $H^{-2}_{\rm loc}$ and Prokhorov's theorem for the pairs of a point and a law do the rest. The graph of $Q_t$ is contained in a countable union of compact sets up to a set of measure zero, and so $Q_t$ is measurable.
5. **Theorem 1.5.** The kernels converge at separated points, again through step functions and the central limit theorem for sums over boxes, and the bounds for their decay give the limits of the sums. The pressure follows from the overlap by thinning the fields, as in the paper.

## What is not here

- The description of $Q_t$ as a posterior law, built from the noise and the critical continuum field (Section 4). Lean proves that the map $Q_t$ exists, that it is measurable and that it is the same for all these laws of the fields. For $t=0$ it is the constant limit law of the model without a field.
- Lemma 4.2, Lemma 5.3 and, in Lemma 5.2 (1), the uniform integrability for test functions $f$ and the inequality $K_R^{\rm disc}(x)\le q_R$. The proofs here do not need them. Two other statements of the paper are here in another form: Lemma 3.2 for sets of lattice sites (`oddsBound_of_shellLog`, used for Theorem 1.2), and the uniform integrability of $(b_R\mu_h(\sigma_0))^2$ in Lemma 5.2 (1) (`exists_siteMean_tail`, used for Theorem 1.5).
- The results of others in Sections 1 and 1.2, except the inequality of Ding, Song and Sun. Among them is the theorem that order survives at every fixed $\beta>\beta_c$ for weak Gaussian disorder. No theorem here uses them.

## Where the steps of the proof are

| Paper | Folder or file in `RandomFieldIsing` | What stands there |
| --- | --- | --- |
| Section 2.1 | `Lattice` | finite Ising models, the infinite-volume state, correlation inequalities, the averages $A_r$, the scale $s_R$ |
| Sections 2.2 to 2.4 | `Field` | the averaged field derivative, the shell, the iteration near $\beta_c$, uniqueness |
| Sections 2.5 to 2.8 | `Weak` | Lemma 2.2 (`Oscillation`), the contraction at the crossover scale, both decay estimates (`Endpoints`), Lemma 2.3 (`BlockVariance`) |
| Section 3 | `Near` | the model slightly above $\beta_c$ in a finite box |
| Section 4 | `Kernel`, `Multilinear`, `Continuum` | the zero-field kernels, multilinear polynomials of independent variables, the space $H^{-2}_{\rm loc}$, tightness and the joint limit (`JointLimit`) |
| Sections 5.1 to 5.3 | `Amplitude`, `Proofs/Tail` | uniform integrability (Lemma 5.1), the limits of the kernels and of the overlap |
| Section 5.4 | `Pressure`, `Proofs` | the quenched pressure and its singular part |

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
