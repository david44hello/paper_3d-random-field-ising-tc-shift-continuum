# Notes on scope

## Results of others

- Seven printed results of T. C. Huang, *Construction of the three-dimensional Ising conformal field theory* (Hexagon 2612.02399v1), are hypotheses: `ZeroFieldMoments`, `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`, `ConditionalOdds`, `UniformSaturation` and `OscillationBound`. They are ordinary hypotheses of the theorems, so the axiom report does not show them. [WHAT_TO_READ.md](WHAT_TO_READ.md) gives the place of each one and says which theorem uses which.
- They are stated for the objects of this library: the pair function of the critical model as a limit over free cubes, the Gibbs laws of finite free subgraphs, and the infinite-volume state in a given field.
- `ConditionalOdds` is stated for all finite free subgraphs and all given real fields on them, as in the source. A pinned site is a site outside the subgraph whose spin acts through the field.
- The library declares no axiom. No step of the paper is a hypothesis.

## Conditions and conventions

- **Fields.** In Theorem 1.1 the common law $\nu$ is any probability measure on $\mathbb{R}$ that is not a point mass. The fields may be multiplied by a function of $\beta$ that is continuous and positive at $\beta_c$. In all other theorems the fields are $\varepsilon g_x$ with a symmetric law of variance one.
- **Distances** between sites are maximum distances. The second moments in Theorem 1.5 use the Euclidean norm (`euclidSq`), as in the paper. $Q_r$ for real $r$ is $Q_{\lfloor r\rfloor}$, and $A_R$ is $A_{\lfloor R\rfloor}$.
- **The scale.** The paper calls $R(\varepsilon)$ a solution of $\varepsilon=b_R/R^{3/2}$. Lean proves that a solution $R\ge1$ exists for every small $\varepsilon>0$, and the theorems hold for every solution.
- **Theorem 1.2.** The constants in the exponential bound may depend on $\varepsilon$, as in the paper. They do not depend on $\beta$ in the interval.
- **Theorem 1.3.** The lower bounds for the two variances hold for every $a$ up to some $a_0>0$, with constants that depend on $a$.
- **Theorem 1.4.** Convergence in law of the pair is stated by means of bounded continuous functions on the product space. The random law of $X_R$ is a function of the fields with values in the space of probability measures, with the topology of weak convergence. White noise is given by its characteristic function.
- **Theorem 1.5.** The constants are chosen before the law of the fields. So they are the same for all symmetric laws of variance one.

## Lean's default values

- `limUnder` has an arbitrary value if there is no limit. It occurs in `stateCorr`, where the limit exists for $\beta\ge0$ by Griffiths' inequality, and in `fieldState`. At the critical coupling `fieldState` is the only Gibbs measure in the given field, by the first part of `theorem_1_3` and the first clause of `theorem_1_4`.
- A sum or an integral that does not converge is 0. `theorem_1_3`, `disconnected_decay` and `theorem_1_5` say that their integrands are integrable over the fields, and `theorem_1_5` that the sums over the sites converge absolutely for large $R$. The influence is a bounded continuous function of the fields. In `IsGibbsMeasure` both integrands are bounded and measurable. In Theorem 1.4 the functions under the integrals are bounded and, for $R\ge1$, measurable.
- `criticalScale R` is the square root of a sum over all pairs of sites. The theorems use it for $R\ge1$, where the Gaussian factors make the sum finite and it is positive.
- `pinnedRange` and `meanGiven` divide by the probability that finitely many spins have given values. It is positive for a Gibbs measure in finite fields.
- `criticalCoupling` is an infimum. `AverageRatioBound` implies that it is positive, and so the set in its definition is not empty.
- `cubeAverage` divides by $r^3$ and is used for $r\ge1$. In `blockSpin` the denominator is positive for a nonempty set and a positive average. In the last part of `theorem_1_3` this holds for all small $\varepsilon$.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
