# What to read

This folder formalizes in Lean 4, with Lean's mathematical library Mathlib, selected finite-graph calculations of the paper and its deductions from the estimates of the critical three-dimensional Ising model. The model is the Ising model on a finite set of sites with couplings `J` and site fields `h`, weight `exp(½ ∑_{u,v} J_uv σ_u σ_v + ∑_v h_v σ_v)`, and pins given by a set of allowed configurations (`Defs/Ising.lean`); the nearest-neighbour model on a box of `ℤ³` at inverse temperature `β` is the case `J_uv = β` for neighbours. Every theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The results and estimates taken as given enter as explicit hypotheses of the theorems that use them, listed below; no result is assumed as an axiom. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every claim of the paper to its theorem, or says why it is not formalized.

## What is proved

With no hypothesis beyond the statement (ferromagnetic couplings and compatible pins where the statement requires them), on finite graphs with arbitrary fields:

- Section 2.1: the oscillation `D(F,B)` does not depend on the fields on `B`; for ferromagnetic couplings and increasing `F`, every assignment of `B` gives a mean between the all-minus and all-plus pinned means, `D(F,B)` increases with `B`, and additional pins averaged over the spin law do not increase it (equation (3)). The monotonicity proofs use Holley's inequality from Mathlib.
- Section 2.2: with every field frozen except `h_i = t` at an unpinned site, the mean of `F` equals `A + ½ D(F,{i}) tanh(u + t)` with `|u| ≤ ∑_j J_ij`, so its derivative is `C(F, σ_i) = ½ D(F,{i}) sech²(u + t)`; for any law with two bounded intervals of positive mass separated by a gap, `𝔼[ψ(X) f(ρX)] ≥ c ρ D` uniformly; and every nonconstant law on `ℝ` has two such intervals.
- Section 2.5: a field change `u` at one site moves the mean by `tanh u · C(F, σ_i) / (1 + m_i tanh u)`, the symmetric average is `−m_i tanh² u / (1 − m_i² tanh² u) · C(F, σ_i)`, and `|m_i| ≤ tanh(∑_j J_ij + |h_i|)` at an unpinned site.
- Section 2.7: pinning `U` moves the mean of `G` by exactly `C(G, 1_U) / μ(U)`.
- Lemma 3.2, steps of the proof: the log cross ratio `4J` and the correlation `tanh J` of the two-ghost table, with `4J ≤ 2 log((1+ρ)/(1−ρ))`; the product inequality `p(a,b′) p(a′,b) ≤ p(a,b) p(a′,b′)` for the joint weights of two sets on a ferromagnetic graph (`a ≥ a′`, `b ≥ b′`), which for disjoint sets is the monotonicity of the likelihood ratio; and the bound by twice the corner contrast for every positive table with monotone likelihood ratios, also for the conditional probabilities.
- Section 4: the quenched mean as a ratio of `μ₀`-means of `∏(1 + σ_i tanh h_i)` (the `cosh` factors cancel); the disorder mean one of `∏(1 + s_i tanh(ε g_i))` for symmetric laws and any real `s_i`; the orthogonality of the products of `tanh(ε g_i)` behind (21) and (39); and the Cauchy–Schwarz step `D(w+u)² ≤ D(w) D(w+2u)` of (22).
- Theorem 5.6, steps of the proof: `Z_V(h_i = x) / Z_V(h_i = 0) = cosh x (1 + m tanh x)`; the symmetrization `𝔼 log(1 + m tanh(εg)) = ½ 𝔼 log(1 − m² tanh²(εg))`; the bound (44); and `(q/2) ∫₀¹ s^{2Δ/(3−2Δ)} ds = (3−2Δ)/6 · q`. Theorem 5.5, step 1: `μ(σ_i) − m = (1 − m²) t / (1 + m t)`, so `|μ(σ_i) − m| ≤ 2|t|`.
- Lemma 5.1 in full: `Y²` is integrable and `𝔼 Y² ≤ S² = ∑ c_i²` (sharper than the printed `4 S²`); the tail bound (28) with the absolute constant `C = 16`; and uniform integrability of the squares for a common law and bounded `S`.
- Probability and analysis lemmas of the proofs: the moments of `tanh(εg)` for a law of unit second moment; the scalar first-exit step used for (17)–(18); the Lipschitz step after (19), `|log((1+ρ_s)/(1−ρ_s)) − log((1+ρ₀)/(1−ρ₀))| ≤ C (ρ_s − ρ₀)`; the sub-Gaussian bound of Lemma 5.3 from `ψ'' ≤ C`; the second moment `∫ η(y) |y + z|² dy = |z|² + σ_η²` of Theorem 5.4 for every even integrable `η` of mass one with integrable second moment; and the choice of `γ` and `J` in (14).

Given a cited result or an estimate (each listed in the next section):

- Lemma 3.2 as printed, `|log(p(a,b) p(a′,b′) / (p(a,b′) p(a′,b)))| ≤ 4 log((1+ρ)/(1−ρ))` and the same bound for the conditional probabilities — given the upper half of Huang's (14.12) in the form `tanh(K/4) ≤ ρ` (item 3), with `K` the log cross ratio of the constant assignments and `ρ` the zero-field correlation of the constant-assignment ghosts (`Defs/Ghost.lean`).
- (2): `∑_{x∈Q_d} G(x)² ≤ C d³ A_d²`; Section 2.4: the coefficient `O(√(L A_L))` tends to zero; (14): the first term is at most `C K^{−(p−1)/2 + γ(2−p)}`; (38), (42): `R³ ε⁴ → 0` — given the scale bounds (1).
- (27): `R(λε)/R(ε) → λ^{−2/(3−2Δ)}` and `b_{R(λε)}/b_{R(ε)} → λ^{−2Δ/(3−2Δ)}` — given the regular variation (25). The bounds on the ratio are proved, not assumed.
- Lemma 2.3, last step: the disorder variance of the block magnetization is bounded below — given the displayed inequality chain of its proof.
- Lemma 5.2(2), as an abstract step: `𝔼[μ_h(σ_0) μ_h(σ_x)] ≤ 3 C² A √β` — given a zero mixed moment of the free-cube means and the free-cube comparisons.
- Theorems 5.4 and 5.5: the interchange of the limits in the removal of the cutoff, with both limits equal and positive — given the fixed-cutoff convergence, the tail bounds and the lower bounds.
- (33): `ξ_{2,R}/R → (A_M / (6 A_χ))^{1/2} ∈ (0, ∞)` — given (31) and (32).
- Theorem 5.6, (41): `R³ Δp(ε) → (3−2Δ)/6 · q` — given the bounds from (45), Theorem 5.5 for the thinned laws, (27) and (38).

## What is taken as given

1. The scale bounds (1) of the critical three-dimensional Ising model (T. C. Huang, *Construction of the three-dimensional Ising conformal field theory*, Hexagon preprint 2612.02399v1, (4.20), (7.12)–(7.13)): `G(x) ≍ A_{1∨|x|_∞}`, `χ_d ≍ d³ A_d`, `c (L/d)^{p₋} ≤ A_d / A_L ≤ C (L/d)^{p₊}` for `1 ≤ d ≤ L`, with `1 < p₋ < p₊ < 3/2`, and `b_R^{−2} ≍ A_R`. Each theorem takes only the parts it uses, as hypotheses on abstract sequences.
2. The regular variation (25), `s_{aR}/s_R → a^{3−Δ}` with `s_R` positive and nondecreasing (Huang, Theorem 1.1; D. Goel, *Any magnetic field opens a 3D Ising mass gap and pins down critical exponents*, Hexagon preprint 2612.03270v1, Section 2), and the calibration (26).
3. For Lemma 3.2: the upper half of Huang's (14.12) (Section 14.4.1), `tanh(K/4) ≤ ρ`, which Huang proves from Corollary 1.3 of J. Ding, J. Song and R. Sun (*A new correlation inequality for Ising models with external fields*, Probab. Theory Related Fields 186 (2023)), ghost balancing and the infinite-strength limit. For the free-cube comparisons of Lemma 5.2: Theorem 1.1 of Ding, Song and Sun, Huang's Theorem 14.4 and (4) of the paper.
4. Estimates of the paper that are not formalized: the inequality chain of Lemma 2.3, (31)–(32), Lemma 5.3 and the fixed-cutoff moments, the tail bounds (35), (37), the representation (45) and Theorem 5.5. The theorems that use them are deductions.

## Where the Lean proofs differ from the printed ones

- The finite-graph statements hold on any finite graph, with the couplings `J` ferromagnetic where the statement requires it, arbitrary real fields and the pins the statement allows, not only for the nearest-neighbour model on `ℤ³`.
- The two-interval bound centres the step function at a threshold between the intervals instead of using an independent copy.
- Lemma 5.1: an induction that conditions on one coordinate at a time gives `𝔼 Y² ≤ ∑ c_i²`; for (28) the change of `Y` from setting one field to zero is split into a bounded and a discarded part, centred separately, and expanding the fourth power of the bounded part replaces the Azuma–Hoeffding inequality.
- (27): the bounds on the ratio of scales come from the regular variation at a geometric mesh and the monotonicity of `s_R`, without the compactness argument from (1).
- (2): the cube sum is bounded by the cube of a one-dimensional sum instead of a dyadic summation.
- The second moment of Theorem 5.4 needs only that `η` is even, not radial.

## Not formalized

Theorems 1.1–1.4 themselves: Propositions 2.1, 3.1 and 4.1, Lemmas 2.2 and 4.2, the shell argument (8)–(13), the random-current response inequality (16) and the perturbation bounds (17)–(19) for the critical model, the bound (14.12) used in Lemma 3.2 (taken as given), the continuum construction of Section 4 (white noise, multiple Wiener integrals and convergence in `H^{−2}_loc` are not in Lean's library), the infinite-volume amplitudes of Theorems 5.4–5.6, and the annealed form (42) beyond `R³ ε⁴ → 0`.

## How the release was checked

`scripts/check.sh` (see [README.md](README.md)) builds every proof, checks the hashes of the frozen statement files, scans the sources and compares the axioms Lean reports for every theorem in `CLAIM_MAP.tsv` with [AUDIT.md](AUDIT.md). The folder [../comparator](../comparator) runs `lake comparator`, which checks in a sandbox that the library proves exactly the statements of `Challenge.lean` using only the standard axioms, in standard mode and in `--paranoid` mode (which also checks the export with further kernels).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
