-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import RandomFieldIsing.Defs.Lattice
public import RandomFieldIsing.Defs.Ghost
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import RandomFieldIsing.Proofs.FieldLaw
public import RandomFieldIsing.Proofs.Intervals
public import RandomFieldIsing.Proofs.ScaleRatio
public import RandomFieldIsing.Proofs.Thinning
public import RandomFieldIsing.Proofs.FieldIdentities
public import RandomFieldIsing.Proofs.RealAnalysis
public import RandomFieldIsing.Proofs.Scales
public import RandomFieldIsing.Proofs.Monotonicity
public import RandomFieldIsing.Proofs.Probability
public import RandomFieldIsing.Proofs.Cutoff
public import RandomFieldIsing.Proofs.Orthogonality
public import RandomFieldIsing.Proofs.Variance
public import RandomFieldIsing.Proofs.CrossRatios
public import RandomFieldIsing.Proofs.Tail
public import RandomFieldIsing.Proofs.SingleSite
public import RandomFieldIsing.Proofs.FiniteGraphOdds

/-!
# Statements: the finite-graph identities and the deductions of the paper

One theorem per formalized claim, named by the paper's numbering. Inputs that the paper takes
from the critical three-dimensional Ising model or from cited work, and the paper's own
infinite-volume estimates, enter as explicit hypotheses of the deduction that uses them.
-/

@[expose] public section

namespace RandomFieldIsing

open Finset MeasureTheory Filter Topology Real

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 2.1: the oscillation `D(F,B)` -/

/-- Section 2.1: `D(F,B)` is independent of the fields on `B`. -/
theorem osc_indep_fields_on_B (J : V → V → ℝ) (h h' : V → ℝ) (S : Finset (V → Bool))
    (F : (V → Bool) → ℝ) (B : Finset V) (hh : ∀ v, v ∉ B → h v = h' v) :
    osc J h S F B = osc J h' S F B :=
  osc_indep_fields_on_B_proof J h h' S F B hh

/-- Section 2.1: by monotonicity, for an increasing `F`, with extra pins `τ` on a set `U` disjoint
from `B`, every assignment `ρ` of the spins of `B` gives a mean of `F` between the all-minus and
the all-plus pinned means; so `D(F,B)` is the range over assignments to `B`. -/
theorem osc_is_range {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (B : Finset V) (hBU : Disjoint B U)
    {F : (V → Bool) → ℝ} (hF : Monotone F) (ρ : V → Bool) :
    meanOn J h (pinOn (pinnedTo U τ) B false) F ≤
        meanOn J h ((pinnedTo U τ).filter fun σ => ∀ v ∈ B, σ v = ρ v) F ∧
      meanOn J h ((pinnedTo U τ).filter fun σ => ∀ v ∈ B, σ v = ρ v) F ≤
        meanOn J h (pinOn (pinnedTo U τ) B true) F :=
  osc_is_range_proof hJ h U τ B hBU hF ρ

/-- Section 2.1: `D(F,B)` increases with `B`. -/
theorem osc_mono {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) {B B' : Finset V} (hBB' : B ⊆ B') (hB'U : Disjoint B' U)
    {F : (V → Bool) → ℝ} (hF : Monotone F) :
    osc J h (pinnedTo U τ) F B ≤ osc J h (pinnedTo U τ) F B' :=
  osc_mono_proof hJ h U τ hBB' hB'U hF

/-- Equation (3): additional pins on a set `W` disjoint from `B`, averaged over the spin law,
do not increase the oscillation: `μ_h[D(F, B ∣ σ_W)] ≤ D(F, B)`. -/
theorem eq_3_pins {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (B W : Finset V) (hBU : Disjoint B U) (hBW : Disjoint B W)
    {F : (V → Bool) → ℝ} (hF : Monotone F) :
    meanOn J h (pinnedTo U τ)
        (fun ζ => osc J h ((pinnedTo U τ).filter fun σ => ∀ v ∈ W, σ v = ζ v) F B) ≤
      osc J h (pinnedTo U τ) F B :=
  eq_3_pins_proof hJ h U τ B W hBU hBW hF

/-! ## Section 2.2: averaging a field derivative -/

/-- Section 2.2: freezing every field except `h_i = t`, the mean of `F` is
`f(t) = A + ½ D(F,{i}) tanh(u + t)` with `|u| ≤ ∑_j J_ij` (`6β` on `ℤ³`), so
`f'(t) = C_{h_i=t}(F, σ_i) = ½ D(F,{i}) sech²(u + t)`. -/
theorem field_derivative {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (i : V) (hi : i ∉ U) (F : (V → Bool) → ℝ) :
    ∃ u A : ℝ, |u| ≤ ∑ j, J i j ∧ ∀ t : ℝ,
      meanOn J (Function.update h i t) (pinnedTo U τ) F =
          A + osc J h (pinnedTo U τ) F {i} / 2 * Real.tanh (u + t) ∧
      HasDerivAt (fun t' => meanOn J (Function.update h i t') (pinnedTo U τ) F)
        (osc J h (pinnedTo U τ) F {i} / 2 * (1 / Real.cosh (u + t)) ^ 2) t ∧
      covOn J (Function.update h i t) (pinnedTo U τ) F (fun σ => spin σ i) =
        osc J h (pinnedTo U τ) F {i} / 2 * (1 / Real.cosh (u + t)) ^ 2 :=
  field_derivative_proof hJ h U τ i hi F

/-- Section 2.2, proof of (6): for a law with two bounded intervals of positive mass separated
by a gap, and the centred step function `ψ` with jump one between them,
`𝔼[ψ(X) f(ρX)] ≥ c ρ D` for `f(t) = K + ½ D tanh(u + t)`, uniformly in `|u| ≤ U`, `K`, `D ≥ 0`
and `0 < ρ ≤ ρ_max`. -/
theorem two_interval_lower_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a₁ b₁ a₂ b₂ m U ρmax : ℝ} (hb₁ : b₁ < m) (ha₂ : m ≤ a₂)
    (h₁ : 0 < ν (Set.Icc a₁ b₁)) (h₂ : 0 < ν (Set.Icc a₂ b₂)) (hU : 0 ≤ U) (hρ : 0 < ρmax) :
    ∃ c > 0, ∀ ρ ∈ Set.Ioc 0 ρmax, ∀ u : ℝ, |u| ≤ U → ∀ D : ℝ, 0 ≤ D → ∀ K : ℝ,
      c * ρ * D ≤ ∫ x, ((if m ≤ x then (1 : ℝ) else 0) - ν.real (Set.Ici m)) *
        (K + D / 2 * Real.tanh (u + ρ * x)) ∂ν :=
  two_interval_lower_bound_proof ν hb₁ ha₂ h₁ h₂ hU hρ

/-- Section 2.2: a nonconstant law on `ℝ` has two bounded intervals of positive mass with a
positive gap between them. -/
theorem nonconstant_two_intervals (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ c : ℝ, ν {c} < 1) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, b₁ < a₂ ∧ 0 < ν (Set.Icc a₁ b₁) ∧ 0 < ν (Set.Icc a₂ b₂) :=
  nonconstant_two_intervals_proof ν hν

/-! ## Sections 2.4 and 2.6: the choice of scales -/

/-- Section 2.4: the coefficient `L² A_L / √χ_L = O(√(L A_L))` tends to zero, given
`χ_L ≥ c L³ A_L` and `A_L ≤ C L^{-p}` with `p > 1` (from (1)). -/
theorem coefficient_tendsto_zero {A χ : ℕ → ℝ} {c C p : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hA : ∀ L : ℕ, 1 ≤ L → 0 < A L) (hχ : ∀ L : ℕ, 1 ≤ L → c * (L : ℝ) ^ 3 * A L ≤ χ L)
    (hAup : ∀ L : ℕ, 1 ≤ L → A L ≤ C * (L : ℝ) ^ (-p)) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ 2 * A L / Real.sqrt (χ L)) atTop (𝓝 0) :=
  coefficient_tendsto_zero_proof hp hc hA hχ hAup

/-- Equation (14): with `L = KR` and `d = R K^{-γ}`, the scale bounds (1)
(`c (L/d)^p ≤ A_d / A_L` for `1 ≤ d ≤ L`, `χ_r ≍ r³ A_r`) give
`(d/L)(χ_R/χ_d)√(χ_L/χ_R) ≤ C' K^{-(p-1)/2 + γ(2-p)}`. -/
theorem eq_14_first_term {A χ : ℝ → ℝ} {c c₂ C₂ p γ : ℝ} (hc : 0 < c) (hc₂ : 0 < c₂)
    (hC₂ : 0 < C₂) (hγ : 0 < γ) (hA : ∀ r, 1 ≤ r → 0 < A r)
    (hratio : ∀ d L, 1 ≤ d → d ≤ L → c * (L / d) ^ p ≤ A d / A L)
    (hχ : ∀ r, 1 ≤ r → c₂ * r ^ 3 * A r ≤ χ r ∧ χ r ≤ C₂ * r ^ 3 * A r) :
    ∃ C' > 0, ∀ K R : ℝ, 1 ≤ K → 1 ≤ R * K ^ (-γ) →
      (R * K ^ (-γ)) / (K * R) * (χ R / χ (R * K ^ (-γ))) * Real.sqrt (χ (K * R) / χ R) ≤
        C' * K ^ (-(p - 1) / 2 + γ * (2 - p)) :=
  eq_14_first_term_proof hc hc₂ hC₂ hγ hA hratio hχ

/-- Equation (14): for `1 < p < 3/2` one can choose `γ > 0` making the exponent of the first
term negative and then `J` with `γ J > 2(1 + γ)`, so both terms of (14) tend to zero as
`K → ∞`. -/
theorem eq_14_choice {p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2) :
    ∃ γ > 0, ∃ J : ℕ, -(p - 1) / 2 + γ * (2 - p) < 0 ∧ 2 * (1 + γ) < γ * J ∧
      Tendsto (fun K : ℝ => K ^ (-(p - 1) / 2 + γ * (2 - p)) + K ^ (2 * (1 + γ) - γ * J))
        atTop (𝓝 0) :=
  eq_14_choice_proof hp1 hp2

/-- Equation (2): the pair bound `G(x) ≤ C A_{1 ∨ |x|_∞}` and the scale bound
`A_d / A_L ≤ C (L/d)^p` (`1 ≤ d ≤ L`) of (1) with `2p < 3` give
`∑_{x ∈ Q_d} G(x)² ≤ C' d³ A_d²` (dyadic summation). -/
theorem eq_2_sum_squares {G : (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ} {C p : ℝ} (hp0 : 0 ≤ p)
    (hp : 2 * p < 3) (hA : ∀ n : ℕ, 1 ≤ n → 0 < A n) (hG0 : ∀ x, 0 ≤ G x)
    (hG : ∀ x, G x ≤ C * A (max 1 (supNorm x)))
    (hratio : ∀ d L : ℕ, 1 ≤ d → d ≤ L → A d / A L ≤ C * ((L : ℝ) / d) ^ p) :
    ∃ C' : ℝ, ∀ d : ℕ, 1 ≤ d → ∑ x ∈ cube d, G x ^ 2 ≤ C' * (d : ℝ) ^ 3 * A d ^ 2 :=
  eq_2_sum_squares_proof hp0 hp hA hG0 hG hratio

/-! ## Section 2.5: restoring fields one site at a time -/

/-- Section 2.5: changing the field at `i` by `u` changes the mean of `F` by
`tanh u · Cov(F, σ_i) / (1 + m_i tanh u)`; averaging the two signs of `u` gives
`- m_i tanh² u / (1 - m_i² tanh² u) · Cov(F, σ_i)`. -/
theorem restore_step (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (hS : S.Nonempty) (i : V) (F : (V → Bool) → ℝ) (u : ℝ) :
    meanOn J (Function.update h i (h i + u)) S F - meanOn J h S F =
        Real.tanh u * covOn J h S F (fun σ => spin σ i) /
          (1 + meanOn J h S (fun σ => spin σ i) * Real.tanh u) ∧
      ((meanOn J (Function.update h i (h i + u)) S F - meanOn J h S F) +
          (meanOn J (Function.update h i (h i - u)) S F - meanOn J h S F)) / 2 =
        -(meanOn J h S (fun σ => spin σ i) * Real.tanh u ^ 2 /
            (1 - meanOn J h S (fun σ => spin σ i) ^ 2 * Real.tanh u ^ 2)) *
          covOn J h S F (fun σ => spin σ i) :=
  restore_step_proof J h S hS i F u

/-- Section 2.5 and Theorem 5.6: at an unpinned site, `|m_i| ≤ tanh(∑_j J_ij + |h_i|)`
(`tanh(6β + C) < 1` on `ℤ³`), even with pins. -/
theorem abs_mean_spin_le {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (i : V) (hi : i ∉ U) :
    |meanOn J h (pinnedTo U τ) (fun σ => spin σ i)| ≤ Real.tanh (∑ j, J i j + |h i|) :=
  abs_mean_spin_le_proof hJ h U τ i hi

/-! ## Section 2.7: endpoints -/

/-- Section 2.7: pinning the spins of `U` to `b` moves the mean of `G` by
`Cov(G, 1_{U b}) / μ(U b)`. -/
theorem pinned_mean_sub_mean (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (U : Finset V) (b : Bool) (hS : (pinOn S U b).Nonempty) (G : (V → Bool) → ℝ) :
    meanOn J h (pinOn S U b) G - meanOn J h S G =
      covOn J h S G (fun σ => if ∀ v ∈ U, σ v = b then 1 else 0) /
        meanOn J h S (fun σ => if ∀ v ∈ U, σ v = b then 1 else 0) :=
  pinned_mean_sub_mean_proof J h S U b hS G

/-! ## Section 2.8: the block variances -/

/-- Lemma 2.3, last step: `c ε |Q_d| √A_d 𝔼C_h(Z,Z) ≤ C √(|Q_d| Var(μ_h Z))` with
`ε² χ_d ≥ c₀`, `χ_d ≤ C₂ |Q_d| A_d` and `𝔼C_h(Z,Z) ≥ c₃ > 0` bound `Var(μ_h Z)` below. -/
theorem lemma_2_3_variance_lower {ε n A χ ECov Var c C c₀ C₂ c₃ : ℝ} (hε : 0 < ε)
    (hn : 0 < n) (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) (hVar : 0 ≤ Var)
    (hmain : c * ε * n * Real.sqrt A * ECov ≤ C * Real.sqrt (n * Var))
    (hχ : c₀ ≤ ε ^ 2 * χ) (hC₂ : 0 < C₂) (hχup : χ ≤ C₂ * n * A)
    (hc₃ : 0 < c₃) (hcov : c₃ ≤ ECov) :
    (c * c₃) ^ 2 * c₀ / (C ^ 2 * C₂) ≤ Var :=
  lemma_2_3_variance_lower_proof hε hn hA hc hC hVar hmain hχ hC₂ hχup hc₃ hcov

/-! ## Section 3: the quantitative interval -/

/-- Lemma 3.2, proof: for the two-ghost table `p(x,y) = exp(Jxy + vx + wy)`, `x, y = ±1`, the log
cross ratio is `4J`; at zero fields the correlation is `tanh J`; if `0 ≤ J` and
`tanh J ≤ ρ < 1`, then `4J ≤ 2 log((1+ρ)/(1-ρ))`. -/
theorem lemma_3_2_ghost_table (J v w : ℝ) :
    Real.log (Real.exp (J + v + w) * Real.exp (J - v - w) /
        (Real.exp (-J + v - w) * Real.exp (-J - v + w))) = 4 * J ∧
      (Real.exp J + Real.exp J - Real.exp (-J) - Real.exp (-J)) /
          (Real.exp J + Real.exp J + Real.exp (-J) + Real.exp (-J)) = Real.tanh J ∧
      ∀ ρ : ℝ, 0 ≤ J → Real.tanh J ≤ ρ → ρ < 1 →
        4 * J ≤ 2 * Real.log ((1 + ρ) / (1 - ρ)) :=
  lemma_3_2_ghost_table_proof J v w

/-- Lemma 3.2, proof: on a finite ferromagnetic graph with fields and pins on `P`, the joint
weights `p(a,b)` of the assignments `a` on `U` and `b` on `W` (disjoint from each other and from
`P`) have monotone likelihood ratios: `p(a,b') p(a',b) ≤ p(a,b) p(a',b')` when `a ≥ a'` on `U`
and `b ≥ b'` on `W`. -/
theorem lemma_3_2_monotone_odds {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ) (P : Finset V)
    (τ : V → Bool) (U W : Finset V) (a a' b b' : V → Bool) (ha : ∀ v ∈ U, a' v ≤ a v)
    (hb : ∀ v ∈ W, b' v ≤ b v) :
    partitionOn J h ((pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a v) ∧ ∀ v ∈ W, σ v = b' v) *
        partitionOn J h
          ((pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a' v) ∧ ∀ v ∈ W, σ v = b v) ≤
      partitionOn J h ((pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a v) ∧ ∀ v ∈ W, σ v = b v) *
        partitionOn J h
          ((pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a' v) ∧ ∀ v ∈ W, σ v = b' v) :=
  lemma_3_2_monotone_odds_proof hJ h P τ U W a a' b b' ha hb

/-- Lemma 3.2, proof: for a positive table `p(a,b)` on two finite bounded orders with monotone
likelihood ratios, every absolute log cross ratio, and every absolute log ratio of the
conditional probabilities `p(a ∣ b) / p(a ∣ b')`, is at most twice the corner contrast
`log(p(⊤,⊤) p(⊥,⊥) / (p(⊤,⊥) p(⊥,⊤)))`. -/
theorem lemma_3_2_table_bridge {α β : Type*} [Fintype α] [Fintype β] [PartialOrder α]
    [PartialOrder β] [BoundedOrder α] [BoundedOrder β] (p : α → β → ℝ) (hp : ∀ a b, 0 < p a b)
    (hmlr : ∀ a a' b b', a' ≤ a → b' ≤ b → p a b' * p a' b ≤ p a b * p a' b') :
    (∀ a a' b b', |Real.log (p a b * p a' b' / (p a b' * p a' b))| ≤
        2 * Real.log (p ⊤ ⊤ * p ⊥ ⊥ / (p ⊤ ⊥ * p ⊥ ⊤))) ∧
      ∀ a b b', |Real.log ((p a b / ∑ x, p x b) / (p a b' / ∑ x, p x b'))| ≤
        2 * Real.log (p ⊤ ⊤ * p ⊥ ⊥ / (p ⊤ ⊥ * p ⊥ ⊤)) :=
  lemma_3_2_table_bridge_proof p hp hmlr

/-- Lemma 3.2 (finite-graph odds). On a ferromagnetic finite graph with fields `h` and pins `τ`
on `P`, take sets `U`, `W` disjoint from each other and from `P`. Let `K` be the log cross ratio of
the constant assignments and `ρ` the zero-field correlation of the two constant-assignment ghosts
(two ghost spins attached to `U` and `W` at infinite strength). Given the comparison of Ding, Song
and Sun (their Corollary 1.3, with the infinite-strength limit) in the form `tanh(K/4) ≤ ρ`, every
absolute log cross ratio of the joint weights `p(a,b)`, and every absolute log ratio of the
conditional probabilities `p(a ∣ b) / p(a ∣ b')`, is at most `4 log((1+ρ)/(1-ρ))`. -/
theorem lemma_3_2 {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ) (P : Finset V) (τ : V → Bool)
    (U W : Finset V) (hUW : Disjoint U W) (hUP : Disjoint U P) (hWP : Disjoint W P)
    (hDSS : Real.tanh (cornerContrast J h P τ U W / 4) ≤ ghostCorrelation J U W) :
    (∀ a a' b b' : V → Bool,
      |Real.log (pairWeight J h P τ U W a b * pairWeight J h P τ U W a' b' /
          (pairWeight J h P τ U W a b' * pairWeight J h P τ U W a' b))| ≤
        4 * Real.log ((1 + ghostCorrelation J U W) / (1 - ghostCorrelation J U W))) ∧
      ∀ a b b' : V → Bool,
        |Real.log ((pairWeight J h P τ U W a b / ∑ x, pairWeight J h P τ U W x b) /
            (pairWeight J h P τ U W a b' / ∑ x, pairWeight J h P τ U W x b'))| ≤
          4 * Real.log ((1 + ghostCorrelation J U W) / (1 - ghostCorrelation J U W)) :=
  lemma_3_2_proof hJ h P τ U W hUW hUP hWP hDSS

/-- Equation (19), consequence: if `ρ₀ ≤ 1 - η` and `0 ≤ ρ_s - ρ₀ ≤ η/2`, then
`log((1+ρ)/(1-ρ))` changes by at most a constant times `ρ_s - ρ₀`. -/
theorem eq_19_log_odds_change {η : ℝ} (hη0 : 0 < η) :
    ∃ C > 0, ∀ ρ₀ ρs : ℝ, 0 ≤ ρ₀ → ρ₀ ≤ 1 - η → ρ₀ ≤ ρs → ρs - ρ₀ ≤ η / 2 →
      |Real.log ((1 + ρs) / (1 - ρs)) - Real.log ((1 + ρ₀) / (1 - ρ₀))| ≤ C * (ρs - ρ₀) :=
  eq_19_log_odds_change_proof hη0

/-- Equations (17), (18): the first exit argument. If `f(0) = 0`, `f' ≤ K` wherever `f ≤ B`,
and `K S < B`, then `f(s) ≤ K s` on `[0, S]`. -/
theorem first_exit {f f' : ℝ → ℝ} {S B K : ℝ} (hK : 0 ≤ K) (hKS : K * S < B) (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Ico 0 S, HasDerivWithinAt f (f' s) (Set.Ici s) s)
    (hbound : ∀ s ∈ Set.Ico 0 S, f s ≤ B → f' s ≤ K) :
    ∀ s ∈ Set.Icc 0 S, f s ≤ K * s :=
  first_exit_proof hK hKS hf0 hcont hderiv hbound

/-! ## Section 4: the continuum measure -/

/-- Section 4.1: with `e^{hσ} = cosh h (1 + σ tanh h)`, adding fields `g` on `T` gives the
quenched mean `μ₀[F ∏_{i∈T}(1 + σ_i tanh g_i)] / μ₀[∏_{i∈T}(1 + σ_i tanh g_i)]`: the `cosh`
factors cancel exactly. -/
theorem tanh_representation (J : V → V → ℝ) (h₀ g : V → ℝ) (T : Finset V)
    (S : Finset (V → Bool)) (hS : S.Nonempty) (F : (V → Bool) → ℝ) :
    meanOn J (fun v => h₀ v + if v ∈ T then g v else 0) S F =
      meanOn J h₀ S (fun σ => F σ * ∏ v ∈ T, (1 + spin σ v * Real.tanh (g v))) /
        meanOn J h₀ S (fun σ => ∏ v ∈ T, (1 + spin σ v * Real.tanh (g v))) :=
  tanh_representation_proof J h₀ g T S hS F

/-- Section 4.1: by symmetry, the product `∏_{i∈T}(1 + σ_i tanh(ε g_i))` has disorder mean one
at each fixed spin configuration (no exponential moment is needed). -/
theorem disorder_mean_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (ε : ℝ) (T : Finset V) (s : V → ℝ) :
    ∫ g, ∏ v ∈ T, (1 + s v * Real.tanh (ε * g v)) ∂(Measure.pi fun _ : V => ν) = 1 :=
  disorder_mean_one_proof ν hsymm ε T s

/-- Equations (21), (39): orthogonality of the multilinear expansion. For a family of distinct
finite sets `S` of sites and real coefficients `c(S)`, under the symmetric product law,
`𝔼[(∑_S c(S) ∏_{i∈S} tanh(ε g_i))²] = ∑_S c(S)² v^{|S|}` with `v = 𝔼 tanh²(εg)`. -/
theorem eq_39_orthogonality (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (ε : ℝ) (𝒮 : Finset (Finset V)) (c : Finset V → ℝ) :
    ∫ g, (∑ S ∈ 𝒮, c S * ∏ i ∈ S, Real.tanh (ε * g i)) ^ 2 ∂(Measure.pi fun _ : V => ν) =
      ∑ S ∈ 𝒮, c S ^ 2 * (∫ x, Real.tanh (ε * x) ^ 2 ∂ν) ^ S.card :=
  eq_39_orthogonality_proof ν hsymm ε 𝒮 c

/-- Section 4.2, proof of (22): Cauchy–Schwarz in the spin measure,
`D(w+u)² ≤ D(w) D(w+2u)` for the Gaussian shift densities `D(w) = μ₀ e^{a}`. -/
theorem eq_22_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (h1 : Integrable (fun ω => Real.exp (a ω)) μ)
    (h2 : Integrable (fun ω => Real.exp (a ω + 2 * b ω)) μ) :
    (∫ ω, Real.exp (a ω + b ω) ∂μ) ^ 2 ≤
      (∫ ω, Real.exp (a ω) ∂μ) * ∫ ω, Real.exp (a ω + 2 * b ω) ∂μ :=
  eq_22_cauchy_schwarz_proof μ ha hb h1 h2

/-- Sections 4.1, 5.3 and 5.4: for a law of unit second moment, `U = tanh(εg)/ε` has second
moment at most one, `𝔼 tanh²(εg)/ε² → 1` and `𝔼 tanh⁴(εg)/ε² → 0` as `ε ↓ 0`. -/
theorem tanh_moments (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    (∀ ε : ℝ, ε ≠ 0 → ∫ x, (Real.tanh (ε * x) / ε) ^ 2 ∂ν ≤ 1) ∧
      Tendsto (fun ε => (∫ x, Real.tanh (ε * x) ^ 2 ∂ν) / ε ^ 2) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε => (∫ x, Real.tanh (ε * x) ^ 4 ∂ν) / ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
  tanh_moments_proof ν h2 hvar

/-! ## Section 5: amplitudes, overlap and pressure -/

/-- Equation (27): if `s_R` is positive and nondecreasing with `s_{aR}/s_R → a^{3-Δ}`
(equation (25)), and `R(ε) → ∞` solves `ε = R^{3/2}/s_R` (equation (26)), then
`R(λε)/R(ε) → λ^{-2/(3-2Δ)}` as `ε ↓ 0`, and `b_R = R³/s_R` satisfies
`b_{R(λε)}/b_{R(ε)} → λ^{-2Δ/(3-2Δ)}`. -/
theorem eq_27_scale_ratio {s Rof : ℝ → ℝ} {Δ : ℝ} (hΔ2 : Δ < 3 / 4)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_mono : MonotoneOn s (Set.Ici 1))
    (hrv : ∀ a : ℝ, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ (3 - Δ))))
    (hR_lim : Tendsto Rof (𝓝[>] 0) atTop)
    (hR_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ Rof ε ∧ ε = Rof ε ^ ((3 : ℝ) / 2) / s (Rof ε))
    (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun ε => Rof (lam * ε) / Rof ε) (𝓝[>] 0) (𝓝 (lam ^ (-2 / (3 - 2 * Δ)))) ∧
      Tendsto (fun ε => (Rof (lam * ε) ^ 3 / s (Rof (lam * ε))) / (Rof ε ^ 3 / s (Rof ε)))
        (𝓝[>] 0) (𝓝 (lam ^ (-2 * Δ / (3 - 2 * Δ)))) :=
  eq_27_scale_ratio_proof hΔ2 hs_pos hs_mono hrv hR_lim hR_eq lam hlam

/-- Lemma 5.1, first assertion: if `𝔼 Y = 0` and changing `g_i` to `g_i'` changes `Y` by at most
`c_i |g_i - g_i'|`, then `Y²` is integrable and `𝔼 Y² ≤ S² = ∑ c_i²` (sharper than the printed
`4 S²`), for i.i.d. `g_i` of unit second moment. -/
theorem lemma_5_1_second_moment {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (Y : (Fin m → ℝ) → ℝ) (hY : Measurable Y)
    (hmean : ∫ g, Y g ∂(Measure.pi fun _ : Fin m => ν) = 0) (c : Fin m → ℝ)
    (hlip : ∀ (g : Fin m → ℝ) (i : Fin m) (x : ℝ),
      |Y (Function.update g i x) - Y g| ≤ c i * |x - g i|) :
    Integrable (fun g => Y g ^ 2) (Measure.pi fun _ : Fin m => ν) ∧
      ∫ g, Y g ^ 2 ∂(Measure.pi fun _ : Fin m => ν) ≤ ∑ i, c i ^ 2 :=
  lemma_5_1_second_moment_proof ν h2 hvar Y hY hmean c hlip

/-- Lemma 5.1, the tail bound. Truncation at `K` costs only the second-moment tail of
the field. Conditioning on one coordinate at a time gives the absolute constant 16. -/
theorem lemma_5_1_tail {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (Y : (Fin m → ℝ) → ℝ) (hY : Measurable Y)
    (hmean : ∫ g, Y g ∂(Measure.pi fun _ : Fin m => ν) = 0) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hlip : ∀ (g : Fin m → ℝ) (i : Fin m) (x : ℝ),
      |Y (Function.update g i x) - Y g| ≤ c i * |x - g i|)
    {S A K : ℝ} (hS : 0 ≤ S) (hSq : S ^ 2 = ∑ i, c i ^ 2) (hA : 0 < A) (hK : 0 < K) :
    (∫ g in {g | A < |Y g|}, Y g ^ 2 ∂(Measure.pi fun _ : Fin m => ν)) ≤
      16 * S ^ 3 * (K + 1) ^ 2 / A +
        2 * S ^ 2 * ∫ x in {x : ℝ | K < |x|}, (|x| + 1) ^ 2 ∂ν :=
  lemma_5_1_tail_proof ν h2 hvar Y hY hmean c hc hlip hS hSq hA hK

/-- Lemma 5.1, uniform square integrability for a common field law and a
common bound on the sum of the squared sensitivities. -/
theorem lemma_5_1_uniform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ M > (0 : ℝ), ∀ A ≥ M, ∀ (m : ℕ) (Y : (Fin m → ℝ) → ℝ), Measurable Y →
      (∫ g, Y g ∂(Measure.pi fun _ : Fin m => ν)) = 0 →
      ∀ c : Fin m → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i ^ 2) ≤ B ^ 2 →
      (∀ (g : Fin m → ℝ) (i : Fin m) (x : ℝ),
        |Y (Function.update g i x) - Y g| ≤ c i * |x - g i|) →
      (∫ g in {g | A < |Y g|}, Y g ^ 2 ∂(Measure.pi fun _ : Fin m => ν)) < δ :=
  lemma_5_1_uniform_proof ν h2 hvar hB hδ

/-- Lemma 5.2(2), proof: with `𝔼[m̃₀ m̃ₓ] = 0`, `𝔼 m̃² ≤ C A`, `|δ| ≤ C √A` and
`𝔼|δ| ≤ C √A β` for `δ = m - m̃` (`β = e^{-c₀ r₀/R} ≤ 1`), the disconnected kernel satisfies
`𝔼[m₀ mₓ] ≤ 3 C² A √β` (for `C ≥ 1`). -/
theorem lemma_5_2_disc_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m₀ mₓ t₀ tₓ : Ω → ℝ} {A C β : ℝ} (hA : 0 ≤ A) (hC : 1 ≤ C)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm₀ : MemLp m₀ 2 P) (hmₓ : MemLp mₓ 2 P) (ht₀ : MemLp t₀ 2 P) (htₓ : MemLp tₓ 2 P)
    (hind : ∫ ω, t₀ ω * tₓ ω ∂P = 0)
    (hvar₀ : ∫ ω, t₀ ω ^ 2 ∂P ≤ C * A) (hvarₓ : ∫ ω, tₓ ω ^ 2 ∂P ≤ C * A)
    (hd₀ : ∀ ω, |m₀ ω - t₀ ω| ≤ C * Real.sqrt A) (hdₓ : ∀ ω, |mₓ ω - tₓ ω| ≤ C * Real.sqrt A)
    (he₀ : ∫ ω, |m₀ ω - t₀ ω| ∂P ≤ C * Real.sqrt A * β)
    (heₓ : ∫ ω, |mₓ ω - tₓ ω| ∂P ≤ C * Real.sqrt A * β) :
    ∫ ω, m₀ ω * mₓ ω ∂P ≤ 3 * C ^ 2 * A * Real.sqrt β :=
  lemma_5_2_disc_bound_proof P hA hC hβ0 hβ1 hm₀ hmₓ ht₀ htₓ hind hvar₀ hvarₓ hd₀ hdₓ he₀ heₓ

/-- Lemma 5.3, proof: integrating twice, `ψ(0) = ψ'(0) = 0` and `ψ'' ≤ C` give
`ψ(u) ≤ C u²/2`, the sub-Gaussian bound for `ψ = log μ_h[e^{u U_R}]`. -/
theorem lemma_5_3_subgaussian {ψ ψ' ψ'' : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ u, HasDerivAt ψ (ψ' u) u) (h2 : ∀ u, HasDerivAt ψ' (ψ'' u) u)
    (hbd : ∀ u, ψ'' u ≤ C) (h0 : ψ 0 = 0) (h0' : ψ' 0 = 0) :
    ∀ u, ψ u ≤ C / 2 * u ^ 2 :=
  lemma_5_3_subgaussian_proof h1 h2 hbd h0 h0'

/-- Theorem 5.4, proof: for an even bump `η` of mass one,
`∫ η(y) |y + z|² dy = |z|² + σ_η²` with `σ_η² = ∫ |y|² η(y) dy`. -/
theorem thm_5_4_smear_second_moment (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (heven : ∀ y, η (-y) = η y) (hint : Integrable η) (hmass : ∫ y, η y = 1)
    (h2 : Integrable fun y => ‖y‖ ^ 2 * η y) (z : EuclideanSpace ℝ (Fin 3)) :
    ∫ y, η y * ‖y + z‖ ^ 2 = ‖z‖ ^ 2 + ∫ y, ‖y‖ ^ 2 * η y :=
  thm_5_4_smear_second_moment_proof η heven hint hmass h2 z

/-- Theorems 5.4 and 5.5, proof: removal of the cutoff. If `g_L(R) → G_L` as `R → ∞`,
`|f(R) - g_L(R)| ≤ err_L + D_L / R` for large `L` and then large `R`, `err_L → 0`, and `f ≥ c > 0`
eventually, then `f(R)` and `G_L` converge to the same limit `q > 0`. (Here `f` is
`(R³/s_R²) χ_R` or `b_R² q_R`, `g_L(R)` the smeared or cut-off quantity, `G_L` its universal
continuum value, and `err_L` the tail bound (35) or (37).) -/
theorem thm_5_4_cutoff_limit {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {G err D : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ L in atTop, Tendsto (g L) atTop (𝓝 (G L)))
    (herr : Tendsto err atTop (𝓝 0))
    (hclose : ∀ᶠ L in atTop, ∀ᶠ R in atTop, |f R - g L R| ≤ err L + D L / R)
    (hpos : ∀ᶠ R in atTop, c ≤ f R) :
    ∃ q > 0, Tendsto f atTop (𝓝 q) ∧ Tendsto G atTop (𝓝 q) :=
  thm_5_4_cutoff_limit_proof hc hg herr hclose hpos

/-- Equation (33): the limits (31), (32) of `ε² χ_R` and `ε² M_R / R²` give
`ξ_{2,R}/R = (M_R/(6 χ_R))^{1/2}/R → (A_M/(6 A_χ))^{1/2} ∈ (0, ∞)`. -/
theorem eq_33_correlation_length {χ M ε : ℝ → ℝ} {Aχ AM : ℝ} (hAχ : 0 < Aχ) (hAM : 0 < AM)
    (hχ : Tendsto (fun R => ε R ^ 2 * χ R) atTop (𝓝 Aχ))
    (hM : Tendsto (fun R => ε R ^ 2 / R ^ 2 * M R) atTop (𝓝 AM)) :
    Tendsto (fun R => Real.sqrt (M R / (6 * χ R)) / R) atTop
        (𝓝 (Real.sqrt (AM / (6 * Aχ)))) ∧
      0 < Real.sqrt (AM / (6 * Aχ)) :=
  eq_33_correlation_length_proof hAχ hAM hχ hM

/-- Theorem 5.5, step 1: with `m` the mean of `σ_i` when `h_i = 0` and `t = tanh h_i`,
`μ_h(σ_i) - m = (1 - m²) t / (1 + m t)`, hence `|μ_h(σ_i) - m| ≤ 2 |t|`. -/
theorem thm_5_5_single_site (J : V → V → ℝ) (h : V → ℝ)
    (S : Finset (V → Bool)) (hS : S.Nonempty) (i : V) :
    meanOn J h S (fun σ => spin σ i) - meanOn J (Function.update h i 0) S (fun σ => spin σ i) =
        (1 - meanOn J (Function.update h i 0) S (fun σ => spin σ i) ^ 2) * Real.tanh (h i) /
          (1 + meanOn J (Function.update h i 0) S (fun σ => spin σ i) * Real.tanh (h i)) ∧
      |meanOn J h S (fun σ => spin σ i) -
          meanOn J (Function.update h i 0) S (fun σ => spin σ i)| ≤ 2 * |Real.tanh (h i)| :=
  thm_5_5_single_site_proof J h S hS i

/-- Equations (38), (42): `b_R² ≤ C R^p` with `p < 3/2` (from (1)) gives
`R³ ε⁴ = b_R⁴ / R³ → 0` for `ε² = b_R²/R³`. -/
theorem eps_fourth_negligible {b : ℝ → ℝ} {C p : ℝ} (hp : p < 3 / 2)
    (hb : ∀ᶠ R in atTop, b R ^ 2 ≤ C * R ^ p) :
    Tendsto (fun R => R ^ 3 * (b R ^ 2 / R ^ 3) ^ 2) atTop (𝓝 0) :=
  eps_fourth_negligible_proof hp hb

/-- Theorem 5.6, proof: `Z_V(h_i = x) / Z_V(h_i = 0) = cosh x (1 + m tanh x)`, with `m` the mean
of `σ_i` when the field at `i` is zero. -/
theorem thm_5_6_single_site_ratio (J : V → V → ℝ) (h : V → ℝ)
    (S : Finset (V → Bool)) (hS : S.Nonempty) (i : V) (x : ℝ) :
    partitionOn J (Function.update h i x) S / partitionOn J (Function.update h i 0) S =
      Real.cosh x * (1 + meanOn J (Function.update h i 0) S (fun σ => spin σ i) * Real.tanh x) :=
  thm_5_6_single_site_ratio_proof J h S hS i x

/-- Theorem 5.6, proof: symmetrizing over `± g`,
`𝔼 log(1 + m tanh(εg)) = ½ 𝔼 log(1 - m² tanh²(εg))` for `|m| < 1`. -/
theorem thm_5_6_symmetrize (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) {m : ℝ} (hm : |m| < 1) (ε : ℝ) :
    ∫ x, Real.log (1 + m * Real.tanh (ε * x)) ∂ν =
      1 / 2 * ∫ x, Real.log (1 - m ^ 2 * Real.tanh (ε * x) ^ 2) ∂ν :=
  thm_5_6_symmetrize_proof ν hsymm hm ε

/-- Equation (44): for `0 ≤ x ≤ a < 1`, `0 ≤ -log(1-x) - x ≤ C x²`. -/
theorem eq_44_log_taylor {a : ℝ} (ha1 : a < 1) :
    ∃ C : ℝ, ∀ x ∈ Set.Icc 0 a, 0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ C * x ^ 2 :=
  eq_44_log_taylor_proof ha1

/-- Theorem 5.6, last step: `(q/2) ∫₀¹ s^{2Δ/(3-2Δ)} ds = (3-2Δ)/6 · q`. -/
theorem thm_5_6_amplitude_integral {Δ q : ℝ} (hΔ : Δ < 3 / 2) :
    q / 2 * ∫ s in (0 : ℝ)..1, s ^ (2 * Δ / (3 - 2 * Δ)) = (3 - 2 * Δ) / 6 * q :=
  thm_5_6_amplitude_integral_proof hΔ

/-- Theorem 5.6, equation (41): the deduction. Write `P(R) = R³ Δp(ε)`, `a_R(s)` for the overlap
`𝔼[(m_0^{(s),∖0})²]` of the thinned field with the field at the origin removed,
`v = 𝔼 tanh²(εg)`, `w = 𝔼 tanh⁴(εg)`. The bounds from (45), (44) and independence,
`½∫₀¹ R³ v a_R ≤ P(R) ≤ ½∫₀¹ R³ (v + C w) a_R`, together with `R³ ε² = b_R²` (26),
`v/ε² → 1`, `w/ε² → 0`, the limits `b_R² a_R(s) → s^{2Δ/(3-2Δ)} q` (from Theorem 5.5 for the
thinned laws, (27) and (38)) and `0 ≤ b_R² a_R(s) ≤ K`, give `P(R) → (3-2Δ)/6 · q`. -/
theorem thm_5_6_pressure_limit {P b e v w : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {Δ q C K : ℝ}
    (hΔ0 : 0 < Δ) (hΔ : Δ < 3 / 2) (hC : 0 ≤ C) (hmeas : ∀ R, Measurable (a R))
    (hlow : ∀ᶠ R in atTop, 1 / 2 * ∫ s in (0 : ℝ)..1, R ^ 3 * v R * a R s ≤ P R)
    (hup : ∀ᶠ R in atTop, P R ≤ 1 / 2 * ∫ s in (0 : ℝ)..1, R ^ 3 * (v R + C * w R) * a R s)
    (heps : ∀ᶠ R in atTop, R ^ 3 * e R ^ 2 = b R ^ 2)
    (hv : Tendsto (fun R => v R / e R ^ 2) atTop (𝓝 1))
    (hw : Tendsto (fun R => w R / e R ^ 2) atTop (𝓝 0))
    (hlim : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun R => b R ^ 2 * a R s) atTop (𝓝 (s ^ (2 * Δ / (3 - 2 * Δ)) * q)))
    (hbd : ∀ᶠ R in atTop, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b R ^ 2 * a R s ∧ b R ^ 2 * a R s ≤ K) :
    Tendsto P atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) :=
  thm_5_6_pressure_limit_proof hΔ0 hΔ hC hmeas hlow hup heps hv hw hlim hbd

end RandomFieldIsing
