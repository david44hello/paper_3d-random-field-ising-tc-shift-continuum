-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import RandomFieldIsing.Defs.Ghost
public import RandomFieldIsing.Proofs.CrossRatios
public import RandomFieldIsing.Proofs.RealAnalysis
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-graph odds of two sets of spins

On a ferromagnetic finite graph with fields and pins on `P`, take sets `U`, `W` of sites disjoint
from each other and from `P`, and let `p(a,b)` be the joint weight of the configurations equal to
`a` on `U`, to `b` on `W` and to the pins on `P`.

* Every `p(a,b)` is positive: the configuration equal to `a` on `U`, to `b` on `W` and to the
  pins elsewhere is allowed.
* The table `p` has monotone likelihood ratios, so every absolute log cross ratio and every
  absolute log ratio of conditional probabilities is at most twice the corner contrast `K`.
* The zero-field, unpinned correlation `ρ` of the two constant-assignment signs is below `1`,
  because the mixed constant assignments have positive weight.
* From `tanh(K/4) ≤ ρ`, the two-spin table gives `K ≤ 2 log((1+ρ)/(1-ρ))`, hence all the ratios
  above are at most `4 log((1+ρ)/(1-ρ))`.
-/

@[expose] public section

namespace RandomFieldIsing

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The configuration equal to `a` on `U`, to `b` on `W` off `U`, and to `τ` elsewhere. -/
def finitegraphodds_glue (U W : Finset V) (a b τ : V → Bool) : V → Bool :=
  fun v => if v ∈ U then a v else if v ∈ W then b v else τ v

/-- The glued configuration has the prescribed spins on `U`, `W` and `P` when these sets are
pairwise disjoint. -/
lemma finitegraphodds_glue_mem (P : Finset V) (τ : V → Bool) (U W : Finset V)
    (hUW : Disjoint U W) (hUP : Disjoint U P) (hWP : Disjoint W P) (a b : V → Bool) :
    finitegraphodds_glue U W a b τ ∈
      (pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a v) ∧ ∀ v ∈ W, σ v = b v := by
  simp only [Finset.mem_filter, pinnedTo, Finset.mem_univ, true_and, finitegraphodds_glue]
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [ite_eq_right (Finset.disjoint_right.mp hUP hv),
      ite_eq_right (Finset.disjoint_right.mp hWP hv)]
  · rw [ite_eq_left hv]
  · rw [ite_eq_right (Finset.disjoint_right.mp hUW hv), ite_eq_left hv]

/-- Every joint weight of two disjoint sets of spins, disjoint from the pins, is positive. -/
lemma finitegraphodds_pairWeight_pos (J : V → V → ℝ) (h : V → ℝ) (P : Finset V)
    (τ : V → Bool) (U W : Finset V) (hUW : Disjoint U W) (hUP : Disjoint U P)
    (hWP : Disjoint W P) (a b : V → Bool) : 0 < pairWeight J h P τ U W a b :=
  Finset.sum_pos (fun σ _ => Real.exp_pos (energy J h σ))
    ⟨_, finitegraphodds_glue_mem P τ U W hUW hUP hWP a b⟩

/-- The zero-field, unpinned correlation of the constant-assignment signs on two disjoint sets
is below `1`. -/
lemma finitegraphodds_ghost_lt_one (J : V → V → ℝ) (U W : Finset V) (hUW : Disjoint U W) :
    ghostCorrelation J U W < 1 := by
  have hq := finitegraphodds_pairWeight_pos J (fun _ => 0) ∅ (fun _ => true) U W hUW
    (Finset.disjoint_empty_right U) (Finset.disjoint_empty_right W)
  have h1 := hq (fun _ => true) (fun _ => true)
  have h2 := hq (fun _ => false) (fun _ => false)
  have h3 := hq (fun _ => true) (fun _ => false)
  have h4 := hq (fun _ => false) (fun _ => true)
  unfold ghostCorrelation
  rw [div_lt_one (by linarith)]
  linarith

/-- The joint weights of two sets of spins have monotone likelihood ratios in the pointwise
order of assignments. -/
lemma finitegraphodds_mlr {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ) (P : Finset V)
    (τ : V → Bool) (U W : Finset V) :
    ∀ a a' b b' : V → Bool, a' ≤ a → b' ≤ b →
      pairWeight J h P τ U W a b' * pairWeight J h P τ U W a' b ≤
        pairWeight J h P τ U W a b * pairWeight J h P τ U W a' b' :=
  fun a a' b b' ha hb =>
    lemma_3_2_monotone_odds_proof hJ h P τ U W a a' b b' (fun v _ => ha v) (fun v _ => hb v)

/-- Finite-graph odds. On a ferromagnetic finite graph with fields `h` and pins `τ` on `P`, take
sets `U`, `W` disjoint from each other and from `P`. Let `K` be the log cross ratio of the
constant assignments and `ρ` the zero-field correlation of the two constant-assignment signs.
If `tanh(K/4) ≤ ρ`, every absolute log cross ratio of the joint weights `p(a,b)`, and every
absolute log ratio of the conditional probabilities `p(a ∣ b) / p(a ∣ b')`, is at most
`4 log((1+ρ)/(1-ρ))`. -/
theorem lemma_3_2_proof {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ) (P : Finset V)
    (τ : V → Bool)
    (U W : Finset V) (hUW : Disjoint U W) (hUP : Disjoint U P) (hWP : Disjoint W P)
    (hDSS : Real.tanh (cornerContrast J h P τ U W / 4) ≤ ghostCorrelation J U W) :
    (∀ a a' b b' : V → Bool,
      |Real.log (pairWeight J h P τ U W a b * pairWeight J h P τ U W a' b' /
          (pairWeight J h P τ U W a b' * pairWeight J h P τ U W a' b))| ≤
        4 * Real.log ((1 + ghostCorrelation J U W) / (1 - ghostCorrelation J U W))) ∧
      ∀ a b b' : V → Bool,
        |Real.log ((pairWeight J h P τ U W a b / ∑ x, pairWeight J h P τ U W x b) /
            (pairWeight J h P τ U W a b' / ∑ x, pairWeight J h P τ U W x b'))| ≤
          4 * Real.log ((1 + ghostCorrelation J U W) / (1 - ghostCorrelation J U W)) := by
  obtain ⟨hcross, hcond⟩ := lemma_3_2_table_bridge_proof (pairWeight J h P τ U W)
    (finitegraphodds_pairWeight_pos J h P τ U W hUW hUP hWP) (finitegraphodds_mlr hJ h P τ U W)
  have hcross' : ∀ a a' b b' : V → Bool,
      |Real.log (pairWeight J h P τ U W a b * pairWeight J h P τ U W a' b' /
          (pairWeight J h P τ U W a b' * pairWeight J h P τ U W a' b))| ≤
        2 * cornerContrast J h P τ U W := hcross
  have hcond' : ∀ a b b' : V → Bool,
      |Real.log ((pairWeight J h P τ U W a b / ∑ x, pairWeight J h P τ U W x b) /
          (pairWeight J h P τ U W a b' / ∑ x, pairWeight J h P τ U W x b'))| ≤
        2 * cornerContrast J h P τ U W := hcond
  have hK0 : 0 ≤ cornerContrast J h P τ U W := by
    have := (abs_nonneg _).trans (hcross' ⊤ ⊤ ⊤ ⊤)
    linarith
  have hlog := (lemma_3_2_ghost_table_proof (cornerContrast J h P τ U W / 4) 0 0).2.2
    (ghostCorrelation J U W) (by linarith) hDSS (finitegraphodds_ghost_lt_one J U W hUW)
  refine ⟨fun a a' b b' => ?_, fun a b b' => ?_⟩
  · linarith [hcross' a a' b b']
  · linarith [hcond' a b b']

end RandomFieldIsing
