-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.GhostRatio
public import RandomFieldIsing.Lattice.CrossRatios
public import RandomFieldIsing.Field.Near

/-!
# Odds bounds from the zero-field ratio of two shells

Lemma 3.2 of the paper on the lattice.  `shellLog β Λ S₁ S₂` is the logarithm of the ratio of the partition functions of
`Λ` without external field, when the spins of `S₁` are plus and those of `S₂` are all plus or all minus.
-/

@[expose] public section

open MeasureTheory

namespace RandomFieldIsing

/-! ### Two pinned sets in a finite model -/

section Abstract

variable {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (g : V → ℝ) (s t : V → Prop) [DecidablePred s]
  [DecidablePred t]

/-- The weight of the configurations that are `a` on `s` and `c` on `t`. -/
private noncomputable def corner (a c : Bool) : ℝ :=
  ∑ σ, pinWeight (weight J g) {v | ¬ (¬ s v ∧ ¬ t v)} (fun v => if s v then a else c) σ

/-- The coupling of a vertex to the set `s`. -/
noncomputable def pull (s : V → Prop) [DecidablePred s] (u : V) : ℝ := ∑ v, if s v then J u v else 0

/-- The exponent of the pinned spins. -/
private noncomputable def cornerExponent (a c : Bool) : ℝ :=
  (1 / 2) * ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, ∑ v : {v // ¬ (¬ s v ∧ ¬ t v)}, J u v
      * (spin (if s u then a else c) * spin (if s v then a else c))
    + ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, g u * spin (if s u then a else c)

theorem sum_pinWeight_eq (hJ : ∀ u v, J u v = J v u) (r : V → Prop) [DecidablePred r] (η : V → Bool) :
    ∑ σ, pinWeight (weight J g) {v | ¬ r v} η σ
      = outerWeight r J g (fun v => η v)
        * partitionFn (fun u v : {v // r v} => J u v) (inducedField r J g fun v => η v) := by
  classical
  have hpin : ∀ σ : V → Bool, pinWeight (weight J g) {v | ¬ r v} η σ
      = weight J g σ * ((fun _ : {v // r v} → Bool => (1 : ℝ)) (fun v => σ v)
        * (fun ζ : {v // ¬ r v} → Bool => if ζ = (fun v : {v // ¬ r v} => η v) then (1 : ℝ) else 0) fun v => σ v) := by
    intro σ
    by_cases h : ∀ x ∈ {v | ¬ r v}, σ x = η x
    · rw [pinWeight_of_agree _ h]
      simp only [if_pos (show (fun v : {v // ¬ r v} => σ v) = fun v : {v // ¬ r v} => η v from funext fun v => h v v.2), mul_one]
    · rw [pinWeight_of_not _ h]
      have h1 : ¬ (fun v : {v // ¬ r v} => σ v) = fun v : {v // ¬ r v} => η v :=
        fun h2 => h fun x hx => congrFun h2 ⟨x, hx⟩
      simp only [if_neg h1, mul_zero]
  rw [Finset.sum_congr rfl fun σ _ => hpin σ, sum_weight_split r J hJ g (fun _ => 1)
      (fun ζ => if ζ = (fun v : {v // ¬ r v} => η v) then 1 else 0), Finset.sum_eq_single fun v : {v // ¬ r v} => η v]
  · simp only [if_true, one_mul, mul_one, partitionFn]
  · intro ζ _ hζ
    simp only [if_neg hζ, zero_mul, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable {J g s t}

/-- The weight of a corner is a partition function of the free spins. -/
private theorem corner_eq (hJ : ∀ u v, J u v = J v u) (hst : ∀ v, s v → ¬ t v) (a c : Bool) :
    corner J g s t a c = Real.exp (cornerExponent J g s t a c)
      * partitionFn (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v)
          fun u => g u + (spin a * pull J s u + spin c * pull J t u) := by
  rw [corner, sum_pinWeight_eq J g hJ fun v => ¬ s v ∧ ¬ t v]
  congr 2
  funext u
  rw [inducedField]
  congr 1
  have h1 : ∀ f : V → ℝ, ∑ v : {v // ¬ (¬ s v ∧ ¬ t v)}, f v = ∑ v, if ¬ (¬ s v ∧ ¬ t v) then f v else 0 := fun f => by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) f).symm
  rw [h1 fun v => J u v * spin (if s v then a else c), pull, pull, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hs : s v
  · simp only [hs, hst v hs, not_true_eq_false, false_and, not_false_eq_true, if_true, if_false, mul_zero, add_zero]
    ring
  · by_cases ht : t v
    · simp only [hs, ht, not_true_eq_false, and_false, not_false_eq_true, if_true, if_false, mul_zero, zero_add]
      ring
    · simp only [hs, ht, not_true_eq_false, and_self, not_false_eq_true, if_false, mul_zero, add_zero]

private theorem spin_values : spin true = 1 ∧ spin false = -1 := by simp [spin]

/-- Opposite corners have the same total exponent, because there is no bond between the two sets. -/
private theorem cornerExponent_cross (hsep : ∀ u v, s u → t v → J u v = 0) (hsep' : ∀ u v, t u → s v → J u v = 0) :
    cornerExponent J g s t true true + cornerExponent J g s t false false
      = cornerExponent J g s t true false + cornerExponent J g s t false true := by
  have h1 : ∀ v : {v // ¬ (¬ s v ∧ ¬ t v)}, ¬ s v → t v := fun v hv => by
    by_contra h2
    exact v.2 ⟨hv, h2⟩
  have hpair : ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, ∑ v : {v // ¬ (¬ s v ∧ ¬ t v)}, J u v
          * (spin (if s u then true else true) * spin (if s v then true else true))
        + ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, ∑ v : {v // ¬ (¬ s v ∧ ¬ t v)}, J u v
          * (spin (if s u then false else false) * spin (if s v then false else false))
      = ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, ∑ v : {v // ¬ (¬ s v ∧ ¬ t v)}, J u v
          * (spin (if s u then true else false) * spin (if s v then true else false))
        + ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, ∑ v : {v // ¬ (¬ s v ∧ ¬ t v)}, J u v
          * (spin (if s u then false else true) * spin (if s v then false else true)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : s u <;> by_cases hv : s v
    · simp only [hu, hv, if_true, spin_values.1, spin_values.2]
    · simp only [hsep u v hu (h1 v hv), zero_mul]
    · simp only [hsep' u v (h1 u hu) hv, zero_mul]
    · simp only [hu, hv, if_false, spin_values.1, spin_values.2]
      ring
  have hfield : ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, g u * spin (if s u then true else true)
        + ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, g u * spin (if s u then false else false)
      = ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, g u * spin (if s u then true else false)
        + ∑ u : {v // ¬ (¬ s v ∧ ¬ t v)}, g u * spin (if s u then false else true) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : s u <;> simp only [hu, if_true, if_false, spin_values.1, spin_values.2] <;> ring
  unfold cornerExponent
  linarith

/-- Without a field also neighbouring corners have the same exponent. -/
private theorem cornerExponent_zero (hsep : ∀ u v, s u → t v → J u v = 0) (hsep' : ∀ u v, t u → s v → J u v = 0) :
    cornerExponent J (fun _ => 0) s t true true = cornerExponent J (fun _ => 0) s t true false := by
  have h1 : ∀ v : {v // ¬ (¬ s v ∧ ¬ t v)}, ¬ s v → t v := fun v hv => by
    by_contra h2
    exact v.2 ⟨hv, h2⟩
  unfold cornerExponent
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : s u <;> by_cases hv : s v
  · simp only [hu, hv, if_true]
  · simp only [hsep u v hu (h1 v hv), zero_mul]
  · simp only [hsep' u v (h1 u hu) hv, zero_mul]
  · simp only [hu, hv, if_false, spin_values.1, spin_values.2]
    ring

/-- The logarithm of the zero-field ratio in the finite model. -/
private noncomputable def finiteLog (J : V → V → ℝ) (s t : V → Prop) [DecidablePred s] [DecidablePred t] : ℝ :=
  Real.log (partitionFn (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) fun u => pull J s u + pull J t u)
    - Real.log (partitionFn (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) fun u => pull J s u - pull J t u)

private theorem pull_nonneg (hJ0 : ∀ u v, 0 ≤ J u v) (u : V) : 0 ≤ pull J s u :=
  Finset.sum_nonneg fun v _ => by split_ifs <;> [exact hJ0 u v; exact le_rfl]

private theorem corner_cross_le (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v)
    (hst : ∀ v, s v → ¬ t v) (hsep : ∀ u v, s u → t v → J u v = 0) (hsep' : ∀ u v, t u → s v → J u v = 0) {b : ℝ}
    (hb : finiteLog J s t ≤ b) :
    corner J g s t true true * corner J g s t false false
      ≤ Real.exp (2 * b) * (corner J g s t true false * corner J g s t false true) := by
  have hcross := partitionFn_cross_le (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) (fun u v => hJ u v) (fun u => hJ' u)
    (fun u v => hJ0 u v) (fun u => g u) (fun u => pull J s u) (fun u => pull J t u) (fun u => pull_nonneg hJ0 u)
    fun u => pull_nonneg hJ0 u
  have hexp := congrArg Real.exp (cornerExponent_cross (g := g) hsep hsep')
  rw [Real.exp_add, Real.exp_add] at hexp
  rw [corner_eq hJ hst, corner_eq hJ hst, corner_eq hJ hst, corner_eq hJ hst]
  simp only [spin_values.1, spin_values.2]
  have e11 : (fun u : {v // ¬ s v ∧ ¬ t v} => g u + (1 * pull J s u + 1 * pull J t u))
      = fun u : {v // ¬ s v ∧ ¬ t v} => g u + (pull J s u + pull J t u) := funext fun u => by ring
  have e10 : (fun u : {v // ¬ s v ∧ ¬ t v} => g u + (1 * pull J s u + -1 * pull J t u))
      = fun u : {v // ¬ s v ∧ ¬ t v} => g u + (pull J s u - pull J t u) := funext fun u => by ring
  have e01 : (fun u : {v // ¬ s v ∧ ¬ t v} => g u + (-1 * pull J s u + 1 * pull J t u))
      = fun u : {v // ¬ s v ∧ ¬ t v} => g u - (pull J s u - pull J t u) := funext fun u => by ring
  have e00 : (fun u : {v // ¬ s v ∧ ¬ t v} => g u + (-1 * pull J s u + -1 * pull J t u))
      = fun u : {v // ¬ s v ∧ ¬ t v} => g u - (pull J s u + pull J t u) := funext fun u => by ring
  rw [e11, e10, e01, e00]
  rw [finiteLog] at hb
  have hP := partitionFn_pos (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) fun u => pull J s u + pull J t u
  have hQ := partitionFn_pos (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) fun u => pull J s u - pull J t u
  have hB := partitionFn_pos (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) fun u => g u + (pull J s u - pull J t u)
  have hC := partitionFn_pos (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) fun u => g u - (pull J s u - pull J t u)
  generalize partitionFn (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) (fun u => pull J s u + pull J t u) = P at *
  generalize partitionFn (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) (fun u => pull J s u - pull J t u) = Q at *
  generalize partitionFn (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) (fun u => g u + (pull J s u - pull J t u)) = B at *
  generalize partitionFn (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) (fun u => g u - (pull J s u - pull J t u)) = C at *
  generalize partitionFn (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) (fun u => g u + (pull J s u + pull J t u)) = A at *
  generalize partitionFn (fun u v : {v // ¬ s v ∧ ¬ t v} => J u v) (fun u => g u - (pull J s u + pull J t u)) = D at *
  have hPQ : P ≤ Real.exp b * Q := by
    have h1 : Real.log P ≤ b + Real.log Q := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_add, Real.exp_log hP, Real.exp_log hQ] at h2
  have h3 : A * D ≤ Real.exp (2 * b) * (B * C) := by
    have h4 : A * D * Q ^ 2 ≤ Real.exp (2 * b) * (B * C) * Q ^ 2 := by
      calc A * D * Q ^ 2 ≤ P ^ 2 * (B * C) := hcross
        _ ≤ (Real.exp b * Q) ^ 2 * (B * C) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP.le hPQ 2) (mul_pos hB hC).le
        _ = _ := by rw [two_mul, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hE := mul_pos (Real.exp_pos (cornerExponent J g s t true false)) (Real.exp_pos (cornerExponent J g s t false true))
  calc _ = Real.exp (cornerExponent J g s t true true) * Real.exp (cornerExponent J g s t false false) * (A * D) := by ring
    _ ≤ Real.exp (cornerExponent J g s t true false) * Real.exp (cornerExponent J g s t false true)
        * (Real.exp (2 * b) * (B * C)) := by
        rw [hexp]
        exact mul_le_mul_of_nonneg_left h3 hE.le
    _ = _ := by ring

/-- An assignment of the two sets. -/
private def joinPins (s t : V → Prop) [DecidablePred s] [DecidablePred t] (i : {v // s v} → Bool)
    (j : {v // t v} → Bool) (v : V) : Bool :=
  if h : s v then i ⟨v, h⟩ else if h' : t v then j ⟨v, h'⟩ else true

/-- The joint weight of the assignments of the two sets. -/
private noncomputable def pairWeight (J : V → V → ℝ) (g : V → ℝ) (s t : V → Prop) [DecidablePred s]
    [DecidablePred t] (i : {v // s v} → Bool) (j : {v // t v} → Bool) : ℝ :=
  ∑ σ, pinWeight (weight J g) {v | ¬ (¬ s v ∧ ¬ t v)} (joinPins s t i j) σ

private theorem isJointWeight_pairWeight (hw : IsSpinWeight (weight J g)) : IsJointWeight (pairWeight J g s t) where
  pos i j := sum_pinWeight_pos hw _ _
  super i i' j j' := by
    refine four_functions_theorem_univ _ _ _ _ (fun σ => pinWeight_nonneg hw _ _ σ)
      (fun σ => pinWeight_nonneg hw _ _ σ) (fun σ => pinWeight_nonneg hw _ _ σ)
      (fun σ => pinWeight_nonneg hw _ _ σ) fun a c => ?_
    by_cases ha : ∀ x ∈ {v | ¬ (¬ s v ∧ ¬ t v)}, a x = joinPins s t i j x
    · by_cases hc : ∀ x ∈ {v | ¬ (¬ s v ∧ ¬ t v)}, c x = joinPins s t i' j' x
      · rw [pinWeight_of_agree _ ha, pinWeight_of_agree _ hc, pinWeight_of_agree, pinWeight_of_agree]
        · exact hw.super a c
        · intro x hx
          rw [Pi.sup_apply, ha x hx, hc x hx]
          unfold joinPins
          split_ifs <;> simp
        · intro x hx
          rw [Pi.inf_apply, ha x hx, hc x hx]
          unfold joinPins
          split_ifs <;> simp
      · rw [pinWeight_of_not _ hc, mul_zero]
        exact mul_nonneg (pinWeight_nonneg hw _ _ _) (pinWeight_nonneg hw _ _ _)
    · rw [pinWeight_of_not _ ha, zero_mul]
      exact mul_nonneg (pinWeight_nonneg hw _ _ _) (pinWeight_nonneg hw _ _ _)

private theorem pairWeight_const (a c : Bool) :
    pairWeight J g s t (fun _ => a) (fun _ => c) = corner J g s t a c := by
  refine Finset.sum_congr rfl fun σ _ => pinWeight_congr _ (fun x hx => ?_) σ
  unfold joinPins
  by_cases hs : s x
  · simp only [hs, dite_true, if_true]
  · have ht : t x := by
      by_contra h
      exact hx ⟨hs, h⟩
    simp only [hs, ht, dite_true, dite_false, if_false]

/-- A sum over the configurations with the assignment `η` on `t`, split by the assignment of `s`. -/
private theorem sum_pinWeight_mul (hst : ∀ v, s v → ¬ t v) (η : V → Bool) (F : (V → Bool) → ℝ)
    (hF : ∀ σ τ : V → Bool, (∀ x, s x → σ x = τ x) → F σ = F τ) :
    ∑ σ, pinWeight (weight J g) {v | t v} η σ * F σ
      = ∑ i : {v // s v} → Bool, pairWeight J g s t i (fun v => η v) * F (joinPins s t i fun v => η v) := by
  classical
  have h1 : ∀ i : {v // s v} → Bool, pairWeight J g s t i (fun v => η v) * F (joinPins s t i fun v => η v)
      = ∑ σ, pinWeight (weight J g) {v | ¬ (¬ s v ∧ ¬ t v)} (joinPins s t i fun v => η v) σ * F σ := fun i => by
    rw [pairWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : ∀ x ∈ {v | ¬ (¬ s v ∧ ¬ t v)}, σ x = joinPins s t i (fun v => η v) x
    · rw [hF σ (joinPins s t i fun v => η v) fun x hx => h x fun h2 => h2.1 hx]
    · rw [pinWeight_of_not _ h, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single fun v : {v // s v} => σ v]
  · have hiff : (∀ x ∈ {v | t v}, σ x = η x) ↔ ∀ x ∈ {v | ¬ (¬ s v ∧ ¬ t v)},
        σ x = joinPins s t (fun v => σ v) (fun v => η v) x := by
      constructor
      · intro h x hx
        unfold joinPins
        by_cases hs : s x
        · simp only [hs, dite_true]
        · have ht : t x := by
            by_contra h2
            exact hx ⟨hs, h2⟩
          simp only [hs, ht, dite_true, dite_false]
          exact h x ht
      · intro h x hx
        have h2 := h x fun h3 => h3.2 hx
        have hs : ¬ s x := fun h3 => hst x h3 hx
        have hx' : t x := hx
        simpa only [joinPins, hs, hx', dite_true, dite_false] using h2
    by_cases h : ∀ x ∈ {v | t v}, σ x = η x
    · rw [pinWeight_of_agree _ h, pinWeight_of_agree _ (hiff.mp h)]
    · rw [pinWeight_of_not _ h, pinWeight_of_not _ fun h2 => h (hiff.mpr h2)]
  · intro i _ hi
    refine pinWeight_of_not _ fun h => hi (funext fun v => ?_)
    have h2 := h v fun h3 => h3.1 v.2
    simpa only [joinPins, v.2, dite_true] using h2.symm
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The conditional means of an observable of `s`, given two assignments of `t`. -/
private theorem pinMean_le_exp_mul (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v)
    (hw : IsSpinWeight (weight J g)) (hst : ∀ v, s v → ¬ t v) (hsep : ∀ u v, s u → t v → J u v = 0)
    (hsep' : ∀ u v, t u → s v → J u v = 0) {b : ℝ} (hb : finiteLog J s t ≤ b) (F : (V → Bool) → ℝ)
    (hF0 : ∀ σ, 0 ≤ F σ) (hF : ∀ σ τ : V → Bool, (∀ x, s x → σ x = τ x) → F σ = F τ) (η η' : V → Bool) :
    pinMean (weight J g) {v | t v} η F ≤ Real.exp (4 * b) * pinMean (weight J g) {v | t v} η' F := by
  have hjoint := isJointWeight_pairWeight (s := s) (t := t) hw
  have hcorner : pairWeight J g s t ⊤ ⊤ * pairWeight J g s t ⊥ ⊥
      ≤ Real.exp (2 * b) * (pairWeight J g s t ⊤ ⊥ * pairWeight J g s t ⊥ ⊤) := by
    have h := corner_cross_le (g := g) hJ hJ' hJ0 hst hsep hsep' hb
    rwa [← pairWeight_const, ← pairWeight_const, ← pairWeight_const, ← pairWeight_const] at h
  have hsum : ∀ ζ : V → Bool, pinMean (weight J g) {v | t v} ζ F
      = (∑ i, pairWeight J g s t i (fun v => ζ v) * F (joinPins s t i fun _ => true))
        / ∑ i, pairWeight J g s t i fun v => ζ v := fun ζ => by
    have h1 := sum_pinWeight_mul (J := J) (g := g) hst ζ F hF
    have h2 := sum_pinWeight_mul (J := J) (g := g) hst ζ (fun _ => 1) fun _ _ _ => rfl
    simp only [mul_one] at h2
    rw [pinMean, h1, h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF (joinPins s t i fun v => ζ v) (joinPins s t i fun _ => true) fun x hx => by
      simp only [joinPins, hx, dite_true]]
  have hpos : ∀ ζ : V → Bool, 0 < ∑ i, pairWeight J g s t i fun v => ζ v := fun ζ =>
    Finset.sum_pos (fun i _ => hjoint.pos i _) Finset.univ_nonempty
  rw [hsum, hsum, ← mul_div_assoc, div_le_div_iff₀ (hpos η) (hpos η'), Finset.sum_mul_sum, mul_assoc,
    Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i' _ => ?_
  have h := cross_le hjoint hcorner i i' (fun v => η v) fun v => η' v
  rw [show 2 * (2 * b) = 4 * b by ring] at h
  have h3 := mul_le_mul_of_nonneg_right h (hF0 (joinPins s t i fun _ => true))
  linarith

end Abstract

/-! ### The lattice -/

/-- The number of neighbours in `S`. -/
noncomputable def pinCount (S : Finset Site) (x : Site) : ℝ := ((neighbours x ∩ S).card : ℝ)

/-- `log (Z(S₁+, S₂+) / Z(S₁+, S₂-))` on `Λ`, without external field. -/
noncomputable def shellLog (β : ℝ) (Λ S₁ S₂ : Finset Site) : ℝ :=
  Real.log (partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => β * (pinCount S₁ u + pinCount S₂ u))
    - Real.log (partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => β * (pinCount S₁ u - pinCount S₂ u))

variable {β b : ℝ}

theorem partitionFn_relabel {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (e : V ≃ W)
    (J : V → V → ℝ) (J' : W → W → ℝ) (g : V → ℝ) (g' : W → ℝ) (hJ : ∀ u v, J u v = J' (e u) (e v))
    (hg : ∀ u, g u = g' (e u)) : partitionFn J g = partitionFn J' g' := by
  unfold partitionFn
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun σ => ?_
  have h1 : ∑ u, ∑ v, J' u v * (spin (σ (e.symm u)) * spin (σ (e.symm v)))
      = ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun v _ => by rw [hJ, e.symm_apply_apply, e.symm_apply_apply]
  have h2 : ∑ u, g' u * spin (σ (e.symm u)) = ∑ u, g u * spin (σ u) := by
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun u _ => by rw [hg, e.symm_apply_apply]
  have h3 : ∀ u, (Equiv.arrowCongr e (Equiv.refl Bool)) σ u = σ (e.symm u) := fun _ => rfl
  simp only [weight, interaction, h3, h1, h2]

theorem pull_coupling (β : ℝ) (Λ : Finset Site) (q : Site → Prop) [DecidablePred q] (u : Λ) :
    pull (fun u v : Λ => coupling β u v) (fun v : Λ => q v) u = β * ((neighbours u ∩ Λ.filter q).card : ℝ) := by
  have h1 : pull (fun u v : Λ => coupling β u v) (fun v : Λ => q v) u
      = ∑ v ∈ Λ, if q v then coupling β u v else 0 :=
    Finset.sum_coe_sort Λ fun v => if q v then coupling β u v else 0
  have h2 : ∀ v ∈ Λ, (if q v then coupling β u v else 0) = if q v ∧ Adjacent u v then β else 0 := fun v _ => by
    unfold coupling
    by_cases hq : q v <;> by_cases ha : Adjacent (u : Site) v <;> simp [hq, ha]
  have h3 : Λ.filter (fun v => q v ∧ Adjacent u v) = neighbours u ∩ Λ.filter q := by
    ext v
    rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_filter, mem_neighbours]
    tauto
  rw [h1, Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const, h3, nsmul_eq_mul, mul_comm]

/-- The finite ratio on the box is the ratio of the shell. -/
private theorem finiteLog_eq_shellLog (β : ℝ) (Λ I I' : Finset Site) :
    finiteLog (fun u v : Λ => coupling β u v) (fun v : Λ => (v : Site) ∈ I) (fun v : Λ => (v : Site) ∉ I')
      = shellLog β (Λ ∩ (I' \ I)) (Λ ∩ I) (Λ ∩ outerLayer I') := by
  let e : {v : Λ // ¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I'} ≃ (Λ ∩ (I' \ I) : Finset Site) :=
    { toFun := fun v => ⟨v, Finset.mem_inter.mpr ⟨v.1.2, Finset.mem_sdiff.mpr ⟨not_not.mp v.2.2, v.2.1⟩⟩⟩
      invFun := fun q => ⟨⟨q, (Finset.mem_inter.mp q.2).1⟩, (Finset.mem_sdiff.mp (Finset.mem_inter.mp q.2).2).2,
        not_not.mpr (Finset.mem_sdiff.mp (Finset.mem_inter.mp q.2).2).1⟩
      left_inv := fun v => rfl
      right_inv := fun q => rfl }
  have h1 : ∀ u : {v : Λ // ¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I'},
      pull (fun u v : Λ => coupling β u v) (fun v : Λ => (v : Site) ∈ I) u = β * pinCount (Λ ∩ I) (e u) := fun u => by
    rw [pull_coupling β Λ (fun v => v ∈ I), Finset.filter_mem_eq_inter]
    rfl
  have h2 : ∀ u : {v : Λ // ¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I'},
      pull (fun u v : Λ => coupling β u v) (fun v : Λ => (v : Site) ∉ I') u
        = β * pinCount (Λ ∩ outerLayer I') (e u) := fun u => by
    rw [pull_coupling β Λ (fun v => v ∉ I')]
    have h3 : neighbours (u : Site) ∩ Λ.filter (fun v => v ∉ I') = neighbours (u : Site) ∩ (Λ ∩ outerLayer I') := by
      ext v
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_inter, Finset.mem_inter, outerLayer, Finset.mem_sdiff,
        Finset.mem_biUnion]
      constructor
      · rintro ⟨h4, h5, h6⟩
        exact ⟨h4, h5, ⟨u, not_not.mp u.2.2, h4⟩, h6⟩
      · rintro ⟨h4, h5, -, h6⟩
        exact ⟨h4, h5, h6⟩
    rw [h3]
    rfl
  rw [finiteLog, shellLog]
  congr 2
  · exact partitionFn_relabel e _ _ _ _ (fun _ _ => rfl) fun u => by rw [h1, h2]; ring
  · exact partitionFn_relabel e _ _ _ _ (fun _ _ => rfl) fun u => by rw [h1, h2]; ring

/-- Neither a site of `I` nor one outside `I'` has a bond to the other set. -/
private theorem coupling_eq_zero {I I' : Finset Site} (hI : I ⊆ I')
    (hsep : ∀ x ∈ I, ∀ y ∈ outerLayer I', ¬ Adjacent x y) {x y : Site} (hx : x ∈ I) (hy : y ∉ I') :
    coupling β x y = 0 := by
  unfold coupling
  rw [if_neg fun h => hsep x hx y (Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨x, hI hx, mem_neighbours.mpr h⟩, hy⟩) h]

/-- Bounds between all conditional probabilities, given the spins outside `I'`, are an odds bound. -/
private theorem oddsBound_of_pinMean (hβ : 0 ≤ β) {B I' D : Finset Site} {M : ℝ} (hBI : B ⊆ I') (hD : Disjoint D I')
    (h : ∀ (Λ : Finset Site) (g : Site → ℝ) (τ : Site → Bool) (η η' : Λ → Bool), B ⊆ Λ →
      pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) {v : Λ | (v : Site) ∉ I'} η
          (fun σ => agreeOn (B : Set Site) τ (extend Λ σ))
        ≤ Real.exp M * pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) {v : Λ | (v : Site) ∉ I'} η'
          fun σ => agreeOn (B : Set Site) τ (extend Λ σ)) : OddsBound β B D M := by
  classical
  intro Λ D' g τ hD'D hBΛ hD'Λ
  have hw := isSpinWeight_box hβ Λ g
  have hBsub : B ⊆ Λ \ D' := fun x hx => Finset.mem_sdiff.mpr
    ⟨hBΛ hx, fun h1 => Finset.disjoint_left.mp hD (hD'D h1) (hBI hx)⟩
  have hbase : 0 < boxExpect β Λ g (agreeOn (B : Set Site) τ) :=
    boxExpect_agreeOn_pos β Λ g (fun x hx => hBΛ hx) τ
  have hcond : 0 < boxPin β Λ g (D' : Set Site) τ (agreeOn (B : Set Site) τ) := pinProb_pos hβ Λ D' g τ hBsub τ
  have hQP : (Subtype.val ⁻¹' (D' : Set Site) : Set Λ) ⊆ {v : Λ | (v : Site) ∉ I'} := fun v hv hvI =>
    Finset.disjoint_left.mp hD (hD'D hv) hvI
  have hcompare : ∀ P : Set Λ, P ⊆ {v : Λ | (v : Site) ∉ I'} → ∀ (η η' : Λ → Bool),
      pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) P η
          (fun σ => agreeOn (B : Set Site) τ (extend Λ σ))
        ≤ Real.exp M * pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) {v : Λ | (v : Site) ∉ I'} η'
          fun σ => agreeOn (B : Set Site) τ (extend Λ σ) := fun P hP η η' => by
    have h1 := pinMean_le_pinMean hw P η
      (F := fun σ => pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) {v : Λ | (v : Site) ∉ I'} σ
        fun σ => agreeOn (B : Set Site) τ (extend Λ σ)) (G := fun _ => _) fun σ _ => h Λ g τ σ η' hBΛ
    rwa [pinMean_tower hw hP, pinMean_const hw] at h1
  have hcompare' : ∀ P Q : Set Λ, P ⊆ {v : Λ | (v : Site) ∉ I'} → Q ⊆ {v : Λ | (v : Site) ∉ I'} → ∀ (η η' : Λ → Bool),
      pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) P η
          (fun σ => agreeOn (B : Set Site) τ (extend Λ σ))
        ≤ Real.exp M * pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) Q η'
          fun σ => agreeOn (B : Set Site) τ (extend Λ σ) := fun P Q hP hQ η η' => by
    have h1 := pinMean_le_pinMean hw Q η' (F := fun _ => _)
      (G := fun σ => Real.exp M * pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
        {v : Λ | (v : Site) ∉ I'} σ fun σ => agreeOn (B : Set Site) τ (extend Λ σ)) fun σ _ => hcompare P hP η σ
    rwa [pinMean_const hw, pinMean_const_mul, pinMean_tower hw hQ] at h1
  have hu := hcompare' _ ∅ hQP (Set.empty_subset _) (fun v => τ v) fun v => τ v
  have hl := hcompare' ∅ _ (Set.empty_subset _) hQP (fun v => τ v) fun v => τ v
  have hempty : pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) ∅ (fun v => τ v)
      (fun σ => agreeOn (B : Set Site) τ (extend Λ σ)) = boxExpect β Λ g (agreeOn (B : Set Site) τ) := by
    rw [pinMean_empty]
    rfl
  rw [hempty] at hu hl
  change boxPin β Λ g (D' : Set Site) τ (agreeOn (B : Set Site) τ) ≤ _ at hu
  change _ ≤ Real.exp M * boxPin β Λ g (D' : Set Site) τ (agreeOn (B : Set Site) τ) at hl
  have hlog : |Real.log (boxPin β Λ g (D' : Set Site) τ (agreeOn (B : Set Site) τ)
      / boxExpect β Λ g (agreeOn (B : Set Site) τ))| ≤ M := by
    have h1 := Real.log_le_log hcond hu
    have h2 := Real.log_le_log hbase hl
    rw [Real.log_mul (Real.exp_pos M).ne' hbase.ne', Real.log_exp] at h1
    rw [Real.log_mul (Real.exp_pos M).ne' hcond.ne', Real.log_exp] at h2
    rw [Real.log_div hcond.ne' hbase.ne', abs_le]
    constructor <;> linarith
  have hprod : (fun σ : Site → Bool => agreeOn (D' : Set Site) τ σ * agreeOn (B : Set Site) τ σ)
      = agreeOn ((B ∪ D' : Finset Site) : Set Site) τ := by
    funext σ
    rw [Finset.coe_union, agreeOn_union, mul_comm]
  have hpin : boxPin β Λ g (D' : Set Site) τ (agreeOn (B : Set Site) τ)
      = assignmentMass (boxLaw β Λ g : Measure (Site → Bool)) (B ∪ D') τ
        / assignmentMass (boxLaw β Λ g : Measure (Site → Bool)) D' τ := by
    rw [boxPin_eq_div hβ Λ g (fun x hx => hD'Λ hx) τ, hprod, boxExpect_agreeOn, boxExpect_agreeOn]
  simpa only [logOdds, hpin, boxExpect_agreeOn, div_div, mul_comm] using hlog

/-- **Lemma 3.2 on the lattice.**  If the zero-field ratios between `I` and the layer around `I'` are at most `b` in all
boxes, then the log odds between a set `B ⊆ I` and any set outside `I'` are at most `4 b`, in every box and every
field. -/
theorem oddsBound_of_shellLog (hβ : 0 ≤ β) {B I I' D : Finset Site} (hBI : B ⊆ I) (hI : I ⊆ I')
    (hsep : ∀ x ∈ I, ∀ y ∈ outerLayer I', ¬ Adjacent x y) (hD : Disjoint D I')
    (h : ∀ Λ : Finset Site, shellLog β (Λ ∩ (I' \ I)) (Λ ∩ I) (Λ ∩ outerLayer I') ≤ b) : OddsBound β B D (4 * b) := by
  classical
  refine oddsBound_of_pinMean hβ (hBI.trans hI) hD fun Λ g τ η η' hBΛ => ?_
  refine pinMean_le_exp_mul (s := fun v : Λ => (v : Site) ∈ I) (t := fun v : Λ => (v : Site) ∉ I')
    (fun u v => coupling_comm β u v) (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ u v)
    (isSpinWeight_box hβ Λ g) (fun v hv => not_not.mpr (hI hv)) (fun u v hu hv => coupling_eq_zero hI hsep hu hv)
    (fun u v hu hv => by rw [coupling_comm]; exact coupling_eq_zero hI hsep hv hu) ?_ _
    (fun σ => agreeOn_nonneg _ _ _) (fun σ σ' hσ => ?_) η η'
  · rw [finiteLog_eq_shellLog]
    exact h Λ
  · refine dependsOn_agreeOn (B : Set Site) τ fun x hx => ?_
    simp only [extend, dif_pos (hBΛ hx)]
    exact hσ ⟨x, hBΛ hx⟩ (hBI hx)

/-- The probability of an assignment of the pinned sites in a box is the weight of a corner. -/
private theorem boxExpect_agreeOn_corner (β : ℝ) (Λ I I' : Finset Site) (a c : Bool) :
    boxExpect β Λ (fun _ => 0) (agreeOn {x | x ∈ Λ ∧ ¬ (¬ x ∈ I ∧ ¬ x ∉ I')} fun x => if x ∈ I then a else c)
      = corner (fun u v : Λ => coupling β u v) (fun _ => 0) (fun v : Λ => (v : Site) ∈ I)
          (fun v : Λ => (v : Site) ∉ I') a c / partitionFn (fun u v : Λ => coupling β u v) fun _ => 0 := by
  classical
  rw [boxExpect, gibbsMean, corner]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff : (∀ x ∈ {v : Λ | ¬ (¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I')}, σ x = if (x : Site) ∈ I then a else c)
      ↔ ∀ x ∈ {x | x ∈ Λ ∧ ¬ (¬ x ∈ I ∧ ¬ x ∉ I')}, extend Λ σ x = if x ∈ I then a else c := by
    constructor
    · intro h x hx
      simp only [extend, dif_pos hx.1]
      exact h ⟨x, hx.1⟩ hx.2
    · intro h x hx
      have h1 := h x ⟨x.2, hx⟩
      simpa only [extend, x.2, dite_true] using h1
  by_cases h : ∀ x ∈ {v : Λ | ¬ (¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I')}, σ x = if (x : Site) ∈ I then a else c
  · rw [pinWeight_of_agree _ h, agreeOn_of_agree (hiff.mp h), mul_one]
  · rw [pinWeight_of_not _ h, agreeOn_of_not fun hh => h (hiff.mpr hh), mul_zero]

/-- Without a field an assignment and its opposite have the same probability. -/
private theorem boxExpect_agreeOn_flip (β : ℝ) (Λ : Finset Site) (S : Set Site) (hS : S ⊆ Λ) (τ : Site → Bool) :
    boxExpect β Λ (fun _ => 0) (agreeOn S fun x => !τ x) = boxExpect β Λ (fun _ => 0) (agreeOn S τ) := by
  classical
  have hflip : Function.Involutive (fun (σ : Λ → Bool) v => !σ v) := fun σ => by funext v; simp
  rw [boxExpect, boxExpect, gibbsMean, gibbsMean]
  congr 1
  rw [← Equiv.sum_comp hflip.toPerm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change weight (fun u v : Λ => coupling β u v) (fun _ => 0) (fun v => !σ v)
    * agreeOn S (fun x => !τ x) (extend Λ fun v => !σ v) = _
  have h1 := weight_flip (fun u v : Λ => coupling β u v) (fun _ => 0) σ
  simp only [neg_zero] at h1
  rw [h1]
  congr 1
  have hiff : (∀ x ∈ S, extend Λ (fun v => !σ v) x = !τ x) ↔ ∀ x ∈ S, extend Λ σ x = τ x := by
    refine forall₂_congr fun x hx => ?_
    have hx' : x ∈ Λ := hS hx
    simp only [extend, hx', dite_true]
    cases σ ⟨x, hx'⟩ <;> cases τ x <;> simp
  by_cases h : ∀ x ∈ S, extend Λ σ x = τ x
  · rw [agreeOn_of_agree h, agreeOn_of_agree (hiff.mpr h)]
  · rw [agreeOn_of_not h, agreeOn_of_not fun hh => h (hiff.mp hh)]

/-- At a coupling with odds bounds in all fields the ratio is bounded. -/
theorem shellLog_le_of_oddsBound (hβ : 0 ≤ β) {I I' : Finset Site} (hI : I ⊆ I')
    (hsep : ∀ x ∈ I, ∀ y ∈ outerLayer I', ¬ Adjacent x y) (h : OddsBound β I (outerLayer I') b) (Λ : Finset Site)
    (hΛ : I ⊆ Λ) :
    shellLog β (Λ ∩ (I' \ I)) I (Λ ∩ outerLayer I') ≤ 2 * b := by
  classical
  -- the box without the sites outside the layer
  set Ω := Λ ∩ (I' ∪ outerLayer I') with hΩ
  have hlayer : ∀ x ∈ outerLayer I', x ∉ I' := fun x hx => (Finset.mem_sdiff.mp hx).2
  have hIΩ : I ⊆ Ω := fun x hx => Finset.mem_inter.mpr ⟨hΛ hx, Finset.mem_union_left _ (hI hx)⟩
  have e1 : Ω ∩ (I' \ I) = Λ ∩ (I' \ I) := by
    ext x
    simp only [hΩ, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have e2 : Ω ∩ I = I := Finset.inter_eq_right.mpr hIΩ
  have e3 : Ω ∩ outerLayer I' = Λ ∩ outerLayer I' := by
    ext x
    simp only [hΩ, Finset.mem_inter, Finset.mem_union]
    tauto
  have hmain := finiteLog_eq_shellLog β Ω I I'
  rw [e1, e2, e3] at hmain
  rw [← hmain]
  set O := Λ ∩ outerLayer I' with hO
  have hOΩ : O ⊆ Ω := e3 ▸ Finset.inter_subset_left
  have hset : ((I ∪ O : Finset Site) : Set Site) = {x | x ∈ Ω ∧ ¬ (¬ x ∈ I ∧ ¬ x ∉ I')} := by
    ext x
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.mem_setOf_eq]
    constructor
    · rintro (hx | hx)
      · exact ⟨hIΩ hx, fun h1 => h1.1 hx⟩
      · exact ⟨hOΩ hx, fun h1 => h1.2 (hlayer x (Finset.mem_inter.mp hx).2)⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x ∈ I
      · exact Or.inl hx
      · have h3 : x ∉ I' := by
          by_contra h4
          exact h2 ⟨hx, not_not.mpr h4⟩
        obtain ⟨h4, h5⟩ := Finset.mem_inter.mp h1
        exact Or.inr (Finset.mem_inter.mpr ⟨h4, (Finset.mem_union.mp h5).resolve_left h3⟩)
  have hIO : ((I ∪ O : Finset Site) : Set Site) ⊆ Ω := fun x hx => by
    rw [hset] at hx
    exact hx.1
  set τ₁ : Site → Bool := fun x => if x ∈ I then true else true with hτ₁
  set τ₂ : Site → Bool := fun x => if x ∈ I then true else false with hτ₂
  have h1 := (abs_le.mp (h Ω O (fun _ => 0) τ₁ Finset.inter_subset_right hIΩ hOΩ)).2
  have h2 := (abs_le.mp (h Ω O (fun _ => 0) τ₂ Finset.inter_subset_right hIΩ hOΩ)).1
  simp only [logOdds, ← boxExpect_agreeOn] at h1 h2
  have hI12 : agreeOn (I : Set Site) τ₂ = agreeOn (I : Set Site) τ₁ := by
    have h3 : ∀ x ∈ (I : Set Site), τ₂ x = τ₁ x := fun x hx => by
      have hx' : x ∈ I := hx
      simp only [hτ₁, hτ₂, hx', if_true]
    funext σ
    by_cases h4 : ∀ x ∈ (I : Set Site), σ x = τ₁ x
    · rw [agreeOn_of_agree h4, agreeOn_of_agree fun x hx => (h4 x hx).trans (h3 x hx).symm]
    · rw [agreeOn_of_not h4, agreeOn_of_not fun h5 => h4 fun x hx => (h5 x hx).trans (h3 x hx)]
  have hO12 : boxExpect β Ω (fun _ => 0) (agreeOn (O : Set Site) τ₂)
      = boxExpect β Ω (fun _ => 0) (agreeOn (O : Set Site) τ₁) := by
    rw [← boxExpect_agreeOn_flip β Ω O (fun x hx => hOΩ hx) τ₁]
    congr 1
    have h3 : ∀ x ∈ (O : Set Site), τ₂ x = !τ₁ x := fun x hx => by
      have hx' : x ∉ I := fun h4 => hlayer x (Finset.mem_inter.mp hx).2 (hI h4)
      simp only [hτ₁, hτ₂, hx', if_false, Bool.not_true]
    funext σ
    by_cases h4 : ∀ x ∈ (O : Set Site), σ x = τ₂ x
    · rw [agreeOn_of_agree h4, agreeOn_of_agree fun x hx => (h4 x hx).trans (h3 x hx)]
    · rw [agreeOn_of_not h4, agreeOn_of_not fun h5 => h4 fun x hx => (h5 x hx).trans (h3 x hx).symm]
  rw [hI12, hO12, hset, boxExpect_agreeOn_corner] at h2
  rw [hset, boxExpect_agreeOn_corner] at h1
  have hJ : ∀ u v : Ω, coupling β u v = coupling β v u := fun u v => coupling_comm β u v
  have hst : ∀ v : Ω, (v : Site) ∈ I → ¬ (v : Site) ∉ I' := fun v hv => not_not.mpr (hI hv)
  have hp1 : 0 < boxExpect β Ω (fun _ => 0) (agreeOn (I : Set Site) τ₁) :=
    boxExpect_agreeOn_pos β Ω _ (fun x hx => hIΩ hx) _
  have hp2 : 0 < boxExpect β Ω (fun _ => 0) (agreeOn (O : Set Site) τ₁) :=
    boxExpect_agreeOn_pos β Ω _ (fun x hx => hOΩ hx) _
  have hZ := partitionFn_pos (fun u v : Ω => coupling β u v) fun _ => 0
  have hE := cornerExponent_zero (J := fun u v : Ω => coupling β u v) (s := fun v : Ω => (v : Site) ∈ I)
    (t := fun v : Ω => (v : Site) ∉ I') (fun u v hu hv => coupling_eq_zero hI hsep hu hv)
    fun u v hu hv => by rw [coupling_comm]; exact coupling_eq_zero hI hsep hv hu
  have f1 : (fun u : {v : Ω // ¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I'} =>
      (0 : ℝ) + (spin true * pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∈ I) u
        + spin true * pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∉ I') u))
      = fun u : {v : Ω // ¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I'} =>
        pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∈ I) u
        + pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∉ I') u :=
    funext fun u => by rw [spin_values.1]; ring
  have f2 : (fun u : {v : Ω // ¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I'} =>
      (0 : ℝ) + (spin true * pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∈ I) u
        + spin false * pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∉ I') u))
      = fun u : {v : Ω // ¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I'} =>
        pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∈ I) u
        - pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∉ I') u :=
    funext fun u => by rw [spin_values.1, spin_values.2]; ring
  rw [corner_eq hJ hst, f1] at h1
  rw [corner_eq hJ hst, f2, ← hE] at h2
  rw [finiteLog]
  have hz1 := partitionFn_pos (fun u v : {v : Ω // ¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I'} => coupling β u v)
    fun u => pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∈ I) u
      + pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∉ I') u
  have hz2 := partitionFn_pos (fun u v : {v : Ω // ¬ (v : Site) ∈ I ∧ ¬ (v : Site) ∉ I'} => coupling β u v)
    fun u => pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∈ I) u
      - pull (fun u v : Ω => coupling β u v) (fun v : Ω => (v : Site) ∉ I') u
  have hx := Real.exp_pos (cornerExponent (fun u v : Ω => coupling β u v) (fun _ => 0)
    (fun v : Ω => (v : Site) ∈ I) (fun v : Ω => (v : Site) ∉ I') true true)
  rw [Real.log_div (div_pos (mul_pos hx hz1) hZ).ne' (mul_pos hp1 hp2).ne', Real.log_div (mul_pos hx hz1).ne' hZ.ne',
    Real.log_mul hx.ne' hz1.ne'] at h1
  rw [Real.log_div (div_pos (mul_pos hx hz2) hZ).ne' (mul_pos hp1 hp2).ne', Real.log_div (mul_pos hx hz2).ne' hZ.ne',
    Real.log_mul hx.ne' hz2.ne'] at h2
  linarith

end RandomFieldIsing
