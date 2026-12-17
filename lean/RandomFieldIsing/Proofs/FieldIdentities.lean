-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Finite identities for site-dependent fields

* The oscillation `D(F, B)` does not depend on the fields on `B`: on configurations whose spins
  on `B` are all equal, the field term on `B` is a constant, which cancels in the mean.
* Adding fields `g` on a set `T` reweights the Gibbs measure by `∏_{v∈T} (1 + σ_v tanh g_v)`,
  since `exp (x s) = cosh x (1 + s tanh x)` for `s = ±1`; the `cosh` factors cancel.
* The single-site partition ratio `Z(h_i = x) / Z(h_i = 0) = cosh x (1 + m tanh x)`.
* Pinning the spins of `U` to `b` moves a mean by `Cov(G, 1_{U b}) / μ(U b)`.
-/

@[expose] public section

namespace RandomFieldIsing

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## General facts about weights and means -/

omit [DecidableEq V] in
/-- The partition sum over a nonempty set of configurations is positive. -/
theorem fieldidentities_partitionOn_pos (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (hS : S.Nonempty) : 0 < partitionOn J h S :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hS

omit [DecidableEq V] in
/-- Changing the fields changes the energy by the field term of the difference. -/
theorem fieldidentities_energy_eq (J : V → V → ℝ) (h h' : V → ℝ) (σ : V → Bool) :
    energy J h σ = energy J h' σ + ∑ v, (h v - h' v) * spin σ v := by
  simp only [energy, sub_mul, Finset.sum_sub_distrib]
  ring

omit [DecidableEq V] in
/-- If the weights for `h` are a fixed nonzero multiple of those for `h'` on `S`, the means over
`S` agree (also when `S` is empty, both means being `0 / 0 = 0`). -/
theorem fieldidentities_meanOn_eq_of_weight_eq_mul (J : V → V → ℝ) (h h' : V → ℝ)
    (S : Finset (V → Bool)) (F : (V → Bool) → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hw : ∀ σ ∈ S, weight J h σ = c * weight J h' σ) :
    meanOn J h S F = meanOn J h' S F := by
  have e1 : ∑ σ ∈ S, F σ * weight J h σ = c * ∑ σ ∈ S, F σ * weight J h' σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hw σ hσ]
    ring
  have e2 : ∑ σ ∈ S, weight J h σ = c * ∑ σ ∈ S, weight J h' σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ hσ => hw σ hσ
  simp only [meanOn, partitionOn]
  rw [e1, e2, mul_div_mul_left _ _ hc]

omit [DecidableEq V] in
/-- If the weights for `h` are `c · P σ` times those for `h'` on a nonempty `S`, with `c ≠ 0`,
then the mean of `F` for `h` is the ratio of the `h'`-means of `F P` and of `P`. -/
theorem fieldidentities_meanOn_reweight (J : V → V → ℝ) (h h' : V → ℝ)
    (S : Finset (V → Bool)) (hS : S.Nonempty) (F P : (V → Bool) → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hw : ∀ σ ∈ S, weight J h σ = c * (P σ * weight J h' σ)) :
    meanOn J h S F = meanOn J h' S (fun σ => F σ * P σ) / meanOn J h' S P := by
  have hZ : partitionOn J h' S ≠ 0 := (fieldidentities_partitionOn_pos J h' S hS).ne'
  have e1 : ∑ σ ∈ S, F σ * weight J h σ = c * ∑ σ ∈ S, F σ * P σ * weight J h' σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hw σ hσ]
    ring
  have e2 : partitionOn J h S = c * ∑ σ ∈ S, P σ * weight J h' σ := by
    rw [partitionOn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ hσ => hw σ hσ
  simp only [meanOn]
  rw [e1, e2, mul_div_mul_left _ _ hc, div_div_div_cancel_right₀ hZ]

omit [Fintype V] [DecidableEq V] in
/-- For a spin `s = ±1`, `exp (x s) = cosh x (1 + s tanh x)`. -/
theorem fieldidentities_exp_mul_spin (x : ℝ) (σ : V → Bool) (v : V) :
    Real.exp (x * spin σ v) = Real.cosh x * (1 + spin σ v * Real.tanh x) := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  unfold spin
  split_ifs
  · rw [mul_one, one_mul, mul_add, mul_one, mul_div_cancel₀ _ hc, Real.cosh_add_sinh]
  · rw [mul_neg_one, neg_one_mul, ← sub_eq_add_neg, mul_sub, mul_one, mul_div_cancel₀ _ hc,
      Real.cosh_sub_sinh]

/-! ## The oscillation does not depend on the fields on `B` -/

omit [DecidableEq V] in
/-- On configurations whose spins on `B` all equal `b`, the field term of a field difference
supported on `B` is a constant. -/
theorem fieldidentities_field_term_pinned (h h' : V → ℝ) (B : Finset V) (b : Bool)
    (hh : ∀ v, v ∉ B → h v = h' v) (σ : V → Bool) (hσ : ∀ v ∈ B, σ v = b) :
    ∑ v, (h v - h' v) * spin σ v = ∑ v ∈ B, (h v - h' v) * (if b then 1 else -1) := by
  have hsplit : ∑ v, (h v - h' v) * spin σ v = ∑ v ∈ B, (h v - h' v) * spin σ v := by
    symm
    apply Finset.sum_subset (Finset.subset_univ B)
    intro v _ hv
    rw [hh v hv, sub_self, zero_mul]
  rw [hsplit]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [spin, hσ v hv]

/-- The means with all spins of `B` pinned to `b` do not depend on the fields on `B`. -/
theorem fieldidentities_meanOn_pinOn_indep (J : V → V → ℝ) (h h' : V → ℝ)
    (S : Finset (V → Bool)) (F : (V → Bool) → ℝ) (B : Finset V) (b : Bool)
    (hh : ∀ v, v ∉ B → h v = h' v) :
    meanOn J h (pinOn S B b) F = meanOn J h' (pinOn S B b) F := by
  refine fieldidentities_meanOn_eq_of_weight_eq_mul J h h' (pinOn S B b) F
    (Real.exp (∑ v ∈ B, (h v - h' v) * (if b then 1 else -1))) (Real.exp_pos _).ne' ?_
  intro σ hσ
  have hpin : ∀ v ∈ B, σ v = b := (Finset.mem_filter.mp hσ).2
  rw [weight, weight, fieldidentities_energy_eq J h h' σ,
    fieldidentities_field_term_pinned h h' B b hh σ hpin, Real.exp_add, mul_comm]

/-- `D(F, B)` is independent of the fields on `B`. -/
theorem osc_indep_fields_on_B_proof (J : V → V → ℝ) (h h' : V → ℝ) (S : Finset (V → Bool))
    (F : (V → Bool) → ℝ) (B : Finset V) (hh : ∀ v, v ∉ B → h v = h' v) :
    osc J h S F B = osc J h' S F B := by
  rw [osc, osc, fieldidentities_meanOn_pinOn_indep J h h' S F B true hh,
    fieldidentities_meanOn_pinOn_indep J h h' S F B false hh]

/-! ## The `tanh` representation of added fields -/

/-- Adding fields `g` on `T` multiplies the weight by `∏_{v∈T} cosh g_v (1 + σ_v tanh g_v)`. -/
theorem fieldidentities_weight_add_on (J : V → V → ℝ) (h₀ g : V → ℝ) (T : Finset V)
    (σ : V → Bool) :
    weight J (fun v => h₀ v + if v ∈ T then g v else 0) σ =
      (∏ v ∈ T, Real.cosh (g v)) *
        ((∏ v ∈ T, (1 + spin σ v * Real.tanh (g v))) * weight J h₀ σ) := by
  have hsum : ∑ v, ((h₀ v + if v ∈ T then g v else 0) - h₀ v) * spin σ v =
      ∑ v ∈ T, g v * spin σ v := by
    simp only [add_sub_cancel_left, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [weight, weight, fieldidentities_energy_eq J _ h₀ σ, hsum, Real.exp_add, Real.exp_sum]
  simp only [fieldidentities_exp_mul_spin, Finset.prod_mul_distrib]
  ring

/-- Adding fields `g` on `T` gives the mean
`μ₀[F ∏_{i∈T}(1 + σ_i tanh g_i)] / μ₀[∏_{i∈T}(1 + σ_i tanh g_i)]`. -/
theorem tanh_representation_proof (J : V → V → ℝ) (h₀ g : V → ℝ) (T : Finset V)
    (S : Finset (V → Bool)) (hS : S.Nonempty) (F : (V → Bool) → ℝ) :
    meanOn J (fun v => h₀ v + if v ∈ T then g v else 0) S F =
      meanOn J h₀ S (fun σ => F σ * ∏ v ∈ T, (1 + spin σ v * Real.tanh (g v))) /
        meanOn J h₀ S (fun σ => ∏ v ∈ T, (1 + spin σ v * Real.tanh (g v))) := by
  have hc : (∏ v ∈ T, Real.cosh (g v)) ≠ 0 :=
    (Finset.prod_pos fun v _ => Real.cosh_pos (g v)).ne'
  exact fieldidentities_meanOn_reweight J _ h₀ S hS F
    (fun σ => ∏ v ∈ T, (1 + spin σ v * Real.tanh (g v))) _ hc
    (fun σ _ => fieldidentities_weight_add_on J h₀ g T σ)

/-! ## The single-site partition ratio -/

/-- Setting the field at `i` to `x` instead of `0` multiplies the weight by
`cosh x (1 + σ_i tanh x)`. -/
theorem fieldidentities_weight_update (J : V → V → ℝ) (h : V → ℝ) (i : V) (x : ℝ)
    (σ : V → Bool) :
    weight J (Function.update h i x) σ =
      Real.cosh x * ((1 + spin σ i * Real.tanh x) * weight J (Function.update h i 0) σ) := by
  have hsum : ∑ v, (Function.update h i x v - Function.update h i 0 v) * spin σ v =
      x * spin σ i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro v _ hv
      rw [Function.update_of_ne hv, Function.update_of_ne hv, sub_self, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [weight, weight, fieldidentities_energy_eq J _ (Function.update h i 0) σ, hsum,
    Real.exp_add, fieldidentities_exp_mul_spin]
  ring

/-- `Z(h_i = x) / Z(h_i = 0) = cosh x (1 + m tanh x)`, with `m` the mean of `σ_i` when the field
at `i` is zero. -/
theorem thm_5_6_single_site_ratio_proof (J : V → V → ℝ) (h : V → ℝ)
    (S : Finset (V → Bool)) (hS : S.Nonempty) (i : V) (x : ℝ) :
    partitionOn J (Function.update h i x) S / partitionOn J (Function.update h i 0) S =
      Real.cosh x * (1 + meanOn J (Function.update h i 0) S (fun σ => spin σ i) * Real.tanh x) := by
  have hZ : partitionOn J (Function.update h i 0) S ≠ 0 :=
    (fieldidentities_partitionOn_pos J _ S hS).ne'
  have e : partitionOn J (Function.update h i x) S =
      Real.cosh x * (partitionOn J (Function.update h i 0) S +
        Real.tanh x * ∑ σ ∈ S, spin σ i * weight J (Function.update h i 0) σ) := by
    simp only [partitionOn, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [fieldidentities_weight_update]
    ring
  rw [e, meanOn]
  field_simp

/-! ## Pinned means -/

/-- The mean of an indicator times `G` is the restricted sum over the pinned set. -/
theorem fieldidentities_sum_indicator (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (U : Finset V) (b : Bool) (G : (V → Bool) → ℝ) :
    ∑ σ ∈ S, G σ * (if ∀ v ∈ U, σ v = b then 1 else 0) * weight J h σ =
      ∑ σ ∈ pinOn S U b, G σ * weight J h σ := by
  rw [pinOn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> ring

/-- Pinning the spins of `U` to `b` moves the mean of `G` by `Cov(G, 1_{U b}) / μ(U b)`. -/
theorem pinned_mean_sub_mean_proof (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (U : Finset V) (b : Bool) (hS : (pinOn S U b).Nonempty) (G : (V → Bool) → ℝ) :
    meanOn J h (pinOn S U b) G - meanOn J h S G =
      covOn J h S G (fun σ => if ∀ v ∈ U, σ v = b then 1 else 0) /
        meanOn J h S (fun σ => if ∀ v ∈ U, σ v = b then 1 else 0) := by
  have hSne : S.Nonempty := hS.mono (Finset.filter_subset _ S)
  have hZp : partitionOn J h (pinOn S U b) ≠ 0 :=
    (fieldidentities_partitionOn_pos J h _ hS).ne'
  have hZ : partitionOn J h S ≠ 0 := (fieldidentities_partitionOn_pos J h S hSne).ne'
  have e1 : meanOn J h S (fun σ => if ∀ v ∈ U, σ v = b then 1 else 0) =
      partitionOn J h (pinOn S U b) / partitionOn J h S := by
    have := fieldidentities_sum_indicator J h S U b (fun _ => 1)
    simp only [one_mul] at this
    simp only [meanOn, this, partitionOn]
  have e2 : meanOn J h S (fun σ => G σ * if ∀ v ∈ U, σ v = b then 1 else 0) =
      (∑ σ ∈ pinOn S U b, G σ * weight J h σ) / partitionOn J h S := by
    rw [meanOn, fieldidentities_sum_indicator]
  rw [covOn, e1, e2, meanOn, meanOn]
  field_simp

end RandomFieldIsing
