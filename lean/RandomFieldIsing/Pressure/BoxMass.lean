-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.Denominator

/-!
# The partition function of a finite box in a field

`boxMass β V S f` is the zero-field mean in the free box `V` of `∏_{i ∈ S} (1 + tanh (f i) σ_i)`.  The logarithm of the
partition function in the field `f` is its value without field, plus `∑ log cosh (f i)`, plus `log (boxMass β V V f)`
(`log_partitionFn_eq`).  One more site multiplies `boxMass` by `1 + tanh (f i) m`, where `m` is the mean of the spin at `i`
in the field on `S` (`boxMass_insert`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The zero-field mean in the free box `V` of `∏_{i ∈ S} (1 + tanh (f i) σ_i)`. -/
noncomputable def boxMass (β : ℝ) (V S : Finset Site) (f : Site → ℝ) : ℝ :=
  boxExpect β V (fun _ => 0) fun σ => ∏ i ∈ S, (1 + Real.tanh (f i) * spin (σ i))

theorem boxMass_empty (β : ℝ) (V : Finset Site) (f : Site → ℝ) : boxMass β V ∅ f = 1 := by
  simp only [boxMass, Finset.prod_empty]
  exact gibbsMean_const _ _ 1

theorem boxMass_congr (β : ℝ) (V : Finset Site) {S : Finset Site} {f f' : Site → ℝ} (h : ∀ i ∈ S, f i = f' i) :
    boxMass β V S f = boxMass β V S f' := by
  rw [boxMass, boxMass]
  refine congrArg _ (funext fun σ => Finset.prod_congr rfl fun i hi => by rw [h i hi])

/-- The mean of the exponential of the field is a product of `cosh` and `boxMass`. -/
theorem boxExpect_exp_eq (β : ℝ) (V S : Finset Site) (f : Site → ℝ) :
    boxExpect β V (fun _ => 0) (fun σ => Real.exp (∑ i ∈ S, f i * spin (σ i)))
      = (∏ i ∈ S, Real.cosh (f i)) * boxMass β V S f := by
  rw [boxMass, ← boxExpect_const_mul]
  exact congrArg _ (funext fun σ => exp_sum_eq_prod S f σ)

theorem boxMass_pos (β : ℝ) (V S : Finset Site) (f : Site → ℝ) : 0 < boxMass β V S f := by
  have hc : 0 < ∏ i ∈ S, Real.cosh (f i) := Finset.prod_pos fun i _ => Real.cosh_pos _
  have h : 0 < boxExpect β V (fun _ => 0) (fun σ => Real.exp (∑ i ∈ S, f i * spin (σ i))) := by
    rw [boxExpect, gibbsMean]
    exact div_pos (Finset.sum_pos (fun σ _ => mul_pos (weight_pos _ _ σ) (Real.exp_pos _)) Finset.univ_nonempty)
      (partitionFn_pos _ _)
  rw [boxExpect_exp_eq] at h
  exact (mul_pos_iff_of_pos_left hc).mp h

theorem boxMean_mul_boxMass (β : ℝ) {V S : Finset Site} (hS : S ⊆ V) (f : Site → ℝ) (i : Site) :
    boxMean β V (cutField S f) i * boxMass β V S f
      = boxExpect β V (fun _ => 0) fun σ => spin (σ i) * ∏ j ∈ S, (1 + Real.tanh (f j) * spin (σ j)) := by
  have hc : 0 < ∏ i ∈ S, Real.cosh (f i) := Finset.prod_pos fun i _ => Real.cosh_pos _
  have h := boxExpect_cutField β hS f fun σ => spin (σ i)
  rw [boxExpect_exp_eq] at h
  have h2 : (boxExpect β V (fun _ => 0) fun σ => spin (σ i) * Real.exp (∑ j ∈ S, f j * spin (σ j)))
      = (∏ i ∈ S, Real.cosh (f i))
        * boxExpect β V (fun _ => 0) fun σ => spin (σ i) * ∏ j ∈ S, (1 + Real.tanh (f j) * spin (σ j)) := by
    rw [← boxExpect_const_mul]
    refine congrArg _ (funext fun σ => ?_)
    rw [exp_sum_eq_prod]
    ring
  rw [h2] at h
  refine mul_left_cancel₀ hc.ne' ?_
  rw [← h, boxMean]
  ring

/-- **One more site.** -/
theorem boxMass_insert (β : ℝ) {V S : Finset Site} (hS : S ⊆ V) {i : Site} (hi : i ∉ S) (f : Site → ℝ) :
    boxMass β V (insert i S) f = boxMass β V S f * (1 + Real.tanh (f i) * boxMean β V (cutField S f) i) := by
  have h := boxMean_mul_boxMass β hS f i
  have h1 : boxMass β V (insert i S) f = boxMass β V S f + Real.tanh (f i)
      * boxExpect β V (fun _ => 0) fun σ => spin (σ i) * ∏ j ∈ S, (1 + Real.tanh (f j) * spin (σ j)) := by
    rw [boxMass, boxMass, ← boxExpect_const_mul, ← boxExpect_add]
    refine congrArg _ (funext fun σ => ?_)
    rw [Finset.prod_insert hi]
    ring
  rw [h1, ← h]
  ring

/-- **The partition function in a field.** -/
theorem log_partitionFn_eq (β : ℝ) (V : Finset Site) (f : Site → ℝ) :
    Real.log (partitionFn (fun u v : V => coupling β u v) fun u : V => f u)
      = Real.log (partitionFn (fun u v : V => coupling β u v) fun _ => 0) + ∑ i ∈ V, Real.log (Real.cosh (f i))
        + Real.log (boxMass β V V f) := by
  classical
  have hZ := partitionFn_pos (fun u v : V => coupling β u v) fun _ => 0
  have hc : 0 < ∏ i ∈ V, Real.cosh (f i) := Finset.prod_pos fun i _ => Real.cosh_pos _
  have h1 : ∀ σ : V → Bool, weight (fun u v : V => coupling β u v) (fun u : V => f u) σ
      = weight (fun u v : V => coupling β u v) (fun _ => 0) σ * Real.exp (∑ i ∈ V, f i * spin (extend V σ i)) := fun σ => by
    have h2 := weight_add_smul (fun u v : V => coupling β u v) (fun _ => 0) (fun u : V => f u) 1 σ
    have h3 : (fun v : V => (0 : ℝ) + 1 * f v) = fun v : V => f v := by
      funext v
      ring
    have h4 : linearSpin (fun u : V => f u) σ = ∑ i ∈ V, f i * spin (extend V σ i) := by
      rw [linearSpin, ← Finset.sum_coe_sort V]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [extend, dif_pos v.2]
    rw [h3, h4, one_mul] at h2
    exact h2
  have h5 : partitionFn (fun u v : V => coupling β u v) (fun u : V => f u)
      = partitionFn (fun u v : V => coupling β u v) (fun _ => 0) * ((∏ i ∈ V, Real.cosh (f i)) * boxMass β V V f) := by
    rw [← boxExpect_exp_eq, boxExpect, gibbsMean, mul_div_cancel₀ _ hZ.ne', partitionFn]
    exact Finset.sum_congr rfl fun σ _ => h1 σ
  rw [h5, Real.log_mul hZ.ne' (mul_pos hc (boxMass_pos β V V f)).ne', Real.log_mul hc.ne' (boxMass_pos β V V f).ne',
    Real.log_prod fun i _ => (Real.cosh_pos (f i)).ne']
  ring

theorem continuous_boxMass (β : ℝ) (V S : Finset Site) : Continuous fun f : Site → ℝ => boxMass β V S f := by
  simp only [boxMass, boxExpect, gibbsMean]
  exact (continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finset_prod _ fun i _ =>
    continuous_const.add ((field_tanh_continuous.comp (continuous_apply i)).mul continuous_const))).div_const _

/-- The factor of a new site stays away from zero. -/
theorem abs_tanh_mul_boxMean_le {β : ℝ} (hβ : 0 ≤ β) {V S : Finset Site} {i : Site} (hiV : i ∈ V) (hi : i ∉ S)
    (f : Site → ℝ) (t : ℝ) : |Real.tanh t * boxMean β V (cutField S f) i| ≤ Real.tanh (6 * β) := by
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one t).le).trans ?_
  exact abs_boxMean_le_tanh hβ hiV (by rw [cutField, if_neg hi])

/-- For a fixed box the logarithm of `boxMass` is bounded. -/
theorem exists_log_boxMass_bound {β : ℝ} (hβ : 0 ≤ β) (V : Finset Site) {S : Finset Site} (hS : S ⊆ V) :
    ∃ M : ℝ, ∀ f : Site → ℝ, |Real.log (boxMass β V S f)| ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun f => by rw [boxMass_empty, Real.log_one, abs_zero]⟩
  | insert i S hi ih =>
    have hSV := (Finset.subset_insert i S).trans hS
    have hiV := hS (Finset.mem_insert_self i S)
    obtain ⟨M, hM⟩ := ih hSV
    have hτ : Real.tanh (6 * β) < 1 := (abs_lt.mp (Real.abs_tanh_lt_one (6 * β))).2
    refine ⟨M + (Real.log 2 - Real.log (1 - Real.tanh (6 * β))), fun f => ?_⟩
    have hZ := boxMass_pos β V S f
    have h2 := hM f
    obtain ⟨h3, h4⟩ := abs_le.mp (abs_tanh_mul_boxMean_le hβ hiV hi f (f i))
    have hτ0 : 0 ≤ Real.tanh (6 * β) := (abs_nonneg _).trans (abs_tanh_mul_boxMean_le hβ hiV hi f (f i))
    rw [boxMass_insert β hSV hi f]
    generalize Real.tanh (f i) * boxMean β V (cutField S f) i = w at h3 h4 ⊢
    have hw0 : 0 < 1 - Real.tanh (6 * β) := by linarith
    have hw1 : 1 - Real.tanh (6 * β) ≤ 1 + w := by linarith
    have hw2 : 1 + w ≤ 2 := by linarith
    have hwpos : 0 < 1 + w := by linarith
    rw [Real.log_mul hZ.ne' hwpos.ne']
    refine (abs_add_le _ _).trans (add_le_add h2 ?_)
    have h5 := Real.log_le_log hw0 hw1
    have h6 := Real.log_le_log hwpos hw2
    have h7 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h8 : Real.log (1 - Real.tanh (6 * β)) ≤ 0 := Real.log_nonpos hw0.le (by linarith)
    rw [abs_le]
    constructor <;> linarith

end RandomFieldIsing
