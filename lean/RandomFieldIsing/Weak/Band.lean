-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Mean
public import RandomFieldIsing.Field.Average
public import RandomFieldIsing.Lattice.Averages

/-!
# The averaged field derivative in infinite volume

Paper, (5): the sum over `i ∈ P` of the mean covariances of `F` with `σ_i` is at most a constant times
`√|P| / ε` times the mean range of `F` over a set that contains `P`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- A symmetric law of second moment one is not a point mass. -/
theorem singleton_lt_one_of_symmetric (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) (a : ℝ) : ν {a} < 1 := by
  refine lt_of_le_of_ne prob_le_one fun h1 => ?_
  have h2 : ν {-a} = 1 := by
    have h3 : (fun x : ℝ => -x) ⁻¹' {-a} = {a} := by ext x; simp
    rw [← hsymm, Measure.map_apply measurable_neg (measurableSet_singleton _), h3, h1]
  have ha : a = 0 := by
    by_contra hne
    have hdisj : Disjoint ({a} : Set ℝ) {-a} := by
      rw [Set.disjoint_singleton]
      intro h
      exact hne (by linarith)
    have h4 := measure_union hdisj (measurableSet_singleton (-a)) (μ := ν)
    rw [h1, h2] at h4
    have h5 : ν ({a} ∪ {-a}) ≤ 1 := prob_le_one
    rw [h4] at h5
    norm_num at h5
  have h6 : ∀ᵐ x ∂ν, x = 0 := by
    rw [ha] at h1
    have h7 := (prob_compl_eq_zero_iff (μ := ν) (measurableSet_singleton (0 : ℝ))).mpr h1
    rw [ae_iff]
    exact h7
  have h8 : ∫ x, x ^ 2 ∂ν = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [h6] with x hx
    rw [hx]; norm_num
  rw [hvar] at h8
  exact one_ne_zero h8

/-- A constant factor of the observable. -/
theorem boxRange_const_mul (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (B : Set Site) (c : ℝ)
    (F : (Site → Bool) → ℝ) : boxRange β Λ g B (fun σ => c * F σ) = c * boxRange β Λ g B F := by
  rw [boxRange, boxRange, boxPin, boxPin, pinMean_const_mul, pinMean_const_mul, mul_sub]
  rfl

/-- The covariance with a spin is at most the range over this spin. -/
theorem boxCov_spin_le_range {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (i : Site)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) :
    boxCov β Λ g F (fun σ => spin (σ i)) ≤ boxRange β Λ g {i} F := by
  have h1 := abs_boxCov_le_range_mul hβ Λ g hF (dependsOn_spin i)
  have h2 := boxCov_spin_le hβ Λ g i i
  rw [pair_self hβ] at h2
  have h3 : √(boxCov β Λ g (fun σ => spin (σ i)) fun σ => spin (σ i)) ≤ 1 := Real.sqrt_le_one.mpr h2
  exact (le_abs_self _).trans (h1.trans (mul_le_of_le_one_right (boxRange_nonneg hβ Λ g _ hF) h3))

/-- **The band estimate** (paper, (6)) for fields `ε g x` on `P ⊆ Q`, in infinite volume. -/
theorem exists_band {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (P Q : Finset Site) (m a : Site → ℝ)
      (F : (Site → Bool) → ℝ), P ⊆ Q → (∀ x ∈ P, m x = 0 ∧ a x = ε) → IsLocal F → Monotone F →
      c * ε * ∑ i ∈ P, meanCovar β ν m a F (fun σ => spin (σ i)) ≤ √P.card * meanRange β ν m a Q F := by
  obtain ⟨c, hc, h⟩ := exists_mul_sum_integral_boxRange_le ν hν (βmax := β) one_pos
  refine ⟨c, hc, fun ε hε0 hε1 P Q m a F hPQ hfield hF hmono => ?_⟩
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  have hbox : ∀ Λ : Finset Site, Q ⊆ Λ →
      c * ε * ∑ i ∈ P, ∫ g, boxCov β Λ (mixedField m a g) F (fun σ => spin (σ i)) ∂fieldLaw ν
        ≤ √P.card * ∫ g, boxRange β Λ (mixedField m a g) Q F ∂fieldLaw ν := by
    intro Λ hQ
    have hcovint : ∀ i : Site, Integrable (fun g : Site → ℝ =>
        boxCov β Λ (mixedField m a g) F fun σ => spin (σ i)) (fieldLaw ν) := fun i =>
      integrable_of_continuous_bounded ν ((continuous_boxCov β Λ F _).comp (continuous_mixedField m a))
        fun g => abs_boxCov_le β Λ _ hM fun σ => (abs_spin (σ i)).le
    have hranint : ∀ i : Site, Integrable (fun g : Site → ℝ =>
        boxRange β Λ (mixedField m a g) {i} F) (fieldLaw ν) := fun i => by
      have h1 : Integrable (fun g : Site → ℝ =>
          boxRange β Λ (mixedField m a g) (({i} : Finset Site) : Set Site) F) (fieldLaw ν) :=
        integrable_of_continuous_bounded ν
          ((continuous_boxRange β Λ {i} F).comp (continuous_mixedField m a))
          fun g => abs_boxRange_le hβ Λ (mixedField m a g) _ hM
      simpa only [Finset.coe_singleton] using h1
    -- the normalized observable
    set q := (M + 1)⁻¹ with hq
    have hq0 : 0 < q := by positivity
    have h1 := h β ⟨hβ, le_rfl⟩ ε ⟨hε0, hε1⟩ Λ P Q m a (fun σ => q * F σ) hPQ hQ hfield
      (fun σ τ hστ => mul_le_mul_of_nonneg_left (hmono hστ) hq0.le) fun σ => by
        rw [abs_mul, abs_of_pos hq0, hq, inv_mul_le_iff₀ (by positivity), mul_one]
        exact (hM σ).trans (by linarith)
    simp only [boxRange_const_mul, integral_const_mul] at h1
    rw [← Finset.mul_sum] at h1
    have h2 : c * ε * ∑ i ∈ P, ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν
        ≤ √P.card * ∫ g, boxRange β Λ (mixedField m a g) Q F ∂fieldLaw ν := by
      refine le_of_mul_le_mul_left ?_ hq0
      calc _ = c * ε * (q * ∑ i ∈ P, ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)) h2
    exact integral_mono (hcovint i) (hranint i) fun g => boxCov_spin_le_range hβ Λ _ i hmono
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  refine le_of_tendsto_of_tendsto
    ((tendsto_finsetSum P fun i _ =>
      tendsto_integral_boxCov hβ hplus ν m a hF (isLocal_spin i)).const_mul _)
    ((tendsto_integral_boxRange hβ hplus ν m a Q hF).const_mul _) ?_
  filter_upwards [eventually_ge_atTop N] with n hn using hbox (cube n) (hN n hn)

end RandomFieldIsing
