-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Band
public import RandomFieldIsing.Weak.BlockTilt

/-!
# Means over the fields of ranges and covariances in a finite box

`boxMeanRange` and `boxMeanCovar` are the means over the random fields of the range of `F` over the spins of `B` and of
the covariance of `F` and `G`, for the model in a finite box `Λ`.  Every increasing function on spin configurations is
bounded, so all means exist.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The mean over the fields of the range of `F` over the spins of `B`, in the box `Λ`. -/
noncomputable def boxMeanRange (β : ℝ) (Λ : Finset Site) (ν : Measure ℝ) (m a : Site → ℝ) (B : Finset Site)
    (F : (Site → Bool) → ℝ) : ℝ :=
  ∫ g, boxRange β Λ (mixedField m a g) B F ∂fieldLaw ν

/-- The mean over the fields of the covariance of `F` and `G` in the box `Λ`. -/
noncomputable def boxMeanCovar (β : ℝ) (Λ : Finset Site) (ν : Measure ℝ) (m a : Site → ℝ)
    (F G : (Site → Bool) → ℝ) : ℝ :=
  ∫ g, boxCov β Λ (mixedField m a g) F G ∂fieldLaw ν

/-- An increasing function of the spins is bounded by its values at the two constant configurations. -/
theorem exists_bound_of_monotone {F : (Site → Bool) → ℝ} (hF : Monotone F) : ∃ M : ℝ, ∀ σ, |F σ| ≤ M :=
  ⟨max |F fun _ => false| |F fun _ => true|, fun σ =>
    abs_le_max_abs_abs (hF fun x => Bool.false_le (σ x)) (hF fun x => Bool.le_true (σ x))⟩

theorem boxCov_comm (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (F G : (Site → Bool) → ℝ) :
    boxCov β Λ g F G = boxCov β Λ g G F := by
  have h1 : (fun σ => F σ * G σ) = fun σ => G σ * F σ := funext fun σ => mul_comm _ _
  rw [boxCov, boxCov, h1, mul_comm (boxExpect β Λ g F)]

theorem boxCov_linearSum_right (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (F : (Site → Bool) → ℝ) (Q : Finset Site)
    (d : Site → ℝ) :
    boxCov β Λ g F (linearSum Q d) = ∑ y ∈ Q, d y * boxCov β Λ g F fun σ => spin (σ y) := by
  rw [boxCov_comm, boxCov_linearSum_left]
  exact Finset.sum_congr rfl fun y _ => by rw [boxCov_comm]

section Mean

variable {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (ν : Measure ℝ) [IsProbabilityMeasure ν]

include hβ

theorem integrable_boxRange_of_monotone (m a : Site → ℝ) (B : Finset Site) {F : (Site → Bool) → ℝ}
    (hF : Monotone F) : Integrable (fun g => boxRange β Λ (mixedField m a g) B F) (fieldLaw ν) := by
  obtain ⟨M, hM⟩ := exists_bound_of_monotone hF
  exact integrable_of_continuous_bounded ν ((continuous_boxRange β Λ B F).comp (continuous_mixedField m a))
    fun g => abs_boxRange_le hβ Λ (mixedField m a g) _ hM

omit hβ in
theorem integrable_boxCov_of_monotone (β : ℝ) (m a : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : Monotone F)
    (hG : Monotone G) : Integrable (fun g => boxCov β Λ (mixedField m a g) F G) (fieldLaw ν) := by
  obtain ⟨M, hM⟩ := exists_bound_of_monotone hF
  obtain ⟨M', hM'⟩ := exists_bound_of_monotone hG
  exact integrable_of_continuous_bounded ν ((continuous_boxCov β Λ F G).comp (continuous_mixedField m a))
    fun g => abs_boxCov_le β Λ _ hM hM'

theorem boxMeanRange_nonneg (m a : Site → ℝ) (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : Monotone F) :
    0 ≤ boxMeanRange β Λ ν m a B F :=
  integral_nonneg fun g => boxRange_nonneg hβ Λ (mixedField m a g) B hF

theorem boxMeanRange_mono (m a : Site → ℝ) {B B' : Finset Site} (h : B ⊆ B') {F : (Site → Bool) → ℝ}
    (hF : Monotone F) : boxMeanRange β Λ ν m a B F ≤ boxMeanRange β Λ ν m a B' F :=
  integral_mono (integrable_boxRange_of_monotone hβ Λ ν m a B hF)
    (integrable_boxRange_of_monotone hβ Λ ν m a B' hF) fun g =>
      boxRange_mono hβ Λ (mixedField m a g) (Finset.coe_subset.mpr h) hF

theorem boxMeanCovar_nonneg (m a : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : Monotone F) (hG : Monotone G) :
    0 ≤ boxMeanCovar β Λ ν m a F G :=
  integral_nonneg fun g => boxCov_nonneg hβ Λ (mixedField m a g) hF hG

end Mean

/-- **The band estimate** (paper, (6)) in a box, for fields `ε g x` on `P ⊆ Q`, uniformly for `0 ≤ β ≤ βmax`. -/
theorem exists_box_band (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1) (βmax : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 ≤ β → β ≤ βmax → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (Λ P Q : Finset Site) (m a : Site → ℝ)
      (F : (Site → Bool) → ℝ), P ⊆ Q → Q ⊆ Λ → (∀ x ∈ P, m x = 0 ∧ a x = ε) → Monotone F →
      c * ε * ∑ i ∈ P, boxMeanCovar β Λ ν m a F (fun σ => spin (σ i))
        ≤ √P.card * boxMeanRange β Λ ν m a Q F := by
  obtain ⟨c, hc, h⟩ := exists_mul_sum_integral_boxRange_le ν hν (βmax := βmax) one_pos
  refine ⟨c, hc, fun β hβ hβm ε hε0 hε1 Λ P Q m a F hPQ hQ hfield hmono => ?_⟩
  obtain ⟨M, hM⟩ := exists_bound_of_monotone hmono
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  have hranint : ∀ i : Site, Integrable (fun g : Site → ℝ =>
      boxRange β Λ (mixedField m a g) {i} F) (fieldLaw ν) := fun i => by
    simpa only [Finset.coe_singleton] using integrable_boxRange_of_monotone hβ Λ ν m a {i} hmono
  -- the normalized observable
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (M + 1)⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have h1 := h β ⟨hβ, hβm⟩ ε ⟨hε0, hε1⟩ Λ P Q m a (fun σ => q * F σ) hPQ hQ hfield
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
  exact integral_mono (integrable_boxCov_of_monotone Λ ν β m a hmono (spin_monotone i)) (hranint i)
    fun g => boxCov_spin_le_range hβ Λ _ i hmono

end RandomFieldIsing
