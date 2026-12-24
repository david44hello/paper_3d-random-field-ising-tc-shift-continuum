-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.Outside
public import RandomFieldIsing.Amplitude.Translate
public import RandomFieldIsing.Amplitude.Denominator
public import RandomFieldIsing.Field.Influence

/-!
# The fields far away have little influence on a function of a sum of spins

Let `F` be a function of the configuration that changes at most as fast as `∑ a_i σ_i`, `a_i ≥ 0`.  If two fields agree on the
cubes of radius `r` about all sites `i` with `a_i ≠ 0`, then the two means of `F` differ by at most `6 ∑ a_i` times the mean of
a central spin with plus boundary at distance `r`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- Two fields that agree near the sites `i` give nearly the same mean of `F`. -/
theorem abs_state_sub_le {k₁ k₂ : Site → ℝ} {F : (Site → Bool) → ℝ} (hF : Continuous F) {J : Finset Site} {a : Site → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hFa : ∀ σ τ : Site → Bool, σ ≤ τ → |F τ - F σ| ≤ ∑ i ∈ J, a i * (spin (τ i) - spin (σ i)))
    {r : ℕ} (hr : 1 ≤ r) (hk : ∀ i ∈ J, ∀ y ∈ openCube i r, k₁ y = k₂ y) :
    |(∫ σ, F σ ∂(fieldState β k₁ : Measure (Site → Bool))) - ∫ σ, F σ ∂(fieldState β k₂ : Measure (Site → Bool))|
      ≤ 6 * (∑ i ∈ J, a i) * plusMean β r := by
  set G : (Site → Bool) → ℝ := fun σ => ∑ i ∈ J, a i * spin (σ i) with hG
  have hGc : Continuous G := continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_spin_apply i)
  have hdiff : ∀ σ τ : Site → Bool, G τ - G σ = ∑ i ∈ J, a i * (spin (τ i) - spin (σ i)) := fun σ τ => by
    rw [hG]
    simp only
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hadd : Monotone fun σ => G σ + F σ := fun σ τ h => by
    have h1 := (abs_le.mp (hFa σ τ h)).1
    have h2 := hdiff σ τ
    simp only
    linarith
  have hsub : Monotone fun σ => G σ - F σ := fun σ τ h => by
    have h1 := (abs_le.mp (hFa σ τ h)).2
    have h2 := hdiff σ τ
    simp only
    linarith
  have hGm : Monotone G := fun σ τ h => by
    have h2 := hdiff σ τ
    have h3 : 0 ≤ ∑ i ∈ J, a i * (spin (τ i) - spin (σ i)) := (abs_nonneg _).trans (hFa σ τ h)
    linarith
  -- the larger and the smaller field
  set u : Site → ℝ := fun y => max (k₁ y) (k₂ y) with hu
  set l : Site → ℝ := fun y => min (k₁ y) (k₂ y) with hl
  set E : (Site → ℝ) → ((Site → Bool) → ℝ) → ℝ := fun k H => ∫ σ, H σ ∂(fieldState β k : Measure (Site → Bool)) with hE
  have hint : ∀ (k : Site → ℝ) {H : (Site → Bool) → ℝ}, Continuous H →
      Integrable H (fieldState β k : Measure (Site → Bool)) := fun k H hH => integrable_of_continuous hH _
  have hEadd : ∀ k, E k (G + F) = E k G + E k F := fun k => integral_add' (hint k hGc) (hint k hF)
  have hEsub : ∀ k, E k (G - F) = E k G - E k F := fun k => integral_sub' (hint k hGc) (hint k hF)
  have hmono : ∀ {k k' : Site → ℝ} {H : (Site → Bool) → ℝ}, (∀ y, k y ≤ k' y) → Continuous H → Monotone H → E k H ≤ E k' H :=
    fun h hH hm => integral_fieldState_mono hβ hplus h hH hm
  have hl1 : ∀ y, l y ≤ k₁ y := fun y => min_le_left _ _
  have hl2 : ∀ y, l y ≤ k₂ y := fun y => min_le_right _ _
  have hu1 : ∀ y, k₁ y ≤ u y := fun y => le_max_left _ _
  have hu2 : ∀ y, k₂ y ≤ u y := fun y => le_max_right _ _
  have hlu : ∀ y, l y ≤ u y := fun y => (hl1 y).trans (hu1 y)
  -- the range of `G`
  have hrange : E u G - E l G ≤ (∑ i ∈ J, a i) * (2 * plusMean β r) := by
    have h1 : ∀ k, E k G = ∑ i ∈ J, a i * siteMean β k i := fun k => by
      rw [hE, hG]
      simp only
      rw [integral_finsetSum _ fun i _ => hint k (H := fun σ => a i * spin (σ i))
        (continuous_const.mul (continuous_spin_apply i))]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [h1, h1, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (ha i)
    have h2 := abs_siteMean_sub_le_influence hβ hplus (k := k₁) (k₁ := u) (k₂ := l) i hr
      (fun y hy => by simp only [hu, hk i hi y hy, max_self]) fun y hy => by simp only [hl, hk i hi y hy, min_self]
    exact (le_abs_self _).trans (h2.trans (influence_le_plusMean hβ _ hr))
  have a1 := hmono hl1 (hGc.add hF) hadd
  have a2 := hmono hu1 (hGc.add hF) hadd
  have a3 := hmono hl2 (hGc.add hF) hadd
  have a4 := hmono hu2 (hGc.add hF) hadd
  have b1 := hmono hl1 hGc hGm
  have b2 := hmono hu1 hGc hGm
  have b3 := hmono hl2 hGc hGm
  have b4 := hmono hu2 hGc hGm
  have c1 := hmono hlu (hGc.sub hF) hsub
  have d1 := hmono hlu (hGc.add hF) hadd
  rw [hEadd, hEadd] at a1 a2 a3 a4 d1
  rw [hEsub, hEsub] at c1
  change |E k₁ F - E k₂ F| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- The mean of `F` in a field on a finite set, times the denominator, is a mean in the state without field. -/
theorem integral_mul_tiltMass (Q : Finset Site) (f : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(fieldState β (cutField Q f) : Measure (Site → Bool))) * tiltMass β Q f
      = ∫ σ, F σ * ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i)) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
  have h := integral_cutField hβ hplus Q f hF
  simp only [exp_sum_eq_prod] at h
  have hc : 0 < ∏ i ∈ Q, Real.cosh (f i) := Finset.prod_pos fun i _ => Real.cosh_pos _
  rw [integral_const_mul] at h
  have h1 : ∀ σ : Site → Bool, F σ * ((∏ i ∈ Q, Real.cosh (f i)) * ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i)))
      = (∏ i ∈ Q, Real.cosh (f i)) * (F σ * ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i))) := fun σ => by ring
  simp only [h1] at h
  rw [integral_const_mul] at h
  refine mul_left_cancel₀ hc.ne' ?_
  rw [← h, tiltMass]
  ring

end State

/-- The real or the imaginary part of the exponential of a sum of spins changes at most as fast as the sum of the moduli. -/
theorem abs_cos_sub_le (J : Finset Site) (a : Site → ℝ) (σ τ : Site → Bool) (h : σ ≤ τ) :
    |Real.cos (∑ i ∈ J, a i * spin (τ i)) - Real.cos (∑ i ∈ J, a i * spin (σ i))|
        ≤ ∑ i ∈ J, |a i| * (spin (τ i) - spin (σ i)) ∧
      |Real.sin (∑ i ∈ J, a i * spin (τ i)) - Real.sin (∑ i ∈ J, a i * spin (σ i))|
        ≤ ∑ i ∈ J, |a i| * (spin (τ i) - spin (σ i)) := by
  have h1 : |∑ i ∈ J, a i * spin (τ i) - ∑ i ∈ J, a i * spin (σ i)| ≤ ∑ i ∈ J, |a i| * (spin (τ i) - spin (σ i)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (spin_mono (h i)))]
  exact ⟨(Real.abs_cos_sub_cos_le _ _).trans h1, (Real.abs_sin_sub_sin_le _ _).trans h1⟩

end RandomFieldIsing
