-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Pressure.BoxMass
public import RandomFieldIsing.Pressure.ThinnedLaw
public import RandomFieldIsing.Pressure.Gain

/-!
# The mean logarithm of the partition function of a finite box

For a symmetric law the mean of `-log` of `boxMass β V V (ε g)` is `1/2 ∫₀¹ ∑_u E_s [gain ν ε (m_u)] ds`.  Here `E_s` is the
mean over fields that are kept with probability `s`, and `m_u` is the mean of the spin at `u` in the box when the field at
`u` is replaced by zero (`neg_integral_log_boxMass`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The field `ε k` with the value zero at `u`. -/
noncomputable def holeField (ε : ℝ) (u : Site) (k : Site → ℝ) : Site → ℝ := Function.update (fun x => ε * k x) u 0

theorem holeField_self (ε : ℝ) (u : Site) (k : Site → ℝ) : holeField ε u k u = 0 := Function.update_self _ _ _

theorem holeField_of_ne (ε : ℝ) {u x : Site} (h : x ≠ u) (k : Site → ℝ) : holeField ε u k x = ε * k x :=
  Function.update_of_ne h _ _

theorem measurable_holeField (ε : ℝ) (u : Site) : Measurable (holeField ε u) :=
  measurable_pi_iff.mpr fun x => by
    by_cases hx : x = u
    · subst hx
      simp only [holeField_self]
      exact measurable_const
    · simp only [holeField_of_ne ε hx]
      exact measurable_const.mul (measurable_pi_apply x)

theorem continuous_holeField (ε : ℝ) (u : Site) : Continuous (holeField ε u) :=
  continuous_pi fun x => by
    by_cases hx : x = u
    · subst hx
      simp only [holeField_self]
      exact continuous_const
    · simp only [holeField_of_ne ε hx]
      exact continuous_const.mul (continuous_apply x)

theorem holeField_cutField (ε : ℝ) {S : Finset Site} {u : Site} (hu : u ∉ S) (g : Site → ℝ) :
    holeField ε u (cutField S g) = cutField S fun x => ε * g x := by
  funext x
  by_cases hx : x = u
  · subst hx
    rw [holeField_self, cutField, if_neg hu]
  · rw [holeField_of_ne ε hx, cutField, cutField]
    split_ifs <;> simp

/-- **The mean logarithm** of `boxMass`. -/
theorem neg_integral_log_boxMass {β : ℝ} (hβ : 0 ≤ β) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (ε : ℝ) (V : Finset Site) :
    -∫ g, Real.log (boxMass β V V fun x => ε * g x) ∂fieldLaw ν
      = 1 / 2 * ∫ s in (0 : ℝ)..1, ∑ u ∈ V, ∫ g, gain ν ε (boxMean β V (holeField ε u g) u) ∂fieldLaw (thinLaw ν s) := by
  classical
  have hτ0 : 0 ≤ Real.tanh (6 * β) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
  have hτ : Real.tanh (6 * β) < 1 := (abs_lt.mp (Real.abs_tanh_lt_one (6 * β))).2
  set F : Finset Site → ℝ := fun S => ∫ g, Real.log (boxMass β V S fun x => ε * g x) ∂fieldLaw ν with hF
  set H : Site → (Site → ℝ) → ℝ := fun u k => gain ν ε (boxMean β V (holeField ε u k) u) with hH
  have hHm : ∀ u, Measurable (H u) := fun u => (measurable_gain ν ε).comp
    ((continuous_boxExpect β V fun σ => spin (σ u)).measurable.comp (measurable_holeField ε u))
  have hsmall : ∀ u ∈ V, ∀ k, |boxMean β V (holeField ε u k) u| ≤ Real.tanh (6 * β) := fun u hu k =>
    abs_boxMean_le_tanh hβ hu (holeField_self ε u k)
  have hHb : ∀ u ∈ V, ∀ k, |H u k| ≤ (1 - Real.tanh (6 * β) ^ 2)⁻¹ := fun u hu k =>
    abs_gain_le ν ε hτ0 hτ (hsmall u hu k)
  have hmul : Measurable fun g : Site → ℝ => fun x => ε * g x :=
    measurable_pi_iff.mpr fun x => measurable_const.mul (measurable_pi_apply x)
  -- one more site
  have hstep : ∀ u ∈ V, ∀ S, S ⊆ V.erase u → F (insert u S) - F S = -(1 / 2) * ∫ g, H u (cutField S g) ∂fieldLaw ν := by
    intro u hu S hS
    have huS : u ∉ S := fun h => Finset.notMem_erase u V (hS h)
    have hSV : S ⊆ V := hS.trans (Finset.erase_subset u V)
    obtain ⟨M₁, hM₁⟩ := exists_log_boxMass_bound hβ V (Finset.insert_subset hu hSV)
    obtain ⟨M₂, hM₂⟩ := exists_log_boxMass_bound hβ V hSV
    have hi : ∀ (T : Finset Site) (M : ℝ), (∀ f : Site → ℝ, |Real.log (boxMass β V T f)| ≤ M) →
        Integrable (fun g : Site → ℝ => Real.log (boxMass β V T fun x => ε * g x)) (fieldLaw ν) := fun T M hM =>
      Integrable.of_bound (Real.measurable_log.comp ((continuous_boxMass β V T).measurable.comp hmul)).aestronglyMeasurable
        M (Eventually.of_forall fun g => hM _)
    set m : (Site → ℝ) → ℝ := fun g => boxMean β V (cutField S fun x => ε * g x) u with hm
    have hmm : Measurable m := (continuous_boxExpect β V fun σ => spin (σ u)).measurable.comp
      ((measurable_cutField S).comp hmul)
    have hmτ : ∀ g, |m g| ≤ Real.tanh (6 * β) := fun g => abs_boxMean_le_tanh hβ hu (by rw [cutField, if_neg huS])
    have hmu : ∀ g t, m (Function.update g u t) = m g := fun g t => by
      simp only [hm]
      rw [cutField_update huS]
    have htanh : Measurable fun g : Site → ℝ => Real.tanh (ε * g u) :=
      field_tanh_continuous.measurable.comp (measurable_const.mul (measurable_pi_apply u))
    have hYm : Measurable fun g : Site → ℝ => Real.log (1 + Real.tanh (ε * g u) * m g) :=
      Real.measurable_log.comp (measurable_const.add (htanh.mul hmm))
    have hYb : ∀ g : Site → ℝ, |Real.log (1 + Real.tanh (ε * g u) * m g)| ≤ (1 - Real.tanh (6 * β))⁻¹ := fun g => by
      refine abs_log_one_add_le hτ ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans (hmτ g)
    have h1 : F (insert u S) - F S = ∫ g, Real.log (1 + Real.tanh (ε * g u) * m g) ∂fieldLaw ν := by
      rw [hF]
      simp only
      rw [← integral_sub (hi _ M₁ hM₁) (hi _ M₂ hM₂)]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only
      have h2 := (abs_le.mp (abs_tanh_mul_boxMean_le hβ hu huS (fun x => ε * g x) (ε * g u))).1
      rw [boxMass_insert β hSV huS, Real.log_mul (boxMass_pos β V S _).ne' (by linarith)]
      ring
    rw [h1, (integral_update_field ν u hYm hYb).2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [Function.update_self, hmu]
    rw [integral_log_one_add_tanh ν ε hτ0 hτ hsymm (hmτ g), hH]
    simp only
    rw [holeField_cutField ε huS]
    ring
  have hempty : F ∅ = 0 := by
    simp only [hF, boxMass_empty, Real.log_one, integral_zero]
  have hmain := sub_eq_integral_thinSum V F
  rw [hempty, sub_zero] at hmain
  change -F V = _
  rw [hmain, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [thinSum_congr s (hstep u hu), thinSum_const_mul]
  have h1 := integral_thinLaw_fields ν s (V.erase u) (hHm u) (hHb u hu)
  rw [unitPart_of_mem hs.1 hs.2] at h1
  rw [← h1]
  have h2 : ∀ g : Site → ℝ, H u (cutField (V.erase u) g) = H u g := fun g => by
    simp only [hH]
    rw [boxMean, boxMean, boxExpect_congr_field β (k := holeField ε u g) fun y hy => ?_]
    by_cases hyu : y = u
    · subst hyu
      rw [holeField_self, holeField_self]
    · rw [holeField_of_ne ε hyu, holeField_of_ne ε hyu, cutField, if_pos (Finset.mem_erase.mpr ⟨hyu, hy⟩)]
  simp only [h2]
  ring

end RandomFieldIsing
