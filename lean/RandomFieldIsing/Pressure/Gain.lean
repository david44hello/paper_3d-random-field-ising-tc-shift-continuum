-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Definitions
public import RandomFieldIsing.Proofs.FieldLaw

/-!
# The effect of one field on the logarithm of the partition function

`gain ν ε m` is the mean of `-log (1 - tanh(ε t)² m²)` over `t` with the law `ν`.  For a symmetric law it is twice the mean
of `-log (1 + tanh(ε t) m)` (`integral_log_one_add_tanh`).  For `|m| ≤ τ < 1` it is bounded, Lipschitz in `m`, and equal to
`m² E tanh(ε t)²` up to an error of the order `m² E tanh(ε t)⁴`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The mean of `-log (1 - tanh(ε t)² m²)` over the field `t`. -/
noncomputable def gain (ν : Measure ℝ) (ε m : ℝ) : ℝ := ∫ t, -Real.log (1 - Real.tanh (ε * t) ^ 2 * m ^ 2) ∂ν

theorem abs_log_one_add_le {x τ : ℝ} (hτ : τ < 1) (hx : |x| ≤ τ) : |Real.log (1 + x)| ≤ (1 - τ)⁻¹ := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have h3 : 0 < 1 + x := by linarith
  have h4 := Real.log_le_sub_one_of_pos (inv_pos.mpr h3)
  rw [Real.log_inv] at h4
  have h5 := Real.log_le_sub_one_of_pos h3
  have h6 : (1 + x)⁻¹ ≤ (1 - τ)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h7 : 1 ≤ (1 - τ)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith [(abs_nonneg x).trans hx])
  rw [abs_le]
  constructor <;> linarith

theorem tanh_sq_mul_sq_le {m τ : ℝ} (hm : |m| ≤ τ) (x : ℝ) :
    0 ≤ Real.tanh x ^ 2 * m ^ 2 ∧ Real.tanh x ^ 2 * m ^ 2 ≤ τ ^ 2 := by
  have h1 : Real.tanh x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one x).le
  have h2 : m ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  exact ⟨by positivity, (mul_le_of_le_one_left (sq_nonneg m) h1).trans h2⟩

theorem measurable_gain (ν : Measure ℝ) [IsProbabilityMeasure ν] (ε : ℝ) : Measurable (gain ν ε) := by
  have h : Measurable fun p : ℝ × ℝ => -Real.log (1 - Real.tanh (ε * p.2) ^ 2 * p.1 ^ 2) := by
    refine (Real.measurable_log.comp (measurable_const.sub ((Measurable.pow_const ?_ 2).mul (measurable_fst.pow_const 2)))).neg
    exact field_tanh_continuous.measurable.comp (measurable_const.mul measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

section Bounds

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (ε : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1)

include hτ0 hτ

theorem abs_neg_log_le {m : ℝ} (hm : |m| ≤ τ) (t : ℝ) :
    |-Real.log (1 - Real.tanh (ε * t) ^ 2 * m ^ 2)| ≤ (1 - τ ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := tanh_sq_mul_sq_le hm (ε * t)
  rw [abs_neg, sub_eq_add_neg]
  exact abs_log_one_add_le (by nlinarith) (by rw [abs_neg, abs_of_nonneg h1]; exact h2)

theorem integrable_neg_log {m : ℝ} (hm : |m| ≤ τ) :
    Integrable (fun t => -Real.log (1 - Real.tanh (ε * t) ^ 2 * m ^ 2)) ν := by
  have hc : Measurable fun t : ℝ => Real.tanh (ε * t) :=
    field_tanh_continuous.measurable.comp (measurable_const.mul measurable_id')
  exact Integrable.of_bound
    (Real.measurable_log.comp (measurable_const.sub ((hc.pow_const 2).mul_const _))).neg.aestronglyMeasurable _
    (Eventually.of_forall fun t => abs_neg_log_le ε hτ0 hτ hm t)

theorem abs_gain_le {m : ℝ} (hm : |m| ≤ τ) : |gain ν ε m| ≤ (1 - τ ^ 2)⁻¹ := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun t => -Real.log (1 - Real.tanh (ε * t) ^ 2 * m ^ 2))
    (C := (1 - τ ^ 2)⁻¹) (Eventually.of_forall fun t => abs_neg_log_le ε hτ0 hτ hm t)
  rwa [probReal_univ, mul_one] at h

/-- `gain` is Lipschitz. -/
theorem abs_gain_sub_le {m m' : ℝ} (hm : |m| ≤ τ) (hm' : |m'| ≤ τ) :
    |gain ν ε m - gain ν ε m'| ≤ 2 * (1 - τ ^ 2)⁻¹ * |m - m'| := by
  have hτ2 : 0 < 1 - τ ^ 2 := by nlinarith
  -- the logarithm at two points
  have hlog : ∀ a b : ℝ, 1 - τ ^ 2 ≤ a → 1 - τ ^ 2 ≤ b → Real.log a - Real.log b ≤ (1 - τ ^ 2)⁻¹ * |a - b| := fun a b ha hb => by
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at h1
    have h2 : a / b - 1 = b⁻¹ * (a - b) := by field_simp
    have h3 : b⁻¹ * (a - b) ≤ (1 - τ ^ 2)⁻¹ * |a - b| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hb0.le)).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hτ2 hb) (abs_nonneg _))
    linarith
  have hpt : ∀ x y t : ℝ, |x| ≤ τ → |y| ≤ τ →
      -Real.log (1 - Real.tanh (ε * t) ^ 2 * x ^ 2) - -Real.log (1 - Real.tanh (ε * t) ^ 2 * y ^ 2)
        ≤ 2 * (1 - τ ^ 2)⁻¹ * |x - y| := fun x y t hx hy => by
    obtain ⟨-, h1⟩ := tanh_sq_mul_sq_le hx (ε * t)
    obtain ⟨-, h2⟩ := tanh_sq_mul_sq_le hy (ε * t)
    have h3 := hlog (1 - Real.tanh (ε * t) ^ 2 * y ^ 2) (1 - Real.tanh (ε * t) ^ 2 * x ^ 2) (by linarith) (by linarith)
    have h4 : |1 - Real.tanh (ε * t) ^ 2 * y ^ 2 - (1 - Real.tanh (ε * t) ^ 2 * x ^ 2)| ≤ 2 * |x - y| := by
      have h5 : 1 - Real.tanh (ε * t) ^ 2 * y ^ 2 - (1 - Real.tanh (ε * t) ^ 2 * x ^ 2)
          = Real.tanh (ε * t) ^ 2 * ((x + y) * (x - y)) := by ring
      have h6 : Real.tanh (ε * t) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le
      have h7 : |x + y| ≤ 2 := (abs_add_le x y).trans (by linarith)
      rw [h5, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
      exact (mul_le_of_le_one_left (by positivity) h6).trans (mul_le_mul_of_nonneg_right h7 (abs_nonneg _))
    have h8 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hτ2.le)
    linarith
  have hone : ∀ x y : ℝ, |x| ≤ τ → |y| ≤ τ → gain ν ε x - gain ν ε y ≤ 2 * (1 - τ ^ 2)⁻¹ * |x - y| := fun x y hx hy => by
    rw [gain, gain, ← integral_sub (integrable_neg_log ν ε hτ0 hτ hx) (integrable_neg_log ν ε hτ0 hτ hy)]
    have h1 := integral_mono ((integrable_neg_log ν ε hτ0 hτ hx).sub (integrable_neg_log ν ε hτ0 hτ hy))
      (integrable_const (μ := ν) (2 * (1 - τ ^ 2)⁻¹ * |x - y|)) fun t => hpt x y t hx hy
    rwa [integral_const, probReal_univ, one_smul] at h1
  rw [abs_le]
  have h1 := hone m m' hm hm'
  have h2 := hone m' m hm' hm
  rw [abs_sub_comm m' m] at h2
  constructor <;> linarith

/-- **`gain` is `m² E tanh(ε t)²` up to higher order.** -/
theorem gain_bounds {m : ℝ} (hm : |m| ≤ τ) :
    (∫ t, Real.tanh (ε * t) ^ 2 ∂ν) * m ^ 2 ≤ gain ν ε m ∧
      gain ν ε m ≤ ((∫ t, Real.tanh (ε * t) ^ 2 ∂ν) + (1 - τ ^ 2)⁻¹ * ∫ t, Real.tanh (ε * t) ^ 4 ∂ν) * m ^ 2 := by
  have hτ2 : 0 < 1 - τ ^ 2 := by nlinarith
  have hc : Measurable fun t : ℝ => Real.tanh (ε * t) :=
    field_tanh_continuous.measurable.comp (measurable_const.mul measurable_id')
  have hpow : ∀ n : ℕ, Integrable (fun t => Real.tanh (ε * t) ^ n) ν := fun n =>
    Integrable.of_bound (hc.pow_const n).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le)
  have hm1 : m ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (by linarith)
  have hpt : ∀ t : ℝ, Real.tanh (ε * t) ^ 2 * m ^ 2 ≤ -Real.log (1 - Real.tanh (ε * t) ^ 2 * m ^ 2) ∧
      -Real.log (1 - Real.tanh (ε * t) ^ 2 * m ^ 2)
        ≤ (Real.tanh (ε * t) ^ 2 + (1 - τ ^ 2)⁻¹ * Real.tanh (ε * t) ^ 4) * m ^ 2 := fun t => by
    obtain ⟨h1, h2⟩ := tanh_sq_mul_sq_le hm (ε * t)
    have h3 : (Real.tanh (ε * t) ^ 2 * m ^ 2) ^ 2 ≤ Real.tanh (ε * t) ^ 4 * m ^ 2 := by
      have h4 : (Real.tanh (ε * t) ^ 2 * m ^ 2) ^ 2 = Real.tanh (ε * t) ^ 4 * m ^ 2 * m ^ 2 := by ring
      rw [h4]
      exact mul_le_of_le_one_right (by positivity) hm1
    generalize hx : Real.tanh (ε * t) ^ 2 * m ^ 2 = x at h1 h2 h3
    have h5 : 0 < 1 - x := by linarith
    have h6 := Real.log_le_sub_one_of_pos h5
    have h7 := Real.log_le_sub_one_of_pos (inv_pos.mpr h5)
    rw [Real.log_inv] at h7
    have h8 : (1 - x)⁻¹ - 1 = x + (1 - x)⁻¹ * x ^ 2 := by field_simp; ring
    have h9 : (1 - x)⁻¹ * x ^ 2 ≤ (1 - τ ^ 2)⁻¹ * (Real.tanh (ε * t) ^ 4 * m ^ 2) :=
      mul_le_mul (inv_anti₀ hτ2 (by linarith)) h3 (sq_nonneg x) (inv_nonneg.mpr hτ2.le)
    refine ⟨by linarith, ?_⟩
    have h10 : (Real.tanh (ε * t) ^ 2 + (1 - τ ^ 2)⁻¹ * Real.tanh (ε * t) ^ 4) * m ^ 2
        = x + (1 - τ ^ 2)⁻¹ * (Real.tanh (ε * t) ^ 4 * m ^ 2) := by rw [← hx]; ring
    rw [h10]
    linarith
  constructor
  · rw [← integral_mul_const]
    exact integral_mono ((hpow 2).mul_const _) (integrable_neg_log ν ε hτ0 hτ hm) fun t => (hpt t).1
  · rw [← integral_const_mul, ← integral_add (hpow 2) ((hpow 4).const_mul _), ← integral_mul_const]
    exact integral_mono (integrable_neg_log ν ε hτ0 hτ hm) (((hpow 2).add ((hpow 4).const_mul _)).mul_const _)
      fun t => (hpt t).2

/-- **A symmetric field.** -/
theorem integral_log_one_add_tanh (hsymm : ν.map (fun x => -x) = ν) {m : ℝ} (hm : |m| ≤ τ) :
    ∫ t, Real.log (1 + Real.tanh (ε * t) * m) ∂ν = -(1 / 2 * gain ν ε m) := by
  have hc : Measurable fun t : ℝ => Real.tanh (ε * t) :=
    field_tanh_continuous.measurable.comp (measurable_const.mul measurable_id')
  have hsmall : ∀ t : ℝ, |Real.tanh (ε * t) * m| ≤ τ := fun t => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans hm
  have hmeas : Measurable fun t : ℝ => Real.log (1 + Real.tanh (ε * t) * m) :=
    Real.measurable_log.comp (measurable_const.add (hc.mul_const _))
  have hint : Integrable (fun t => Real.log (1 + Real.tanh (ε * t) * m)) ν :=
    Integrable.of_bound hmeas.aestronglyMeasurable _ (Eventually.of_forall fun t => abs_log_one_add_le hτ (hsmall t))
  have hflip : ∫ t, Real.log (1 + Real.tanh (ε * t) * m) ∂ν = ∫ t, Real.log (1 + Real.tanh (ε * -t) * m) ∂ν := by
    conv_lhs => rw [← hsymm]
    exact integral_map measurable_neg.aemeasurable (by rw [hsymm]; exact hmeas.aestronglyMeasurable)
  have hint' : Integrable (fun t => Real.log (1 + Real.tanh (ε * -t) * m)) ν :=
    Integrable.of_bound (hmeas.comp measurable_neg).aestronglyMeasurable _
      (Eventually.of_forall fun t => abs_log_one_add_le hτ (hsmall (-t)))
  have hsum : (∫ t, Real.log (1 + Real.tanh (ε * t) * m) ∂ν) + ∫ t, Real.log (1 + Real.tanh (ε * -t) * m) ∂ν
      = -gain ν ε m := by
    rw [← integral_add hint hint', gain, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have h1 := (abs_le.mp (hsmall t)).1
    have h2 := (abs_le.mp (hsmall t)).2
    simp only [mul_neg, Real.tanh_neg, neg_neg, neg_mul]
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1
    ring
  linarith

end Bounds

end RandomFieldIsing
