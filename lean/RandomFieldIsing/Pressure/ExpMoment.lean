-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Proofs.FieldLaw

/-!
# The logarithm of the mean and the mean of the logarithm of `cosh`

If `exp (c₀ |x|)` has a finite mean under a law with variance one, then `log E cosh (ε x)` and `E log cosh (ε x)` differ by at
most a constant times `ε⁴` for small `ε`.  Both are `ε² / 2` up to such an error.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

theorem cosh_le_quartic (x : ℝ) : Real.cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 8 * Real.exp |x| := by
  -- `cosh x = 1 + 2 sinh² (x / 2)` and `sinh² y ≤ y² cosh² y = y² + y² sinh² y ≤ y² + y⁴ cosh² y`
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h := Real.cosh_two_mul (x / 2)
    rw [mul_div_cancel₀ x two_ne_zero, Real.cosh_sq] at h
    linarith
  have h2 : Real.sinh (x / 2) ^ 2 ≤ (x / 2) ^ 2 * Real.cosh (x / 2) ^ 2 := by
    have h3 := field_tanh_abs (x / 2)
    have hc := Real.cosh_pos (x / 2)
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hc, div_le_iff₀ hc] at h3
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rwa [mul_pow, sq_abs, sq_abs] at h4
  have h3 : Real.cosh (x / 2) ^ 2 ≤ Real.exp |x| := by
    have h4 : Real.cosh (x / 2) ≤ Real.exp |x / 2| := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have h5 : Real.exp (-|x / 2|) ≤ Real.exp |x / 2| := Real.exp_le_exp.mpr (by linarith [abs_nonneg (x / 2)])
      linarith
    have h6 := pow_le_pow_left₀ (Real.cosh_pos _).le h4 2
    rwa [← Real.exp_nat_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero] at h6
  have h4 : Real.sinh (x / 2) ^ 2 ≤ (x / 2) ^ 2 + (x / 2) ^ 4 * Real.exp |x| := by
    have h5 := Real.cosh_sq (x / 2)
    calc Real.sinh (x / 2) ^ 2 ≤ (x / 2) ^ 2 * Real.cosh (x / 2) ^ 2 := h2
      _ = (x / 2) ^ 2 + (x / 2) ^ 2 * Real.sinh (x / 2) ^ 2 := by rw [h5]; ring
      _ ≤ (x / 2) ^ 2 + (x / 2) ^ 2 * ((x / 2) ^ 2 * Real.cosh (x / 2) ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (x / 2))]
      _ ≤ (x / 2) ^ 2 + (x / 2) ^ 2 * ((x / 2) ^ 2 * Real.exp |x|) := by
          linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg (x / 2))) (sq_nonneg (x / 2))]
      _ = _ := by ring
  rw [h1]
  have h5 : 2 * ((x / 2) ^ 2 + (x / 2) ^ 4 * Real.exp |x|) = x ^ 2 / 2 + x ^ 4 / 8 * Real.exp |x| := by ring
  linarith

theorem quartic_le_log_cosh (x : ℝ) : x ^ 2 / 2 - x ^ 4 / 8 ≤ Real.log (Real.cosh x) := by
  have h1 : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
    have h := Real.cosh_two_mul (x / 2)
    rw [mul_div_cancel₀ x two_ne_zero, Real.cosh_sq] at h
    have h2 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
      rw [← sq_abs, ← sq_abs (Real.sinh _), Real.abs_sinh]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
    nlinarith
  have h2 : 0 ≤ x ^ 2 / 2 := by positivity
  have h3 := Real.le_log_one_add_of_nonneg h2
  have h4 := Real.log_le_log (by linarith) h1
  have h5 : x ^ 2 / 2 - x ^ 4 / 8 ≤ 2 * (x ^ 2 / 2) / (x ^ 2 / 2 + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (x ^ 2), mul_nonneg (sq_nonneg (x ^ 2)) (sq_nonneg x)]
  linarith

theorem log_cosh_nonneg (x : ℝ) : 0 ≤ Real.log (Real.cosh x) := Real.log_nonneg (Real.one_le_cosh x)

theorem log_cosh_le_abs (x : ℝ) : Real.log (Real.cosh x) ≤ |x| := by
  rw [← Real.log_exp |x|]
  refine Real.log_le_log (Real.cosh_pos x) ?_
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  linarith

theorem measurable_log_cosh (ε : ℝ) : Measurable fun x : ℝ => Real.log (Real.cosh (ε * x)) :=
  Real.measurable_log.comp (Real.continuous_cosh.measurable.comp (measurable_const.mul measurable_id'))

/-- `log cosh (ε x)` has a finite mean if `x` has a second moment. -/
theorem integrable_log_cosh {ν : Measure ℝ} [IsProbabilityMeasure ν] (h2 : Integrable (fun x => x ^ 2) ν) (ε : ℝ) :
    Integrable (fun x => Real.log (Real.cosh (ε * x))) ν := by
  refine ((integrable_const (1 : ℝ)).add (h2.const_mul (ε ^ 2))).mono' (measurable_log_cosh ε).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (log_cosh_nonneg _)]
  refine (log_cosh_le_abs _).trans ?_
  have h : 0 ≤ (|ε * x| - 1) ^ 2 := sq_nonneg _
  have h3 : |ε * x| ^ 2 = ε ^ 2 * x ^ 2 := by rw [sq_abs, mul_pow]
  simp only [Pi.add_apply]
  nlinarith [abs_nonneg (ε * x)]

/-- **The two logarithms** differ by at most `C ε⁴`. -/
theorem exists_log_cosh_bound {ν : Measure ℝ} [IsProbabilityMeasure ν] (h2 : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {c₀ : ℝ} (hc₀ : 0 < c₀) (hexp : Integrable (fun x => Real.exp (c₀ * |x|)) ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ c₀ / 2 →
      |Real.log (∫ x, Real.cosh (ε * x) ∂ν) - ∫ x, Real.log (Real.cosh (ε * x)) ∂ν| ≤ C * ε ^ 4 := by
  -- the fourth power against half of the exponent
  have hfour : ∀ x : ℝ, x ^ 4 * Real.exp (c₀ / 2 * |x|) ≤ 24 * (2 / c₀) ^ 4 * Real.exp (c₀ * |x|) := fun x => by
    have h1 := Real.pow_div_factorial_le_exp (c₀ / 2 * |x|) (by positivity) 4
    have h3 : x ^ 4 = |x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]
    have h4 : |x| ^ 4 ≤ 24 * (2 / c₀) ^ 4 * Real.exp (c₀ / 2 * |x|) := by
      have h5 : |x| ^ 4 = 24 * (2 / c₀) ^ 4 * ((c₀ / 2 * |x|) ^ 4 / (Nat.factorial 4 : ℕ)) := by
        have h6 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [h6]
        field_simp
      rw [h5]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h7 : Real.exp (c₀ * |x|) = Real.exp (c₀ / 2 * |x|) * Real.exp (c₀ / 2 * |x|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h3, h7, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have hm4 : Measurable fun x : ℝ => x ^ 4 * Real.exp (c₀ / 2 * |x|) := by fun_prop
  have hint : Integrable (fun x => x ^ 4 * Real.exp (c₀ / 2 * |x|)) ν :=
    (hexp.const_mul (24 * (2 / c₀) ^ 4)).mono' hm4.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hfour x)
  set D : ℝ := ∫ x, x ^ 4 * Real.exp (c₀ / 2 * |x|) ∂ν with hD
  have hD0 : 0 ≤ D := integral_nonneg fun x => by positivity
  refine ⟨D / 4, by positivity, fun ε hε0 hε => ?_⟩
  have hup : ∀ x : ℝ, Real.cosh (ε * x) ≤ 1 + ε ^ 2 / 2 * x ^ 2 + ε ^ 4 / 8 * (x ^ 4 * Real.exp (c₀ / 2 * |x|)) := fun x => by
    have h1 := cosh_le_quartic (ε * x)
    have h3 : Real.exp |ε * x| ≤ Real.exp (c₀ / 2 * |x|) := Real.exp_le_exp.mpr (by
      rw [abs_mul, abs_of_nonneg hε0]
      exact mul_le_mul_of_nonneg_right hε (abs_nonneg x))
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (ε * x) ^ 4 / 8)
    calc Real.cosh (ε * x) ≤ 1 + (ε * x) ^ 2 / 2 + (ε * x) ^ 4 / 8 * Real.exp (c₀ / 2 * |x|) := by linarith
      _ = _ := by ring
  have hlow : ∀ x : ℝ, ε ^ 2 / 2 * x ^ 2 - ε ^ 4 / 8 * (x ^ 4 * Real.exp (c₀ / 2 * |x|)) ≤ Real.log (Real.cosh (ε * x)) :=
    fun x => by
      have h1 := quartic_le_log_cosh (ε * x)
      have h3 : 1 ≤ Real.exp (c₀ / 2 * |x|) := Real.one_le_exp (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (ε * x) ^ 4 / 8)
      calc ε ^ 2 / 2 * x ^ 2 - ε ^ 4 / 8 * (x ^ 4 * Real.exp (c₀ / 2 * |x|))
          = (ε * x) ^ 2 / 2 - (ε * x) ^ 4 / 8 * Real.exp (c₀ / 2 * |x|) := by ring
        _ ≤ _ := by linarith
  have hi1 : Integrable (fun x => 1 + ε ^ 2 / 2 * x ^ 2) ν := (integrable_const 1).add (h2.const_mul _)
  have hi2 : Integrable (fun x => ε ^ 4 / 8 * (x ^ 4 * Real.exp (c₀ / 2 * |x|))) ν := hint.const_mul _
  have hcm : Measurable fun x : ℝ => Real.cosh (ε * x) :=
    Real.continuous_cosh.measurable.comp (measurable_const.mul measurable_id')
  have hci : Integrable (fun x => Real.cosh (ε * x)) ν :=
    (hi1.add hi2).mono' hcm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      exact hup x)
  have hli := integrable_log_cosh h2 ε
  have h1 : ∫ x, Real.cosh (ε * x) ∂ν ≤ 1 + ε ^ 2 / 2 + ε ^ 4 / 8 * D := by
    refine (integral_mono hci (hi1.add hi2) hup).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add hi1 hi2, integral_add (integrable_const 1) (h2.const_mul _), integral_const_mul, integral_const_mul,
      hvar, integral_const, probReal_univ, one_smul, mul_one]
  have h3 : ε ^ 2 / 2 - ε ^ 4 / 8 * D ≤ ∫ x, Real.log (Real.cosh (ε * x)) ∂ν := by
    refine (le_of_eq ?_).trans (integral_mono ((h2.const_mul (ε ^ 2 / 2)).sub hi2) hli hlow)
    simp only [Pi.sub_apply]
    rw [integral_sub (h2.const_mul _) hi2, integral_const_mul, integral_const_mul, hvar, mul_one]
  have hpos : 0 < ∫ x, Real.cosh (ε * x) ∂ν := by
    have h4 := integral_mono (integrable_const (μ := ν) (1 : ℝ)) hci fun x => Real.one_le_cosh (ε * x)
    rw [integral_const, probReal_univ, one_smul] at h4
    linarith
  have h4 := Real.log_le_sub_one_of_pos hpos
  -- the lower bound is the concavity of the logarithm
  have h5 : ∫ x, Real.log (Real.cosh (ε * x)) ∂ν ≤ Real.log (∫ x, Real.cosh (ε * x) ∂ν) := by
    have h6 : ∀ x : ℝ, Real.log (Real.cosh (ε * x))
        ≤ Real.log (∫ x, Real.cosh (ε * x) ∂ν) + ((∫ x, Real.cosh (ε * x) ∂ν)⁻¹ * Real.cosh (ε * x) - 1) := fun x => by
      have h7 := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.mpr hpos) (Real.cosh_pos (ε * x)))
      rw [Real.log_mul (inv_ne_zero hpos.ne') (Real.cosh_pos _).ne', Real.log_inv] at h7
      linarith
    have hi3 : Integrable (fun x => (∫ x, Real.cosh (ε * x) ∂ν)⁻¹ * Real.cosh (ε * x) - 1) ν :=
      (hci.const_mul _).sub (integrable_const 1)
    refine (integral_mono hli ((integrable_const _).add hi3) h6).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi3, integral_sub (hci.const_mul _) (integrable_const 1), integral_const_mul,
      inv_mul_cancel₀ hpos.ne', integral_const, integral_const, probReal_univ, one_smul, one_smul, sub_self, add_zero]
  rw [abs_of_nonneg (by linarith)]
  linarith

end RandomFieldIsing
