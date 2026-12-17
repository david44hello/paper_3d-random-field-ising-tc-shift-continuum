-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric field laws and the pressure interpolation

The second moment of the field suffices to control both rescaled
hyperbolic tangent moments, even without a finite fourth moment.
-/

public section
namespace RandomFieldIsing

open MeasureTheory Filter Real
open scoped Topology

theorem field_tanh_deriv (x : ℝ) : HasDerivAt Real.tanh ((1 / Real.cosh x) ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq, ← one_pow 2 (M := ℝ), ← div_pow] at h
  simpa only [← Real.tanh_eq_sinh_div_cosh] using h

theorem field_tanh_continuous : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x => (field_tanh_deriv x).continuousAt

theorem field_tanh_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.tanh) (f' := fun t => (1 / Real.cosh t) ^ 2) (C := 1)
    (fun t _ => (field_tanh_deriv t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (div_nonneg zero_le_one (cosh_pos t).le)
        ((div_le_one (cosh_pos t)).mpr (one_le_cosh t)))
    (Set.mem_univ 0) (Set.mem_univ x)
  simpa using h

private theorem field_tanh_scaled_sq (ε x : ℝ) (hε : ε ≠ 0) :
    (Real.tanh (ε * x) / ε) ^ 2 ≤ x ^ 2 := by
  refine sq_le_sq.mpr ?_
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hε)]
  simpa [abs_mul, mul_comm] using field_tanh_abs (ε * x)

private theorem field_tanh_ratio_limit (x : ℝ) :
    Tendsto (fun ε : ℝ => Real.tanh (ε * x) / ε) (𝓝[>] 0) (𝓝 x) := by
  have h : HasDerivAt (fun ε : ℝ => Real.tanh (ε * x)) x 0 := by
    simpa [Function.comp_def] using
      (field_tanh_deriv (0 * x)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).mul_const x)
  simpa [smul_eq_mul, div_eq_inv_mul] using h.tendsto_slope_zero_right

theorem tanh_moments_proof (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    (∀ ε : ℝ, ε ≠ 0 → ∫ x, (Real.tanh (ε * x) / ε) ^ 2 ∂ν ≤ 1) ∧
      Tendsto (fun ε => (∫ x, Real.tanh (ε * x) ^ 2 ∂ν) / ε ^ 2) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε => (∫ x, Real.tanh (ε * x) ^ 4 ∂ν) / ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have cont (ε : ℝ) : Continuous (fun x => Real.tanh (ε * x) / ε) :=
    (field_tanh_continuous.comp (continuous_const.mul continuous_id')).div_const ε
  have bound (ε : ℝ) (hε : ε ≠ 0) (x : ℝ) :
      ‖(Real.tanh (ε * x) / ε) ^ 2‖ ≤ x ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact field_tanh_scaled_sq ε x hε
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    exact (integral_mono (h2.mono' ((cont ε).pow 2).aestronglyMeasurable
      (.of_forall (bound ε hε))) h2 (field_tanh_scaled_sq ε · hε)).trans_eq hvar
  · simp_rw [← integral_div, ← div_pow]
    rw [← hvar]
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun ε =>
      ((cont ε).pow 2).aestronglyMeasurable) ?_ h2 (.of_forall fun x =>
        (field_tanh_ratio_limit x).pow 2)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact .of_forall (bound ε (ne_of_gt hε))
  · let F (ε x : ℝ) := (Real.tanh (ε * x) / ε) ^ 2 * Real.tanh (ε * x) ^ 2
    have heq (ε x : ℝ) : Real.tanh (ε * x) ^ 4 / ε ^ 2 = F ε x := by
      unfold F
      rw [div_pow, div_mul_eq_mul_div, ← pow_add]
    simp_rw [← integral_div, heq]
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ : ℝ, (0 : ℝ) ∂ν) by simp]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h2 ?_
    · exact .of_forall fun ε => (((cont ε).pow 2).mul
        ((field_tanh_continuous.comp (continuous_const.mul continuous_id')).pow 2)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine .of_forall fun x => ?_
      unfold F
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (Real.tanh_sq_lt_one _).le) |>.trans (bound ε (ne_of_gt hε) x)
    · refine .of_forall fun x => ?_
      have hsmall : Tendsto (fun ε : ℝ => Real.tanh (ε * x)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (field_tanh_continuous.comp (continuous_id'.mul continuous_const)).continuousWithinAt
          (x := (0 : ℝ)) (s := Set.Ioi 0) (f := fun y => Real.tanh (y * x)) |>.tendsto
      simpa [F] using ((field_tanh_ratio_limit x).pow 2).mul (hsmall.pow 2)


end RandomFieldIsing
