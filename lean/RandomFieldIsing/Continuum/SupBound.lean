-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.Space
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The Sobolev bound `sup |φ| ≤ C ‖φ‖` in three dimensions

The norm of `TestFn n` is `(‖φ‖² + ‖Δ φ‖²)^(1/2)` of `L²`.  By Fourier inversion `|φ x| ≤ ∫ |𝓕 φ|`, and
`(1 + 4π²‖ξ‖²) 𝓕 φ` is the Fourier transform of `φ - Δ φ`.  The function `(1 + ‖ξ‖²)⁻¹` is in `L²(ℝ³)` because `4 > 3`, so
the bound follows from the inequality of Cauchy and Schwarz and Plancherel's theorem.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff InnerProductSpace Laplacian FourierTransform SchwartzMap

namespace RandomFieldIsing

/-- The Fourier transform of `f - Δ f` is `(1 + 4π²‖ξ‖²) 𝓕 f`. -/
theorem fourier_sub_laplacian (f : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (f - Δ f) ξ = ((1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 f ξ := by
  have hg : (fun x : Space => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  have h : 𝓕 (Δ f) = -(2 * Real.pi) ^ 2 • SchwartzMap.smulLeftCLM ℂ (fun x : Space => ‖x‖ ^ 2) (𝓕 f) := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq]
  have hsub : 𝓕 (f - Δ f) = 𝓕 f - 𝓕 (Δ f) := (FourierTransform.fourierCLM ℂ 𝓢(Space, ℂ)).map_sub f (Δ f)
  rw [hsub, h, sub_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- The weight `(1 + ‖ξ‖²)⁻¹` is square integrable on `ℝ³`. -/
theorem integrable_weight_sq : Integrable fun ξ : Space => ((1 + ‖ξ‖ ^ 2)⁻¹) ^ 2 := by
  have h : (Module.finrank ℝ Space : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  refine (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Space)) h).congr (Eventually.of_forall fun ξ => ?_)
  have h1 : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by positivity
  change (1 + ‖ξ‖ ^ 2) ^ (-4 / 2 : ℝ) = ((1 + ‖ξ‖ ^ 2)⁻¹) ^ 2
  rw [show (-4 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1, Real.rpow_natCast, inv_pow]

/-- The bound for Schwartz functions, with the square root of the integral of `|f - Δ f|²`. -/
theorem norm_schwartz_le (f : 𝓢(Space, ℂ)) (x : Space) :
    ‖f x‖ ≤ √(∫ ξ : Space, ((1 + ‖ξ‖ ^ 2)⁻¹) ^ 2) * √(∫ y, ‖(f - Δ f) y‖ ^ 2) := by
  set g : 𝓢(Space, ℂ) := f - Δ f with hgdef
  have h1 : ‖f x‖ ≤ ∫ ξ, ‖𝓕 f ξ‖ := by
    have h : f x = ∫ ξ, Real.fourierChar (inner ℝ ξ x) • 𝓕 f ξ := by
      conv_lhs => rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(Space, ℂ)) f]
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    rw [h]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp
  have hw : ∀ ξ : Space, 0 ≤ (1 + ‖ξ‖ ^ 2)⁻¹ := fun ξ => by positivity
  have h2 : ∀ ξ, ‖𝓕 f ξ‖ ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * ‖𝓕 g ξ‖ := fun ξ => by
    have hp : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have hle : 1 + ‖ξ‖ ^ 2 ≤ 1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
    have h0 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [hgdef, fourier_sub_laplacian, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0.le.trans hle),
      inv_mul_eq_div, le_div_iff₀ h0, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hwm : MemLp (fun ξ : Space => (1 + ‖ξ‖ ^ 2)⁻¹) 2 volume :=
    (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr integrable_weight_sq
  have hgm : MemLp (fun ξ : Space => ‖𝓕 g ξ‖) 2 volume := ((𝓕 g).memLp 2).norm
  have h3 : ∫ ξ, ‖𝓕 f ξ‖ ≤ ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ * ‖𝓕 g ξ‖ :=
    integral_mono (𝓕 f).integrable.norm (hwm.integrable_mul hgm) h2
  have h4 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure Space)) Real.HolderConjugate.two_two
    (Eventually.of_forall hw) (Eventually.of_forall fun ξ => norm_nonneg (𝓕 g ξ)) (by simpa using hwm) (by simpa using hgm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h4
  rw [SchwartzMap.integral_norm_sq_fourier] at h4
  exact h1.trans (h3.trans h4)

/-- The function `φ` as a complex Schwartz function. -/
noncomputable def TestFn.toSchwartz {n : ℕ} (φ : TestFn n) : 𝓢(Space, ℂ) :=
  (φ.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

theorem TestFn.toSchwartz_apply {n : ℕ} (φ : TestFn n) (x : Space) : φ.toSchwartz x = (φ x : ℂ) := rfl

theorem TestFn.laplacian_toSchwartz {n : ℕ} (φ : TestFn n) (x : Space) :
    Δ φ.toSchwartz x = (Δ (φ : Space → ℝ) x : ℂ) := by
  rw [SchwartzMap.laplacian_apply]
  exact (φ.contDiff.contDiffAt.of_le (by norm_num)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)

/-- The Sobolev bound in three dimensions: the supremum of `φ` is at most a constant times the norm of `H²`. -/
theorem exists_sup_le : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (φ : TestFn n) (x : Space), |φ x| ≤ C * ‖φ‖ := by
  set A : ℝ := √(∫ ξ : Space, ((1 + ‖ξ‖ ^ 2)⁻¹) ^ 2) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨A * 2 + 1, by positivity, fun n φ x => ?_⟩
  have h1 := norm_schwartz_le φ.toSchwartz x
  rw [TestFn.toSchwartz_apply, Complex.norm_real, Real.norm_eq_abs] at h1
  have hi1 : Integrable fun y => φ y ^ 2 :=
    (memLp_two_iff_integrable_sq φ.memLp.aestronglyMeasurable).mp φ.memLp
  have hi2 : Integrable fun y => Δ (φ : Space → ℝ) y ^ 2 :=
    (memLp_two_iff_integrable_sq φ.memLp_laplacian.aestronglyMeasurable).mp φ.memLp_laplacian
  have h2 : ∫ y, ‖(φ.toSchwartz - Δ φ.toSchwartz) y‖ ^ 2 ≤ (2 * ‖φ‖) ^ 2 := by
    have h3 : ∀ y, ‖(φ.toSchwartz - Δ φ.toSchwartz) y‖ ^ 2 = (φ y - Δ (φ : Space → ℝ) y) ^ 2 := fun y => by
      rw [sub_apply, TestFn.toSchwartz_apply, TestFn.laplacian_toSchwartz, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h4 : ∫ y, (φ y - Δ (φ : Space → ℝ) y) ^ 2 ≤ ∫ y, (2 * φ y ^ 2 + 2 * Δ (φ : Space → ℝ) y ^ 2) :=
      integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) ((hi1.const_mul 2).add (hi2.const_mul 2))
        (Eventually.of_forall fun y => by
          change (φ y - Δ (φ : Space → ℝ) y) ^ 2 ≤ 2 * φ y ^ 2 + 2 * Δ (φ : Space → ℝ) y ^ 2
          nlinarith [sq_nonneg (φ y + Δ (φ : Space → ℝ) y)])
    rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul] at h4
    simp only [h3]
    nlinarith [TestFn.norm_sq φ, sq_nonneg ‖φ‖]
  have h5 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (by positivity)] at h5
  nlinarith [mul_le_mul_of_nonneg_left h5 hA0, norm_nonneg φ]

end RandomFieldIsing
