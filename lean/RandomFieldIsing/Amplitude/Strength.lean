-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.UniformSquares
public import RandomFieldIsing.Weak.Crossover

/-!
# The strength of the field at the scale `R`

`strength β R = b_R / R^(3/2)` is positive and tends to zero, `ε² χ_R` stays between two constants, and the functions
`tanh (ε x) / ε` of the disorder satisfy the hypotheses of the universality theorem.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

theorem strength_eq (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    strength β R = bScale (blockScale (stateCorr β)) R / R ^ (3 / 2 : ℝ) := by
  have h1 : √(R ^ 3) = R ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR]
    norm_num
  rw [strength, noiseScale, h1, ← div_eq_mul_inv]
  rfl

variable {β e K : ℝ}

theorem strength_pos (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) : 0 < strength β R := by
  rw [strength_eq β (by linarith)]
  exact div_pos (bScale_pos hβ hR) (Real.rpow_pos_of_pos (by linarith) _)

theorem bOf_pos (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) : 0 < bOf β R := bScale_pos hβ hR

theorem exists_strength_bounds (hβ : 0 ≤ β) (hA : AvgBounds β e K) :
    ∃ θ Θ : ℝ, 0 < θ ∧ 0 < Θ ∧ ∀ R : ℝ, 1 ≤ R →
      θ ≤ strength β R ^ 2 * chi β ⌊R⌋₊ ∧ strength β R ^ 2 * chi β ⌊R⌋₊ ≤ Θ := by
  obtain ⟨θ, Θ, hθ, hΘ, h⟩ := exists_crossover_bounds hβ hA
  refine ⟨θ, Θ, hθ, hΘ, fun R hR => ?_⟩
  rw [chi_eq β (Nat.le_floor (by exact_mod_cast hR)), strength_eq β (by linarith)]
  exact h R hR

/-- The susceptibility of a cube grows at least linearly. -/
theorem mul_le_chi (hβ : 0 ≤ β) (hA : AvgBounds β e K) {n : ℕ} (hn : 1 ≤ n) : avg β 1 / K * n ≤ chi β n := by
  have hK := hA.K_pos hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 := hA.growth 1 n le_rfl hn
  rw [Nat.cast_one, div_one] at h1
  have h2 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hav := avg_pos hβ hn
  rw [chi_eq β hn, div_mul_eq_mul_div, div_le_iff₀ hK]
  calc avg β 1 * n ≤ K * (n : ℝ) ^ (3 / 2 : ℝ) * avg β n * n := mul_le_mul_of_nonneg_right h1 hn0.le
    _ ≤ K * (n : ℝ) ^ 2 * avg β n * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK.le) hav.le) hn0.le
    _ = (n : ℝ) ^ 3 * avg β n * K := by ring

theorem tendsto_strength (hβ : 0 ≤ β) (hA : AvgBounds β e K) : Tendsto (strength β) atTop (𝓝 0) := by
  obtain ⟨θ, Θ, -, hΘ, h⟩ := exists_strength_bounds hβ hA
  have hK := hA.K_pos hβ
  have hav := avg_pos hβ (le_refl 1)
  have hc : 0 < avg β 1 / K := by positivity
  have hfloor : Tendsto (fun R : ℝ => ((⌊R⌋₊ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have h1 : Tendsto (fun R : ℝ => Θ / (avg β 1 / K * (⌊R⌋₊ : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hfloor.const_mul_atTop hc)
  have h2 : Tendsto (fun R : ℝ => strength β R ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun R => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR)
    have hn0 : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mul_le_chi hβ hA hn) (sq_nonneg _)).trans (h R hR).2
  have h3 := h2.sqrt
  rw [Real.sqrt_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact Real.sqrt_sq (strength_nonneg β hR)

/-- `tanh (ε x) / ε` tends to `x`. -/
theorem tendsto_tanh_div (x : ℝ) : Tendsto (fun ε : ℝ => Real.tanh (ε * x) / ε) (𝓝[≠] 0) (𝓝 x) := by
  have h0 : HasDerivAt (fun ε : ℝ => ε * x) x 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const x
  have h1 := HasDerivAt.comp (0 : ℝ) (h₂ := Real.tanh) (h := fun ε : ℝ => ε * x) (field_tanh_deriv (0 * x)) h0
  have h2 := h1.tendsto_slope_zero
  simp only [Function.comp_apply, zero_mul, Real.cosh_zero, div_one, one_pow, one_mul, zero_add, Real.tanh_zero, sub_zero,
    smul_eq_mul] at h2
  exact h2.congr fun ε => by rw [div_eq_inv_mul]

/-- **The functions `tanh (ε x) / ε` of the disorder** satisfy the hypotheses of the universality theorem. -/
theorem disorder_tanh (hβ : 0 ≤ β) (hA : AvgBounds β e K) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    Disorder ν fun R x => Real.tanh (strength β R * x) / strength β R := by
  have hm : ∀ ε : ℝ, Continuous fun x : ℝ => Real.tanh (ε * x) / ε := fun ε =>
    (field_tanh_continuous.comp (continuous_const.mul continuous_id')).div_const ε
  have hle : ∀ ε x : ℝ, |Real.tanh (ε * x) / ε| ≤ |x| := fun ε x => by
    rcases eq_or_ne ε 0 with rfl | hε
    · simp
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hε), mul_comm |x|, ← abs_mul]
      exact field_tanh_abs _
  have hsq : ∀ ε : ℝ, Integrable (fun x => (Real.tanh (ε * x) / ε) ^ 2) ν := fun ε =>
    hint.mono' ((hm ε).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle ε x) 2)
  refine ⟨inferInstance, ?_, hint, hvar, fun R => ⟨(hm _).measurable, ?_, hsq _⟩, fun R => ?_, ?_⟩
  · have h : ∫ x, x ∂ν = ∫ x, -x ∂ν := by
      conv_lhs => rw [← hsymm]
      exact integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
    rw [integral_neg] at h
    linarith
  · rw [integral_div, integral_tanh_eq_zero ν hsymm, zero_div]
  · refine (integral_mono (hsq _) hint fun x => ?_).trans hvar.le
    simp only
    rw [← sq_abs, ← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle _ x) 2
  · have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * x ^ 2)
      (Eventually.of_forall fun R => (((hm _).sub continuous_id').pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun R => Eventually.of_forall fun x => ?_) (hint.const_mul 4)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |Real.tanh (strength β R * x) / strength β R - x| ≤ 2 * |x| := by
        have h2 := abs_sub (Real.tanh (strength β R * x) / strength β R) x
        linarith [hle (strength β R) x]
      calc (Real.tanh (strength β R * x) / strength β R - x) ^ 2
          = |Real.tanh (strength β R * x) / strength β R - x| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * |x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 * x ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    · have h1 : Tendsto (strength β) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_strength hβ hA, (eventually_ge_atTop 1).mono fun R hR =>
          (strength_pos hβ hR).ne'⟩
      have h2 := (((tendsto_tanh_div x).comp h1).sub_const x).pow 2
      rw [sub_self] at h2
      simpa using h2

/-- The variables of the multilinear polynomials. -/
theorem noiseScale_mul_tanh (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    noiseScale R * (Real.tanh (strength β R * x) / strength β R) = Real.tanh (strength β R * x) / bOf β R := by
  have hb := (bOf_pos hβ hR).ne'
  have hn : noiseScale R ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 : strength β R = bOf β R * noiseScale R := rfl
  rw [show Real.tanh (strength β R * x) / strength β R = Real.tanh (strength β R * x) / (bOf β R * noiseScale R) by rw [← h1]]
  field_simp

end RandomFieldIsing
