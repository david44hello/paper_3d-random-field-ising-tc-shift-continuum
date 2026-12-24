-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.Tight
public import RandomFieldIsing.Kernel.Approx

/-!
# The characteristic functions of the disorder field

For independent fields with mean zero and variance one the characteristic function of `W_R φ` tends to `exp (-½ ∫ φ²)`.
`W_R φ` is a sum of independent terms `e_i g_i` with `∑ e_i² → ∫ φ²` and `max |e_i| → 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- Products of numbers of modulus at most one. -/
theorem norm_prod_sub_prod_le_sum {ι : Type*} (I : Finset ι) {p q : ι → ℂ} (hp : ∀ i, ‖p i‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ‖∏ i ∈ I, p i - ∏ i ∈ I, q i‖ ≤ ∑ i ∈ I, ‖p i - q i‖ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 : p j * ∏ i ∈ I, p i - q j * ∏ i ∈ I, q i = (p j - q j) * ∏ i ∈ I, p i + q j * (∏ i ∈ I, p i - ∏ i ∈ I, q i) := by ring
    have h2 : ‖∏ i ∈ I, p i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hp i
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) h2
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hq j)).trans ih

/-- The characteristic function of `ν` near zero, compared with the one of the normal law. -/
theorem exists_charFun_close {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∫ x, x ∂ν = 0) (h1 : ∫ x, x ^ 2 ∂ν = 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, |s| ≤ s₀ →
      ‖(∫ x, Complex.exp ((s * x : ℝ) * Complex.I) ∂ν) - Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ)‖ ≤ δ * s ^ 2 := by
  have h2 := taylor_charFun_two (P := ν) (X := fun x => x) aemeasurable_id h0 h1
  have h3 := h2.def (half_pos hδ)
  have h4 : ∀ᶠ s : ℝ in 𝓝 0, |s| ^ 2 ≤ δ := by
    have h : Tendsto (fun s : ℝ => |s| ^ 2) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ 2)) := (continuous_abs.pow 2).tendsto 0
    rw [abs_zero, zero_pow two_ne_zero] at h
    exact h.eventually (ge_mem_nhds hδ)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (h3.and h4)
  refine ⟨r / 2, half_pos hr, fun s hs => ?_⟩
  obtain ⟨h5, h6⟩ := hball (show dist s 0 < r by rw [Real.dist_eq, sub_zero]; linarith)
  have h7 : charFun (ν.map fun x => x) s = ∫ x, Complex.exp ((s * x : ℝ) * Complex.I) ∂ν := by
    rw [Measure.map_id', charFun_apply_real]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    push_cast
    rfl
  rw [h7, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)] at h5
  have h8 : ‖((1 - s ^ 2 / 2 : ℝ) : ℂ) - Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ)‖ ≤ δ / 2 * s ^ 2 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    set u : ℝ := s ^ 2 / 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have h9 := Real.add_one_le_exp (-u)
    have h10 : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
      have h11 : Real.exp (-u) ≤ (1 + u)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
      refine h11.trans ?_
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [pow_nonneg hu0 3]
    rw [abs_le]
    have h12 : u ^ 2 ≤ δ / 2 * s ^ 2 := by
      rw [sq_abs] at h6
      rw [hu]
      nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_right h6 (sq_nonneg s)]
    constructor <;> nlinarith [sq_nonneg u]
  have h9 : (∫ x, Complex.exp ((s * x : ℝ) * Complex.I) ∂ν) - Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ)
      = ((∫ x, Complex.exp ((s * x : ℝ) * Complex.I) ∂ν) - (1 - (s : ℂ) ^ 2 / 2))
        + (((1 - s ^ 2 / 2 : ℝ) : ℂ) - Complex.exp ((-(s ^ 2 / 2) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [h9]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- A smooth function of compact support on the cells of side `1 / R`: the sum of the squares of the integrals. -/
theorem tendsto_sum_cellMass_sq {n : ℕ} (φ : TestFn n) :
    Tendsto (fun R : ℝ => ∑ i ∈ cellRange R n, (R ^ (3 / 2 : ℝ) * cellMass R φ i) ^ 2) atTop (𝓝 (∫ x, φ x ^ 2)) := by
  have hc : Continuous (φ : Space → ℝ) := φ.contDiff.continuous
  have hφ : Integrable (φ : Space → ℝ) := hc.integrable_of_hasCompactSupport φ.hasCompactSupport
  have huc : UniformContinuous (φ : Space → ℝ) := φ.hasCompactSupport.uniformContinuous_of_continuous hc
  have hI0 : 0 ≤ ∫ x, |φ x| := integral_nonneg fun x => abs_nonneg _
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨d, hd, hdφ⟩ := Metric.uniformContinuous_iff.mp huc (η / ((∫ x, |φ x|) + 1)) (by positivity)
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2 / d)] with R hR0 hRd
  -- the mean of `φ` over the cell
  set m : Site → ℝ := fun i => R ^ 3 * cellMass R φ i with hm
  have h1 : ∑ i ∈ cellRange R n, (R ^ (3 / 2 : ℝ) * cellMass R φ i) ^ 2 = ∫ x, m (siteOf R x) * φ x := by
    rw [(integral_cell R m φ).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, rpow_sq_eq hR0, hm]
    simp only [cellMass]
    ring
  have hcell : ∀ x y : Space, siteOf R x = siteOf R y → dist x y < d := fun x y hxy => by
    have hk : ∀ k, |x k - y k| ≤ 1 / R := fun k => by
      have h2 : ⌊R * x k⌋ = ⌊R * y k⌋ := congrFun hxy k
      have h3 := (Int.abs_sub_lt_one_of_floor_eq_floor h2).le
      rw [← mul_sub, abs_mul, abs_of_pos hR0] at h3
      rwa [le_div_iff₀ hR0, mul_comm]
    have h2 : ‖x - y‖ ≤ 2 * (1 / R) := norm_le_two_mul (by positivity) fun k => hk k
    rw [dist_eq_norm]
    refine lt_of_le_of_lt h2 ?_
    rw [mul_one_div, div_lt_iff₀ hR0]
    rwa [div_lt_iff₀ hd, mul_comm] at hRd
  have hmean : ∀ x : Space, |m (siteOf R x) - φ x| ≤ η / ((∫ x, |φ x|) + 1) := fun x => by
    set C := siteOf R ⁻¹' {siteOf R x} with hC
    have hv : volume.real C = (R ^ 3)⁻¹ := volume_cell hR0 _
    have hfin : volume C ≠ ⊤ := volume_cell_ne_top hR0 _
    have h2 : m (siteOf R x) - φ x = R ^ 3 * ∫ y in C, (φ y - φ x) := by
      rw [integral_sub hφ.integrableOn (integrableOn_const hfin), setIntegral_const, hv, smul_eq_mul, hm]
      simp only [cellMass]
      field_simp
      rfl
    have h3 : ‖∫ y in C, (φ y - φ x)‖ ≤ η / ((∫ x, |φ x|) + 1) * volume.real C := by
      refine norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hfin) fun y hy => ?_
      rw [← dist_eq_norm]
      exact (hdφ (hcell y x hy)).le
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < R ^ 3)]
    rw [Real.norm_eq_abs, hv] at h3
    calc R ^ 3 * |∫ y in C, (φ y - φ x)| ≤ R ^ 3 * (η / ((∫ x, |φ x|) + 1) * (R ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp
  have hφ2 : Integrable fun x => φ x ^ 2 := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mp φ.memLp
  have h2 : ∑ i ∈ cellRange R n, (R ^ (3 / 2 : ℝ) * cellMass R φ i) ^ 2 - ∫ x, φ x ^ 2 = ∫ x, (m (siteOf R x) - φ x) * φ x := by
    rw [h1, ← integral_sub (integral_cell R m φ).1 hφ2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [Real.dist_eq, h2]
  have h3 : |∫ x, (m (siteOf R x) - φ x) * φ x| ≤ ∫ x, η / ((∫ x, |φ x|) + 1) * |φ x| := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (hφ.abs.const_mul _)
      (Eventually.of_forall fun x => ?_))
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right (hmean x) (abs_nonneg _)
  refine lt_of_le_of_lt h3 ?_
  rw [integral_const_mul, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **The characteristic function of the disorder field.** -/
theorem tendsto_charFun_disorder {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∫ x, x ∂ν = 0) (h2 : Integrable (fun x => x ^ 2) ν)
    (h1 : ∫ x, x ^ 2 ∂ν = 1) {n : ℕ} (φ : TestFn n) :
    Tendsto (fun R : ℝ => ∫ g : Site → ℝ, Complex.exp (((cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n φ : ℝ) * Complex.I)
      ∂fieldLaw ν) atTop (𝓝 (Complex.exp (-(∫ x, φ x ^ 2 : ℝ) / 2))) := by
  have hc : Continuous (φ : Space → ℝ) := φ.contDiff.continuous
  set I : ℝ := ∫ x, φ x ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  set e : ℝ → Site → ℝ := fun R i => R ^ (3 / 2 : ℝ) * cellMass R φ i with he
  -- the mean as a product
  have hprod : ∀ R : ℝ, ∫ g : Site → ℝ, Complex.exp (((cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n φ : ℝ) * Complex.I) ∂fieldLaw ν
      = ∏ i ∈ cellRange R n, ∫ x, Complex.exp ((e R i * x : ℝ) * Complex.I) ∂ν := fun R => by
    rw [← (integral_prod_fields ν (cellRange R n) (h := fun i x => Complex.exp ((e R i * x : ℝ) * Complex.I)) fun i _ =>
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I])).2]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [disorder_eval_eq_sum R φ subset_rfl g, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rfl
  -- the squares are small
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support φ.hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsmall : ∀ R : ℝ, 0 < R → ∀ i, |e R i| ≤ M * noiseScale R := fun R hR i => by
    have h3 : ‖∫ x in siteOf R ⁻¹' {i}, φ x‖ ≤ M * volume.real (siteOf R ⁻¹' {i}) :=
      norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (volume_cell_ne_top hR i)) fun x _ => hM x
    rw [volume_cell hR, Real.norm_eq_abs] at h3
    have hp : (0 : ℝ) < R ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hR _
    rw [he, abs_mul, abs_of_pos hp, ← rpow_mul_inv_cube hR]
    calc R ^ (3 / 2 : ℝ) * |cellMass R φ i| ≤ R ^ (3 / 2 : ℝ) * (M * (R ^ 3)⁻¹) := mul_le_mul_of_nonneg_left h3 hp.le
      _ = _ := by ring
  have hnoise : Tendsto noiseScale atTop (𝓝 0) := by
    unfold noiseScale
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop (by norm_num)))
  have hsum := tendsto_sum_cellMass_sq φ
  -- the comparison with the normal law
  have hgauss : Tendsto (fun R : ℝ => ∏ i ∈ cellRange R n, Complex.exp ((-(e R i ^ 2 / 2) : ℝ) : ℂ)) atTop
      (𝓝 (Complex.exp (-(I : ℝ) / 2))) := by
    have h3 : ∀ R : ℝ, ∏ i ∈ cellRange R n, Complex.exp ((-(e R i ^ 2 / 2) : ℝ) : ℂ)
        = Complex.exp ((-((∑ i ∈ cellRange R n, e R i ^ 2) / 2) : ℝ) : ℂ) := fun R => by
      rw [← Complex.exp_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
      push_cast
      rfl
    simp only [h3]
    have h4 : Complex.exp (-(I : ℝ) / 2) = Complex.exp ((-(I / 2) : ℝ) : ℂ) := by
      congr 1
      push_cast
      ring
    rw [h4]
    exact (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp ((hsum.div_const 2).neg)
  have hdiff : Tendsto (fun R : ℝ => (∏ i ∈ cellRange R n, ∫ x, Complex.exp ((e R i * x : ℝ) * Complex.I) ∂ν)
      - ∏ i ∈ cellRange R n, Complex.exp ((-(e R i ^ 2 / 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨s₀, hs₀, hclose⟩ := exists_charFun_close h0 h1 (show 0 < η / (I + 2) by positivity)
    have h3 : Tendsto (fun R => M * noiseScale R) atTop (𝓝 0) := by simpa using hnoise.const_mul M
    filter_upwards [eventually_gt_atTop 0, h3.eventually (ge_mem_nhds hs₀), hsum.eventually (gt_mem_nhds (lt_add_one I))]
      with R hR h4 h5
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_prod_sub_prod_le_sum _ (fun i => ?_) fun i => ?_) ?_
    · refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)).trans ?_
      rw [probReal_univ, mul_one]
    · rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (e R i)])
    · refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hclose (e R i) ((hsmall R hR i).trans h4)) ?_
      rw [← Finset.mul_sum, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h6 : ∑ i ∈ cellRange R n, e R i ^ 2 < I + 1 := h5
      nlinarith
  have h := hdiff.add hgauss
  rw [zero_add] at h
  refine h.congr fun R => ?_
  rw [hprod R]
  ring

end RandomFieldIsing
