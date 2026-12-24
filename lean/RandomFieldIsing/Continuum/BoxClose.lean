-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.WindowCut
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The box sums of the disorder are close to values of the field `W_R`

For a box `a` the sum `b⁻¹ ∑_{i ∈ box a} tanh (ε g_i)` is close to `t W_R χ` in the second mean, if `ε R^(3/2) / b → t` and `χ` is a
smooth function close to the indicator of the box in `L²`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace RandomFieldIsing

/-- The indicator of a box is close to a test function in `L²`. -/
theorem exists_testFn_close {m : ℕ} (hm : 1 ≤ m) (a : Site) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (χ : TestFn n), ∫ z, ((if siteOf m z = a then 1 else 0) - χ z) ^ 2 ≤ η := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hset : MeasurableSet (siteOf m ⁻¹' {a}) := measurableSet_cell m a
  have hf : MemLp ((siteOf m ⁻¹' {a}).indicator fun _ => (1 : ℝ)) 2 (volume : Measure Space) :=
    memLp_indicator_const 2 hset.nullMeasurableSet 1 (Or.inr (volume_cell_ne_top hm0 a))
  obtain ⟨g, hg1, hg2, hg3⟩ := hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (Real.sqrt_pos.mpr hη)
  obtain ⟨r, hr⟩ := hg1.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨n, hn⟩ := exists_nat_ge r
  obtain ⟨χ, hχ⟩ : ∃ χ : TestFn n, ∀ z, χ z = g z := ⟨⟨g, hg2, hr.trans (Metric.closedBall_subset_closedBall hn)⟩, fun z => rfl⟩
  refine ⟨n, χ, ?_⟩
  have hgL : MemLp g 2 (volume : Measure Space) := hg2.continuous.memLp_of_hasCompactSupport hg1
  have hd := hf.sub hgL
  have h1 : eLpNorm (((siteOf m ⁻¹' {a}).indicator fun _ => (1 : ℝ)) - g) 2 (volume : Measure Space)
      = ENNReal.ofReal (√(∫ z, (((siteOf m ⁻¹' {a}).indicator (fun _ => (1 : ℝ)) - g) z) ^ 2)) := by
    rw [hd.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    norm_num
  rw [h1, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _), Real.sqrt_le_sqrt_iff hη.le] at hg3
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))) hg3
  simp only [Pi.sub_apply, hχ]
  by_cases hz : siteOf m z = a
  · rw [if_pos hz, Set.indicator_of_mem (show z ∈ siteOf m ⁻¹' {a} from hz)]
  · rw [if_neg hz, Set.indicator_of_notMem (show z ∉ siteOf m ⁻¹' {a} from hz)]

theorem tendsto_ratio_of_strength {β : ℝ} {ε : ℝ → ℝ} {t : ℝ} (hβ : 0 ≤ β)
    (hε : Tendsto (fun R => ε R * R ^ (3 / 2 : ℝ) / bOf β R) atTop (𝓝 t)) :
    Tendsto (fun R => ε R / strength β R) atTop (𝓝 t) := by
  refine hε.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have h1 : strength β R = bOf β R / R ^ (3 / 2 : ℝ) := strength_eq β (by linarith)
  have hb := (bOf_pos hβ hR).ne'
  have hR3 : (0 : ℝ) < R ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [h1]
  field_simp

section Noise

variable {β e K : ℝ} (hβ : 0 ≤ β) (hA : AvgBounds β e K) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)

omit hβ hA in
include hsymm in
theorem isCentred_tanh_div (ε b : ℝ) : IsCentred ν fun x => Real.tanh (ε * x) / b := by
  have hc : Continuous fun x : ℝ => Real.tanh (ε * x) / b :=
    (field_tanh_continuous.comp (continuous_const.mul continuous_id')).div_const b
  refine ⟨hc.measurable, by rw [integral_div, integral_tanh_eq_zero ν hsymm, zero_div], ?_⟩
  refine Integrable.of_bound (hc.pow 2).aestronglyMeasurable ((1 / |b|) ^ 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_div]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (Real.abs_tanh_lt_one _).le (abs_nonneg _)) 2

include hβ hint hvar in
theorem integral_tanh_div_sq_le {R ε T : ℝ} (hR : 1 ≤ R) (hε : |ε| ≤ T * strength β R) :
    ∫ x, (Real.tanh (ε * x) / bOf β R) ^ 2 ∂ν ≤ T ^ 2 * (R ^ 3)⁻¹ := by
  have hb := bOf_pos hβ hR
  simp only [div_pow]
  rw [integral_div, div_le_iff₀ (by positivity)]
  refine (integral_tanh_sq_le ν hint hvar ε).trans ?_
  have h := pow_le_pow_left₀ (abs_nonneg ε) hε 2
  rw [sq_abs, mul_pow, strength_sq β (by linarith)] at h
  linarith

include hβ hA hint in
/-- The one-site variables, scaled, tend to `t` times the disorder. -/
theorem tendsto_site_noise {ε : ℝ → ℝ} {t : ℝ} (hε : Tendsto (fun R => ε R / strength β R) atTop (𝓝 t)) :
    Tendsto (fun R => ∫ x, (Real.tanh (ε R * x) / strength β R - t * x) ^ 2 ∂ν) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) ∂ν := by simp
  have hs := tendsto_strength hβ hA
  have hpos : ∀ᶠ R in atTop, 0 < strength β R := (eventually_ge_atTop 1).mono fun R hR => strength_pos hβ hR
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h := hε.mul hs
    rw [mul_zero] at h
    exact h.congr' (hpos.mono fun R hR => by field_simp)
  have hbd : ∀ᶠ R in atTop, |ε R / strength β R| ≤ |t| + 1 :=
    (hε.abs.eventually (gt_mem_nhds (lt_add_one |t|))).mono fun R hR => hR.le
  have hc : ∀ R, Continuous fun x : ℝ => (Real.tanh (ε R * x) / strength β R - t * x) ^ 2 := fun R =>
    (((field_tanh_continuous.comp (continuous_const.mul continuous_id')).div_const _).sub (continuous_const.mul continuous_id')).pow 2
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (2 * |t| + 1) ^ 2 * x ^ 2)
    (Eventually.of_forall fun R => (hc R).aestronglyMeasurable) ?_ (hint.const_mul _) (Eventually.of_forall fun x => ?_)
  · filter_upwards [hbd, hpos] with R h1 h2
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs, ← sq_abs (_ * x)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h3 : |Real.tanh (ε R * x) / strength β R| ≤ (|t| + 1) * |x| := by
      rw [abs_div, abs_of_pos h2, div_le_iff₀ h2]
      refine (field_tanh_abs _).trans ?_
      rw [abs_div, abs_of_pos h2, div_le_iff₀ h2] at h1
      rw [abs_mul]
      calc |ε R| * |x| ≤ (|t| + 1) * strength β R * |x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = _ := by ring
    have h4 := abs_sub (Real.tanh (ε R * x) / strength β R) (t * x)
    rw [abs_mul t] at h4
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |t| + 1)]
    linarith
  · -- the limit at a point
    have h1 : Tendsto (fun R => Real.tanh (ε R * x) / strength β R) atTop (𝓝 (t * x)) := by
      have h2 : ∀ u : ℝ, |Real.tanh u - u| ≤ |u| * u ^ 2 := fun u => by
        have hd : ∀ y ∈ Set.uIcc 0 u, HasDerivAt (fun y => Real.tanh y - y) (1 / Real.cosh y ^ 2 - 1) y := fun y _ => by
          have h := (field_tanh_deriv y).fun_sub (hasDerivAt_id' y)
          rwa [div_pow, one_pow] at h
        have h3 : ∀ y ∈ Set.uIcc 0 u, ‖1 / Real.cosh y ^ 2 - 1‖ ≤ u ^ 2 := fun y hy => by
          have hy2 : y ^ 2 ≤ u ^ 2 := by
            rw [← sq_abs y, ← sq_abs u]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            rcases le_total 0 u with hu | hu
            · rw [Set.uIcc_of_le hu] at hy
              rw [abs_of_nonneg hy.1, abs_of_nonneg hu]
              exact hy.2
            · rw [Set.uIcc_of_ge hu] at hy
              rw [abs_of_nonpos hy.2, abs_of_nonpos hu]
              linarith [hy.1]
          have h4 := Real.cosh_pos y
          have h5 : 1 / Real.cosh y ^ 2 = 1 - Real.tanh y ^ 2 := by
            rw [Real.tanh_eq_sinh_div_cosh]
            field_simp
            linarith [Real.cosh_sq y]
          rw [h5, Real.norm_eq_abs, show 1 - Real.tanh y ^ 2 - 1 = -(Real.tanh y ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg _)]
          refine le_trans ?_ hy2
          rw [← sq_abs (Real.tanh y), ← sq_abs y]
          exact pow_le_pow_left₀ (abs_nonneg _) (field_tanh_abs y) 2
        have h6 := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => Real.tanh y - y)
          (fun y hy => (hd y hy).hasDerivWithinAt) h3 Set.left_mem_uIcc Set.right_mem_uIcc
        simp only [Real.tanh_zero, sub_zero, Real.norm_eq_abs] at h6
        linarith
      have h3 : Tendsto (fun R => ε R / strength β R * x) atTop (𝓝 (t * x)) := hε.mul_const x
      have h4 : Tendsto (fun R => |ε R / strength β R| * |x| * (ε R * x) ^ 2) atTop (𝓝 0) := by
        have h := (hε.abs.mul_const |x|).mul ((hε0.mul_const x).pow 2)
        simpa using h
      have h5 : Tendsto (fun R => Real.tanh (ε R * x) / strength β R - ε R / strength β R * x) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ h4
        filter_upwards [hpos] with R hR
        have h6 : Real.tanh (ε R * x) / strength β R - ε R / strength β R * x
            = (Real.tanh (ε R * x) - ε R * x) / strength β R := by ring
        rw [h6, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hR, div_le_iff₀ hR]
        refine (h2 _).trans (le_of_eq ?_)
        rw [abs_mul]
        field_simp
      simpa using h5.add h3
    have h2 := (h1.sub_const (t * x)).pow 2
    simpa using h2

include hβ hA hsymm hint hvar in
/-- **The box sums are close to the values of `W_R`.** -/
theorem eventually_box_close {L m : ℕ} (hm : 1 ≤ m) {a : Site} (ha : a ∈ boxes L m) {n : ℕ} (χ : TestFn n) {t θ : ℝ}
    (hθ : 0 < θ) (hχ : ∫ z, ((if siteOf m z = a then 1 else 0) - χ z) ^ 2 ≤ θ / (4 * (t ^ 2 + 1))) {ε : ℝ → ℝ}
    (hε : Tendsto (fun R => ε R / strength β R) atTop (𝓝 t)) :
    ∀ᶠ R in atTop, Integrable (fun g : Site → ℝ => ((∑ i ∈ boxSites m R a, Real.tanh (ε R * g i) / bOf β R)
        - t * (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ) ^ 2) (fieldLaw ν) ∧
      ∫ g : Site → ℝ, ((∑ i ∈ boxSites m R a, Real.tanh (ε R * g i) / bOf β R)
        - t * (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ) ^ 2 ∂fieldLaw ν ≤ θ := by
  classical
  have hmean : ∫ x, x ∂ν = 0 := (disorder_tanh hβ hA ν hsymm hint hvar).mean
  have hid : Integrable (fun x : ℝ => x) ν :=
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint).integrable (by norm_num)
  set h : Site → ℝ := fun c => if c = a then 1 else 0 with hh
  have hh0 : ∀ c ∉ boxes L m, h c = 0 := fun c hc => if_neg fun hca => hc (by rw [hca]; exact ha)
  set ρ : ℝ → ℝ := fun R => ∫ x, (Real.tanh (ε R * x) / strength β R - t * x) ^ 2 ∂ν with hρ
  have hlim : Tendsto (fun R => 2 * ((2 * L + 1) ^ 3 * ρ R) + 2 * (t ^ 2 * ∫ z, (h (boxOf m R (siteOf R z)) - χ z) ^ 2)) atTop
      (𝓝 (2 * ((2 * L + 1) ^ 3 * 0) + 2 * (t ^ 2 * ∫ z, (h (siteOf m z) - χ z) ^ 2))) :=
    (((tendsto_site_noise hβ hA ν hint hε).const_mul _).const_mul 2).add
      (((tendsto_step_sub_sq hm hh0 χ).const_mul (t ^ 2)).const_mul 2)
  have hlt : 2 * ((2 * L + 1) ^ 3 * 0) + 2 * (t ^ 2 * ∫ z, (h (siteOf m z) - χ z) ^ 2) < θ := by
    have h1 := mul_le_mul_of_nonneg_left hχ (sq_nonneg t)
    have h2 : t ^ 2 * (θ / (4 * (t ^ 2 + 1))) ≤ θ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg t]
    have h3 : t ^ 2 * ∫ z, (h (siteOf m z) - χ z) ^ 2 ≤ θ / 4 := h1.trans h2
    linarith
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hlt)] with R hR hbound
  have hR0 : 0 < R := by linarith
  have hs := (strength_pos hβ hR).ne'
  have hb := (bOf_pos hβ hR).ne'
  have hn0 : noiseScale R ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  set f : ℝ → ℝ := fun x => Real.tanh (ε R * x) / bOf β R - t * (noiseScale R * x) with hf
  have hfeq : ∀ x, f x = noiseScale R * (Real.tanh (ε R * x) / strength β R - t * x) := fun x => by
    have h1 : strength β R = bOf β R * noiseScale R := rfl
    rw [hf, h1]
    field_simp
  have htc : Continuous fun x : ℝ => Real.tanh (ε R * x) := field_tanh_continuous.comp (continuous_const.mul continuous_id')
  have hti : Integrable (fun x : ℝ => Real.tanh (ε R * x) / bOf β R) ν :=
    (Integrable.of_bound htc.aestronglyMeasurable 1 (Eventually.of_forall fun x => (Real.abs_tanh_lt_one _).le)).div_const _
  have hxi : Integrable (fun x : ℝ => t * (noiseScale R * x)) ν := (hid.const_mul _).const_mul _
  have hfc : Continuous f := (htc.div_const _).sub (continuous_const.mul (continuous_const.mul continuous_id'))
  have hf2 : Integrable (fun x => f x ^ 2) ν := by
    have h1 : MemLp (fun x : ℝ => Real.tanh (ε R * x) / bOf β R) 2 ν :=
      MemLp.of_bound (htc.div_const _).aestronglyMeasurable (1 / |bOf β R|) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_div]
        exact div_le_div_of_nonneg_right (Real.abs_tanh_lt_one _).le (abs_nonneg _))
    have h2 : MemLp (fun x : ℝ => t * (noiseScale R * x)) 2 ν :=
      (((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint).const_mul _).const_mul _
    exact (memLp_two_iff_integrable_sq hfc.aestronglyMeasurable).mp (h1.sub h2)
  have hfC : IsCentred ν f := by
    refine ⟨hfc.measurable, ?_, hf2⟩
    rw [hf, integral_sub hti hxi, integral_div, integral_tanh_eq_zero ν hsymm, integral_const_mul, integral_const_mul, hmean]
    simp
  have hf2v : ∫ x, f x ^ 2 ∂ν = (R ^ 3)⁻¹ * ρ R := by
    rw [hρ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hfeq, mul_pow, noiseScale_sq hR0.le]
  have hsub := boxSites_subset_window (L := L) hm hR0 ha
  obtain ⟨u1, u2⟩ := integral_linear_sq hfC (boxSites m R a) fun _ => 1
  obtain ⟨v1, v2⟩ := integral_step_sub_disorder_sq_le (L := L) hmean hint hvar hm hh0 χ hR0
  have hcard : ((boxSites m R a).card : ℝ) ≤ ((2 * L + 1) * R) ^ 3 :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_window_le L hR)
  have hρ0 : 0 ≤ ρ R := integral_nonneg fun x => sq_nonneg _
  have hu : ∫ g : Site → ℝ, (∑ i ∈ boxSites m R a, 1 * f (g i)) ^ 2 ∂fieldLaw ν ≤ (2 * L + 1) ^ 3 * ρ R := by
    rw [u2, hf2v]
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ((boxSites m R a).card : ℝ) * ((R ^ 3)⁻¹ * ρ R) ≤ ((2 * L + 1) * R) ^ 3 * ((R ^ 3)⁻¹ * ρ R) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  have hsum : ∀ g : Site → ℝ, ∑ i ∈ window L R, h (boxOf m R i) * g i = ∑ i ∈ boxSites m R a, g i := fun g => by
    rw [← Finset.sum_subset hsub fun i _ hi => by
      rw [hh]
      simp only
      rw [if_neg fun hc => hi ((mem_boxSites hm hR0).mpr hc), zero_mul]]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hh]
    simp only
    rw [if_pos ((mem_boxSites hm hR0).mp hi), one_mul]
  have hsplit : ∀ g : Site → ℝ, (∑ i ∈ boxSites m R a, Real.tanh (ε R * g i) / bOf β R)
      - t * (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ
      = (∑ i ∈ boxSites m R a, 1 * f (g i)) + t * (noiseScale R * ∑ i ∈ window L R, h (boxOf m R i) * g i
        - (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ) := fun g => by
    rw [hsum g]
    simp only [hf, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hpt : ∀ g : Site → ℝ, ((∑ i ∈ boxSites m R a, Real.tanh (ε R * g i) / bOf β R)
      - t * (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ) ^ 2
      ≤ 2 * (∑ i ∈ boxSites m R a, 1 * f (g i)) ^ 2 + 2 * (t ^ 2 * (noiseScale R * ∑ i ∈ window L R, h (boxOf m R i) * g i
        - (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ) ^ 2) := fun g => by
    rw [hsplit g, ← mul_pow]
    nlinarith [sq_nonneg ((∑ i ∈ boxSites m R a, 1 * f (g i)) - t * (noiseScale R * ∑ i ∈ window L R, h (boxOf m R i) * g i
        - (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ))]
  have hI : Integrable (fun g : Site → ℝ => 2 * (∑ i ∈ boxSites m R a, 1 * f (g i)) ^ 2
      + 2 * (t ^ 2 * (noiseScale R * ∑ i ∈ window L R, h (boxOf m R i) * g i
        - (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ) ^ 2)) (fieldLaw ν) :=
    (u1.const_mul 2).add ((v1.const_mul _).const_mul 2)
  have hmeas : Measurable fun g : Site → ℝ => ((∑ i ∈ boxSites m R a, Real.tanh (ε R * g i) / bOf β R)
      - t * (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ) ^ 2 := by
    have h1 : Measurable fun g : Site → ℝ => (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ :=
      ((LocalDual.continuous_eval n χ).comp ((continuous_cellField R).comp
        (continuous_pi fun i => continuous_const.mul (continuous_apply i)))).measurable
    exact ((Finset.measurable_sum _ fun i _ => (htc.div_const _).measurable.comp (measurable_pi_apply i)).sub
      (h1.const_mul t)).pow_const 2
  refine ⟨hI.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun g => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt g
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun g => sq_nonneg _) hI (Eventually.of_forall hpt)).trans ?_
    rw [integral_add (u1.const_mul 2) ((v1.const_mul _).const_mul 2), integral_const_mul, integral_const_mul,
      integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left v2 (sq_nonneg t)
    linarith

include hβ hsymm hint hvar in
/-- The second moments of the box sums are bounded. -/
theorem integral_box_sq_le {L m : ℕ} (hm : 1 ≤ m) {a : Site} (ha : a ∈ boxes L m) {R ε T : ℝ} (hR : 1 ≤ R)
    (hε : |ε| ≤ T * strength β R) :
    Integrable (fun g : Site → ℝ => (∑ i ∈ boxSites m R a, Real.tanh (ε * g i) / bOf β R) ^ 2) (fieldLaw ν) ∧
      ∫ g : Site → ℝ, (∑ i ∈ boxSites m R a, Real.tanh (ε * g i) / bOf β R) ^ 2 ∂fieldLaw ν ≤ (2 * L + 1) ^ 3 * T ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hb := bOf_pos hβ hR
  obtain ⟨h1, h2⟩ := integral_linear_sq (isCentred_tanh_div ν hsymm ε (bOf β R)) (boxSites m R a) fun _ => 1
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
  refine ⟨h1, h2.le.trans ?_⟩
  have hcard : ((boxSites m R a).card : ℝ) ≤ ((2 * L + 1) * R) ^ 3 :=
    (Nat.cast_le.mpr (Finset.card_le_card (boxSites_subset_window hm hR0 ha))).trans (card_window_le L hR)
  calc ((boxSites m R a).card : ℝ) * ∫ x, (Real.tanh (ε * x) / bOf β R) ^ 2 ∂ν
      ≤ ((2 * L + 1) * R) ^ 3 * (T ^ 2 * (R ^ 3)⁻¹) :=
        mul_le_mul hcard (integral_tanh_div_sq_le hβ ν hint hvar hR hε) (integral_nonneg fun x => sq_nonneg _) (by positivity)
    _ = _ := by field_simp

end Noise

end RandomFieldIsing
