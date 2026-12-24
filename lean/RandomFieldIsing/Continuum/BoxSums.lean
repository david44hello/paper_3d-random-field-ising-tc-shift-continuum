-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.Space
public import RandomFieldIsing.Multilinear.Universal

/-!
# Sums of the disorder over boxes, and the disorder field at a test function

Let `h` be a function of the boxes of side `1 / m` that vanishes outside `[-L, L)³`.  The mean square distance between
`R^(-3/2) ∑_i h(box of i) g_i` and the value of the disorder field `W_R` at a test function `χ` is at most the square of the
`L²` distance between `χ` and a step function that tends to `h ⌊m z⌋` almost everywhere.
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory

namespace RandomFieldIsing

/-! ### Cells -/

theorem measurableSet_cell (R : ℝ) (i : Site) : MeasurableSet (siteOf R ⁻¹' {i}) :=
  measurable_siteOf R (measurableSet_singleton i)

/-- The volume of a cell. -/
theorem volume_cell {R : ℝ} (hR : 0 < R) (i : Site) : volume.real (siteOf R ⁻¹' {i}) = (R ^ 3)⁻¹ := by
  have h1 : siteOf R ⁻¹' {i} = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.pi univ fun k => Ico ((i k : ℝ) / R) (((i k : ℝ) + 1) / R)) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, funext_iff, siteOf, Int.floor_eq_iff, Set.mem_pi, mem_univ, true_implies,
      mem_Ico, div_le_iff₀ hR, lt_div_iff₀ hR]
    refine forall_congr' fun k => ?_
    rw [mul_comm R]
    rfl
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
    (s := Set.pi univ fun k => Ico ((i k : ℝ) / R) (((i k : ℝ) + 1) / R))
    (MeasurableSet.univ_pi fun k => measurableSet_Ico).nullMeasurableSet
  rw [Measure.real, h1, h2, Real.volume_pi_Ico, ENNReal.toReal_prod]
  have h3 : ∀ k : Fin 3, (ENNReal.ofReal (((i k : ℝ) + 1) / R - (i k : ℝ) / R)).toReal = R⁻¹ := fun k => by
    rw [ENNReal.toReal_ofReal] <;> rw [← sub_div, add_sub_cancel_left, one_div]
    positivity
  simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

theorem volume_cell_ne_top {R : ℝ} (hR : 0 < R) (i : Site) : volume (siteOf R ⁻¹' {i}) ≠ ⊤ := fun h => by
  have h1 := volume_cell hR i
  rw [Measure.real, h, ENNReal.toReal_top] at h1
  exact (inv_pos.mpr (pow_pos hR 3)).ne h1

/-- Cauchy's inequality on a set of finite volume. -/
theorem sq_setIntegral_le {C : Set Space} (hv : 0 < volume.real C) (hfin : volume C ≠ ⊤) {u : Space → ℝ}
    (hu : IntegrableOn u C) (hu2 : IntegrableOn (fun x => u x ^ 2) C) :
    (∫ x in C, u x) ^ 2 ≤ volume.real C * ∫ x in C, u x ^ 2 := by
  set v := volume.real C with hvdef
  set I := ∫ x in C, u x with hI
  have h1 : 2 * (I / v) * I ≤ (I / v) ^ 2 * v + ∫ x in C, u x ^ 2 := by
    have hc : IntegrableOn (fun _ : Space => (I / v) ^ 2) C := integrableOn_const hfin
    have h2 : ∫ _x in C, (I / v) ^ 2 = (I / v) ^ 2 * v := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hI, ← integral_const_mul, ← hI, ← h2, ← integral_add hc hu2]
    exact integral_mono (hu.const_mul _) (hc.add hu2) fun x => by nlinarith [sq_nonneg (I / v - u x)]
  have h3 : 2 * (I / v) * I = 2 * (I ^ 2 / v) := by ring
  have h4 : (I / v) ^ 2 * v = I ^ 2 / v := by field_simp
  rw [h3, h4] at h1
  have h5 : I ^ 2 / v ≤ ∫ x in C, u x ^ 2 := by linarith
  rw [div_le_iff₀ hv] at h5
  linarith

/-! ### The boxes of the sites and the boxes of the points -/

/-- For almost every point `z` the box of the site of `z` is the box of `z`, for large `R`. -/
theorem ae_eventually_boxOf {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ z : Space, ∀ᶠ R : ℝ in atTop, boxOf m R (siteOf R z) = siteOf m z := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hnull : ∀ k : Fin 3, ∀ᵐ z : Space, ∀ j : ℤ, (m : ℝ) * z k ≠ j := fun k => by
    refine ae_all_iff.mpr fun j => ?_
    have h1 : ∀ᵐ y : Fin 3 → ℝ, (m : ℝ) * y k ≠ j := by
      have h2 := Measure.ae_eval_ne (μ := fun _ : Fin 3 => (volume : Measure ℝ)) k ((j : ℝ) / m)
      filter_upwards [h2] with y hy h
      exact hy (by rw [eq_div_iff hm0.ne', mul_comm]; exact h)
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.mpr hnull] with z hz
  have hcoord : ∀ k, ∀ᶠ R : ℝ in atTop, ⌊(m : ℝ) * (⌊R * z k⌋ : ℤ) / R⌋ = ⌊(m : ℝ) * z k⌋ := fun k => by
    have hlim : Tendsto (fun R : ℝ => (m : ℝ) * (⌊R * z k⌋ : ℤ) / R) atTop (𝓝 ((m : ℝ) * z k)) := by
      have h1 : Tendsto (fun R : ℝ => (⌊R * z k⌋ : ℝ) / R) atTop (𝓝 (z k)) := by
        have h2 : Tendsto (fun R : ℝ => z k - R⁻¹) atTop (𝓝 (z k)) := by
          simpa using tendsto_inv_atTop_zero.const_sub (z k)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with R hR
          rw [le_div_iff₀ hR, sub_mul, inv_mul_cancel₀ hR.ne', mul_comm (z k)]
          linarith [Int.lt_floor_add_one (R * z k)]
        · filter_upwards [eventually_gt_atTop 0] with R hR
          rw [div_le_iff₀ hR, mul_comm (z k)]
          exact Int.floor_le _
      exact (h1.const_mul (m : ℝ)).congr fun R => by rw [mul_div_assoc]
    have h3 : (⌊(m : ℝ) * z k⌋ : ℝ) < m * z k := lt_of_le_of_ne (Int.floor_le _) fun h => hz k _ h.symm
    have h4 : (m : ℝ) * z k < ⌊(m : ℝ) * z k⌋ + 1 := Int.lt_floor_add_one _
    filter_upwards [hlim.eventually_const_lt h3, hlim.eventually_lt_const h4] with R h5 h6
    exact Int.floor_eq_iff.mpr ⟨h5.le, h6⟩
  filter_upwards [eventually_all.mpr hcoord] with R hR
  funext k
  exact hR k

theorem mem_window_iff {L m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {i : Site} :
    i ∈ window L R ↔ boxOf m R i ∈ boxes L m :=
  ⟨boxOf_mem_boxes hm hR, fun h => boxSites_subset_window hm hR h ((mem_boxSites hm hR).mpr rfl)⟩

/-! ### The second moment of a linear combination of the fields -/

theorem integral_linear_sq {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : IsCentred ν f) (J : Finset Site)
    (e : Site → ℝ) :
    Integrable (fun g : Site → ℝ => (∑ i ∈ J, e i * f (g i)) ^ 2) (fieldLaw ν) ∧
      ∫ g, (∑ i ∈ J, e i * f (g i)) ^ 2 ∂fieldLaw ν = (∑ i ∈ J, e i ^ 2) * ∫ x, f x ^ 2 ∂ν := by
  classical
  have hc := integral_multilinear_sq hf (J.image fun i => ({i} : Finset Site)) fun S => ∑ i ∈ S, e i
  have hinj : Set.InjOn (fun i : Site => ({i} : Finset Site)) J := fun i _ j _ h => Finset.singleton_injective h
  have heq : ∀ g : Site → ℝ, multilinear (J.image fun i => ({i} : Finset Site)) (fun S => ∑ i ∈ S, e i) (fun i => f (g i))
      = ∑ i ∈ J, e i * f (g i) := fun g => by
    rw [multilinear, Finset.sum_image hinj]
    simp
  simp_rw [heq] at hc
  refine ⟨hc.1, hc.2.trans ?_⟩
  rw [Finset.sum_image hinj, Finset.sum_mul]
  simp

/-- `R^(3/2)` and the scale of the variables. -/
theorem rpow_mul_inv_cube {R : ℝ} (hR : 0 < R) : R ^ (3 / 2 : ℝ) * (R ^ 3)⁻¹ = noiseScale R := by
  have h1 : R ^ (3 / 2 : ℝ) = √(R ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le]
    norm_num
  have h2 : 0 < √(R ^ 3) := Real.sqrt_pos.mpr (by positivity)
  rw [h1, noiseScale]
  nth_rewrite 2 [← Real.mul_self_sqrt (show 0 ≤ R ^ 3 by positivity)]
  field_simp

theorem rpow_sq_eq {R : ℝ} (hR : 0 < R) : (R ^ (3 / 2 : ℝ)) ^ 2 = R ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R 3]
  norm_num

/-- The value of the cell field of `R^(3/2) g` as a sum over any set of sites that contains all cells of the ball. -/
theorem disorder_eval_eq_sum {n : ℕ} (R : ℝ) (χ : TestFn n) {J : Finset Site} (hJ : cellRange R n ⊆ J) (g : Site → ℝ) :
    (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ
      = ∑ i ∈ J, (R ^ (3 / 2 : ℝ) * ∫ x in siteOf R ⁻¹' {i}, χ x) * g i := by
  rw [cellField_eval_eq_sum]
  rw [Finset.sum_subset hJ fun i _ hi => ?_]
  · exact Finset.sum_congr rfl fun i _ => by ring
  · have h0 : ∫ x in siteOf R ⁻¹' {i}, χ x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      by_contra hne
      refine hi ?_
      have h1 : siteOf R x = i := hx
      rw [← h1]
      exact siteOf_mem_cellRange (χ.support_subset (subset_tsupport _ hne))
    rw [h0, mul_zero]

/-- **The mean square distance** between a sum over boxes and the disorder field at a test function. -/
theorem integral_step_sub_disorder_sq_le {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∫ x, x ∂ν = 0)
    (h2 : Integrable (fun x => x ^ 2) ν) (h1 : ∫ x, x ^ 2 ∂ν = 1) {L m : ℕ} (hm : 1 ≤ m) {h : Site → ℝ}
    (hh : ∀ a ∉ boxes L m, h a = 0) {n : ℕ} (χ : TestFn n) {R : ℝ} (hR : 0 < R) :
    Integrable (fun g : Site → ℝ => (noiseScale R * ∑ i ∈ window L R, h (boxOf m R i) * g i
        - (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ) ^ 2) (fieldLaw ν) ∧
      ∫ g : Site → ℝ, (noiseScale R * ∑ i ∈ window L R, h (boxOf m R i) * g i
        - (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ) ^ 2 ∂fieldLaw ν
        ≤ ∫ z, (h (boxOf m R (siteOf R z)) - χ z) ^ 2 := by
  classical
  have hid : IsCentred ν id := ⟨measurable_id, h0, h2⟩
  set J := window L R ∪ cellRange R n with hJ
  set D : Site → ℝ := fun i => h (boxOf m R i) with hD
  have hDJ : ∀ i ∉ window L R, D i = 0 := fun i hi => hh _ fun h' => hi ((mem_window_iff hm hR).mpr h')
  have hχc : Continuous (χ : Space → ℝ) := χ.contDiff.continuous
  have hχ : Integrable (χ : Space → ℝ) := hχc.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hχ2 : Integrable fun x => χ x ^ 2 := (memLp_two_iff_integrable_sq hχc.aestronglyMeasurable).mp χ.memLp
  have hR3 : 0 < R ^ 3 := by positivity
  -- the integrand on a cell
  have hcellint : ∀ i, IntegrableOn (fun x => D i - χ x) (siteOf R ⁻¹' {i}) := fun i =>
    (integrableOn_const (volume_cell_ne_top hR i)).sub hχ.integrableOn
  have hcellint2 : ∀ i, IntegrableOn (fun x => (D i - χ x) ^ 2) (siteOf R ⁻¹' {i}) := fun i => by
    have h3 : (fun x => (D i - χ x) ^ 2) = fun x => D i ^ 2 + (-(2 * D i)) * χ x + χ x ^ 2 := by
      funext x
      ring
    rw [h3]
    exact ((integrableOn_const (volume_cell_ne_top hR i)).add (hχ.integrableOn.const_mul _)).add hχ2.integrableOn
  -- the coefficients
  set e : Site → ℝ := fun i => R ^ (3 / 2 : ℝ) * ∫ x in siteOf R ⁻¹' {i}, (D i - χ x) with he
  have hsum : ∀ g : Site → ℝ, noiseScale R * ∑ i ∈ window L R, h (boxOf m R i) * g i
      - (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n χ = ∑ i ∈ J, e i * id (g i) := fun g => by
    have h3 : ∑ i ∈ window L R, h (boxOf m R i) * g i = ∑ i ∈ J, D i * g i :=
      Finset.sum_subset Finset.subset_union_left fun i _ hi => by
        change D i * g i = 0
        rw [hDJ i hi, zero_mul]
    rw [disorder_eval_eq_sum R χ (Finset.subset_union_right : cellRange R n ⊆ J) g, h3, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : ∫ x in siteOf R ⁻¹' {i}, (D i - χ x) = (R ^ 3)⁻¹ * D i - ∫ x in siteOf R ⁻¹' {i}, χ x := by
      rw [integral_sub (integrableOn_const (volume_cell_ne_top hR i)) hχ.integrableOn, setIntegral_const, volume_cell hR,
        smul_eq_mul]
    rw [he]
    simp only
    rw [h4, ← rpow_mul_inv_cube hR]
    simp only [id]
    ring
  simp_rw [hsum]
  obtain ⟨h5, h6⟩ := integral_linear_sq hid J e
  refine ⟨h5, h6.le.trans ?_⟩
  simp only [id]
  rw [h1, mul_one]
  -- each coefficient by Cauchy's inequality
  have hcoef : ∀ i ∈ J, e i ^ 2 ≤ ∫ x in siteOf R ⁻¹' {i}, (D i - χ x) ^ 2 := fun i _ => by
    have h7 := sq_setIntegral_le (by rw [volume_cell hR]; positivity) (volume_cell_ne_top hR i) (hcellint i) (hcellint2 i)
    rw [volume_cell hR] at h7
    rw [he]
    simp only
    rw [mul_pow, rpow_sq_eq hR]
    calc R ^ 3 * (∫ x in siteOf R ⁻¹' {i}, (D i - χ x)) ^ 2
        ≤ R ^ 3 * ((R ^ 3)⁻¹ * ∫ x in siteOf R ⁻¹' {i}, (D i - χ x) ^ 2) := mul_le_mul_of_nonneg_left h7 hR3.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hR3.ne', one_mul]
  refine (Finset.sum_le_sum hcoef).trans ?_
  -- the cells are disjoint
  set F : Space → ℝ := fun z => (h (boxOf m R (siteOf R z)) - χ z) ^ 2 with hF
  have hFi : ∀ i, IntegrableOn F (siteOf R ⁻¹' {i}) := fun i =>
    (hcellint2 i).congr_fun (fun x hx => by
      have h8 : siteOf R x = i := hx
      simp only [hF, hD, h8]) (measurableSet_cell R i)
  have hcell : ∀ i ∈ J, ∫ x in siteOf R ⁻¹' {i}, (D i - χ x) ^ 2 = ∫ x in siteOf R ⁻¹' {i}, F x := fun i _ =>
    setIntegral_congr_fun (measurableSet_cell R i) fun x hx => by
      have h8 : siteOf R x = i := hx
      simp only [hF, hD, h8]
  rw [Finset.sum_congr rfl hcell, ← integral_biUnion_finset J (fun i _ => measurableSet_cell R i)
    (fun i _ j _ hij => Disjoint.preimage _ (by simpa using hij)) fun i _ => hFi i]
  -- outside of the cells of `J` the integrand is zero
  have hout : ∀ z ∉ ⋃ i ∈ J, siteOf R ⁻¹' {i}, F z = 0 := fun z hz => by
    have h9 : siteOf R z ∉ J := fun h' => hz (mem_iUnion₂.mpr ⟨_, h', rfl⟩)
    have h10 : χ z = 0 := by
      by_contra hne
      exact h9 (Finset.mem_union_right _ (siteOf_mem_cellRange (χ.support_subset (subset_tsupport _ hne))))
    have h11 := hDJ (siteOf R z) fun h' => h9 (Finset.mem_union_left _ h')
    simp only [hD] at h11
    simp only [hF, h10, h11, sub_zero]
    norm_num
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hout).le

/-- The bound tends to the square of the `L²` distance between the step function `h ⌊m z⌋` and `χ`. -/
theorem tendsto_step_sub_sq {L m : ℕ} (hm : 1 ≤ m) {h : Site → ℝ} (hh : ∀ a ∉ boxes L m, h a = 0) {n : ℕ}
    (χ : TestFn n) :
    Tendsto (fun R : ℝ => ∫ z, (h (boxOf m R (siteOf R z)) - χ z) ^ 2) atTop (𝓝 (∫ z, (h (siteOf m z) - χ z) ^ 2)) := by
  classical
  have hχc : Continuous (χ : Space → ℝ) := χ.contDiff.continuous
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ a, |h a| ≤ M := by
    refine ⟨∑ a ∈ boxes L m, |h a|, fun a => ?_⟩
    by_cases ha : a ∈ boxes L m
    · exact Finset.single_le_sum (f := fun a => |h a|) (fun a _ => abs_nonneg _) ha
    · rw [hh a ha, abs_zero]
      exact Finset.sum_nonneg fun a _ => abs_nonneg _
  set B : Set Space := Metric.closedBall 0 (2 * ((L : ℝ) + 1)) with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hχ2 : Integrable fun x => χ x ^ 2 := (memLp_two_iff_integrable_sq hχc.aestronglyMeasurable).mp χ.memLp
  have hbound : Integrable fun z => B.indicator (fun _ => 2 * M ^ 2) z + 2 * χ z ^ 2 :=
    ((integrable_indicator_iff hBm).mpr (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)).add
      (hχ2.const_mul 2)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbound ?_
  · refine Eventually.of_forall fun R => ?_
    have h1 : Measurable fun z : Space => h (boxOf m R (siteOf R z)) :=
      (Measurable.of_discrete (f := fun i => h (boxOf m R i))).comp (measurable_siteOf R)
    exact ((h1.sub hχc.measurable).pow_const 2).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with R hR
    refine Eventually.of_forall fun z => ?_
    have hR0 : 0 < R := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h2 : (h (boxOf m R (siteOf R z)) - χ z) ^ 2 ≤ 2 * h (boxOf m R (siteOf R z)) ^ 2 + 2 * χ z ^ 2 := by
      nlinarith [sq_nonneg (h (boxOf m R (siteOf R z)) + χ z)]
    refine h2.trans (add_le_add ?_ le_rfl)
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (hM (boxOf m R (siteOf R z))) 2
      rw [sq_abs] at h3
      linarith
    · rw [indicator_of_notMem hz]
      have h3 : siteOf R z ∉ window L R := fun hmem => hz (by
        rw [hB, mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have h4 : ∀ k, |z k| ≤ (L : ℝ) + 1 := fun k => by
          obtain ⟨h5, h6⟩ := mem_window.mp hmem k
          have h7 := Int.floor_le (R * z k)
          have h8 := Int.lt_floor_add_one (R * z k)
          rw [siteOf] at h5 h6
          rw [abs_le]
          constructor
          · by_contra hcon
            push Not at hcon
            nlinarith
          · by_contra hcon
            push Not at hcon
            nlinarith
        calc ∑ k, ‖z k‖ ^ 2 ≤ ∑ _k : Fin 3, ((L : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun k _ => by
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (h4 k) 2
          _ ≤ (2 * ((L : ℝ) + 1)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              nlinarith [sq_nonneg ((L : ℝ) + 1)])
      rw [hh _ fun h' => h3 ((mem_window_iff hm hR0).mpr h')]
      norm_num
  · filter_upwards [ae_eventually_boxOf hm] with z hz
    refine tendsto_const_nhds.congr' (hz.mono fun R hR => ?_)
    simp only [hR]

/-- The sum over the sites of a box of the integrals of `φ` over their cells tends to the integral of `φ` over the box. -/
theorem tendsto_sum_cells {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (φ : TestFn n) (a : Site) :
    Tendsto (fun R : ℝ => ∑ i ∈ boxSites m R a, ∫ x in siteOf R ⁻¹' {i}, φ x) atTop
      (𝓝 (∫ x in siteOf m ⁻¹' {a}, φ x)) := by
  classical
  have hφc : Continuous (φ : Space → ℝ) := φ.contDiff.continuous
  have hφ : Integrable (φ : Space → ℝ) := hφc.integrable_of_hasCompactSupport φ.hasCompactSupport
  have h1 : ∀ R : ℝ, 0 < R → ∑ i ∈ boxSites m R a, ∫ x in siteOf R ⁻¹' {i}, φ x
      = ∫ x, (if boxOf m R (siteOf R x) = a then (1 : ℝ) else 0) * φ x := fun R hR => by
    have hint : Integrable fun x => (if boxOf m R (siteOf R x) = a then (1 : ℝ) else 0) * φ x :=
      (integral_cell R (fun i => if boxOf m R i = a then (1 : ℝ) else 0) φ).1
    rw [← integral_biUnion_finset _ (fun i _ => measurableSet_cell R i)
      (fun i _ j _ hij => Disjoint.preimage _ (by simpa using hij)) fun i _ => hφ.integrableOn]
    have hU : MeasurableSet (⋃ i ∈ boxSites m R a, siteOf R ⁻¹' {i}) :=
      Finset.measurableSet_biUnion _ fun i _ => measurableSet_cell R i
    rw [← integral_indicator hU]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h2 : x ∈ (⋃ i ∈ boxSites m R a, siteOf R ⁻¹' {i}) ↔ boxOf m R (siteOf R x) = a := by
      rw [← mem_boxSites hm hR]
      simp
    by_cases hx : boxOf m R (siteOf R x) = a
    · simp only [indicator_of_mem (h2.mpr hx), if_pos hx, one_mul]
    · simp only [indicator_of_notMem fun h' => hx (h2.mp h'), if_neg hx, zero_mul]
  have h3 : ∫ x in siteOf m ⁻¹' {a}, φ x = ∫ x, (if siteOf m x = a then (1 : ℝ) else 0) * φ x := by
    rw [← integral_indicator (measurableSet_cell m a)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : siteOf (m : ℝ) x = a
    · simp only [indicator_of_mem (show x ∈ siteOf (m : ℝ) ⁻¹' {a} from hx), if_pos hx, one_mul]
    · simp only [indicator_of_notMem (show x ∉ siteOf (m : ℝ) ⁻¹' {a} from hx), if_neg hx, zero_mul]
  rw [h3]
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono fun R hR => (h1 R hR).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |φ x|) ?_ ?_ hφ.abs ?_
  · exact Eventually.of_forall fun R =>
      (integral_cell R (fun i => if boxOf m R i = a then (1 : ℝ) else 0) φ).1.aestronglyMeasurable
  · refine Eventually.of_forall fun R => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    split_ifs <;> simp
  · filter_upwards [ae_eventually_boxOf hm] with x hx
    refine tendsto_const_nhds.congr' (hx.mono fun R hR => ?_)
    simp only [hR]

end RandomFieldIsing
