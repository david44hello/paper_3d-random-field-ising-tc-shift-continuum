-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.BoxSums
public import RandomFieldIsing.Continuum.StateCut
public import RandomFieldIsing.Amplitude.WindowRemoval
public import RandomFieldIsing.Weak.Bounds

/-!
# The characters of the spin field and the field on a window

`X_R φ = ∑ b_R σ_i ∫_{C_i} φ` for a test function `φ`.  The mean of `exp (i X_R φ)` in any field changes little if the field is
set to zero outside a large window `[-L R, L R)³`, uniformly in the field.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The integral of `φ` over the cell of the site `i`. -/
noncomputable def cellMass {n : ℕ} (R : ℝ) (φ : TestFn n) (i : Site) : ℝ := ∫ x in siteOf R ⁻¹' {i}, φ x

/-- The random variable `X_R φ`. -/
noncomputable def spinSum {n : ℕ} (β R : ℝ) (φ : TestFn n) (σ : Site → Bool) : ℝ :=
  (cellField R fun i => bOf β R * spin (σ i)).eval n φ

theorem cellMass_eq_zero {n : ℕ} {R : ℝ} (φ : TestFn n) {i : Site} (hi : i ∉ cellRange R n) : cellMass R φ i = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  refine image_eq_zero_of_notMem_tsupport fun h => hi ?_
  have h1 := siteOf_mem_cellRange (R := R) (φ.support_subset h)
  rwa [show siteOf R x = i from hx] at h1

theorem spinSum_eq {n : ℕ} (β R : ℝ) (φ : TestFn n) {J : Finset Site} (hJ : cellRange R n ⊆ J) (σ : Site → Bool) :
    spinSum β R φ σ = ∑ i ∈ J, bOf β R * cellMass R φ i * spin (σ i) := by
  rw [spinSum, cellField_eval_eq_sum]
  rw [← Finset.sum_subset hJ fun i _ hi => by rw [cellMass_eq_zero φ hi, mul_zero, zero_mul]]
  exact Finset.sum_congr rfl fun i _ => by rw [cellMass]; ring

theorem continuous_spinSum {n : ℕ} (β R : ℝ) (φ : TestFn n) : Continuous (spinSum β R φ) := by
  rw [funext (spinSum_eq β R φ subset_rfl)]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_spin_apply i)

/-- The sum of the integrals over cells is at most the integral of `|φ|`. -/
theorem sum_abs_cellMass_le {n : ℕ} {R : ℝ} (φ : TestFn n) (J : Finset Site) : ∑ i ∈ J, |cellMass R φ i| ≤ ∫ x, |φ x| := by
  have hφ : Integrable (φ : Space → ℝ) := φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hd : Set.PairwiseDisjoint (J : Set Site) fun i => siteOf R ⁻¹' {i} := fun i _ j _ hij =>
    Set.disjoint_left.mpr fun x hx hy => hij ((show siteOf R x = i from hx).symm.trans hy)
  calc ∑ i ∈ J, |cellMass R φ i| ≤ ∑ i ∈ J, ∫ x in siteOf R ⁻¹' {i}, |φ x| :=
        Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs
    _ = ∫ x in ⋃ i ∈ J, siteOf R ⁻¹' {i}, |φ x| :=
        (integral_biUnion_finset J (fun i _ => measurableSet_cell R i) hd fun i _ => hφ.abs.integrableOn).symm
    _ ≤ ∫ x, |φ x| := setIntegral_le_integral hφ.abs (Eventually.of_forall fun x => abs_nonneg _)

/-- The sum of the squares of the integrals over cells. -/
theorem sum_cellMass_sq_le {n : ℕ} {R : ℝ} (hR : 0 < R) (φ : TestFn n) (J : Finset Site) :
    ∑ i ∈ J, cellMass R φ i ^ 2 ≤ (∫ x, φ x ^ 2) * (R ^ 3)⁻¹ := by
  have hφ : Integrable (φ : Space → ℝ) := φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hφ2 : Integrable fun x => φ x ^ 2 :=
    (memLp_two_iff_integrable_sq φ.contDiff.continuous.aestronglyMeasurable).mp φ.memLp
  have hd : Set.PairwiseDisjoint (J : Set Site) fun i => siteOf R ⁻¹' {i} := fun i _ j _ hij =>
    Set.disjoint_left.mpr fun x hx hy => hij ((show siteOf R x = i from hx).symm.trans hy)
  have hv : ∀ i : Site, 0 < volume.real (siteOf R ⁻¹' {i}) := fun i => by rw [volume_cell hR]; positivity
  calc ∑ i ∈ J, cellMass R φ i ^ 2 ≤ ∑ i ∈ J, (R ^ 3)⁻¹ * ∫ x in siteOf R ⁻¹' {i}, φ x ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := sq_setIntegral_le (hv i) (volume_cell_ne_top hR i) hφ.integrableOn hφ2.integrableOn
        rwa [volume_cell hR] at h
    _ = (R ^ 3)⁻¹ * ∫ x in ⋃ i ∈ J, siteOf R ⁻¹' {i}, φ x ^ 2 := by
        rw [← Finset.mul_sum, integral_biUnion_finset J (fun i _ => measurableSet_cell R i) hd fun i _ => hφ2.integrableOn]
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (setIntegral_le_integral hφ2 (Eventually.of_forall fun x => sq_nonneg _)) (by positivity)

/-- The sites that carry a test function lie well inside a window. -/
theorem abs_le_of_mem_cellRange {n : ℕ} {R : ℝ} (hR : 2 ≤ R) {i : Site} (hi : i ∈ cellRange R n) (k : Fin 3) :
    |(i k : ℝ)| ≤ (n + 1) * R := by
  rw [cellRange, mem_cube] at hi
  have h1 : |(i k : ℝ)| ≤ (⌈|R| * n + 1⌉₊ : ℝ) := by exact_mod_cast hi k
  have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ |R| * n + 1)).le
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R)] at h1 h2
  linarith

theorem cellRange_subset_window {n L : ℕ} (hL : n + 2 ≤ L) {R : ℝ} (hR : 2 ≤ R) : cellRange R n ⊆ window L R := fun i hi => by
  rw [mem_window]
  intro k
  have h1 := abs_le.mp (abs_le_of_mem_cellRange hR hi k)
  have h2 : ((n : ℝ) + 2) ≤ L := by exact_mod_cast hL
  have h3 : ((n : ℝ) + 2) * R ≤ L * R := mul_le_mul_of_nonneg_right h2 (by linarith)
  constructor <;> nlinarith

theorem norm_exp_sub_exp_le (x y : ℝ) : ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have h1 : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)
      = Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- `b_R` times the boundary influence at distance `k R` is small for large `k`. -/
theorem exists_bOf_mul_plusMean_le {β e K : ℝ} (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ R : ℝ, 1 ≤ R → bOf β R * plusMean β (k * ⌊R⌋₊) ≤ η := by
  have hβ := hA.nonneg
  obtain ⟨C, hC, hb⟩ := exists_bOf_sq_mul_avg_le hβ hpair hratio
  have hK1 := hA.one_le
  have hK : 0 < K := by linarith
  -- the choice of `k`
  have hlim : Tendsto (fun k : ℕ => K ^ 3 * C * ((k : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (K ^ 3 * C)
  obtain ⟨k, hk1, hk⟩ := ((eventually_ge_atTop 1).and (hlim.eventually (ge_mem_nhds (show 0 < η ^ 2 by positivity)))).exists
  refine ⟨k, hk1, fun R hR => ?_⟩
  have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR)
  have hkn : 1 ≤ k * ⌊R⌋₊ := Nat.mul_pos hk1 hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast hn
  have hb0 : 0 ≤ bOf β R := bOf_nonneg β (by linarith)
  have hav : avg β (k * ⌊R⌋₊) ≤ K * (k : ℝ)⁻¹ * avg β ⌊R⌋₊ := by
    have h1 := hA.decay ⌊R⌋₊ (k * ⌊R⌋₊) hn (Nat.le_mul_of_pos_left _ hk1)
    have h2 : ((⌊R⌋₊ : ℝ) / ((k * ⌊R⌋₊ : ℕ) : ℝ)) = (k : ℝ)⁻¹ := by push_cast; field_simp
    rw [h2] at h1
    have h3 : ((k : ℝ)⁻¹) ^ (1 + e) ≤ (k : ℝ)⁻¹ := by
      have h4 := Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hk0) (inv_le_one_of_one_le₀ (by exact_mod_cast hk1))
        (show (1 : ℝ) ≤ 1 + e by linarith [hA.eps_pos])
      rwa [Real.rpow_one] at h4
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK.le) (avg_pos hβ hn).le)
  have h1 : (bOf β R * (K * √(avg β (k * ⌊R⌋₊)))) ^ 2 ≤ η ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (avg_pos hβ hkn).le]
    calc bOf β R ^ 2 * (K ^ 2 * avg β (k * ⌊R⌋₊)) ≤ bOf β R ^ 2 * (K ^ 2 * (K * (k : ℝ)⁻¹ * avg β ⌊R⌋₊)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hav (by positivity)) (by positivity)
      _ = K ^ 3 * (k : ℝ)⁻¹ * (bOf β R ^ 2 * avg β ⌊R⌋₊) := by ring
      _ ≤ K ^ 3 * (k : ℝ)⁻¹ * C := mul_le_mul_of_nonneg_left (hb R hR) (by positivity)
      _ = K ^ 3 * C * (k : ℝ)⁻¹ := by ring
      _ ≤ η ^ 2 := hk
  exact (mul_le_mul_of_nonneg_left (hA.plus_le _ hkn) hb0).trans (abs_le_of_sq_le_sq' h1 hη.le).2

/-- **The field outside a window does not matter** for the characters of the spin field. -/
theorem exists_window_cut {β e K : ℝ} (hA : CriticalBounds β e K) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hpair : PairAverageBound (stateCorr β)) (hratio : AverageRatioBound (stateCorr β)) {n : ℕ} (φ : TestFn n)
    {p : ℂ → ℝ} (hp : Continuous p) (hp1 : ∀ z w, |p z - p w| ≤ ‖z - w‖) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, n + 2 ≤ L ∧ ∀ R : ℝ, 2 ≤ R → ∀ f : Site → ℝ,
      |(∫ σ, p (Complex.exp (spinSum β R φ σ * Complex.I)) ∂(fieldState β f : Measure (Site → Bool)))
        - ∫ σ, p (Complex.exp (spinSum β R φ σ * Complex.I)) ∂(fieldState β (cutField (window L R) f) : Measure (Site → Bool))|
        ≤ η := by
  have hI0 : 0 ≤ ∫ x, |φ x| := integral_nonneg fun x => abs_nonneg _
  obtain ⟨k, hk1, hk⟩ := exists_bOf_mul_plusMean_le hA hpair hratio
    (show 0 < η / (6 * ((∫ x, |φ x|) + 1)) by positivity)
  refine ⟨n + k + 2, by omega, fun R hR f => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hb0 : 0 ≤ bOf β R := bOf_nonneg β (by linarith)
  have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR1)
  have hc : Continuous fun σ : Site → Bool => p (Complex.exp (spinSum β R φ σ * Complex.I)) :=
    hp.comp (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_spinSum β R φ)).mul continuous_const))
  have h := abs_state_sub_le hA.nonneg hplus (k₁ := f) (k₂ := cutField (window (n + k + 2) R) f) hc (J := cellRange R n)
    (a := fun i => bOf β R * |cellMass R φ i|) (fun i => mul_nonneg hb0 (abs_nonneg _)) (fun σ τ hστ => ?_)
    (r := k * ⌊R⌋₊) (Nat.mul_pos hk1 hn) fun i hi y hy => ?_
  · refine h.trans ?_
    rw [← Finset.mul_sum]
    have h1 := sum_abs_cellMass_le (R := R) φ (cellRange R n)
    have h2 := hk R hR1
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ bOf β R * plusMean β (k * ⌊R⌋₊) := mul_nonneg hb0 (plusMean_nonneg hA.nonneg _)
    calc 6 * (bOf β R * ∑ i ∈ cellRange R n, |cellMass R φ i|) * plusMean β (k * ⌊R⌋₊)
        = bOf β R * plusMean β (k * ⌊R⌋₊) * (6 * ∑ i ∈ cellRange R n, |cellMass R φ i|) := by ring
      _ ≤ bOf β R * plusMean β (k * ⌊R⌋₊) * (6 * ((∫ x, |φ x|) + 1)) := mul_le_mul_of_nonneg_left (by linarith) h3
      _ ≤ η := h2
  · refine (hp1 _ _).trans ((norm_exp_sub_exp_le _ _).trans ?_)
    rw [spinSum_eq β R φ subset_rfl, spinSum_eq β R φ subset_rfl, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (spin_mono (hστ i))), abs_mul, abs_of_nonneg hb0]
  · have h1 : openCube i (k * ⌊R⌋₊) ⊆ window (n + k + 2) R := by
      refine openCube_subset_window (m := (n + 1) * R) (fun j => abs_le_of_mem_cellRange hR hi j) ?_
      push_cast
      have h2 := Nat.floor_le (by linarith : 0 ≤ R)
      have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    rw [cutField, if_pos (h1 hy)]

end RandomFieldIsing
