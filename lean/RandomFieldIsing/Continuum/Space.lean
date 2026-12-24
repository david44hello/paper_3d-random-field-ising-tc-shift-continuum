-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.Auxiliary

/-!
# The space `H⁻²_loc(ℝ³)` and fields that are constant on cells

`TestFn n` is the space of smooth real functions on `ℝ³` with support in the closed ball of radius `n`, with the norm
`(‖φ‖² + ‖Δ φ‖²)^(1/2)` of `L²`, which is equivalent to the norm of `H²`.  An element of `LocalDual` is a linear functional on
all smooth functions of compact support that is bounded for this norm on each ball.  The topology is the one of the norms of
the functionals on the balls of radius `0, 1, 2, …`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff InnerProductSpace Laplacian

namespace RandomFieldIsing

namespace LocalDual

theorem continuous_eval (n : ℕ) (φ : TestFn n) : Continuous fun T : LocalDual => T.eval n φ := by
  have h : Continuous fun T : LocalDual => T.1 n := (continuous_apply n).comp continuous_subtype_val
  exact (ContinuousLinearMap.apply ℝ ℝ φ).continuous.comp h

end LocalDual

/-! ### Fields that are constant on cells -/

theorem measurable_siteOf (R : ℝ) : Measurable (siteOf R) := by
  refine measurable_pi_iff.mpr fun k => Int.measurable_floor.comp ?_
  exact ((EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.measurable).const_mul R

/-- The sites whose cells meet the ball of radius `n`, and perhaps some more. -/
noncomputable def cellRange (R : ℝ) (n : ℕ) : Finset Site := cube ⌈|R| * n + 1⌉₊

theorem siteOf_mem_cellRange {R : ℝ} {n : ℕ} {x : Space} (hx : x ∈ Metric.closedBall 0 (n : ℝ)) :
    siteOf R x ∈ cellRange R n := by
  rw [cellRange, cube, Fintype.mem_piFinset]
  intro k
  have h1 : |x k| ≤ n := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x k).trans (mem_closedBall_zero_iff.mp hx)
  have h2 : |R * x k| ≤ |R| * n := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg R)
  have h3 := Nat.le_ceil (|R| * n + 1)
  obtain ⟨h4, h5⟩ := abs_le.mp h2
  rw [Finset.mem_Icc, siteOf]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith
  · have h6 : (⌊R * x k⌋ : ℝ) ≤ (⌈|R| * n + 1⌉₊ : ℤ) := by
      push_cast
      linarith [Int.floor_le (R * x k)]
    exact_mod_cast h6

/-- For a function `a` of the sites and a test function `φ`: the integral of `a ⌊R x⌋ φ x` is a finite sum. -/
theorem integral_cell {n : ℕ} (R : ℝ) (a : Site → ℝ) (φ : TestFn n) :
    Integrable (fun x => a (siteOf R x) * φ x) ∧
      ∫ x, a (siteOf R x) * φ x = ∑ i ∈ cellRange R n, a i * ∫ x in siteOf R ⁻¹' {i}, φ x := by
  have hφ : Integrable (φ : Space → ℝ) := φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hset : ∀ i, MeasurableSet (siteOf R ⁻¹' {i}) := fun i => measurable_siteOf R (measurableSet_singleton i)
  have heq : (fun x => a (siteOf R x) * φ x)
      = fun x => ∑ i ∈ cellRange R n, a i * (siteOf R ⁻¹' {i}).indicator φ x := by
    funext x
    by_cases hx : x ∈ Metric.closedBall (0 : Space) n
    · rw [Finset.sum_eq_single_of_mem _ (siteOf_mem_cellRange hx),
        indicator_of_mem (show x ∈ siteOf R ⁻¹' {siteOf R x} from rfl)]
      intro i _ hi
      rw [indicator_of_notMem (show x ∉ siteOf R ⁻¹' {i} from fun h => hi (mem_singleton_iff.mp h).symm), mul_zero]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (φ.support_subset h)
      have h1 : ∀ i, (siteOf R ⁻¹' {i}).indicator φ x = 0 := fun i =>
        indicator_apply_eq_zero.mpr fun _ => h0
      simp [h0, h1]
  have hint : ∀ i, Integrable fun x => a i * (siteOf R ⁻¹' {i}).indicator φ x := fun i =>
    (hφ.indicator (hset i)).const_mul _
  rw [heq]
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint i]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_indicator (hset i)]

/-- The integral of `φ` over a set is bounded by the norm of `φ`. -/
theorem abs_setIntegral_le (n : ℕ) : ∃ C : ℝ, ∀ (s : Set Space) (φ : TestFn n), |∫ x in s, φ x| ≤ C * ‖φ‖ := by
  set v : ℝ := volume.real (Metric.closedBall (0 : Space) n) + 1 with hv
  have hv0 : 0 < v := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  refine ⟨√v, fun s φ => ?_⟩
  have hc : Continuous (φ : Space → ℝ) := φ.contDiff.continuous
  have hφ : Integrable (φ : Space → ℝ) := hc.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hsq : Integrable fun x => φ x ^ 2 := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mp φ.memLp
  have h1 : |∫ x in s, φ x| ≤ ∫ x, |φ x| :=
    (abs_integral_le_integral_abs).trans (setIntegral_le_integral hφ.abs (Eventually.of_forall fun x => abs_nonneg _))
  refine h1.trans ?_
  have hB : MeasurableSet (Metric.closedBall (0 : Space) (n : ℝ)) := Metric.isClosed_closedBall.measurableSet
  have hBfin : volume (Metric.closedBall (0 : Space) (n : ℝ)) ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  -- `2 c |φ| ≤ c² + φ²` on the ball
  have hball : ∀ c : ℝ, 2 * c * ∫ x, |φ x| ≤ c ^ 2 * v + ∫ x, φ x ^ 2 := fun c => by
    have hind : Integrable ((Metric.closedBall (0 : Space) (n : ℝ)).indicator fun _ => c ^ 2) :=
      (integrable_indicator_iff hB).mpr (integrableOn_const hBfin)
    have h3 : ∫ x, (Metric.closedBall (0 : Space) (n : ℝ)).indicator (fun _ => c ^ 2) x ≤ c ^ 2 * v := by
      rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
    rw [← integral_const_mul]
    refine le_trans ?_ (add_le_add h3 le_rfl)
    rw [← integral_add hind hsq]
    refine integral_mono (hφ.abs.const_mul _) (hind.add hsq) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Space) (n : ℝ)
    · simp only [indicator_of_mem hx, Pi.add_apply]
      nlinarith [sq_nonneg (c - |φ x|), sq_abs (φ x)]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (φ.support_subset h)
      simp [indicator_of_notMem hx, h0]
  have hN : ∫ x, φ x ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [TestFn.norm_sq]
    exact le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg _)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt hv0.le]
  have h4 := hball ((∫ x, |φ x|) / v)
  have h5 : 2 * ((∫ x, |φ x|) / v) * ∫ x, |φ x| = 2 * ((∫ x, |φ x|) ^ 2 / v) := by ring
  have h6 : ((∫ x, |φ x|) / v) ^ 2 * v = (∫ x, |φ x|) ^ 2 / v := by field_simp
  rw [h5, h6] at h4
  have h7 : (∫ x, |φ x|) ^ 2 / v ≤ ‖φ‖ ^ 2 := by linarith
  rw [div_le_iff₀ hv0] at h7
  linarith

theorem cellField_eval (R : ℝ) (a : Site → ℝ) (n : ℕ) (φ : TestFn n) :
    (cellField R a).eval n φ = ∫ x, a (siteOf R x) * φ x := rfl

theorem cellField_eval_eq_sum (R : ℝ) (a : Site → ℝ) (n : ℕ) (φ : TestFn n) :
    (cellField R a).eval n φ = ∑ i ∈ cellRange R n, a i * ∫ x in siteOf R ⁻¹' {i}, φ x := (integral_cell R a φ).2

/-- The field depends continuously on the values, because every ball meets finitely many cells. -/
theorem continuous_cellField (R : ℝ) : Continuous (cellField R) := by
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  have h : ∀ a : Site → ℝ, (cellField R a).1 n
      = ∑ i ∈ cellRange R n, a i • (cellField R (Pi.single i 1)).1 n := fun a => by
    ext φ
    change (cellField R a).eval n φ = _
    rw [cellField_eval_eq_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
    congr 1
    change _ = (cellField R (Pi.single i 1)).eval n φ
    rw [cellField_eval_eq_sum, Finset.sum_eq_single_of_mem i hi, Pi.single_eq_same, one_mul]
    intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  change Continuous fun a : Site → ℝ => (cellField R a).1 n
  rw [funext h]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

end RandomFieldIsing
