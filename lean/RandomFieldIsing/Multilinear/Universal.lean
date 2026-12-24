-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Multilinear.BlockLimit
public import RandomFieldIsing.Multilinear.Steps

/-!
# The limit of multilinear polynomials does not depend on the law of the disorder

Let `κ p R`, for `p` in a finite set, be kernels on the finite sets of sites `i` with `|i| ≤ L R` that are close to step
kernels in mean square, for boxes of side `1 / m` and `m` large (`StepApprox`).  Then for every bounded Lipschitz function `φ`
the mean of `φ` at the multilinear polynomials `∑_S κ p R S ∏_{i ∈ S} R^(-3/2) U_R(g i)` converges as `R → ∞`, and the limit
is the same for all laws of the disorder of variance one (`exists_universal_limit`).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-- The kernel is close to step kernels in mean square. -/
def StepApprox (L : ℕ) (κ : ℝ → Finset Site → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∃ c : Finset Site → ℝ, ∀ᶠ R : ℝ in atTop,
    ∑ S ∈ (window L R).powerset, (κ R S - stepKernel L m c R S) ^ 2 * ((R ^ 3)⁻¹) ^ S.card ≤ δ

/-- A law `ν` of the disorder with mean zero and variance one, and centred functions `U R` of the disorder with second
moments at most one that tend to the disorder itself in the second mean. -/
structure Disorder (ν : Measure ℝ) (U : ℝ → ℝ → ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  mean : ∫ x, x ∂ν = 0
  square : Integrable (fun x => x ^ 2) ν
  variance : ∫ x, x ^ 2 ∂ν = 1
  centred : ∀ R, IsCentred ν (U R)
  le_one : ∀ R, ∫ x, U R x ^ 2 ∂ν ≤ 1
  limit : Tendsto (fun R => ∫ x, (U R x - x) ^ 2 ∂ν) atTop (𝓝 0)

/-- Functions that all come close to the same numbers have the same limit. -/
theorem exists_common_limit {σ ι : Type*} {l : Filter ι} [l.NeBot] {F : σ → ι → ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ ℓ : ℝ, ∀ s, ∀ᶠ R in l, |F s R - ℓ| ≤ η) :
    ∃ ℓ : ℝ, ∀ s, Tendsto (F s) l (𝓝 ℓ) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨s₀⟩⟩
  · exact ⟨0, fun s => (hσ.false s).elim⟩
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose ℓ hℓ using fun n : ℕ => h _ (hη n)
  have hdist : ∀ n k : ℕ, |ℓ n - ℓ k| ≤ 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1) := fun n k => by
    obtain ⟨R, h1, h2⟩ := ((hℓ n s₀).and (hℓ k s₀)).exists
    calc |ℓ n - ℓ k| = |(F s₀ R - ℓ k) - (F s₀ R - ℓ n)| := by congr 1; ring
      _ ≤ |F s₀ R - ℓ k| + |F s₀ R - ℓ n| := abs_sub _ _
      _ ≤ _ := by linarith
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy : CauchySeq ℓ := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (hzero.eventually_lt_const (show 0 < ε / 2 by positivity)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    linarith [hdist n N, hN n hn, hN N le_rfl]
  obtain ⟨ℓ', hℓ'⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hnear : ∀ n : ℕ, |ℓ n - ℓ'| ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have h1 : Tendsto (fun k => |ℓ n - ℓ k|) atTop (𝓝 |ℓ n - ℓ'|) := (tendsto_const_nhds.sub hℓ').abs
    have h2 : Tendsto (fun k : ℕ => 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 / ((n : ℝ) + 1) + 0)) :=
      hzero.const_add _
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 (hdist n)
  refine ⟨ℓ', fun s => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (hzero.eventually_lt_const (show 0 < ε / 2 by positivity)).exists
  filter_upwards [hℓ n s] with R hR
  rw [Real.dist_eq]
  calc |F s R - ℓ'| ≤ |F s R - ℓ n| + |ℓ n - ℓ'| := abs_sub_le _ _ _
    _ < ε := by linarith [hnear n]

/-- The scale of the variables. -/
noncomputable def noiseScale (R : ℝ) : ℝ := (√(R ^ 3))⁻¹

theorem noiseScale_sq {R : ℝ} (hR : 0 ≤ R) : noiseScale R ^ 2 = (R ^ 3)⁻¹ := by
  rw [noiseScale, inv_pow, Real.sq_sqrt (by positivity)]

variable {q : Type*} [Fintype q]

/-- The means for step kernels converge. -/
theorem tendsto_step_mean {L m : ℕ} (hm : 1 ≤ m) (c : q → Finset Site → ℝ) {φ : (q → ℝ) → ℝ} (hφ : Continuous φ) {M : ℝ}
    (hM : ∀ y, |φ y| ≤ M) :
    ∃ ℓ : ℝ, ∀ (ν : Measure ℝ) (U : ℝ → ℝ → ℝ), Disorder ν U → Tendsto (fun R : ℝ => ∫ g : Site → ℝ,
      φ (fun p => multilinear (window L R).powerset (stepKernel L m (c p) R) fun i => noiseScale R * U R (g i)) ∂fieldLaw ν)
        atTop (𝓝 ℓ) := by
  classical
  -- the polynomials of the box sums
  set Φ : (boxes L m → ℝ) → ℝ := fun y => φ fun p => ∑ T ∈ (boxes L m).powerset,
    c p T * ∏ a ∈ T, if ha : a ∈ boxes L m then y ⟨a, ha⟩ else 0 with hΦ
  have hΦc : Continuous Φ := by
    refine hφ.comp (continuous_pi fun p => continuous_finsetSum _ fun T _ => continuous_const.mul
      (continuous_finset_prod _ fun a _ => ?_))
    by_cases ha : a ∈ boxes L m
    · simp only [dif_pos ha]
      exact continuous_apply _
    · simp only [dif_neg ha]
      exact continuous_const
  set w : NNReal := ((m : NNReal)⁻¹) ^ 3 with hw
  refine ⟨∫ y, Φ y ∂Measure.pi fun _ : boxes L m => gaussianReal 0 w, fun ν U hν => ?_⟩
  have := hν.prob
  -- blocks for all real R, with empty blocks for R ≤ 0
  set B : boxes L m → ℝ → Finset Site := fun a R => if 0 < R then boxSites m R a else ∅ with hB
  have hBpos : ∀ a {R : ℝ}, 0 < R → B a R = boxSites m R a := fun a R hR => if_pos hR
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard0 : ∀ a : boxes L m, Tendsto (fun R : ℝ => ((B a R).card : ℝ) / R ^ 3) atTop (𝓝 (((m : ℝ)⁻¹) ^ 3)) := fun a =>
    (tendsto_card_boxSites hm a.1).congr' (by
      filter_upwards [eventually_gt_atTop 0] with R hR
      rw [hBpos a hR])
  have hlim := tendsto_blocks (l := (atTop : Filter ℝ)) hν.mean hν.variance hν.square (B := B) (r := noiseScale)
    (w := fun _ => w) (U := U) (by
      intro R a b hab
      by_cases hR : 0 < R
      · rw [hBpos a hR, hBpos b hR]
        exact disjoint_boxSites hm hR fun h => hab (Subtype.ext h)
      · rw [hB]
        simp [hR]) (fun a => by
      have h3 : Tendsto (fun R : ℝ => R ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
      have h := (hcard0 a).pos_mul_atTop (by positivity) h3
      refine tendsto_natCast_atTop_iff.mp (h.congr' ?_)
      filter_upwards [eventually_gt_atTop 0] with R hR
      rw [div_mul_cancel₀ _ (by positivity)]) (fun a => by
      have hwc : ((w : NNReal) : ℝ) = ((m : ℝ)⁻¹) ^ 3 := by rw [hw]; push_cast; rfl
      rw [hwc]
      refine (hcard0 a).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with R hR
      rw [noiseScale_sq hR.le, div_eq_mul_inv]) hν.centred hν.limit hΦc (M := M) fun y => hM _
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [hΦ]
  congr 1
  funext p
  rw [multilinear_stepKernel hm hR]
  refine Finset.sum_congr rfl fun T hT => ?_
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [dif_pos (Finset.mem_powerset.mp hT ha), hBpos _ hR, Finset.mul_sum]

/-- **Universality.**  The means of a bounded Lipschitz function of finitely many multilinear polynomials converge, and the
limit does not depend on the law of the disorder. -/
theorem exists_universal_limit {L : ℕ} {κ : q → ℝ → Finset Site → ℝ} (hκ : ∀ p, StepApprox L (κ p)) {φ : (q → ℝ) → ℝ}
    {M K : ℝ} (hM : ∀ y, |φ y| ≤ M) (hK : 0 ≤ K) (hφ : ∀ y z, |φ y - φ z| ≤ K * ∑ p, |y p - z p|) :
    ∃ ℓ : ℝ, ∀ (ν : Measure ℝ) (U : ℝ → ℝ → ℝ), Disorder ν U → Tendsto (fun R : ℝ => ∫ g : Site → ℝ,
      φ (fun p => multilinear (window L R).powerset (κ p R) fun i => noiseScale R * U R (g i)) ∂fieldLaw ν) atTop (𝓝 ℓ) := by
  classical
  have hφc : Continuous φ := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h : Tendsto (fun y : q → ℝ => K * ∑ p, |y p - z p|) (𝓝 z) (𝓝 (K * ∑ p, |z p - z p|)) :=
      Continuous.tendsto (by fun_prop) z
    simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero] at h
    exact squeeze_zero (fun _ => dist_nonneg) (fun y => hφ y z) h
  have hcommon := exists_common_limit (σ := {s : Measure ℝ × (ℝ → ℝ → ℝ) // Disorder s.1 s.2}) (l := (atTop : Filter ℝ))
    (F := fun s R => ∫ g : Site → ℝ, φ (fun p => multilinear (window L R).powerset (κ p R)
      fun i => noiseScale R * s.1.2 R (g i)) ∂fieldLaw s.1.1) ?_
  · obtain ⟨ℓ, hℓ⟩ := hcommon
    exact ⟨ℓ, fun ν U hν => hℓ ⟨(ν, U), hν⟩⟩
  intro η hη
  -- the mean square error that is allowed
  set n : ℝ := (Fintype.card q : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set δ : ℝ := (η / (2 * (K * n + 1))) ^ 2 with hδ
  have hden : 0 < K * n + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  choose m₀ hm₀ hstep using fun p => hκ p δ hδ0
  set m : ℕ := 1 + ∑ p, m₀ p with hmdef
  have hm : 1 ≤ m := by omega
  have hmle : ∀ p, m₀ p ≤ m := fun p => by
    have := Finset.single_le_sum (f := m₀) (fun p _ => Nat.zero_le _) (Finset.mem_univ p)
    omega
  choose c hc using fun p => hstep p m (hmle p)
  obtain ⟨ℓ, hℓ⟩ := tendsto_step_mean (L := L) hm c hφc hM
  refine ⟨ℓ, fun s => ?_⟩
  obtain ⟨⟨ν, U⟩, hν⟩ := s
  simp only at hν ⊢
  have := hν.prob
  have h1 : ∀ᶠ R : ℝ in atTop, |∫ g : Site → ℝ, φ (fun p => multilinear (window L R).powerset (stepKernel L m (c p) R)
      fun i => noiseScale R * U R (g i)) ∂fieldLaw ν - ℓ| ≤ η / 2 := by
    have h := (Metric.tendsto_nhds.mp (hℓ ν U hν)) (η / 2) (by positivity)
    filter_upwards [h] with R hR
    exact (Real.dist_eq _ _ ▸ hR).le
  filter_upwards [h1, eventually_all.mpr hc, eventually_gt_atTop 0] with R hR1 hR2 hR
  -- the distance of the two means
  set f : ℝ → ℝ := fun x => noiseScale R * U R x with hf
  have hfc : IsCentred ν f := by
    refine ⟨(hν.centred R).measurable.const_mul _, ?_, ?_⟩
    · rw [hf, integral_const_mul, (hν.centred R).mean, mul_zero]
    · simp only [hf, mul_pow]
      exact (hν.centred R).square.const_mul _
  have hfsq : ∫ x, f x ^ 2 ∂ν ≤ (R ^ 3)⁻¹ := by
    simp only [hf, mul_pow]
    rw [integral_const_mul, noiseScale_sq hR.le]
    exact mul_le_of_le_one_right (by positivity) (hν.le_one R)
  have hfsq0 : 0 ≤ ∫ x, f x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have hdist : ∀ p, Integrable (fun g : Site → ℝ => |multilinear (window L R).powerset (κ p R) (fun i => f (g i))
        - multilinear (window L R).powerset (stepKernel L m (c p) R) fun i => f (g i)|) (fieldLaw ν) ∧
      ∫ g : Site → ℝ, |multilinear (window L R).powerset (κ p R) (fun i => f (g i))
        - multilinear (window L R).powerset (stepKernel L m (c p) R) fun i => f (g i)| ∂fieldLaw ν
          ≤ η / (2 * (K * n + 1)) := fun p => by
    obtain ⟨h3, h4⟩ := integral_abs_multilinear_sub_le hfc (window L R).powerset (κ p R) (stepKernel L m (c p) R)
    refine ⟨h3, h4.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)⟩
    refine le_trans (Finset.sum_le_sum fun S _ => ?_) (hR2 p)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfsq0 hfsq _) (sq_nonneg _)
  have hmeasf : Measurable f := hfc.measurable
  have hint : ∀ κ' : q → Finset Site → ℝ, Integrable (fun g : Site → ℝ =>
      φ fun p => multilinear (window L R).powerset (κ' p) fun i => f (g i)) (fieldLaw ν) := fun κ' =>
    Integrable.of_bound (hφc.measurable.comp (measurable_pi_iff.mpr fun p =>
      measurable_multilinear hmeasf _ _)).aestronglyMeasurable M (Eventually.of_forall fun g => hM _)
  have h2 : |∫ g : Site → ℝ, φ (fun p => multilinear (window L R).powerset (κ p R) fun i => f (g i)) ∂fieldLaw ν
      - ∫ g : Site → ℝ, φ (fun p => multilinear (window L R).powerset (stepKernel L m (c p) R) fun i => f (g i)) ∂fieldLaw ν|
        ≤ η / 2 := by
    rw [← integral_sub (hint _) (hint _)]
    refine (abs_integral_le_integral_abs).trans ?_
    have hsum : Integrable (fun g : Site → ℝ => K * ∑ p, |multilinear (window L R).powerset (κ p R) (fun i => f (g i))
        - multilinear (window L R).powerset (stepKernel L m (c p) R) fun i => f (g i)|) (fieldLaw ν) :=
      (integrable_finsetSum _ fun p _ => (hdist p).1).const_mul K
    refine (integral_mono ((hint _).sub (hint _)).abs hsum fun g => hφ _ _).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun p _ => (hdist p).1]
    have hle : ∑ p : q, ∫ g : Site → ℝ, |multilinear (window L R).powerset (κ p R) (fun i => f (g i))
        - multilinear (window L R).powerset (stepKernel L m (c p) R) fun i => f (g i)| ∂fieldLaw ν
          ≤ n * (η / (2 * (K * n + 1))) := by
      refine (Finset.sum_le_sum fun p _ => (hdist p).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hle hK).trans ?_
    rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hK hn0]
  calc _ ≤ _ := abs_sub_le _ (∫ g : Site → ℝ, φ (fun p => multilinear (window L R).powerset (stepKernel L m (c p) R)
        fun i => f (g i)) ∂fieldLaw ν) ℓ
    _ ≤ η / 2 + η / 2 := add_le_add h2 hR1
    _ = η := by ring

end RandomFieldIsing
