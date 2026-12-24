-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.Susceptibility
public import RandomFieldIsing.Weak.BlockVariance

/-!
# The limits are positive

For the normalized spin `Z` of a block of radius `a R` the mean variance and the variance of the mean stay above a constant
(`exists_block_variances`).  Both are at most a constant times the sums of the two kernels, and the second one is at most a
constant times the local overlap.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

variable {β Δ e K : ℝ}

/-- A double sum of a nonnegative summable kernel over a block. -/
theorem sum_sum_le_card_mul_tsum {κ : Site → ℝ} (h0 : ∀ x, 0 ≤ κ x) (hs : Summable κ) (B : Finset Site) :
    ∑ x ∈ B, ∑ y ∈ B, κ (y - x) ≤ B.card * ∑' z, κ z := by
  classical
  have h1 : ∀ x ∈ B, ∑ y ∈ B, κ (y - x) ≤ ∑' z, κ z := fun x _ => by
    have hinj : Set.InjOn (fun y : Site => y - x) B := fun a _ b _ h => by simpa using h
    rw [← Finset.sum_image (f := κ) hinj]
    exact hs.sum_le_tsum _ fun z _ => h0 z
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The scale of the block: `b_R² A_d` is bounded below and `|B|` is a part of `R³`. -/
theorem exists_block_scale (hA : CriticalBounds β e K) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R → 1 ≤ a * R →
      c ≤ bOf β R ^ 2 * avg β ⌊a * R⌋₊ ∧ c ≤ (R ^ 3)⁻¹ * ((cube ⌊a * R⌋₊).card * (bOf β R ^ 2 * avg β ⌊a * R⌋₊)) := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  obtain ⟨θ, Θ, hθ, hΘ, hχ⟩ := exists_strength_bounds hβ hA.toAvgBounds
  refine ⟨min (θ / K) (a ^ 3 / 8 * (θ / K)), by positivity, fun R hR haR => ?_⟩
  have hR0 : 0 < R := by linarith
  set d := ⌊a * R⌋₊ with hd
  set N := ⌊R⌋₊ with hN
  have hd1 : 1 ≤ d := Nat.le_floor (by exact_mod_cast haR)
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hR)
  have hdN : d ≤ N := Nat.floor_le_floor (by nlinarith)
  have hNR : (N : ℝ) ≤ R := Nat.floor_le hR0.le
  have havN := avg_pos hβ hN1
  have havd := avg_pos hβ hd1
  have h1 : θ ≤ bOf β R ^ 2 * avg β N := by
    have h2 := (hχ R hR).1
    rw [strength_sq β hR0.le, chi_eq β hN1] at h2
    refine h2.trans ?_
    have h3 : (R ^ 3)⁻¹ * (N : ℝ) ^ 3 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNR 3
    calc bOf β R ^ 2 * (R ^ 3)⁻¹ * ((N : ℝ) ^ 3 * avg β N) = bOf β R ^ 2 * avg β N * ((R ^ 3)⁻¹ * (N : ℝ) ^ 3) := by ring
      _ ≤ bOf β R ^ 2 * avg β N * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := mul_one _
  have h2 : θ / K ≤ bOf β R ^ 2 * avg β d := by
    rw [div_le_iff₀ hK]
    calc θ ≤ bOf β R ^ 2 * avg β N := h1
      _ ≤ bOf β R ^ 2 * (K * avg β d) := mul_le_mul_of_nonneg_left (hA.avg_le hβ hd1 hdN) (sq_nonneg _)
      _ = _ := by ring
  refine ⟨(min_le_left _ _).trans h2, (min_le_right _ _).trans ?_⟩
  have h3 : a ^ 3 / 8 * R ^ 3 ≤ (cube d).card := by
    have h4 : a * R / 2 ≤ d := by
      have h5 := Nat.lt_floor_add_one (a * R)
      have h6 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      rw [← hd] at h5
      linarith
    rw [card_cube]
    push_cast
    calc a ^ 3 / 8 * R ^ 3 = (a * R / 2) ^ 3 := by ring
      _ ≤ (2 * (d : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d]) 3
  calc a ^ 3 / 8 * (θ / K) = (R ^ 3)⁻¹ * (a ^ 3 / 8 * R ^ 3 * (θ / K)) := by field_simp
    _ ≤ (R ^ 3)⁻¹ * ((cube d).card * (bOf β R ^ 2 * avg β d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (by positivity) (Nat.cast_nonneg _)) (by positivity)

section Kernels

variable (hA : CriticalBounds β e K) {ν : Measure ℝ} (hν : IsNoiseLaw ν)

include hA hν

theorem integral_covar_translate {R : ℝ} (hR : 0 ≤ R) (x y : Site) :
    ∫ g, bOf β R ^ 2 * covar β (fun z => strength β R * g z) (fun σ => spin (σ x)) (fun σ => spin (σ y)) ∂fieldLaw ν
      = scaledConnected β ν R (y - x) := by
  haveI := hν.prob
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hm : Measurable fun g : Site → ℝ => bOf β R ^ 2 * covar β (fun z => strength β R * g z) (fun σ => spin (σ x))
      (fun σ => spin (σ y)) :=
    measurable_const.mul ((measurable_covar hβ hplus (isLocal_spin x) (isLocal_spin y)).1.comp
      (measurable_pi_iff.mpr fun z => measurable_const.mul (measurable_pi_apply z)))
  rw [scaledConnected]
  have hm0 : Measurable fun g : Site → ℝ => bOf β R ^ 2 * covar β (fun z => strength β R * g z) (fun σ => spin (σ 0))
      (fun σ => spin (σ (y - x))) :=
    measurable_const.mul ((measurable_covar hβ hplus (isLocal_spin 0) (isLocal_spin (y - x))).1.comp
      (measurable_pi_iff.mpr fun z => measurable_const.mul (measurable_pi_apply z)))
  rw [← integral_shift_field ν x hm0]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have h := covar_translate hβ hplus (fun z => strength β R * g z) x 0 (y - x)
  simp only [add_zero, add_sub_cancel] at h
  simp only [h]

theorem integral_product_translate {R : ℝ} (hR : 0 ≤ R) (x y : Site) :
    ∫ g, (bOf β R * siteMean β (fun z => strength β R * g z) x) * (bOf β R * siteMean β (fun z => strength β R * g z) y)
      ∂fieldLaw ν = scaledDisconnected β ν R (y - x) := by
  haveI := hν.prob
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hm : ∀ u, Measurable fun g : Site → ℝ => bOf β R * siteMean β (fun z => strength β R * g z) u := fun u =>
    measurable_const.mul ((measurable_siteMean hβ hplus u).comp
      (measurable_pi_iff.mpr fun z => measurable_const.mul (measurable_pi_apply z)))
  have hshift := integral_shift_field ν x (H := fun g : Site → ℝ => (bOf β R * siteMean β (fun z => strength β R * g z) 0)
    * (bOf β R * siteMean β (fun z => strength β R * g z) (y - x))) ((hm 0).mul (hm (y - x)))
  rw [scaledDisconnected, ← hshift]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have h1 := siteMean_translate hβ hplus (fun z => strength β R * g z) x 0
  have h2 := siteMean_translate hβ hplus (fun z => strength β R * g z) x (y - x)
  simp only [add_zero, add_sub_cancel] at h1 h2
  simp only [h1, h2]

/-- The mean variance of the block spin through the connected kernel. -/
theorem bOf_sq_mul_meanVariance {R : ℝ} (hR : 0 ≤ R) (B : Finset Site) {A : ℝ} (hA0 : 0 < A) (hB : 0 < B.card) :
    B.card ^ 2 * A * (bOf β R ^ 2 * ∫ g, Var[blockSpin B A; (fieldState β (fun x => strength β R * g x) : Measure (Site → Bool))]
      ∂fieldLaw ν) = ∑ x ∈ B, ∑ y ∈ B, scaledConnected β ν R (y - x) := by
  haveI := hν.prob
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB
  have hblock : blockSpin B A = linearSum B fun _ => (B.card * √A)⁻¹ := by
    funext σ
    rw [blockSpin, linearSum, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by rw [div_eq_inv_mul]
  have hcont : Continuous (blockSpin B A) := by
    rw [hblock]
    exact (isLocal_of_dependsOn (dependsOn_linearSum _ _)).continuous
  have hvar : ∀ g : Site → ℝ, Var[blockSpin B A; (fieldState β (fun x => strength β R * g x) : Measure (Site → Bool))]
      = (B.card ^ 2 * A)⁻¹ * ∑ x ∈ B, ∑ y ∈ B, covar β (fun z => strength β R * g z) (fun σ => spin (σ x)) fun σ => spin (σ y) := by
    intro g
    rw [← covariance_self hcont.measurable.aemeasurable]
    change covar β (fun x => strength β R * g x) (blockSpin B A) (blockSpin B A) = _
    rw [hblock, covar_linearSum_right hβ hplus _ (isLocal_of_dependsOn (dependsOn_linearSum _ _)).continuous]
    have h1 : ∀ y, covar β (fun x => strength β R * g x) (linearSum B fun _ => (B.card * √A)⁻¹) (fun σ => spin (σ y))
        = ∑ x ∈ B, (B.card * √A)⁻¹ * covar β (fun x => strength β R * g x) (fun σ => spin (σ x)) fun σ => spin (σ y) := fun y => by
      have h2 := covar_linearSum_right hβ hplus (fun x => strength β R * g x) (continuous_spin_apply y) B fun _ => (B.card * √A)⁻¹
      rw [covar, covariance_comm]
      change covar β (fun x => strength β R * g x) (fun σ => spin (σ y)) _ = _
      rw [h2]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [covar, covar, covariance_comm]
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have h3 : (B.card * √A)⁻¹ * (B.card * √A)⁻¹ = ((B.card : ℝ) ^ 2 * A)⁻¹ := by
      rw [← mul_inv, ← sq, mul_pow, Real.sq_sqrt hA0.le]
    rw [← mul_assoc, h3]
  have hi : ∀ x y, Integrable (fun g : Site → ℝ => covar β (fun z => strength β R * g z) (fun σ => spin (σ x))
      fun σ => spin (σ y)) (fieldLaw ν) := fun x y => by
    have h := integrable_covar hβ hplus ν 0 (fun _ => strength β R) (isLocal_spin x) (isLocal_spin y)
    simpa only [mixedField_zero_const] using h
  simp only [hvar]
  rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  have h4 : ∀ x ∈ B, ∫ g, ∑ y ∈ B, covar β (fun z => strength β R * g z) (fun σ => spin (σ x)) (fun σ => spin (σ y)) ∂fieldLaw ν
      = ∑ y ∈ B, ∫ g, covar β (fun z => strength β R * g z) (fun σ => spin (σ x)) (fun σ => spin (σ y)) ∂fieldLaw ν := fun x _ =>
    integral_finsetSum _ fun y _ => hi x y
  rw [Finset.sum_congr rfl h4]
  have h5 : ∀ x y, scaledConnected β ν R (y - x) = bOf β R ^ 2
      * ∫ g, covar β (fun z => strength β R * g z) (fun σ => spin (σ x)) (fun σ => spin (σ y)) ∂fieldLaw ν := fun x y => by
    rw [← integral_covar_translate hA hν hR x y, integral_const_mul]
  simp only [h5, ← Finset.mul_sum]
  field_simp

/-- The variance over the fields of the mean of the block spin is at most its mean square, a double sum of the
disconnected kernel. -/
theorem bOf_sq_mul_variance_le {R : ℝ} (hR : 0 ≤ R) (B : Finset Site) {A : ℝ} (hA0 : 0 < A) (hB : 0 < B.card)
    (hL2 : MemLp (fun g => ∫ σ, blockSpin B A σ ∂(fieldState β (fun x => strength β R * g x) : Measure (Site → Bool))) 2 (fieldLaw ν)) :
    B.card ^ 2 * A * (bOf β R ^ 2 * Var[fun g => ∫ σ, blockSpin B A σ
      ∂(fieldState β (fun x => strength β R * g x) : Measure (Site → Bool)); fieldLaw ν])
      ≤ ∑ x ∈ B, ∑ y ∈ B, scaledDisconnected β ν R (y - x) := by
  haveI := hν.prob
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB
  have hmean : ∀ g : Site → ℝ, ∫ σ, blockSpin B A σ ∂(fieldState β (fun x => strength β R * g x) : Measure (Site → Bool))
      = (B.card * √A)⁻¹ * ∑ x ∈ B, siteMean β (fun z => strength β R * g z) x := fun g => by
    simp only [blockSpin, div_eq_inv_mul]
    rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_of_continuous (continuous_spin_apply x) _]
    rfl
  have h1 := variance_le_expectation_sq hL2.aestronglyMeasurable
  have h2 : ∀ g : Site → ℝ, B.card ^ 2 * A * (bOf β R ^ 2 * ((B.card * √A)⁻¹ * ∑ x ∈ B, siteMean β (fun z => strength β R * g z) x) ^ 2)
      = ∑ x ∈ B, ∑ y ∈ B, (bOf β R * siteMean β (fun z => strength β R * g z) x) * (bOf β R * siteMean β (fun z => strength β R * g z) y) :=
    fun g => by
      have h3 : ∑ x ∈ B, ∑ y ∈ B, (bOf β R * siteMean β (fun z => strength β R * g z) x)
          * (bOf β R * siteMean β (fun z => strength β R * g z) y)
          = bOf β R ^ 2 * (∑ x ∈ B, siteMean β (fun z => strength β R * g z) x) ^ 2 := by
        rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
        ring
      rw [h3, mul_pow, inv_pow, mul_pow, Real.sq_sqrt hA0.le]
      field_simp
  have hi : ∀ x y, Integrable (fun g : Site → ℝ => (bOf β R * siteMean β (fun z => strength β R * g z) x)
      * (bOf β R * siteMean β (fun z => strength β R * g z) y)) (fieldLaw ν) := fun x y => by
    have hm : ∀ u, Measurable fun g : Site → ℝ => bOf β R * siteMean β (fun z => strength β R * g z) u := fun u =>
      measurable_const.mul ((measurable_siteMean hβ hplus u).comp
        (measurable_pi_iff.mpr fun z => measurable_const.mul (measurable_pi_apply z)))
    have hb1 : ∀ u (g : Site → ℝ), |bOf β R * siteMean β (fun z => strength β R * g z) u| ≤ bOf β R := fun u g => by
      rw [abs_mul, abs_of_nonneg (bOf_nonneg β hR)]
      exact mul_le_of_le_one_right (bOf_nonneg β hR) (abs_siteMean_le_one hβ hplus _ u)
    exact Integrable.of_bound ((hm x).mul (hm y)).aestronglyMeasurable (bOf β R * bOf β R) (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb1 _ _) (hb1 _ _) (abs_nonneg _) (bOf_nonneg β hR))
  calc _ ≤ B.card ^ 2 * A * (bOf β R ^ 2 * ∫ g, (∫ σ, blockSpin B A σ
        ∂(fieldState β (fun x => strength β R * g x) : Measure (Site → Bool))) ^ 2 ∂fieldLaw ν) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (by positivity)
    _ = ∫ g, ∑ x ∈ B, ∑ y ∈ B, (bOf β R * siteMean β (fun z => strength β R * g z) x)
          * (bOf β R * siteMean β (fun z => strength β R * g z) y) ∂fieldLaw ν := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        simp only [hmean g, ← h2 g]
    _ = _ := by
        rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_finsetSum _ fun y _ => hi x y]
        exact Finset.sum_congr rfl fun y _ => integral_product_translate hA hν hR x y

end Kernels

/-- **The three limits are positive.** -/
theorem limits_pos (hA : CriticalBounds β e K) {kc kd : (Fin 3 → ℝ) → ℝ} {q : ℝ} (hkc : HasKernelLimit (scaledConnected β) kc)
    (hkd : HasKernelLimit (scaledDisconnected β) kd)
    (hq : ∀ ν : Measure ℝ, IsNoiseLaw ν → Tendsto (fun R => scaledDisconnected β ν R 0) atTop (𝓝 q)) :
    0 < ∫ y, kc y ∧ 0 < ∫ y, kd y ∧ 0 < q := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨ν, hν⟩ := exists_noiseLaw
  haveI := hν.prob
  obtain ⟨θ, Θ, hθ, hΘ, hχ⟩ := exists_strength_bounds hβ hA.toAvgBounds
  obtain ⟨a₀, ha₀, hblock⟩ := exists_block_variances hA ν hν.symm hν.square hν.variance (θ := θ) (Θ := Θ) hθ
  set a : ℝ := min a₀ 1 with ha
  have ha0 : 0 < a := lt_min ha₀ one_pos
  obtain ⟨c, hc, hvar⟩ := hblock a ha0 (min_le_left _ _)
  obtain ⟨c', hc', hscale⟩ := exists_block_scale hA ha0 (min_le_right _ _)
  have hev : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ 1 ≤ a * R ∧ strength β R ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (1 / a),
      (tendsto_strength hβ hA.toAvgBounds).eventually_le_const one_pos] with R h1 h2 h3
    refine ⟨h1, ?_, h3⟩
    rwa [div_le_iff₀ ha0, mul_comm] at h2
  refine ⟨lt_of_lt_of_le (mul_pos hc hc') (ge_of_tendsto (hkc.2.2 ν hν).2.1 ?_),
    lt_of_lt_of_le (mul_pos hc hc') (ge_of_tendsto (hkd.2.2 ν hν).2.1 ?_),
    lt_of_lt_of_le (mul_pos hc hc') (ge_of_tendsto (hq ν hν) ?_)⟩
  · filter_upwards [hev, (hkc.2.2 ν hν).1] with R ⟨hR, haR, hε⟩ hsum
    have hR0 : 0 < R := by linarith
    obtain ⟨hlow, hup⟩ := hχ R hR
    obtain ⟨h1, -, -⟩ := hvar (strength β R) R (strength_pos hβ hR) hε hR haR hlow hup
    set B := cube ⌊a * R⌋₊ with hB
    set A := avg β ⌊a * R⌋₊ with hAdef
    have hA0 : 0 < A := avg_pos hβ (Nat.le_floor (by exact_mod_cast haR))
    have hBc : 0 < B.card := by rw [hB, card_cube]; positivity
    have hBc' : (0 : ℝ) < B.card := by exact_mod_cast hBc
    have h2 := bOf_sq_mul_meanVariance hA hν hR0.le B hA0 hBc
    have hnn : ∀ x, 0 ≤ scaledConnected β ν R x := fun x => integral_nonneg fun g => mul_nonneg (sq_nonneg _)
      (covar_nonneg hβ hplus _ (continuous_spin_apply 0) (continuous_spin_apply x) (spin_monotone _) (spin_monotone _))
    have h3 := sum_sum_le_card_mul_tsum hnn hsum.1 B
    rw [← h2] at h3
    have h4 : (B.card : ℝ) * (bOf β R ^ 2 * A) * c ≤ ∑' z, scaledConnected β ν R z := by
      refine le_of_mul_le_mul_left ?_ hBc'
      refine le_trans ?_ h3
      calc (B.card : ℝ) * (B.card * (bOf β R ^ 2 * A) * c) = B.card ^ 2 * A * (bOf β R ^ 2 * c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (by positivity)
    calc c * c' ≤ c * ((R ^ 3)⁻¹ * (B.card * (bOf β R ^ 2 * A))) := mul_le_mul_of_nonneg_left (hscale R hR haR).2 hc.le
      _ = (R ^ 3)⁻¹ * (B.card * (bOf β R ^ 2 * A) * c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  · filter_upwards [hev, (hkd.2.2 ν hν).1] with R ⟨hR, haR, hε⟩ hsum
    have hR0 : 0 < R := by linarith
    obtain ⟨hlow, hup⟩ := hχ R hR
    obtain ⟨-, hL2, h1⟩ := hvar (strength β R) R (strength_pos hβ hR) hε hR haR hlow hup
    set B := cube ⌊a * R⌋₊ with hB
    set A := avg β ⌊a * R⌋₊ with hAdef
    have hA0 : 0 < A := avg_pos hβ (Nat.le_floor (by exact_mod_cast haR))
    have hBc : 0 < B.card := by rw [hB, card_cube]; positivity
    have hBc' : (0 : ℝ) < B.card := by exact_mod_cast hBc
    have h2 := bOf_sq_mul_variance_le hA hν hR0.le B hA0 hBc hL2
    have h3 := h2.trans (sum_sum_le_card_mul_tsum (fun x => scaledDisconnected_nonneg hβ hplus hν hR0.le x) hsum.1 B)
    have h4 : (B.card : ℝ) * (bOf β R ^ 2 * A) * c ≤ ∑' z, scaledDisconnected β ν R z := by
      refine le_of_mul_le_mul_left ?_ hBc'
      refine le_trans ?_ h3
      calc (B.card : ℝ) * (B.card * (bOf β R ^ 2 * A) * c) = B.card ^ 2 * A * (bOf β R ^ 2 * c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (by positivity)
    calc c * c' ≤ c * ((R ^ 3)⁻¹ * (B.card * (bOf β R ^ 2 * A))) := mul_le_mul_of_nonneg_left (hscale R hR haR).2 hc.le
      _ = (R ^ 3)⁻¹ * (B.card * (bOf β R ^ 2 * A) * c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  · filter_upwards [hev] with R ⟨hR, haR, hε⟩
    have hR0 : 0 < R := by linarith
    obtain ⟨hlow, hup⟩ := hχ R hR
    obtain ⟨-, hL2, h1⟩ := hvar (strength β R) R (strength_pos hβ hR) hε hR haR hlow hup
    set B := cube ⌊a * R⌋₊ with hB
    set A := avg β ⌊a * R⌋₊ with hAdef
    have hA0 : 0 < A := avg_pos hβ (Nat.le_floor (by exact_mod_cast haR))
    have hBc : 0 < B.card := by rw [hB, card_cube]; positivity
    have hBc' : (0 : ℝ) < B.card := by exact_mod_cast hBc
    have h2 := bOf_sq_mul_variance_le hA hν hR0.le B hA0 hBc hL2
    -- every value of the kernel is at most the value at zero
    have hle : ∀ x, scaledDisconnected β ν R x ≤ scaledDisconnected β ν R 0 := fun x => by
      have hm : ∀ u, Measurable fun g : Site → ℝ => bOf β R * siteMean β (fun z => strength β R * g z) u := fun u =>
        measurable_const.mul ((measurable_siteMean hβ hplus u).comp
          (measurable_pi_iff.mpr fun z => measurable_const.mul (measurable_pi_apply z)))
      have hb1 : ∀ u (g : Site → ℝ), |bOf β R * siteMean β (fun z => strength β R * g z) u| ≤ bOf β R := fun u g => by
        rw [abs_mul, abs_of_nonneg (bOf_nonneg β hR0.le)]
        exact mul_le_of_le_one_right (bOf_nonneg β hR0.le) (abs_siteMean_le_one hβ hplus _ u)
      have hi : ∀ u v, Integrable (fun g : Site → ℝ => (bOf β R * siteMean β (fun z => strength β R * g z) u)
          * (bOf β R * siteMean β (fun z => strength β R * g z) v)) (fieldLaw ν) := fun u v =>
        Integrable.of_bound ((hm u).mul (hm v)).aestronglyMeasurable (bOf β R * bOf β R) (Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb1 _ _) (hb1 _ _) (abs_nonneg _) (bOf_nonneg β hR0.le))
      have e1 := integral_product_translate hA hν hR0.le x x
      have e0 := integral_product_translate hA hν hR0.le 0 0
      rw [sub_self] at e1 e0
      have hsum2 : Integrable (fun g : Site → ℝ => 1 / 2 * ((bOf β R * siteMean β (fun z => strength β R * g z) 0)
          * (bOf β R * siteMean β (fun z => strength β R * g z) 0)) + 1 / 2 * ((bOf β R * siteMean β (fun z => strength β R * g z) x)
          * (bOf β R * siteMean β (fun z => strength β R * g z) x))) (fieldLaw ν) := ((hi 0 0).const_mul _).add ((hi x x).const_mul _)
      have h5 := integral_mono (hi 0 x) hsum2 fun g => by
        simp only
        nlinarith [sq_nonneg (bOf β R * siteMean β (fun z => strength β R * g z) 0 - bOf β R * siteMean β (fun z => strength β R * g z) x)]
      rw [integral_add ((hi 0 0).const_mul _) ((hi x x).const_mul _), integral_const_mul, integral_const_mul, e0, e1] at h5
      change scaledDisconnected β ν R x ≤ _ at h5
      linarith
    have h3 : ∑ x ∈ B, ∑ y ∈ B, scaledDisconnected β ν R (y - x) ≤ (B.card : ℝ) ^ 2 * scaledDisconnected β ν R 0 := by
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hle (y - x)).trans (le_of_eq ?_)
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    have h4 : bOf β R ^ 2 * A * c ≤ scaledDisconnected β ν R 0 := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (B.card : ℝ) ^ 2)
      refine le_trans ?_ (h2.trans h3)
      calc (B.card : ℝ) ^ 2 * (bOf β R ^ 2 * A * c) = B.card ^ 2 * A * (bOf β R ^ 2 * c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (by positivity)
    calc c * c' ≤ c * (bOf β R ^ 2 * A) := mul_le_mul_of_nonneg_left (hscale R hR haR).1 hc.le
      _ = bOf β R ^ 2 * A * c := by ring
      _ ≤ _ := h4

end RandomFieldIsing
