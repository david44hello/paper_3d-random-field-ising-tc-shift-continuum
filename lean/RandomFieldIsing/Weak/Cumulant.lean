-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.Interpolate

/-!
# The variance of a linear combination of spins under a tilt

If the variance of `Z = ∑ φ_v σ_v` is at most `C` under every tilt `exp (s Z)`, then its third central moment
is bounded, and the variance changes at most linearly in the tilt.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cumulant_centered_cube_eq {w : (V → Bool) → ℝ}
    (hw : IsSpinWeight w) (P : Set V) (η : V → Bool) (Z : (V → Bool) → ℝ) :
    pinMean w P η (fun σ => (Z σ - pinMean w P η Z) ^ 3) =
      pinCov w P η (fun σ => Z σ * Z σ) Z -
        2 * pinMean w P η Z * pinCov w P η Z Z := by
  have hpoly :
      (fun σ => (Z σ - pinMean w P η Z) ^ 3) =
        (fun σ =>
          Z σ * Z σ * Z σ -
            (3 * pinMean w P η Z) * (Z σ * Z σ) +
            (3 * pinMean w P η Z ^ 2) * Z σ -
            pinMean w P η Z ^ 3) := by
    funext σ
    ring
  rw [hpoly]
  simp only [pinMean_sub, pinMean_add, pinMean_const_mul, pinMean_const hw, pinCov]
  ring

private lemma cumulant_hasDerivAt_variance
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (k φ : V → ℝ) (η : V → Bool) (s : ℝ) :
    HasDerivAt
      (fun t => pinCov (weight J fun v => k v + t * φ v) ∅ η
        (linearSpin φ) (linearSpin φ))
      (pinMean (weight J fun v => k v + s * φ v) ∅ η fun σ =>
        (linearSpin φ σ -
          pinMean (weight J fun v => k v + s * φ v) ∅ η (linearSpin φ)) ^ 3)
      s := by
  let Z := linearSpin φ
  let w : ℝ → (V → Bool) → ℝ :=
    fun t => weight J (fun v => k v + t * φ v)
  change HasDerivAt
    (fun t => pinCov (w t) ∅ η Z Z)
    (pinMean (w s) ∅ η fun σ => (Z σ - pinMean (w s) ∅ η Z) ^ 3) s
  have hmean :
      HasDerivAt (fun t => pinMean (w t) ∅ η Z)
        (pinCov (w s) ∅ η Z Z) s :=
    hasDerivAt_pinMean J hJ k φ ∅ η Z s
  have hsecond :
      HasDerivAt (fun t => pinMean (w t) ∅ η (fun σ => Z σ * Z σ))
        (pinCov (w s) ∅ η (fun σ => Z σ * Z σ) Z) s :=
    hasDerivAt_pinMean J hJ k φ ∅ η (fun σ => Z σ * Z σ) s
  have hw : IsSpinWeight (w s) := isSpinWeight_weight J hJ _
  rw [cumulant_centered_cube_eq hw ∅ η Z]
  change HasDerivAt
    (fun t =>
      pinMean (w t) ∅ η (fun σ => Z σ * Z σ) -
        pinMean (w t) ∅ η Z * pinMean (w t) ∅ η Z)
    (pinCov (w s) ∅ η (fun σ => Z σ * Z σ) Z -
      2 * pinMean (w s) ∅ η Z * pinCov (w s) ∅ η Z Z) s
  convert hsecond.sub (hmean.mul hmean) using 1 <;> ring

private lemma cumulant_abs_sub_le_of_hasDerivAt_bound
    (f f' : ℝ → ℝ) {M : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hbound : ∀ t, |f' t| ≤ M) (s : ℝ) :
    |f s - f 0| ≤ M * |s| := by
  have hnorm : ‖f s - f 0‖ ≤ M * ‖s - (0 : ℝ)‖ := by
    apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := f')
    all_goals
      first
      | exact Set.mem_univ _
      | exact fun t _ => (hf t).hasDerivWithinAt
      | exact fun t _ => by
          simpa only [Real.norm_eq_abs] using hbound t
      | exact fun t _ => (hf t).continuousAt.continuousWithinAt
      | exact le_trans (abs_nonneg (f' 0)) (hbound 0)
  simpa only [Real.norm_eq_abs, sub_zero] using hnorm

private lemma cumulant_abs_cube_le_exp (x : ℝ) :
    |x ^ 3| ≤ 6 * (Real.exp x + Real.exp (-x)) := by
  have hpow := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) 3
  norm_num at hpow
  have hexp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]
      linarith [Real.exp_pos x]
  rw [abs_pow]
  linarith

private lemma cumulant_hasDerivAt_expMean
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (k φ : V → ℝ) (η : V → Bool) (t : ℝ) :
    HasDerivAt
      (fun t => pinMean (weight J k) ∅ η
        (fun σ => Real.exp (t * linearSpin φ σ)))
      (pinMean (weight J k) ∅ η (fun σ => Real.exp (t * linearSpin φ σ)) *
        pinMean (weight J fun v => k v + t * φ v) ∅ η (linearSpin φ))
      t := by
  let Z := linearSpin φ
  let w := weight J k
  have hd :
      HasDerivAt
        (fun t => pinMean w ∅ η (fun σ => Real.exp (t * Z σ)))
        (pinMean w ∅ η (fun σ => Z σ * Real.exp (t * Z σ))) t := by
    unfold pinMean
    refine HasDerivAt.div_const (HasDerivAt.fun_sum fun σ _ => ?_) _
    have hlin : HasDerivAt (fun r : ℝ => r * Z σ) (Z σ) t := by
      simpa only [id_eq, one_mul] using
        (hasDerivAt_id t).mul_const (Z σ)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      hlin.exp.const_mul (pinWeight w ∅ η σ)
  have hden :
      (∑ σ, pinWeight (weight J fun v => k v + t * φ v) ∅ η σ) =
        ∑ σ, pinWeight w ∅ η σ * Real.exp (t * Z σ) := by
    apply Finset.sum_congr rfl
    intro σ _
    exact pinWeight_add_smul J k φ ∅ η t σ
  have hnum :
      (∑ σ, pinWeight (weight J fun v => k v + t * φ v) ∅ η σ * Z σ) =
        ∑ σ, pinWeight w ∅ η σ * (Z σ * Real.exp (t * Z σ)) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [pinWeight_add_smul]
    dsimp only [w, Z]
    ring
  have hne :
      (∑ σ, pinWeight w ∅ η σ * Real.exp (t * Z σ)) ≠ 0 := by
    rw [← hden]
    exact ne_of_gt (sum_pinWeight_pos (isSpinWeight_weight J hJ _) ∅ η)
  have hbase : (∑ σ, pinWeight w ∅ η σ) ≠ 0 :=
    ne_of_gt (sum_pinWeight_pos (isSpinWeight_weight J hJ k) ∅ η)
  have heq :
      pinMean w ∅ η (fun σ => Z σ * Real.exp (t * Z σ)) =
        pinMean w ∅ η (fun σ => Real.exp (t * Z σ)) *
          pinMean (weight J fun v => k v + t * φ v) ∅ η Z := by
    unfold pinMean
    rw [hnum, hden]
    field_simp [hne, hbase] <;> ring_nf <;>
      simp only [mul_comm, mul_left_comm, mul_assoc]
  change HasDerivAt
    (fun t => pinMean w ∅ η (fun σ => Real.exp (t * Z σ)))
    (pinMean w ∅ η (fun σ => Real.exp (t * Z σ)) *
      pinMean (weight J fun v => k v + t * φ v) ∅ η Z) t
  rw [← heq]
  exact hd

/-- The exponential moments of a centred sum of spins whose variance is bounded under all tilts. -/
theorem cumulant_centered_exp_le
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (k φ : V → ℝ) (η : V → Bool)
    {C : ℝ}
    (hC : ∀ t : ℝ,
      pinCov (weight J fun v => k v + t * φ v) ∅ η
        (linearSpin φ) (linearSpin φ) ≤ C)
    (s : ℝ) :
    pinMean (weight J k) ∅ η
        (fun σ => Real.exp
          (s * (linearSpin φ σ - pinMean (weight J k) ∅ η (linearSpin φ))))
      ≤ Real.exp (C * s ^ 2 / 2) := by
  let f : ℝ → ℝ := fun t =>
    pinMean (weight J fun v => k v + t * φ v) ∅ η (linearSpin φ)
  let variance : ℝ → ℝ := fun t =>
    pinCov (weight J fun v => k v + t * φ v) ∅ η
      (linearSpin φ) (linearSpin φ)
  have hvariance_nonneg : ∀ t, 0 ≤ variance t := by
    intro t
    dsimp only [variance]
    rw [pinCov_self_eq (isSpinWeight_weight J hJ _)]
    exact pinMean_nonneg (isSpinWeight_weight J hJ _) ∅ η
      (fun σ => sq_nonneg _)
  have hC0 : 0 ≤ C := le_trans (hvariance_nonneg 0) (hC 0)
  have hf : ∀ t, HasDerivAt f (variance t) t := by
    intro t
    exact hasDerivAt_pinMean J hJ k φ ∅ η (linearSpin φ) t
  have hvariance_bound : ∀ t, |variance t| ≤ C := by
    intro t
    rw [abs_of_nonneg (hvariance_nonneg t)]
    exact hC t
  have hmean : ∀ t, |f t - f 0| ≤ C * |t| := by
    intro t
    exact cumulant_abs_sub_le_of_hasDerivAt_bound f variance hf hvariance_bound t
  let m : ℝ → ℝ := fun t =>
    pinMean (weight J k) ∅ η (fun σ => Real.exp (t * linearSpin φ σ))
  have hm : ∀ t, HasDerivAt m (m t * f t) t := by
    intro t
    exact cumulant_hasDerivAt_expMean J hJ k φ η t
  have hm0 : m 0 = 1 := by
    dsimp only [m]
    simp only [zero_mul, Real.exp_zero, pinMean_const (isSpinWeight_weight J hJ k)]
  let G : ℝ → ℝ := fun t =>
    m (t * s) * Real.exp (-(t * s * f 0 + C * (t * s) ^ 2 / 2))
  have hG : ∀ t, HasDerivAt G
      (G t * (s * (f (t * s) - f 0) - C * s ^ 2 * t)) t := by
    intro t
    have hinner : HasDerivAt (fun r : ℝ => r * s) s t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const s
    have he :
        HasDerivAt
          (fun r : ℝ => -(r * s * f 0 + C * (r * s) ^ 2 / 2))
          (-(s * f 0 + C * s ^ 2 * t)) t := by
      have he0 :=
        ((hinner.mul_const (f 0)).add
          (((hinner.pow 2).const_mul C).div_const 2)).neg
      convert he0 using 1 <;> ring
    convert ((hm (t * s)).comp t hinner).mul he.exp using 1 <;>
      dsimp only [G, Function.comp_apply, Pi.mul_apply] <;>
      first | rfl | ring
  have hanti : AntitoneOn G (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hG t).continuousAt.continuousWithinAt)
      (fun t _ => (hG t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hG t).deriv]
    have hGnonneg : 0 ≤ G t := by
      dsimp only [G]
      apply mul_nonneg _ (Real.exp_pos _).le
      exact pinMean_nonneg (isSpinWeight_weight J hJ k) ∅ η
        (fun σ => (Real.exp_pos _).le)
    apply mul_nonpos_of_nonneg_of_nonpos hGnonneg
    apply sub_nonpos.mpr
    calc
      s * (f (t * s) - f 0)
          ≤ |s * (f (t * s) - f 0)| := le_abs_self _
      _ = |s| * |f (t * s) - f 0| := abs_mul _ _
      _ ≤ |s| * (C * |t * s|) :=
        mul_le_mul_of_nonneg_left (hmean (t * s)) (abs_nonneg s)
      _ = C * s ^ 2 * t := by
        rw [abs_mul, abs_of_nonneg (le_of_lt ht)]
        calc
          |s| * (C * (t * |s|)) = C * |s| ^ 2 * t := by ring
          _ = C * s ^ 2 * t := by rw [sq_abs]
  have hGzero : G 0 = 1 := by
    simp [G, hm0]
  have h01 : G 1 ≤ G 0 :=
    hanti (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by norm_num)) (by norm_num)
  have hnormalized :
      m s * Real.exp (-(s * f 0 + C * s ^ 2 / 2)) ≤ 1 := by
    rw [hGzero] at h01
    simpa only [G, one_mul] using h01
  have hproduct :
      m s * Real.exp (-(s * f 0)) ≤ Real.exp (C * s ^ 2 / 2) := by
    apply (div_le_one (Real.exp_pos (C * s ^ 2 / 2))).mp
    calc
      (m s * Real.exp (-(s * f 0))) / Real.exp (C * s ^ 2 / 2) =
          m s * Real.exp (-(s * f 0 + C * s ^ 2 / 2)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
        congr 2 <;> ring
      _ ≤ 1 := hnormalized
  have hfzero :
      f 0 = pinMean (weight J k) ∅ η (linearSpin φ) := by
    simp only [f, zero_mul, add_zero]
  have hcenter :
      pinMean (weight J k) ∅ η
          (fun σ => Real.exp
            (s * (linearSpin φ σ - pinMean (weight J k) ∅ η (linearSpin φ)))) =
        m s * Real.exp (-(s * f 0)) := by
    rw [hfzero]
    dsimp only [m]
    rw [← pinMean_mul_const]
    apply congrArg (pinMean (weight J k) ∅ η)
    funext σ
    rw [← Real.exp_add]
    congr 1
    ring
  exact hcenter.trans_le hproduct

/-- The third central moment of a sum of spins whose variance is bounded under all tilts. -/
theorem abs_third_central_moment_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (k φ : V → ℝ) (η : V → Bool)
    {C : ℝ} (hC : ∀ s : ℝ, pinCov (weight J fun v => k v + s * φ v) ∅ η (linearSpin φ) (linearSpin φ) ≤ C) :
    |pinMean (weight J k) ∅ η fun σ => (linearSpin φ σ - pinMean (weight J k) ∅ η (linearSpin φ)) ^ 3|
      ≤ 12 * Real.exp (C / 2) := by
  let w := weight J k
  let Z := linearSpin φ
  let μ := pinMean w ∅ η Z
  have hw : IsSpinWeight w := isSpinWeight_weight J hJ k
  change |pinMean w ∅ η (fun σ => (Z σ - μ) ^ 3)| ≤
    12 * Real.exp (C / 2)
  have hplus :
      pinMean w ∅ η (fun σ => Real.exp (Z σ - μ)) ≤ Real.exp (C / 2) := by
    simpa only [one_mul, one_pow, mul_one] using
      (cumulant_centered_exp_le J hJ k φ η hC 1)
  have hminus :
      pinMean w ∅ η (fun σ => Real.exp (-(Z σ - μ))) ≤ Real.exp (C / 2) := by
    simpa using (cumulant_centered_exp_le J hJ k φ η hC (-1))
  calc
    |pinMean w ∅ η (fun σ => (Z σ - μ) ^ 3)|
        ≤ pinMean w ∅ η (fun σ => |(Z σ - μ) ^ 3|) :=
      abs_pinMean_le hw ∅ η _
    _ ≤ pinMean w ∅ η
        (fun σ => 6 * (Real.exp (Z σ - μ) + Real.exp (-(Z σ - μ)))) :=
      pinMean_le_pinMean hw ∅ η
        (fun σ _ => cumulant_abs_cube_le_exp (Z σ - μ))
    _ = 6 * (pinMean w ∅ η (fun σ => Real.exp (Z σ - μ)) +
        pinMean w ∅ η (fun σ => Real.exp (-(Z σ - μ)))) := by
      rw [pinMean_const_mul, pinMean_add]
    _ ≤ 12 * Real.exp (C / 2) := by
      linarith

/-- The variance changes at most linearly in the tilt. -/
theorem abs_variance_tilt_sub_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (k φ : V → ℝ) (η : V → Bool)
    {C : ℝ} (hC : ∀ s : ℝ, pinCov (weight J fun v => k v + s * φ v) ∅ η (linearSpin φ) (linearSpin φ) ≤ C)
    (s : ℝ) :
    |pinCov (weight J fun v => k v + s * φ v) ∅ η (linearSpin φ) (linearSpin φ)
        - pinCov (weight J k) ∅ η (linearSpin φ) (linearSpin φ)| ≤ 12 * Real.exp (C / 2) * |s| := by
  let variance : ℝ → ℝ := fun t =>
    pinCov (weight J fun v => k v + t * φ v) ∅ η (linearSpin φ) (linearSpin φ)
  let third : ℝ → ℝ := fun t =>
    pinMean (weight J fun v => k v + t * φ v) ∅ η fun σ =>
      (linearSpin φ σ -
        pinMean (weight J fun v => k v + t * φ v) ∅ η (linearSpin φ)) ^ 3
  have hderiv : ∀ t, HasDerivAt variance (third t) t := by
    intro t
    exact cumulant_hasDerivAt_variance J hJ k φ η t
  have hbound : ∀ t, |third t| ≤ 12 * Real.exp (C / 2) := by
    intro t
    apply abs_third_central_moment_le J hJ (fun v => k v + t * φ v) φ η
    intro u
    have hfield :
        (fun v => (k v + t * φ v) + u * φ v) =
          (fun v => k v + (t + u) * φ v) := by
      funext v
      ring
    simpa only [hfield] using hC (t + u)
  have h :=
    cumulant_abs_sub_le_of_hasDerivAt_bound variance third hderiv hbound s
  simpa only [variance, zero_mul, add_zero] using h

end RandomFieldIsing
