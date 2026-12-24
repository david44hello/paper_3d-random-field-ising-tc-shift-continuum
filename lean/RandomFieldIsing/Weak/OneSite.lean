-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.SingleSite

/-!
# A small symmetric field at one site
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Positivity of the pinned partition function.

The alternatives accommodate possible argument orders of the imported lemma.
-/
private theorem oneSite_mass_pos (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (k : V → ℝ) (P : Set V) (η : V → Bool) :
    0 < ∑ σ : V → Bool, pinWeight (weight J k) P η σ := by
  classical
  first
  | exact sum_pinWeight_pos (isSpinWeight_weight J hJ k) P η
  | exact sum_pinWeight_pos P η (isSpinWeight_weight J hJ k)
  | exact sum_pinWeight_pos (fun σ => weight_pos J k σ) P η
  | exact sum_pinWeight_pos P η (fun σ => weight_pos J k σ)
  | exact sum_pinWeight_pos (w := weight J k) (P := P) (η := η)
      (isSpinWeight_weight J hJ k)
  | exact sum_pinWeight_pos (w := weight J k) (P := P) (η := η)
      (fun σ => weight_pos J k σ)

/-- The exponential of a Boolean spin is affine in that spin. -/
private theorem oneSite_exp_factor (t : ℝ) (b : Bool) :
    Real.exp (t * spin b) =
      Real.cosh t * (1 + Real.tanh t * spin b) := by
  have hc : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
  have ht : Real.cosh t * Real.tanh t = Real.sinh t := by
    first
    | rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hc] <;> ring
    | change Real.cosh t * (Real.sinh t / Real.cosh t) = Real.sinh t
      field_simp [hc] <;> ring
  have hp : Real.exp t = Real.cosh t + Real.sinh t := by
    first
    | exact (Real.cosh_add_sinh t).symm
    | exact Real.exp_eq_cosh_add_sinh t
    | rw [Real.cosh_eq, Real.sinh_eq]
      ring
  have hn : Real.exp (-t) = Real.cosh t - Real.sinh t := by
    first
    | exact (Real.cosh_sub_sinh t).symm
    | rw [Real.cosh_eq, Real.sinh_eq]
      ring
  cases b with
  | false =>
      calc
        Real.exp (t * spin false) = Real.exp (-t) := by simp [spin]
        _ = Real.cosh t - Real.sinh t := hn
        _ = Real.cosh t * (1 + Real.tanh t * spin false) := by
          simp [spin, mul_add, ht, sub_eq_add_neg]
  | true =>
      calc
        Real.exp (t * spin true) = Real.exp t := by simp [spin]
        _ = Real.cosh t + Real.sinh t := hp
        _ = Real.cosh t * (1 + Real.tanh t * spin true) := by
          simp [spin, mul_add, ht]

/-- **Changing the field at one site by `t`** changes the pinned mean of `F` by
`tanh t · Cov (F, σ_i) / (1 + tanh t · m)`, where `m` is the mean of the spin at `i` before the change. -/
theorem pinMean_add_field_sub (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (k : V → ℝ) (P : Set V)
    (η : V → Bool) (i : V) (F : (V → Bool) → ℝ) (t : ℝ) :
    pinMean (weight J fun v => k v + t * if v = i then 1 else 0) P η F - pinMean (weight J k) P η F
      = Real.tanh t * pinCov (weight J k) P η F (fun σ => spin (σ i))
        / (1 + Real.tanh t * pinMean (weight J k) P η fun σ => spin (σ i)) := by
  classical
  let k' : V → ℝ := fun v => k v + t * if v = i then 1 else 0
  let w : (V → Bool) → ℝ := fun σ => pinWeight (weight J k) P η σ
  let A : ℝ := Real.cosh t
  let T : ℝ := Real.tanh t
  let Z : ℝ := ∑ σ : V → Bool, w σ
  let S : ℝ := ∑ σ : V → Bool, w σ * spin (σ i)
  let N : ℝ := ∑ σ : V → Bool, w σ * F σ
  let C : ℝ := ∑ σ : V → Bool, w σ * (F σ * spin (σ i))

  have hweight (σ : V → Bool) :
      pinWeight (weight J k') P η σ =
        A * (w σ + T * (w σ * spin (σ i))) := by
    have hlin :
        linearSpin (fun v : V => if v = i then (1 : ℝ) else 0) σ =
          spin (σ i) := by
      simp [linearSpin, ite_mul]
    change
      pinWeight (weight J fun v => k v + t * (if v = i then 1 else 0)) P η σ =
        A * (w σ + T * (w σ * spin (σ i)))
    rw [pinWeight_add_smul J k (fun v => if v = i then 1 else 0) P η t σ,
      hlin, oneSite_exp_factor]
    dsimp only [A, T, w]
    ring

  have hden :
      (∑ σ : V → Bool, pinWeight (weight J k') P η σ) =
        A * (Z + T * S) := by
    calc
      (∑ σ : V → Bool, pinWeight (weight J k') P η σ) =
          ∑ σ : V → Bool, A * (w σ + T * (w σ * spin (σ i))) := by
            apply Finset.sum_congr rfl
            intro σ _
            exact hweight σ
      _ = A * (Z + T * S) := by
        dsimp only [Z, S]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

  have hnum :
      (∑ σ : V → Bool, pinWeight (weight J k') P η σ * F σ) =
        A * (N + T * C) := by
    calc
      (∑ σ : V → Bool, pinWeight (weight J k') P η σ * F σ) =
          ∑ σ : V → Bool,
            A * (w σ * F σ + T * (w σ * (F σ * spin (σ i)))) := by
              apply Finset.sum_congr rfl
              intro σ _
              rw [hweight]
              ring
      _ = A * (N + T * C) := by
        dsimp only [N, C]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

  have hz0 : Z ≠ 0 := by
    exact ne_of_gt (oneSite_mass_pos J hJ k P η)

  have hden0 : A * (Z + T * S) ≠ 0 := by
    rw [← hden]
    exact ne_of_gt (oneSite_mass_pos J hJ k' P η)

  have ha : A ≠ 0 := (mul_ne_zero_iff.mp hden0).1
  have hs : Z + T * S ≠ 0 := (mul_ne_zero_iff.mp hden0).2

  have hD : 1 + T * (S / Z) ≠ 0 := by
    intro he
    apply hs
    have halg : (1 + T * (S / Z)) * Z = Z + T * S := by
      field_simp [hz0] <;> ring
    rw [← halg, he, zero_mul]

  change
    (∑ σ : V → Bool, pinWeight (weight J k') P η σ * F σ) /
        (∑ σ : V → Bool, pinWeight (weight J k') P η σ) - N / Z =
      T * (C / Z - (N / Z) * (S / Z)) / (1 + T * (S / Z))
  rw [hnum, hden]
  field_simp [ha, hz0, hs, hD] <;> ring

/-- The strict bound follows directly from positivity of the two exponential factors. -/
private theorem oneSite_abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  have hp : 0 < Real.cosh x * (1 + Real.tanh x) := by
    have h := Real.exp_pos (x * spin true)
    rw [oneSite_exp_factor] at h
    simpa [spin] using h
  have hn : 0 < Real.cosh x * (1 - Real.tanh x) := by
    have h := Real.exp_pos (x * spin false)
    rw [oneSite_exp_factor] at h
    simpa [spin, sub_eq_add_neg] using h
  have hp' : 0 < 1 + Real.tanh x :=
    (mul_pos_iff_of_pos_left (Real.cosh_pos x)).mp hp
  have hn' : 0 < 1 - Real.tanh x :=
    (mul_pos_iff_of_pos_left (Real.cosh_pos x)).mp hn
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The remaining elementary hyperbolic estimate, isolated from the integral argument. -/
private theorem oneSite_tanh_abs_le (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have hderiv (t : ℝ) :
      HasDerivAt Real.tanh ((1 / Real.cosh t) ^ 2) t := by
    have h := (Real.hasDerivAt_sinh t).fun_div
      (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq,
      ← one_pow 2 (M := ℝ), ← div_pow] at h
    simpa only [← Real.tanh_eq_sinh_div_cosh] using h
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.tanh) (f' := fun t => (1 / Real.cosh t) ^ 2) (C := 1)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (div_nonneg zero_le_one (Real.cosh_pos t).le)
        ((div_le_one (Real.cosh_pos t)).mpr (Real.one_le_cosh t)))
    (Set.mem_univ 0) (Set.mem_univ x)
  simpa using h

/-- Averaging an odd fractional-linear response against a symmetric law cancels its
first-order part. Only continuity of the response, not of the auxiliary function `T`,
is needed for the integration argument. -/
private theorem oneSite_integral_response_bound
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν)
    (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (f T : ℝ → ℝ) (hf : Continuous f)
    (hodd : ∀ x, T (-x) = -T x)
    (hT : ∀ x, |T x| ≤ 1)
    (a ε m c m₀ : ℝ) (hm₀ : m₀ < 1) (hm : |m| ≤ m₀)
    (hsmall : ∀ x, |T x| ≤ |ε * x|)
    (hresp : ∀ x, f x - a = T x * c / (1 + T x * m)) :
    |(∫ x, f x ∂ν) - a| ≤ ε ^ 2 / (1 - m₀ ^ 2) * |m| * |c| := by
  let d : ℝ → ℝ := fun x => f x - a
  let R : ℝ := |c| / (1 - |m|)
  let K : ℝ := ε ^ 2 / (1 - m₀ ^ 2) * |m| * |c|

  have hm₀nonneg : 0 ≤ m₀ := le_trans (abs_nonneg m) hm
  have hmabs : |m| < 1 := lt_of_le_of_lt hm hm₀
  have hmargin : 0 < 1 - |m| := sub_pos.mpr hmabs
  have hbase : 0 < 1 - m₀ ^ 2 := by
    have hp : 0 < 1 + m₀ := by linarith
    have hh := mul_pos (sub_pos.mpr hm₀) hp
    nlinarith

  have hden_lower (x : ℝ) : 1 - |m| ≤ 1 + T x * m := by
    have hp : |T x * m| ≤ |m| := by
      rw [abs_mul]
      calc
        |T x| * |m| ≤ 1 * |m| :=
          mul_le_mul_of_nonneg_right (hT x) (abs_nonneg m)
        _ = |m| := one_mul _
    have hn := neg_abs_le (T x * m)
    linarith

  have hden (x : ℝ) : 0 < 1 + T x * m :=
    lt_of_lt_of_le hmargin (hden_lower x)

  have hbound (x : ℝ) : |d x| ≤ R := by
    dsimp only [d, R]
    rw [hresp x, abs_div, abs_mul, abs_of_pos (hden x)]
    have hn : |T x| * |c| ≤ |c| := by
      calc
        |T x| * |c| ≤ 1 * |c| :=
          mul_le_mul_of_nonneg_right (hT x) (abs_nonneg c)
        _ = |c| := one_mul _
    apply (div_le_div_iff₀ (hden x) hmargin).2
    calc
      (|T x| * |c|) * (1 - |m|) ≤ |c| * (1 - |m|) :=
        mul_le_mul_of_nonneg_right hn hmargin.le
      _ ≤ |c| * (1 + T x * m) :=
        mul_le_mul_of_nonneg_left (hden_lower x) (abs_nonneg c)

  have hd : Continuous d := hf.sub continuous_const
  have hdint : Integrable d ν := by
    refine (integrable_const R).mono' hd.aestronglyMeasurable ?_
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs] using hbound x

  have hnint : Integrable (fun x => d (-x)) ν := by
    refine (integrable_const R).mono'
      (hd.comp continuous_neg).aestronglyMeasurable ?_
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs] using hbound (-x)

  have hsymmint : (∫ x, d (-x) ∂ν) = ∫ x, d x ∂ν := by
    calc
      (∫ x, d (-x) ∂ν) =
          ∫ x, d x ∂(ν.map (fun x : ℝ => -x)) := by
            exact (integral_map (μ := ν) (φ := fun x : ℝ => -x)
              measurable_neg.aemeasurable hd.aestronglyMeasurable).symm
      _ = ∫ x, d x ∂ν := by rw [hsymm]

  let q : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (d x + d (-x))
  have hqint : Integrable q ν :=
    (hdint.add hnint).const_mul (1 / 2 : ℝ)

  have hq_integral : (∫ x, q x ∂ν) = ∫ x, d x ∂ν := by
    change (∫ x, (1 / 2 : ℝ) * (d x + d (-x)) ∂ν) = _
    rw [integral_const_mul, integral_add hdint hnint, hsymmint]
    ring

  have hm2 : m ^ 2 ≤ m₀ ^ 2 := by
    calc
      m ^ 2 = |m| ^ 2 := (sq_abs m).symm
      _ ≤ m₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg m) hm 2

  have hT2 (x : ℝ) : (T x) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      (pow_le_pow_left₀ (abs_nonneg (T x)) (hT x) 2)

  have hsmall2 (x : ℝ) : (T x) ^ 2 ≤ ε ^ 2 * x ^ 2 := by
    simpa only [sq_abs, mul_pow] using
      (pow_le_pow_left₀ (abs_nonneg (T x)) (hsmall x) 2)

  have hquad_lower (x : ℝ) :
      1 - m₀ ^ 2 ≤ 1 - m ^ 2 * (T x) ^ 2 := by
    have hh : m ^ 2 * (T x) ^ 2 ≤ m₀ ^ 2 := by
      calc
        m ^ 2 * (T x) ^ 2 ≤ m ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (hT2 x) (sq_nonneg m)
        _ = m ^ 2 := mul_one _
        _ ≤ m₀ ^ 2 := hm2
    linarith

  have hquad_pos (x : ℝ) : 0 < 1 - m ^ 2 * (T x) ^ 2 :=
    lt_of_lt_of_le hbase (hquad_lower x)

  have hpair (x : ℝ) :
      q x = -(m * c) * (T x) ^ 2 / (1 - m ^ 2 * (T x) ^ 2) := by
    have hp : (f x - a) * (1 + T x * m) = T x * c :=
      (eq_div_iff (ne_of_gt (hden x))).mp (hresp x)
    have hn : (f (-x) - a) * (1 - T x * m) = -(T x) * c := by
      have hh := (eq_div_iff (ne_of_gt (hden (-x)))).mp (hresp (-x))
      simpa only [hodd x, neg_mul, ← sub_eq_add_neg] using hh
    apply (eq_div_iff (ne_of_gt (hquad_pos x))).2
    change (1 / 2 : ℝ) * ((f x - a) + (f (-x) - a)) *
        (1 - m ^ 2 * (T x) ^ 2) = -(m * c) * (T x) ^ 2
    linear_combination
      ((1 - T x * m) / 2) * hp + ((1 + T x * m) / 2) * hn

  have hqbound (x : ℝ) : |q x| ≤ K * x ^ 2 := by
    rw [hpair x]
    calc
      |-(m * c) * (T x) ^ 2 / (1 - m ^ 2 * (T x) ^ 2)| =
          (|m| * |c|) * (T x) ^ 2 / (1 - m ^ 2 * (T x) ^ 2) := by
            simp only [abs_div, abs_mul, abs_neg,
              abs_of_nonneg (sq_nonneg (T x)), abs_of_pos (hquad_pos x)]
      _ ≤ (|m| * |c|) * (ε ^ 2 * x ^ 2) / (1 - m₀ ^ 2) := by
        apply (div_le_div_iff₀ (hquad_pos x) hbase).2
        have hmc : 0 ≤ |m| * |c| := mul_nonneg (abs_nonneg m) (abs_nonneg c)
        calc
          ((|m| * |c|) * (T x) ^ 2) * (1 - m₀ ^ 2) ≤
              ((|m| * |c|) * (ε ^ 2 * x ^ 2)) * (1 - m₀ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hsmall2 x) hmc) hbase.le
          _ ≤ ((|m| * |c|) * (ε ^ 2 * x ^ 2)) *
                (1 - m ^ 2 * (T x) ^ 2) :=
            mul_le_mul_of_nonneg_left (hquad_lower x)
              (mul_nonneg hmc (mul_nonneg (sq_nonneg ε) (sq_nonneg x)))
      _ = K * x ^ 2 := by
        dsimp only [K]
        ring

  have hfint : Integrable f ν := by
    refine (hdint.add (integrable_const a)).congr ?_
    filter_upwards [] with x
    change (f x - a) + a = f x
    ring

  have hdiff : (∫ x, f x ∂ν) - a = ∫ x, d x ∂ν := by
    dsimp only [d]
    rw [integral_sub hfint (integrable_const a)]
    simp

  rw [hdiff, ← hq_integral]
  calc
    |∫ x, q x ∂ν| ≤ ∫ x, |q x| ∂ν := by
      first
      | exact abs_integral_le_integral_abs
      | exact abs_integral_le_integral_abs _
      | simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm q
    _ ≤ ∫ x, K * x ^ 2 ∂ν :=
      integral_mono hqint.abs (hint.const_mul K) hqbound
    _ = K := by
      rw [integral_const_mul, hvar, mul_one]
    _ = ε ^ 2 / (1 - m₀ ^ 2) * |m| * |c| := rfl

/-- **A random field `ε x` with a symmetric law of variance one** at the site `i` changes the mean of `F` only by
the order `ε²` times the mean of the spin at `i` times its covariance with `F`. -/
theorem abs_integral_pinMean_sub_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (k : V → ℝ) (P : Set V)
    (η : V → Bool) (i : V) (F : (V → Bool) → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {m₀ : ℝ} (hm₀ : m₀ < 1) (hm : |pinMean (weight J k) P η fun σ => spin (σ i)| ≤ m₀) (ε : ℝ) :
    |∫ x, pinMean (weight J fun v => k v + ε * x * if v = i then 1 else 0) P η F ∂ν
        - pinMean (weight J k) P η F|
      ≤ ε ^ 2 / (1 - m₀ ^ 2) * |pinMean (weight J k) P η fun σ => spin (σ i)|
        * |pinCov (weight J k) P η F fun σ => spin (σ i)| := by
  classical
  let f : ℝ → ℝ := fun x =>
    pinMean (weight J fun v => k v + ε * x * if v = i then 1 else 0) P η F
  let T : ℝ → ℝ := fun x => Real.tanh (ε * x)
  have hf : Continuous f := by
    apply continuous_pinMean J
    intro v
    exact continuous_const.add
      ((continuous_const.mul continuous_id).mul continuous_const)
  refine oneSite_integral_response_bound ν hsymm hint hvar f T hf
    ?_ ?_ (pinMean (weight J k) P η F) ε
    (pinMean (weight J k) P η fun σ => spin (σ i))
    (pinCov (weight J k) P η F fun σ => spin (σ i))
    m₀ hm₀ hm ?_ ?_
  · intro x
    dsimp only [T]
    rw [mul_neg, Real.tanh_neg]
  · intro x
    exact (oneSite_abs_tanh_lt_one (ε * x)).le
  · intro x
    exact oneSite_tanh_abs_le (ε * x)
  · intro x
    exact pinMean_add_field_sub J hJ k P η i F (ε * x)

end RandomFieldIsing
