-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Multilinear.Shift

/-!
# An exponential of a sum of spins as a product

For spins `s i = ±1`, real `Y i ∈ [-1, 1]` and small `a i` the products `∏ exp (i a s) (1 + Y s)` and `∏ (1 + (Y + i a) s)` are
close.  For independent centred `Y i = f (g i)` the mean of the distance is at most `exp (∑ (2 a² + m |a|)) - 1`, where `m` bounds
the mean of `|Y i|`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-- `|∏ p - ∏ q| ≤ ∏ (|p| + |p - q|) - ∏ |p|`. -/
theorem norm_prod_sub_prod_le {ι : Type*} (I : Finset ι) (p q : ι → ℂ) :
    ‖∏ i ∈ I, p i - ∏ i ∈ I, q i‖ ≤ ∏ i ∈ I, (‖p i‖ + ‖p i - q i‖) - ∏ i ∈ I, ‖p i‖ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    set P := ∏ i ∈ I, p i with hP
    set Q := ∏ i ∈ I, q i with hQ
    set A := ∏ i ∈ I, (‖p i‖ + ‖p i - q i‖) with hA
    have hPn : ‖P‖ = ∏ i ∈ I, ‖p i‖ := norm_prod _ _
    have hQA : ‖Q‖ ≤ A := by
      rw [hQ, norm_prod]
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
      calc ‖q i‖ = ‖p i - (p i - q i)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have h1 : p j * P - q j * Q = p j * (P - Q) + (p j - q j) * Q := by ring
    rw [h1, ← hPn]
    rw [← hPn] at ih
    calc ‖p j * (P - Q) + (p j - q j) * Q‖ ≤ ‖p j‖ * ‖P - Q‖ + ‖p j - q j‖ * ‖Q‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul]
      _ ≤ ‖p j‖ * (A - ‖P‖) + ‖p j - q j‖ * A :=
          add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg _)) (mul_le_mul_of_nonneg_left hQA (norm_nonneg _))
      _ = _ := by ring

/-- `|exp (i θ) - 1 - i θ| ≤ 2 θ²`. -/
theorem norm_exp_mul_I_sub_le (θ : ℝ) : ‖Complex.exp ((θ : ℝ) * Complex.I) - 1 - (θ : ℝ) * Complex.I‖ ≤ 2 * θ ^ 2 := by
  have h0 : ‖(θ : ℂ) * Complex.I‖ = |θ| := by simp
  rcases le_or_gt |θ| 1 with h | h
  · have h1 := Complex.norm_exp_sub_one_sub_id_le (x := (θ : ℂ) * Complex.I) (by rw [h0]; exact h)
    rw [h0, sq_abs] at h1
    linarith [sq_nonneg θ]
  · have h1 : ‖Complex.exp ((θ : ℝ) * Complex.I) - 1‖ ≤ |θ| := by
      rw [mul_comm]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have h2 := norm_sub_le (Complex.exp ((θ : ℝ) * Complex.I) - 1) ((θ : ℝ) * Complex.I)
    rw [h0] at h2
    nlinarith [sq_abs θ]

/-- One factor: `exp (i a s) (1 + Y s)` against `1 + (Y + i a) s`. -/
theorem norm_factor_sub_le {a Y s : ℝ} (hs : s ^ 2 = 1) (hY : 0 ≤ 1 + Y * s) :
    ‖Complex.exp ((a * s : ℝ) * Complex.I) * ((1 + Y * s : ℝ) : ℂ) - (1 + ((Y : ℂ) + (a : ℂ) * Complex.I) * (s : ℂ))‖
      ≤ (1 + Y * s) * (2 * a ^ 2) + |a| * |Y| := by
  have h1 : Complex.exp ((a * s : ℝ) * Complex.I) * ((1 + Y * s : ℝ) : ℂ) - (1 + ((Y : ℂ) + (a : ℂ) * Complex.I) * (s : ℂ))
      = (Complex.exp ((a * s : ℝ) * Complex.I) - 1 - (a * s : ℝ) * Complex.I) * ((1 + Y * s : ℝ) : ℂ)
        + ((a * Y : ℝ) : ℂ) * Complex.I * ((s ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h1, hs]
  refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hY, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hY
    have h2 := norm_exp_mul_I_sub_le (a * s)
    rwa [mul_pow, hs, mul_one] at h2
  · rw [Complex.ofReal_one, mul_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul]

/-- **The mean distance of the two products**, for a fixed configuration of the spins. -/
theorem integral_norm_products_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : IsCentred ν f)
    (hf1 : ∀ x, |f x| ≤ 1) {m : ℝ} (hm : ∫ x, |f x| ∂ν ≤ m) (Q : Finset Site) (a s : Site → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    ∫ g : Site → ℝ, ‖Complex.exp ((∑ i ∈ Q, a i * s i : ℝ) * Complex.I) * ((∏ i ∈ Q, (1 + f (g i) * s i) : ℝ) : ℂ)
        - ∏ i ∈ Q, (1 + ((f (g i) : ℂ) + (a i : ℂ) * Complex.I) * (s i : ℂ))‖ ∂fieldLaw ν
      ≤ Real.exp (∑ i ∈ Q, (2 * a i ^ 2 + |a i| * m)) - 1 := by
  have hsabs : ∀ i, |s i| = 1 := fun i => by
    have h1 : |s i| ^ 2 = 1 := by rw [sq_abs, hs i]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by norm_num)).mp h1
  have hpos : ∀ i x, 0 ≤ 1 + f x * s i := fun i x => by
    have h1 : |f x * s i| ≤ 1 := by rw [abs_mul, hsabs, mul_one]; exact hf1 x
    linarith [(abs_le.mp h1).1]
  have hfi : Integrable f ν := hf.integrable
  have hm0 : 0 ≤ m := (integral_nonneg fun x => abs_nonneg _).trans hm
  -- the means of the factors
  have hone : ∀ i, Integrable (fun x => 1 + f x * s i) ν ∧ ∫ x, (1 + f x * s i) ∂ν = 1 := fun i => by
    have h1 : Integrable (fun x => f x * s i) ν := hfi.mul_const _
    refine ⟨(integrable_const 1).add h1, ?_⟩
    rw [integral_add (integrable_const 1) h1, integral_mul_const, hf.mean, zero_mul, add_zero]
    simp
  have htwo : ∀ i, Integrable (fun x => (1 + f x * s i) + ((1 + f x * s i) * (2 * a i ^ 2) + |a i| * |f x|)) ν ∧
      ∫ x, ((1 + f x * s i) + ((1 + f x * s i) * (2 * a i ^ 2) + |a i| * |f x|)) ∂ν ≤ 1 + (2 * a i ^ 2 + |a i| * m) := fun i => by
    have h1 : Integrable (fun x => (1 + f x * s i) * (2 * a i ^ 2)) ν := (hone i).1.mul_const _
    have h2 : Integrable (fun x => |a i| * |f x|) ν := hfi.abs.const_mul _
    refine ⟨(hone i).1.add (h1.add h2), ?_⟩
    have h3 : Integrable (fun x => (1 + f x * s i) * (2 * a i ^ 2) + |a i| * |f x|) ν := h1.add h2
    rw [integral_add (hone i).1 h3, integral_add h1 h2, integral_mul_const, integral_const_mul, (hone i).2, one_mul]
    have h4 := mul_le_mul_of_nonneg_left hm (abs_nonneg (a i))
    linarith
  have hP := integral_prod_fields ν Q (h := fun i x => (1 + f x * s i)) fun i _ => (hone i).1
  have hR := integral_prod_fields ν Q
    (h := fun i x => (1 + f x * s i) + ((1 + f x * s i) * (2 * a i ^ 2) + |a i| * |f x|)) fun i _ => (htwo i).1
  -- the bound at every point
  have hpt : ∀ g : Site → ℝ, ‖Complex.exp ((∑ i ∈ Q, a i * s i : ℝ) * Complex.I) * ((∏ i ∈ Q, (1 + f (g i) * s i) : ℝ) : ℂ)
        - ∏ i ∈ Q, (1 + ((f (g i) : ℂ) + (a i : ℂ) * Complex.I) * (s i : ℂ))‖
      ≤ ∏ i ∈ Q, ((1 + f (g i) * s i) + ((1 + f (g i) * s i) * (2 * a i ^ 2) + |a i| * |f (g i)|))
        - ∏ i ∈ Q, (1 + f (g i) * s i) := fun g => by
    set p : Site → ℂ := fun i => Complex.exp ((a i * s i : ℝ) * Complex.I) * ((1 + f (g i) * s i : ℝ) : ℂ) with hp
    have h1 : Complex.exp ((∑ i ∈ Q, a i * s i : ℝ) * Complex.I) * ((∏ i ∈ Q, (1 + f (g i) * s i) : ℝ) : ℂ)
        = ∏ i ∈ Q, p i := by
      rw [hp, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul]
      push_cast
      rfl
    have h2 : ∀ i, ‖p i‖ = 1 + f (g i) * s i := fun i => by
      rw [hp]
      simp only
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos _ _)]
    rw [h1]
    refine (norm_prod_sub_prod_le Q p _).trans ?_
    simp only [h2]
    refine sub_le_sub_right (Finset.prod_le_prod₀ (fun i _ => add_nonneg (hpos _ _) (norm_nonneg _)) fun i _ => ?_) _
    exact add_le_add le_rfl (norm_factor_sub_le (hs i) (hpos _ _))
  calc _ ≤ ∫ g : Site → ℝ, (∏ i ∈ Q, ((1 + f (g i) * s i) + ((1 + f (g i) * s i) * (2 * a i ^ 2) + |a i| * |f (g i)|))
        - ∏ i ∈ Q, (1 + f (g i) * s i)) ∂fieldLaw ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun g => norm_nonneg _) (hR.1.sub hP.1) (Eventually.of_forall hpt)
    _ = ∏ i ∈ Q, (∫ x, ((1 + f x * s i) + ((1 + f x * s i) * (2 * a i ^ 2) + |a i| * |f x|)) ∂ν) - 1 := by
        rw [integral_sub hR.1 hP.1, hR.2, hP.2]
        simp only [(hone _).2, Finset.prod_const_one]
    _ ≤ _ := by
        refine sub_le_sub_right ?_ 1
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun x => ?_) fun i _ => (htwo i).2.trans ?_
        · have h1 := hpos i x
          positivity
        · have := Real.add_one_le_exp (2 * a i ^ 2 + |a i| * m)
          linarith

end RandomFieldIsing
