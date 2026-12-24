-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.Numerator
public import RandomFieldIsing.Amplitude.Clip
public import RandomFieldIsing.Amplitude.Truncate

/-!
# The quotient of two polynomials of the box sums

`stepFn` is the clipped quotient of the polynomial of a step kernel at the complex box sums `x_a + i y_a` and at the real box sums
`x_a`.  It is a bounded continuous function of the finitely many numbers `x_a`, `y_a`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- A function on the finite set `J`, continued by zero. -/
noncomputable def extendZero (J : Finset Site) (x : J → ℝ) (a : Site) : ℝ := if h : a ∈ J then x ⟨a, h⟩ else 0

theorem continuous_extendZero (J : Finset Site) (a : Site) : Continuous fun x : J → ℝ => extendZero J x a := by
  unfold extendZero
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem extendZero_restrict {J : Finset Site} (x : Site → ℝ) {a : Site} (ha : a ∈ J) :
    extendZero J (fun b => x b) a = x a := by rw [extendZero, dif_pos ha]

/-- The polynomial of the box sums at `x + i y`. -/
noncomputable def boxPoly (J : Finset Site) (c : Finset Site → ℝ) (x y : Site → ℝ) : ℂ :=
  ∑ T ∈ J.powerset, (c T : ℂ) * ∏ a ∈ T, ((x a : ℂ) + (y a : ℂ) * Complex.I)

theorem boxPoly_congr {J : Finset Site} {c : Finset Site → ℝ} {x y x' y' : Site → ℝ} (hx : ∀ a ∈ J, x a = x' a)
    (hy : ∀ a ∈ J, y a = y' a) : boxPoly J c x y = boxPoly J c x' y' := by
  refine Finset.sum_congr rfl fun T hT => ?_
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [hx a (Finset.mem_powerset.mp hT ha), hy a (Finset.mem_powerset.mp hT ha)]

/-- The clipped quotient of the polynomials at `x + i y` and at `x`. -/
noncomputable def stepQuot (J : Finset Site) (c : Finset Site → ℝ) (p : ℂ → ℝ) (δ : ℝ) (x y : Site → ℝ) : ℝ :=
  clipQuot 1 δ (p (boxPoly J c x y)) (boxPoly J c x fun _ => 0).re

/-- The same as a function of finitely many real numbers. -/
noncomputable def stepFn (J : Finset Site) (c : Finset Site → ℝ) (p : ℂ → ℝ) (δ : ℝ) (v : J ⊕ J → ℝ) : ℝ :=
  stepQuot J c p δ (extendZero J fun a => v (Sum.inl a)) (extendZero J fun a => v (Sum.inr a))

theorem stepFn_restrict (J : Finset Site) (c : Finset Site → ℝ) (p : ℂ → ℝ) (δ : ℝ) (x y : Site → ℝ) :
    stepFn J c p δ (Sum.elim (fun a : J => x a) fun a : J => y a) = stepQuot J c p δ x y := by
  rw [stepFn, stepQuot, stepQuot]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [boxPoly_congr (x' := x) (y' := y) (fun a ha => extendZero_restrict x ha) fun a ha => extendZero_restrict y ha,
    boxPoly_congr (x' := x) (y' := fun _ => 0) (fun a ha => extendZero_restrict x ha) fun a _ => rfl]

theorem abs_stepFn_le (J : Finset Site) (c : Finset Site → ℝ) (p : ℂ → ℝ) (δ : ℝ) (v : J ⊕ J → ℝ) : |stepFn J c p δ v| ≤ 1 :=
  abs_clipQuot_le zero_le_one _ _ _

theorem continuous_stepFn (J : Finset Site) (c : Finset Site → ℝ) {p : ℂ → ℝ} (hp : Continuous p) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (stepFn J c p δ) := by
  have hl : Continuous fun v : J ⊕ J → ℝ => fun b : J => v (Sum.inl b) := continuous_pi fun b => continuous_apply (Sum.inl b)
  have hr : Continuous fun v : J ⊕ J → ℝ => fun b : J => v (Sum.inr b) := continuous_pi fun b => continuous_apply (Sum.inr b)
  have h1 : ∀ a, Continuous fun v : J ⊕ J → ℝ => ((extendZero J (fun b => v (Sum.inl b)) a : ℝ) : ℂ) := fun a =>
    Complex.continuous_ofReal.comp ((continuous_extendZero J a).comp hl)
  have h2 : ∀ a, Continuous fun v : J ⊕ J → ℝ => ((extendZero J (fun b => v (Sum.inr b)) a : ℝ) : ℂ) := fun a =>
    Complex.continuous_ofReal.comp ((continuous_extendZero J a).comp hr)
  have h3 : Continuous fun v : J ⊕ J → ℝ => boxPoly J c (extendZero J fun a => v (Sum.inl a)) (extendZero J fun a => v (Sum.inr a)) :=
    continuous_finsetSum _ fun T _ => continuous_const.mul (continuous_finset_prod _ fun a _ => (h1 a).add ((h2 a).mul continuous_const))
  have h4 : Continuous fun v : J ⊕ J → ℝ => (boxPoly J c (extendZero J fun a => v (Sum.inl a)) fun _ => 0).re :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun T _ =>
      continuous_const.mul (continuous_finset_prod _ fun a _ => (h1 a).add continuous_const))
  unfold stepFn stepQuot clipQuot clip
  exact continuous_const.max (continuous_const.min ((hp.comp h3).div (h4.max continuous_const) fun v =>
    (lt_of_lt_of_le hδ (le_max_right _ _)).ne'))

/-- The polynomial of a step kernel at `y_i + i α_i` is the polynomial of the box sums. -/
theorem cmultilinear_eq_boxPoly {L m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (c : Finset Site → ℝ) (y α : Site → ℝ) :
    (cmultilinear (window L R).powerset (stepKernel L m c R) fun i => (y i : ℂ) + (α i : ℂ) * Complex.I)
      = boxPoly (boxes L m) c (fun a => ∑ i ∈ boxSites m R a, y i) fun a => ∑ i ∈ boxSites m R a, α i := by
  rw [cmultilinear_stepKernel hm hR, boxPoly]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  rfl

/-- **The error at one configuration of the fields.**  `N / D` is a mean of a function bounded by one, `P` is close to `N`, and `V`, `V₀`
are close to `P`, `D`. -/
theorem abs_sub_clipQuot_le {p : ℂ →L[ℝ] ℝ} (hp : ∀ z, |p z| ≤ ‖z‖) {M D δ : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hM : |M| ≤ 1)
    {N P V V₀ : ℂ} (hN : M * D = p N) :
    |M - clipQuot 1 δ (p V) V₀.re| ≤ (if D ≤ δ then 2 else 0) + 2 / δ * (‖N - P‖ + ‖P - V‖ + ‖(D : ℂ) - V₀‖) := by
  have h1 : |clipQuot 1 δ (p N) D - clipQuot 1 δ (p V) V₀.re| ≤ 2 / δ * (‖N - P‖ + ‖P - V‖ + ‖(D : ℂ) - V₀‖) := by
    refine (abs_clipQuot_sub_le zero_le_one hδ _ _ _ _).trans ?_
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · rw [← map_sub]
      refine (hp _).trans ?_
      rw [show N - V = (N - P) + (P - V) by ring]
      exact norm_add_le _ _
    · have h2 := Complex.abs_re_le_norm ((D : ℂ) - V₀)
      rwa [Complex.sub_re, Complex.ofReal_re] at h2
  have h3 : |M - clipQuot 1 δ (p N) D| ≤ if D ≤ δ then 2 else 0 := by
    split_ifs with h
    · have h4 := abs_sub M (clipQuot 1 δ (p N) D)
      linarith [abs_clipQuot_le zero_le_one δ (p N) D]
    · rw [clipQuot_eq_clip hD (not_le.mp h).le hN, clip_of_abs_le hM, sub_self, abs_zero]
  have h5 : M - clipQuot 1 δ (p V) V₀.re = (M - clipQuot 1 δ (p N) D) + (clipQuot 1 δ (p N) D - clipQuot 1 δ (p V) V₀.re) := by ring
  rw [h5]
  exact (abs_add_le _ _).trans (add_le_add h3 h1)

end RandomFieldIsing
