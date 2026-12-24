-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Kernel.Moment
public import RandomFieldIsing.Kernel.ExpMoment
public import RandomFieldIsing.Multilinear.Products

/-!
# Means in a field on a finite set as quotients of multilinear polynomials

Let the field be `f i` for `i` in the finite set `Q` and zero outside.  The factors `cosh (f i)` cancel, and the mean of a
product of marked spins is the quotient of two multilinear polynomials of the variables `tanh (f i)` with the zero-field
kernels as coefficients (`markMean_mul_multilinear`).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace RandomFieldIsing

/-- The field `f` on `Q`, and zero outside. -/
noncomputable def cutField (Q : Finset Site) (f : Site → ℝ) (x : Site) : ℝ := if x ∈ Q then f x else 0

/-- In a box that contains `Q` the field on `Q` is a tilt of the state without field. -/
theorem boxExpect_cutField (β : ℝ) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (f : Site → ℝ) (F : (Site → Bool) → ℝ) :
    boxExpect β Λ (cutField Q f) F * boxExpect β Λ (fun _ => 0) (fun σ => Real.exp (∑ i ∈ Q, f i * spin (σ i)))
      = boxExpect β Λ (fun _ => 0) fun σ => F σ * Real.exp (∑ i ∈ Q, f i * spin (σ i)) := by
  classical
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJ
  set X : (Λ → Bool) → ℝ := fun σ => ∑ i ∈ Q, f i * spin (extend Λ σ i) with hX
  have hw : ∀ σ : Λ → Bool, weight J (fun v : Λ => cutField Q f v) σ = weight J (fun _ => 0) σ * Real.exp (X σ) := by
    intro σ
    have h1 := weight_add_smul J (fun _ => 0) (fun v : Λ => cutField Q f v) 1 σ
    have h2 : (fun v : Λ => (0 : ℝ) + 1 * cutField Q f v) = fun v : Λ => cutField Q f v := by
      funext v
      ring
    have h3 : linearSpin (fun v : Λ => cutField Q f v) σ = X σ := by
      rw [linearSpin_eq_sum Λ Q hQ (cutField Q f) fun z hz => by rw [cutField, if_neg hz]]
      exact Finset.sum_congr rfl fun x hx => by rw [cutField, if_pos hx]
    rw [h2, one_mul, h3] at h1
    exact h1
  have hZ₀ := partitionFn_pos J (fun _ => (0 : ℝ))
  have hZ₁ := partitionFn_pos J (fun v : Λ => cutField Q f v)
  have hsum : ∑ σ : Λ → Bool, weight J (fun _ => 0) σ * Real.exp (X σ) = partitionFn J (fun v : Λ => cutField Q f v) :=
    Finset.sum_congr rfl fun σ _ => (hw σ).symm
  change gibbsMean J (fun v : Λ => cutField Q f v) (fun σ => F (extend Λ σ))
      * gibbsMean J (fun _ => 0) (fun σ => Real.exp (X σ))
    = gibbsMean J (fun _ => 0) fun σ => F (extend Λ σ) * Real.exp (X σ)
  rw [gibbsMean, gibbsMean, gibbsMean, hsum, div_mul_div_comm, mul_comm (partitionFn J fun v : Λ => cutField Q f v),
    mul_div_mul_right _ _ hZ₁.ne']
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by rw [hw]; ring

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The same in infinite volume. -/
theorem integral_cutField (Q : Finset Site) (f : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(fieldState β (cutField Q f) : Measure (Site → Bool)))
        * ∫ σ, Real.exp (∑ i ∈ Q, f i * spin (σ i)) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool))
      = ∫ σ, F σ * Real.exp (∑ i ∈ Q, f i * spin (σ i)) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
  have hc : Continuous fun σ : Site → Bool => Real.exp (∑ i ∈ Q, f i * spin (σ i)) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_spin_apply i))
  have h1 := (tendsto_boxExpect_cube hβ hplus (cutField Q f) hF).mul (tendsto_boxExpect_cube hβ hplus (fun _ => 0) hc)
  have h2 := tendsto_boxExpect_cube hβ hplus (fun _ => 0) (hF.mul hc)
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  refine tendsto_nhds_unique h1 (h2.congr' ((eventually_ge_atTop N).mono fun n hn => ?_))
  exact (boxExpect_cutField β (hN n hn) f F).symm

omit hβ hplus in
/-- The exponential of the field is a product of factors `cosh (f i) (1 + tanh (f i) σ_i)`. -/
theorem exp_sum_eq_prod (Q : Finset Site) (f : Site → ℝ) (σ : Site → Bool) :
    Real.exp (∑ i ∈ Q, f i * spin (σ i))
      = (∏ i ∈ Q, Real.cosh (f i)) * ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i)) := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hc := (Real.cosh_pos (f i)).ne'
  rw [mul_add, mul_one, ← mul_assoc, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ hc]
  cases σ i
  · simp only [spin, Bool.false_eq_true, if_false]
    rw [mul_neg_one, ← Real.cosh_sub_sinh]
    ring
  · simp only [spin, if_true]
    rw [mul_one, ← Real.cosh_add_sinh]
    ring

/-- The multilinear polynomial with the zero-field kernels. -/
theorem multilinear_markKernel_eq {b : ℝ} (hb : b ≠ 0) (u : Fin 2 → Site) (A : Finset (Fin 2)) (Q : Finset Site) (Y : Site → ℝ) :
    multilinear Q.powerset (markKernel β b u A) (fun i => Y i / b)
      = b ^ A.card * ∫ σ, (∏ e ∈ A, spin (σ (u e))) * ∏ i ∈ Q, (1 + Y i * spin (σ i))
          ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
  have hint : ∀ F : (Site → Bool) → ℝ, Continuous F → Integrable F (fieldState β (fun _ => 0) : Measure (Site → Bool)) :=
    fun F hF => integrable_of_continuous hF _
  have hcA : Continuous fun σ : Site → Bool => ∏ e ∈ A, spin (σ (u e)) :=
    continuous_finset_prod _ fun e _ => continuous_spin_apply (u e)
  have hcS : ∀ S : Finset Site, Continuous fun σ : Site → Bool => ∏ i ∈ S, Y i * spin (σ i) := fun S =>
    continuous_finset_prod _ fun i _ => continuous_const.mul (continuous_spin_apply i)
  have hexpand : ∀ σ : Site → Bool, (∏ e ∈ A, spin (σ (u e))) * ∏ i ∈ Q, (1 + Y i * spin (σ i))
      = ∑ S ∈ Q.powerset, (∏ e ∈ A, spin (σ (u e))) * ∏ i ∈ S, Y i * spin (σ i) := fun σ => by
    rw [Finset.prod_one_add, Finset.mul_sum]
  simp_rw [hexpand]
  have hsum := integral_finsetSum (μ := (fieldState β (fun _ => 0) : Measure (Site → Bool))) Q.powerset
    (f := fun S σ => (∏ e ∈ A, spin (σ (u e))) * ∏ i ∈ S, Y i * spin (σ i)) fun S _ => hint _ (hcA.mul (hcS S))
  rw [hsum, multilinear, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [markKernel_eq, Finset.prod_div_distrib, Finset.prod_const, pow_add]
  have h1 : ∀ σ : Site → Bool, (∏ e ∈ A, spin (σ (u e))) * ∏ i ∈ S, Y i * spin (σ i)
      = (∏ i ∈ S, Y i) * ((∏ e ∈ A, spin (σ (u e))) * ∏ i ∈ S, spin (σ i)) := fun σ => by
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [h1]
  rw [integral_const_mul]
  field_simp

/-- **The mean of the marked spins is a quotient of two polynomials.** -/
theorem markMean_mul_multilinear {b : ℝ} (hb : b ≠ 0) (u : Fin 2 → Site) (A : Finset (Fin 2)) (Q : Finset Site) (f : Site → ℝ) :
    0 < multilinear Q.powerset (markKernel β b u ∅) (fun i => Real.tanh (f i) / b) ∧
      b ^ A.card * (∫ σ, ∏ e ∈ A, spin (σ (u e)) ∂(fieldState β (cutField Q f) : Measure (Site → Bool)))
          * multilinear Q.powerset (markKernel β b u ∅) (fun i => Real.tanh (f i) / b)
        = multilinear Q.powerset (markKernel β b u A) fun i => Real.tanh (f i) / b := by
  rw [multilinear_markKernel_eq hβ hplus hb u ∅ Q fun i => Real.tanh (f i), multilinear_markKernel_eq hβ hplus hb u A Q
    fun i => Real.tanh (f i)]
  simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul]
  set μ : Measure (Site → Bool) := (fieldState β (fun _ => 0) : Measure (Site → Bool)) with hμ
  set c : ℝ := ∏ i ∈ Q, Real.cosh (f i) with hc
  have hc0 : 0 < c := Finset.prod_pos fun i _ => Real.cosh_pos _
  have hcA : Continuous fun σ : Site → Bool => ∏ e ∈ A, spin (σ (u e)) :=
    continuous_finset_prod _ fun e _ => continuous_spin_apply (u e)
  have hcQ : Continuous fun σ : Site → Bool => ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i)) :=
    continuous_finset_prod _ fun i _ => continuous_const.add (continuous_const.mul (continuous_spin_apply i))
  have h := integral_cutField hβ hplus Q f hcA
  simp_rw [exp_sum_eq_prod] at h
  rw [integral_const_mul] at h
  have h2 : ∫ σ, (∏ e ∈ A, spin (σ (u e))) * (c * ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i))) ∂μ
      = c * ∫ σ, (∏ e ∈ A, spin (σ (u e))) * ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i)) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun σ => by simp only; ring)
  rw [h2] at h
  constructor
  · -- positive, with an explicit lower bound
    have hlow : ∀ σ : Site → Bool, ∏ i ∈ Q, (1 - |Real.tanh (f i)|) ≤ ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i)) := fun σ => by
      refine Finset.prod_le_prod₀ (fun i _ => by linarith [Real.abs_tanh_lt_one (f i)]) fun i _ => ?_
      have h3 : |Real.tanh (f i) * spin (σ i)| = |Real.tanh (f i)| := by rw [abs_mul, abs_spin, mul_one]
      linarith [neg_abs_le (Real.tanh (f i) * spin (σ i))]
    have hpos : 0 < ∏ i ∈ Q, (1 - |Real.tanh (f i)|) :=
      Finset.prod_pos fun i _ => by linarith [Real.abs_tanh_lt_one (f i)]
    have h4 := integral_mono (integrable_const (μ := μ) (∏ i ∈ Q, (1 - |Real.tanh (f i)|)))
      (integrable_of_continuous hcQ μ) hlow
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at h4
    exact hpos.trans_le h4
  · have h5 : (∫ σ, ∏ e ∈ A, spin (σ (u e)) ∂(fieldState β (cutField Q f) : Measure (Site → Bool)))
        * ∫ σ, ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i)) ∂μ
        = ∫ σ, (∏ e ∈ A, spin (σ (u e))) * ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i)) ∂μ := by
      refine mul_left_cancel₀ hc0.ne' ?_
      rw [← h]
      ring
    rw [mul_assoc, h5]

end State

end RandomFieldIsing
