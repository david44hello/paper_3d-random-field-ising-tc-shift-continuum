-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.Product
public import RandomFieldIsing.Continuum.StateCut

/-!
# The numerator as a multilinear polynomial at complex variables

The zero-field mean of `exp (i ∑ b α_i σ_i) ∏ (1 + Y_i σ_i)` is close to the multilinear polynomial with the coefficients
`b^|S| ⟨σ_S⟩` at the variables `Y_i / b + i α_i`, in the mean over independent centred `Y_i = f (g i)`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-- The polynomial with the zero-field correlations as coefficients at complex variables. -/
theorem cmultilinear_markKernel_eq {β b : ℝ} (hb : b ≠ 0) (u : Fin 2 → Site) (Q : Finset Site) (z : Site → ℂ) :
    cmultilinear Q.powerset (markKernel β b u ∅) (fun i => z i / b)
      = ∫ σ, ∏ i ∈ Q, (1 + z i * (spin (σ i) : ℂ)) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
  have hexpand : ∀ σ : Site → Bool, ∏ i ∈ Q, (1 + z i * (spin (σ i) : ℂ))
      = ∑ S ∈ Q.powerset, (∏ i ∈ S, z i) * ((∏ i ∈ S, spin (σ i) : ℝ) : ℂ) := fun σ => by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
  have hc : ∀ S : Finset Site, Continuous fun σ : Site → Bool => ∏ i ∈ S, spin (σ i) := fun S =>
    continuous_finset_prod _ fun i _ => continuous_spin_apply i
  have hint : ∀ S : Finset Site, Integrable (fun σ : Site → Bool => (∏ i ∈ S, z i) * ((∏ i ∈ S, spin (σ i) : ℝ) : ℂ))
      (fieldState β (fun _ => 0) : Measure (Site → Bool)) := fun S =>
    ((integrable_of_continuous (hc S) _).ofReal).const_mul _
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun S _ => hint S, cmultilinear]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [integral_const_mul, integral_complex_ofReal, markKernel_eq, Finset.prod_div_distrib, Finset.prod_const]
  simp only [Finset.card_empty, zero_add, Finset.prod_empty, one_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp

/-- **The numerator is close to a polynomial.** -/
theorem integral_norm_numerator_sub_le {β b : ℝ} (hb : b ≠ 0) (u : Fin 2 → Site) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : IsCentred ν f) (hf1 : ∀ x, |f x| ≤ 1) {m : ℝ} (hm : ∫ x, |f x| ∂ν ≤ m) (Q : Finset Site) (α : Site → ℝ) :
    Integrable (fun g : Site → ℝ => ‖(∫ σ, Complex.exp ((∑ i ∈ Q, b * α i * spin (σ i) : ℝ) * Complex.I)
          * ((∏ i ∈ Q, (1 + f (g i) * spin (σ i)) : ℝ) : ℂ) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)))
        - cmultilinear Q.powerset (markKernel β b u ∅) fun i => ((f (g i) / b : ℝ) : ℂ) + (α i : ℂ) * Complex.I‖) (fieldLaw ν) ∧
      ∫ g : Site → ℝ, ‖(∫ σ, Complex.exp ((∑ i ∈ Q, b * α i * spin (σ i) : ℝ) * Complex.I)
          * ((∏ i ∈ Q, (1 + f (g i) * spin (σ i)) : ℝ) : ℂ) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)))
        - cmultilinear Q.powerset (markKernel β b u ∅) fun i => ((f (g i) / b : ℝ) : ℂ) + (α i : ℂ) * Complex.I‖ ∂fieldLaw ν
        ≤ Real.exp (∑ i ∈ Q, (2 * (b * α i) ^ 2 + |b * α i| * m)) - 1 := by
  set μ : Measure (Site → Bool) := (fieldState β (fun _ => 0) : Measure (Site → Bool)) with hμ
  have hs : Measurable spin := measurable_of_finite _
  have hfm := hf.measurable
  set A : (Site → ℝ) → (Site → Bool) → ℂ := fun g σ => Complex.exp ((∑ i ∈ Q, b * α i * spin (σ i) : ℝ) * Complex.I)
    * ((∏ i ∈ Q, (1 + f (g i) * spin (σ i)) : ℝ) : ℂ) with hA
  set B : (Site → ℝ) → (Site → Bool) → ℂ := fun g σ =>
    ∏ i ∈ Q, (1 + ((f (g i) : ℂ) + ((b * α i : ℝ) : ℂ) * Complex.I) * (spin (σ i) : ℂ)) with hB
  have hAm : Measurable (Function.uncurry A) := by
    simp only [hA, Function.uncurry_def]
    fun_prop
  have hBm : Measurable (Function.uncurry B) := by
    simp only [hB, Function.uncurry_def]
    fun_prop
  have hsp : ∀ (σ : Site → Bool) i, |spin (σ i)| = 1 := fun σ i => abs_spin _
  have hAb : ∀ g σ, ‖A g σ‖ ≤ 2 ^ Q.card := fun g σ => by
    simp only [hA]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, hsp, mul_one]
    linarith [hf1 (g i)]
  have hBb : ∀ g σ, ‖B g σ‖ ≤ ∏ i ∈ Q, (2 + |b * α i|) := fun g σ => by
    simp only [hB]
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsp, mul_one]
    have h1 : ‖(f (g i) : ℂ) + ((b * α i : ℝ) : ℂ) * Complex.I‖ ≤ |f (g i)| + |b * α i| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hf1 (g i)]
  have hAi : ∀ g, Integrable (A g) μ := fun g =>
    Integrable.of_bound (hAm.comp measurable_prodMk_left).aestronglyMeasurable _ (Eventually.of_forall (hAb g))
  have hBi : ∀ g, Integrable (B g) μ := fun g =>
    Integrable.of_bound (hBm.comp measurable_prodMk_left).aestronglyMeasurable _ (Eventually.of_forall (hBb g))
  have hpoly : ∀ g : Site → ℝ, (cmultilinear Q.powerset (markKernel β b u ∅) fun i => ((f (g i) / b : ℝ) : ℂ) + (α i : ℂ) * Complex.I)
      = ∫ σ, B g σ ∂μ := fun g => by
    rw [hB, ← cmultilinear_markKernel_eq hb u Q fun i => (f (g i) : ℂ) + ((b * α i : ℝ) : ℂ) * Complex.I]
    congr 1
    funext i
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
  have hdiff : ∀ g : Site → ℝ, (∫ σ, A g σ ∂μ)
      - (cmultilinear Q.powerset (markKernel β b u ∅) fun i => ((f (g i) / b : ℝ) : ℂ) + (α i : ℂ) * Complex.I)
      = ∫ σ, (A g σ - B g σ) ∂μ := fun g => by
    rw [hpoly, integral_sub (hAi g) (hBi g)]
  set H : (Site → ℝ) × (Site → Bool) → ℝ := fun p => ‖Function.uncurry A p - Function.uncurry B p‖ with hH
  have hHi : Integrable H ((fieldLaw ν).prod μ) :=
    Integrable.of_bound (hAm.sub hBm).norm.aestronglyMeasurable (2 ^ Q.card + ∏ i ∈ Q, (2 + |b * α i|))
      (Eventually.of_forall fun p => by
        rw [hH, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hAb p.1 p.2) (hBb p.1 p.2)))
  have hpt : ∀ g : Site → ℝ, ‖(∫ σ, A g σ ∂μ)
      - (cmultilinear Q.powerset (markKernel β b u ∅) fun i => ((f (g i) / b : ℝ) : ℂ) + (α i : ℂ) * Complex.I)‖
      ≤ ∫ σ, H (g, σ) ∂μ := fun g => by
    rw [hdiff]
    exact norm_integral_le_integral_norm _
  have hmeas : AEStronglyMeasurable (fun g : Site → ℝ => ‖(∫ σ, A g σ ∂μ)
      - (cmultilinear Q.powerset (markKernel β b u ∅) fun i => ((f (g i) / b : ℝ) : ℂ) + (α i : ℂ) * Complex.I)‖) (fieldLaw ν) := by
    simp only [hdiff]
    exact ((hAm.sub hBm).stronglyMeasurable.integral_prod_right (ν := μ)).norm.aestronglyMeasurable
  refine ⟨hHi.integral_prod_left.mono' hmeas (Eventually.of_forall fun g => ?_), ?_⟩
  · rw [norm_norm]
    exact hpt g
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun g => norm_nonneg _) hHi.integral_prod_left
      (Eventually.of_forall hpt)).trans ?_
    rw [integral_integral_swap hHi]
    have h1 : ∀ σ : Site → Bool, ∫ g, H (g, σ) ∂fieldLaw ν ≤ Real.exp (∑ i ∈ Q, (2 * (b * α i) ^ 2 + |b * α i| * m)) - 1 := fun σ =>
      integral_norm_products_le hf hf1 hm Q (fun i => b * α i) (fun i => spin (σ i)) fun i => by rw [← sq_abs, hsp, one_pow]
    refine (integral_mono hHi.integral_prod_right (integrable_const _) h1).trans (le_of_eq ?_)
    simp

/-- Two polynomials whose coefficients are close in the weighted square mean. -/
theorem integral_norm_cmultilinear_sub_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : IsCentred ν f) (Q : Finset Site)
    (κ d : Finset Site → ℝ) (α : Site → ℝ) {c r D δ : ℝ} (hc : 1 ≤ c) (hr : 0 < r) (hv : ∫ x, f x ^ 2 ∂ν ≤ (c ^ 2 - 1) * r)
    (hα : ∑ i ∈ Q, α i ^ 2 ≤ D * r) (h : ∑ S ∈ Q.powerset, (c ^ S.card * κ S - c ^ S.card * d S) ^ 2 * r ^ S.card ≤ δ) :
    Integrable (fun g : Site → ℝ => ‖(cmultilinear Q.powerset κ fun i => (f (g i) : ℂ) + (α i : ℂ) * Complex.I)
        - cmultilinear Q.powerset d fun i => (f (g i) : ℂ) + (α i : ℂ) * Complex.I‖) (fieldLaw ν) ∧
      ∫ g : Site → ℝ, ‖(cmultilinear Q.powerset κ fun i => (f (g i) : ℂ) + (α i : ℂ) * Complex.I)
        - cmultilinear Q.powerset d fun i => (f (g i) : ℂ) + (α i : ℂ) * Complex.I‖ ∂fieldLaw ν ≤ √(Real.exp D * δ) := by
  simp only [cmultilinear_sub]
  obtain ⟨h1, h2⟩ := integral_norm_shift_sq_le hf Q (fun S => κ S - d S) α hr
  obtain ⟨h3, h4⟩ := integral_norm_le_sqrt (measurable_cmultilinear hf.measurable Q.powerset (fun S => κ S - d S) α).aestronglyMeasurable h1
  refine ⟨h3, h4.trans (Real.sqrt_le_sqrt (h2.trans ?_))⟩
  have hv0 : 0 ≤ ∫ x, f x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have h5 : ∑ S ∈ Q.powerset, (κ S - d S) ^ 2 * ((∫ x, f x ^ 2 ∂ν) + r) ^ S.card ≤ δ := by
    refine (Finset.sum_le_sum fun S _ => ?_).trans h
    have h6 : (c ^ S.card * κ S - c ^ S.card * d S) ^ 2 * r ^ S.card = (κ S - d S) ^ 2 * (c ^ 2 * r) ^ S.card := by
      rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul]
      ring
    rw [h6]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (sq_nonneg _)
    linarith
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) h5 (Finset.sum_nonneg fun S _ => by positivity) (Real.exp_pos _).le
  rw [← Finset.sum_div, div_le_iff₀ hr]
  exact hα

end RandomFieldIsing
