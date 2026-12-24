-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Multilinear.Steps

/-!
# Multilinear polynomials at shifted complex variables

Let `V(z) = ∑_S κ(S) ∏_{i ∈ S} z i`.  At independent centred real variables `y i` with second moment `v`, shifted by imaginary
numbers `α i`, the second moment of `V(y + i α)` is at most `exp (∑ α_i² / w) ∑_S (v + w)^|S| κ(S)²` for every `w > 0`.  This is
the lattice form of a translation of white noise.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-- The multilinear polynomial with real coefficients at complex variables. -/
noncomputable def cmultilinear (𝒮 : Finset (Finset Site)) (c : Finset Site → ℝ) (z : Site → ℂ) : ℂ :=
  ∑ S ∈ 𝒮, (c S : ℂ) * ∏ i ∈ S, z i

theorem cmultilinear_ofReal (𝒮 : Finset (Finset Site)) (c : Finset Site → ℝ) (y : Site → ℝ) :
    cmultilinear 𝒮 c (fun i => (y i : ℂ)) = (multilinear 𝒮 c y : ℝ) := by
  rw [cmultilinear, multilinear]
  push_cast
  rfl

theorem cmultilinear_sub (𝒮 : Finset (Finset Site)) (c d : Finset Site → ℝ) (z : Site → ℂ) :
    cmultilinear 𝒮 c z - cmultilinear 𝒮 d z = cmultilinear 𝒮 (fun S => c S - d S) z := by
  rw [cmultilinear, cmultilinear, cmultilinear, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by push_cast; ring

/-- The complex polynomial of a step kernel is a polynomial of the box sums. -/
theorem cmultilinear_stepKernel {L m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (c : Finset Site → ℝ) (z : Site → ℂ) :
    cmultilinear (window L R).powerset (stepKernel L m c R) z
      = ∑ T ∈ (boxes L m).powerset, (c T : ℂ) * ∏ a ∈ T, ∑ i ∈ boxSites m R a, z i := by
  classical
  have hterm : ∀ T ∈ (boxes L m).powerset, (c T : ℂ) * ∏ a ∈ T, ∑ i ∈ boxSites m R a, z i
      = ∑ S ∈ (window L R).powerset, if Set.InjOn (boxOf m R) S ∧ S.image (boxOf m R) = T
          then (c T : ℂ) * ∏ i ∈ S, z i else 0 := fun T hT => by
    rw [prod_sum_boxes hm hR (fun a ha => boxSites_subset_window hm hR (Finset.mem_powerset.mp hT ha)) z,
      Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, cmultilinear]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [stepKernel]
  by_cases h : Set.InjOn (boxOf m R) S ∧ S.image (boxOf m R) ⊆ boxes L m
  · rw [if_pos h, Finset.sum_eq_single_of_mem (S.image (boxOf m R)) (Finset.mem_powerset.mpr h.2), if_pos ⟨h.1, rfl⟩]
    intro T _ hT
    exact if_neg fun h' => hT h'.2.symm
  · rw [if_neg h, Complex.ofReal_zero, zero_mul]
    refine (Finset.sum_eq_zero fun T hT => if_neg fun h' => h ⟨h'.1, ?_⟩).symm
    rw [h'.2]
    exact Finset.mem_powerset.mp hT

/-- A sum over the sets and their subsets is a sum over pairs of disjoint sets. -/
theorem sum_powerset_sdiff {M : Type*} [AddCommMonoid M] (Q : Finset Site) (F : Finset Site → Finset Site → M) :
    ∑ U ∈ Q.powerset, ∑ S ∈ U.powerset, F S (U \ S) = ∑ S ∈ Q.powerset, ∑ T ∈ (Q \ S).powerset, F S T := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U, S⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 subset_rfl⟩
  · rintro ⟨S, T⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨U, S⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    simp only [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨S, T⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    have hd : Disjoint T S := Finset.disjoint_of_subset_left h.2 Finset.sdiff_disjoint
    simp only [Finset.union_sdiff_cancel_left hd.symm]
  · rintro ⟨U, S⟩ _
    rfl

/-- The coefficient of `∏_{i ∈ S} y i` in the shifted polynomial. -/
noncomputable def shiftCoeff (Q : Finset Site) (κ : Finset Site → ℝ) (α : Site → ℝ) (S : Finset Site) : ℂ :=
  ∑ T ∈ (Q \ S).powerset, (κ (S ∪ T) : ℂ) * ∏ i ∈ T, ((α i : ℂ) * Complex.I)

theorem cmultilinear_shift (Q : Finset Site) (κ : Finset Site → ℝ) (y α : Site → ℝ) :
    cmultilinear Q.powerset κ (fun i => (y i : ℂ) + (α i : ℂ) * Complex.I)
      = ∑ S ∈ Q.powerset, shiftCoeff Q κ α S * ∏ i ∈ S, (y i : ℂ) := by
  classical
  have h1 : ∀ U : Finset Site, (κ U : ℂ) * ∏ i ∈ U, ((y i : ℂ) + (α i : ℂ) * Complex.I)
      = ∑ S ∈ U.powerset, (κ (S ∪ U \ S) : ℂ) * ((∏ i ∈ S, (y i : ℂ)) * ∏ i ∈ U \ S, ((α i : ℂ) * Complex.I)) := fun U => by
    rw [Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)]
  rw [cmultilinear, Finset.sum_congr rfl fun U _ => h1 U,
    sum_powerset_sdiff Q fun S T => (κ (S ∪ T) : ℂ) * ((∏ i ∈ S, (y i : ℂ)) * ∏ i ∈ T, ((α i : ℂ) * Complex.I))]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [shiftCoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun T _ => by ring

/-- Cauchy's inequality for one coefficient. -/
theorem norm_shiftCoeff_sq_le (Q : Finset Site) (κ : Finset Site → ℝ) (α : Site → ℝ) {w : ℝ} (hw : 0 < w)
    (S : Finset Site) :
    ‖shiftCoeff Q κ α S‖ ^ 2
      ≤ Real.exp (∑ i ∈ Q, α i ^ 2 / w) * ∑ T ∈ (Q \ S).powerset, w ^ T.card * κ (S ∪ T) ^ 2 := by
  classical
  have hsw : 0 < √w := Real.sqrt_pos.mpr hw
  have h1 : ‖shiftCoeff Q κ α S‖
      ≤ ∑ T ∈ (Q \ S).powerset, (∏ i ∈ T, |α i| / √w) * (√w ^ T.card * |κ (S ∪ T)|) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun T _ => ?_))
    rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs, Finset.prod_div_distrib, Finset.prod_const]
    have h2 : ∀ i, ‖(α i : ℂ) * Complex.I‖ = |α i| := fun i => by simp
    simp only [h2]
    field_simp
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Q \ S).powerset (fun T => ∏ i ∈ T, |α i| / √w)
    fun T => √w ^ T.card * |κ (S ∪ T)|
  have h4 : ∑ T ∈ (Q \ S).powerset, (∏ i ∈ T, |α i| / √w) ^ 2 ≤ Real.exp (∑ i ∈ Q, α i ^ 2 / w) := by
    have h5 : ∑ T ∈ (Q \ S).powerset, (∏ i ∈ T, |α i| / √w) ^ 2 = ∏ i ∈ Q \ S, (1 + α i ^ 2 / w) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [div_pow, sq_abs, Real.sq_sqrt hw.le]
    rw [h5, Real.exp_sum]
    calc ∏ i ∈ Q \ S, (1 + α i ^ 2 / w) ≤ ∏ i ∈ Q \ S, Real.exp (α i ^ 2 / w) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by
            have := Real.add_one_le_exp (α i ^ 2 / w)
            linarith
      _ ≤ ∏ i ∈ Q, Real.exp (α i ^ 2 / w) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset (fun i _ => (Real.exp_pos _).le)
            fun i _ _ => Real.one_le_exp (by positivity)
  have h6 : ∑ T ∈ (Q \ S).powerset, (√w ^ T.card * |κ (S ∪ T)|) ^ 2
      = ∑ T ∈ (Q \ S).powerset, w ^ T.card * κ (S ∪ T) ^ 2 :=
    Finset.sum_congr rfl fun T _ => by rw [mul_pow, sq_abs, ← pow_mul, mul_comm T.card 2, pow_mul, Real.sq_sqrt hw.le]
  rw [h6] at h3
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h3.trans ?_)
  exact mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg fun T _ => by positivity)

/-- The second moment of a polynomial with complex coefficients. -/
theorem integral_norm_sum_sq {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : IsCentred ν f)
    (𝒮 : Finset (Finset Site)) (c : Finset Site → ℂ) :
    Integrable (fun g : Site → ℝ => ‖∑ S ∈ 𝒮, c S * ∏ i ∈ S, (f (g i) : ℂ)‖ ^ 2) (fieldLaw ν) ∧
      ∫ g, ‖∑ S ∈ 𝒮, c S * ∏ i ∈ S, (f (g i) : ℂ)‖ ^ 2 ∂fieldLaw ν
        = ∑ S ∈ 𝒮, ‖c S‖ ^ 2 * (∫ x, f x ^ 2 ∂ν) ^ S.card := by
  have hprod : ∀ (S : Finset Site) (g : Site → ℝ), ∏ i ∈ S, (f (g i) : ℂ) = ((∏ i ∈ S, f (g i) : ℝ) : ℂ) := fun S g => by
    push_cast
    rfl
  have heq : ∀ g : Site → ℝ, ‖∑ S ∈ 𝒮, c S * ∏ i ∈ S, (f (g i) : ℂ)‖ ^ 2
      = multilinear 𝒮 (fun S => (c S).re) (fun i => f (g i)) ^ 2 + multilinear 𝒮 (fun S => (c S).im) (fun i => f (g i)) ^ 2 :=
    fun g => by
      rw [Complex.sq_norm, Complex.normSq_apply, multilinear, multilinear, Complex.re_sum, Complex.im_sum, ← sq, ← sq]
      congr 2 <;> refine Finset.sum_congr rfl fun S _ => ?_
      · rw [hprod, Complex.re_mul_ofReal]
      · rw [hprod, Complex.im_mul_ofReal]
  obtain ⟨h1, h2⟩ := integral_multilinear_sq hf 𝒮 fun S => (c S).re
  obtain ⟨h3, h4⟩ := integral_multilinear_sq hf 𝒮 fun S => (c S).im
  simp_rw [heq]
  refine ⟨h1.add h3, ?_⟩
  rw [integral_add h1 h3, h2, h4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **The second moment of a multilinear polynomial at shifted variables.** -/
theorem integral_norm_shift_sq_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : IsCentred ν f)
    (Q : Finset Site) (κ : Finset Site → ℝ) (α : Site → ℝ) {w : ℝ} (hw : 0 < w) :
    Integrable (fun g : Site → ℝ => ‖cmultilinear Q.powerset κ fun i => (f (g i) : ℂ) + (α i : ℂ) * Complex.I‖ ^ 2) (fieldLaw ν) ∧
      ∫ g, ‖cmultilinear Q.powerset κ fun i => (f (g i) : ℂ) + (α i : ℂ) * Complex.I‖ ^ 2 ∂fieldLaw ν
        ≤ Real.exp (∑ i ∈ Q, α i ^ 2 / w) * ∑ S ∈ Q.powerset, κ S ^ 2 * ((∫ x, f x ^ 2 ∂ν) + w) ^ S.card := by
  classical
  obtain ⟨h1, h2⟩ := integral_norm_sum_sq hf Q.powerset (shiftCoeff Q κ α)
  have hv : 0 ≤ ∫ x, f x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  simp_rw [fun g : Site → ℝ => cmultilinear_shift Q κ (fun i => f (g i)) α]
  refine ⟨h1, h2.le.trans ?_⟩
  set v : ℝ := ∫ x, f x ^ 2 ∂ν with hvdef
  set E : ℝ := Real.exp (∑ i ∈ Q, α i ^ 2 / w) with hE
  calc ∑ S ∈ Q.powerset, ‖shiftCoeff Q κ α S‖ ^ 2 * v ^ S.card
      ≤ ∑ S ∈ Q.powerset, E * ∑ T ∈ (Q \ S).powerset, κ (S ∪ T) ^ 2 * (v ^ S.card * w ^ T.card) := by
        refine Finset.sum_le_sum fun S _ => ?_
        refine (mul_le_mul_of_nonneg_right (norm_shiftCoeff_sq_le Q κ α hw S) (pow_nonneg hv _)).trans (le_of_eq ?_)
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun T _ => by ring
    _ = E * ∑ U ∈ Q.powerset, ∑ S ∈ U.powerset, κ (S ∪ U \ S) ^ 2 * (v ^ S.card * w ^ (U \ S).card) := by
        rw [← Finset.mul_sum, sum_powerset_sdiff Q fun S T => κ (S ∪ T) ^ 2 * (v ^ S.card * w ^ T.card)]
    _ = E * ∑ U ∈ Q.powerset, κ U ^ 2 * (v + w) ^ U.card := by
        congr 1
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [← Finset.sum_pow_mul_eq_add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSU := Finset.mem_powerset.mp hS
        rw [Finset.union_sdiff_of_subset hSU, Finset.card_sdiff_of_subset hSU]

/-- The mean modulus is at most the root of the second moment. -/
theorem integral_norm_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℂ}
    (hF : AEStronglyMeasurable F μ) (h2 : Integrable (fun ω => ‖F ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖F ω‖) μ ∧ ∫ ω, ‖F ω‖ ∂μ ≤ √(∫ ω, ‖F ω‖ ^ 2 ∂μ) := by
  have hmem : MemLp (fun ω => ‖F ω‖) 2 μ := (memLp_two_iff_integrable_sq hF.norm).mpr h2
  refine ⟨hmem.integrable (by norm_num), Real.le_sqrt_of_sq_le ?_⟩
  have hvar := variance_nonneg (fun ω => ‖F ω‖) μ
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply] at hvar
  linarith

theorem measurable_cmultilinear {f : ℝ → ℝ} (hf : Measurable f) (𝒮 : Finset (Finset Site)) (c : Finset Site → ℝ)
    (α : Site → ℝ) : Measurable fun g : Site → ℝ => cmultilinear 𝒮 c fun i => (f (g i) : ℂ) + (α i : ℂ) * Complex.I := by
  unfold cmultilinear
  fun_prop

end RandomFieldIsing
