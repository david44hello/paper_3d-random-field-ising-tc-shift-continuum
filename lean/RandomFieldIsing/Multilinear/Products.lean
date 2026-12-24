-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Definitions

/-!
# Multilinear polynomials of independent centred variables

For a finite family of sets of sites and coefficients `c S` let `multilinear 𝒮 c y = ∑_S c(S) ∏_{i ∈ S} y i`.  At independent
centred variables `y i = f (g i)` the monomials are orthogonal, so the second moment is `∑_S c(S)² v^|S|` with
`v = E f(g)²`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-- The multilinear polynomial `∑_{S ∈ 𝒮} c(S) ∏_{i ∈ S} y i`. -/
noncomputable def multilinear (𝒮 : Finset (Finset Site)) (c : Finset Site → ℝ) (y : Site → ℝ) : ℝ :=
  ∑ S ∈ 𝒮, c S * ∏ i ∈ S, y i

instance isProbabilityMeasure_fieldLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (fieldLaw ν) := by
  unfold fieldLaw
  infer_instance

/-- The mean of a product of functions of different fields is the product of the means. -/
theorem integral_prod_fields {𝕜 : Type*} [RCLike 𝕜] (ν : Measure ℝ) [IsProbabilityMeasure ν] (I : Finset Site)
    {h : Site → ℝ → 𝕜} (hm : ∀ i ∈ I, Integrable (h i) ν) :
    Integrable (fun g : Site → ℝ => ∏ i ∈ I, h i (g i)) (fieldLaw ν) ∧
      ∫ g, ∏ i ∈ I, h i (g i) ∂fieldLaw ν = ∏ i ∈ I, ∫ x, h i x ∂ν := by
  have hint : Integrable (fun y : I → ℝ => ∏ i : I, h i (y i)) (Measure.pi fun _ : I => ν) :=
    Integrable.fintype_prod_dep fun i => hm i i.2
  have hmap : (fieldLaw ν).map (Finset.restrict I) = Measure.pi fun _ : I => ν := by
    unfold fieldLaw
    exact Measure.infinitePi_map_restrict _
  have heq : (fun g : Site → ℝ => ∏ i ∈ I, h i (g i))
      = (fun y : I → ℝ => ∏ i : I, h i (y i)) ∘ Finset.restrict I := by
    funext g
    exact (Finset.prod_coe_sort I fun i => h i (g i)).symm
  have hmeas : Measurable (Finset.restrict I : (Site → ℝ) → (I → ℝ)) := Finset.measurable_restrict I
  constructor
  · rw [heq]
    rw [← hmap] at hint
    exact hint.comp_measurable hmeas
  · have h1 : ∫ g, ∏ i ∈ I, h i (g i) ∂fieldLaw ν
        = ∫ y, ∏ i : I, h i (y i) ∂((fieldLaw ν).map (Finset.restrict I)) := by
      rw [integral_map hmeas.aemeasurable (by rw [hmap]; exact hint.aestronglyMeasurable)]
      exact integral_congr_ae (Eventually.of_forall fun g => congrFun heq g)
    rw [h1, hmap, integral_fintype_prod_eq_prod fun (i : I) x => h i x]
    exact Finset.prod_coe_sort I fun i => ∫ x, h i x ∂ν

/-- A measurable function of the field with mean zero and a finite second moment. -/
structure IsCentred (ν : Measure ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  mean : ∫ x, f x ∂ν = 0
  square : Integrable (fun x => f x ^ 2) ν

theorem IsCentred.integrable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : IsCentred ν f) :
    Integrable f ν := by
  have h : MemLp f 2 ν := (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr hf.square
  exact h.integrable (by norm_num)

/-- Two monomials are orthogonal, or equal. -/
theorem integral_monomial_mul {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : IsCentred ν f)
    (S T : Finset Site) :
    Integrable (fun g : Site → ℝ => (∏ i ∈ S, f (g i)) * ∏ i ∈ T, f (g i)) (fieldLaw ν) ∧
      ∫ g, (∏ i ∈ S, f (g i)) * ∏ i ∈ T, f (g i) ∂fieldLaw ν
        = if S = T then (∫ x, f x ^ 2 ∂ν) ^ S.card else 0 := by
  classical
  set h : Site → ℝ → ℝ := fun i x => (if i ∈ S then f x else 1) * if i ∈ T then f x else 1 with hh
  have heq : ∀ g : Site → ℝ, (∏ i ∈ S, f (g i)) * ∏ i ∈ T, f (g i) = ∏ i ∈ S ∪ T, h i (g i) := fun g => by
    rw [hh]
    simp only [Finset.prod_mul_distrib]
    rw [Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  have hhi : ∀ i, Integrable (h i) ν := fun i => by
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T
    · simpa [hh, h1, h2, sq] using hf.square
    · simpa [hh, h1, h2] using hf.integrable
    · simpa [hh, h1, h2] using hf.integrable
    · simp [hh, h1, h2]
  have hmain := integral_prod_fields ν (S ∪ T) fun i _ => hhi i
  simp_rw [heq]
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  split_ifs with hST
  · subst hST
    rw [Finset.union_idempotent]
    refine Finset.prod_eq_pow_card fun i hi => ?_
    simp [hh, hi, sq]
  · obtain ⟨i, hi⟩ : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
      by_contra hcon
      push Not at hcon
      exact hST (Finset.ext fun i => ⟨fun h1 => (hcon i).1 h1, fun h1 => (hcon i).2 h1⟩)
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.prod_eq_zero (Finset.mem_union_left _ h1) (by simpa [hh, h1, h2] using hf.mean)
    · exact Finset.prod_eq_zero (Finset.mem_union_right _ h1) (by simpa [hh, h1, h2] using hf.mean)

/-- The second moment of a multilinear polynomial of independent centred variables. -/
theorem integral_multilinear_sq {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : IsCentred ν f)
    (𝒮 : Finset (Finset Site)) (c : Finset Site → ℝ) :
    Integrable (fun g : Site → ℝ => multilinear 𝒮 c (fun i => f (g i)) ^ 2) (fieldLaw ν) ∧
      ∫ g, multilinear 𝒮 c (fun i => f (g i)) ^ 2 ∂fieldLaw ν = ∑ S ∈ 𝒮, c S ^ 2 * (∫ x, f x ^ 2 ∂ν) ^ S.card := by
  classical
  have heq : ∀ g : Site → ℝ, multilinear 𝒮 c (fun i => f (g i)) ^ 2
      = ∑ S ∈ 𝒮, ∑ T ∈ 𝒮, c S * c T * ((∏ i ∈ S, f (g i)) * ∏ i ∈ T, f (g i)) := fun g => by
    rw [multilinear, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
  have hint : ∀ S T, Integrable (fun g : Site → ℝ => c S * c T * ((∏ i ∈ S, f (g i)) * ∏ i ∈ T, f (g i)))
      (fieldLaw ν) := fun S T => (integral_monomial_mul hf S T).1.const_mul _
  simp_rw [heq]
  refine ⟨integrable_finsetSum _ fun S _ => integrable_finsetSum _ fun T _ => hint S T, ?_⟩
  rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun T _ => hint S T]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [integral_finsetSum _ fun T _ => hint S T, Finset.sum_eq_single_of_mem S hS]
  · rw [integral_const_mul, (integral_monomial_mul hf S S).2, if_pos rfl]
    ring
  · intro T _ hTS
    rw [integral_const_mul, (integral_monomial_mul hf S T).2, if_neg fun h => hTS h.symm, mul_zero]

theorem measurable_multilinear {f : ℝ → ℝ} (hf : Measurable f) (𝒮 : Finset (Finset Site)) (c : Finset Site → ℝ) :
    Measurable fun g : Site → ℝ => multilinear 𝒮 c (fun i => f (g i)) := by
  unfold multilinear
  fun_prop

/-- The mean distance of two multilinear polynomials of the same variables. -/
theorem integral_abs_multilinear_sub_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : IsCentred ν f)
    (𝒮 : Finset (Finset Site)) (c d : Finset Site → ℝ) :
    Integrable (fun g : Site → ℝ => |multilinear 𝒮 c (fun i => f (g i)) - multilinear 𝒮 d (fun i => f (g i))|) (fieldLaw ν) ∧
      ∫ g, |multilinear 𝒮 c (fun i => f (g i)) - multilinear 𝒮 d (fun i => f (g i))| ∂fieldLaw ν
        ≤ √(∑ S ∈ 𝒮, (c S - d S) ^ 2 * (∫ x, f x ^ 2 ∂ν) ^ S.card) := by
  have heq : ∀ g : Site → ℝ, multilinear 𝒮 c (fun i => f (g i)) - multilinear 𝒮 d (fun i => f (g i))
      = multilinear 𝒮 (fun S => c S - d S) fun i => f (g i) := fun g => by
    simp only [multilinear, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  simp_rw [heq]
  obtain ⟨h1, h2⟩ := integral_multilinear_sq hf 𝒮 fun S => c S - d S
  have hmem : MemLp (fun g : Site → ℝ => multilinear 𝒮 (fun S => c S - d S) fun i => f (g i)) 2 (fieldLaw ν) :=
    (memLp_two_iff_integrable_sq (measurable_multilinear hf.measurable _ _).aestronglyMeasurable).mpr h1
  have hint := hmem.integrable (by norm_num)
  refine ⟨hint.abs, ?_⟩
  rw [← h2]
  refine Real.le_sqrt_of_sq_le ?_
  have hvar := variance_nonneg (fun g : Site → ℝ => |multilinear 𝒮 (fun S => c S - d S) fun i => f (g i)|) (fieldLaw ν)
  have habs : MemLp (fun g : Site → ℝ => |multilinear 𝒮 (fun S => c S - d S) fun i => f (g i)|) 2 (fieldLaw ν) := hmem.abs
  rw [variance_eq_sub habs] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  linarith

end RandomFieldIsing
