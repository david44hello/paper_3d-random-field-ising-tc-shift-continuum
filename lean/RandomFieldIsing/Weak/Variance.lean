-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Average

/-!
# The variance of a function of finitely many independent fields
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The variance of a Lipschitz function of one field of second moment one.  It is at most the mean square
distance to the value at zero. -/
theorem one_field_variance_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hM : ∀ t, |φ t| ≤ M) {c : ℝ} (hc : ∀ t, |φ t - φ 0| ≤ c * |t|) :
    ∫ t, φ t ^ 2 ∂ν ≤ (∫ t, φ t ∂ν) ^ 2 + c ^ 2 := by
  have hφi : Integrable φ ν :=
    Integrable.of_bound hφ.aestronglyMeasurable M (Eventually.of_forall hM)
  have hφ2 : Integrable (fun t => φ t ^ 2) ν :=
    Integrable.of_bound (hφ.pow_const 2).aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM t) 2)
  have hexp : ∀ t, (φ t - φ 0) ^ 2 = φ t ^ 2 - 2 * φ 0 * φ t + φ 0 ^ 2 := fun t => by ring
  have hi : Integrable (fun t => (φ t - φ 0) ^ 2) ν := by
    simp only [hexp]
    exact (hφ2.sub (hφi.const_mul _)).add (integrable_const _)
  have h1 : ∫ t, (φ t - φ 0) ^ 2 ∂ν ≤ c ^ 2 := by
    have hpt : ∀ t, (φ t - φ 0) ^ 2 ≤ c ^ 2 * t ^ 2 := fun t => by
      rw [← mul_pow, ← sq_abs (φ t - φ 0), ← sq_abs (c * t)]
      refine pow_le_pow_left₀ (abs_nonneg _) ((hc t).trans ?_) 2
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg t)
    calc ∫ t, (φ t - φ 0) ^ 2 ∂ν ≤ ∫ t, c ^ 2 * t ^ 2 ∂ν := integral_mono hi (hint.const_mul _) hpt
      _ = c ^ 2 := by rw [integral_const_mul, hvar, mul_one]
  have h2 : ∫ t, (φ t - φ 0) ^ 2 ∂ν
      = ∫ t, φ t ^ 2 ∂ν - 2 * φ 0 * ∫ t, φ t ∂ν + φ 0 ^ 2 := by
    have hl : Integrable (fun t => 2 * φ 0 * φ t) ν := hφi.const_mul _
    have hs : Integrable (fun t => φ t ^ 2 - 2 * φ 0 * φ t) ν := hφ2.sub hl
    simp only [hexp]
    rw [integral_add hs (integrable_const _), integral_sub hφ2 hl, integral_const_mul, integral_const,
      probReal_univ, one_smul]
  nlinarith [sq_nonneg ((∫ t, φ t ∂ν) - φ 0)]

/-- **The product variance inequality** (Efron and Stein) for a Lipschitz function of the fields on `P`: with a law
of second moment one the variance is at most the sum of the squares of the Lipschitz constants. -/
theorem variance_le_sum_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) (P : Finset Site)
    {f : (Site → ℝ) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ g, |f g| ≤ M)
    (hdep : DependsOn f (P : Set Site)) (c : Site → ℝ)
    (hc : ∀ i ∈ P, ∀ (g : Site → ℝ) (t : ℝ), |f (Function.update g i t) - f g| ≤ c i * |t - g i|) :
    ∫ g, f g ^ 2 ∂fieldLaw ν - (∫ g, f g ∂fieldLaw ν) ^ 2 ≤ ∑ i ∈ P, c i ^ 2 := by
  classical
  haveI : IsProbabilityMeasure (fieldLaw ν) := by unfold fieldLaw; infer_instance
  induction P using Finset.induction_on generalizing f with
  | empty =>
    have hconst : ∀ g, f g = f 0 := fun g => hdep (fun i hi => by simp at hi)
    simp [hconst]
  | insert i P hi ih =>
    have hslice : ∀ g : Site → ℝ, Measurable fun t => f (Function.update g i t) := fun g =>
      hf.comp (measurable_update g)
    have hsliceI : ∀ g : Site → ℝ, Integrable (fun t => f (Function.update g i t)) ν := fun g =>
      Integrable.of_bound (hslice g).aestronglyMeasurable M (Eventually.of_forall fun t => hM _)
    have hhm : Measurable fun g : Site → ℝ => ∫ t, f (Function.update g i t) ∂ν :=
      (StronglyMeasurable.integral_prod_right (ν := ν) (f := fun (g : Site → ℝ) t => f (Function.update g i t))
        (hf.comp (measurePreserving_update_field ν i).measurable).stronglyMeasurable).measurable
    have hhM : ∀ g : Site → ℝ, |∫ t, f (Function.update g i t) ∂ν| ≤ M := fun g => by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (μ := ν) (C := M)
        (Eventually.of_forall fun t => ?_)).trans_eq (by rw [probReal_univ, mul_one])
      rw [Real.norm_eq_abs]
      exact hM _
    have hhdep : DependsOn (fun g : Site → ℝ => ∫ t, f (Function.update g i t) ∂ν) (P : Set Site) := by
      intro g g' hgg
      refine integral_congr_ae (Eventually.of_forall fun t => hdep fun j hj => ?_)
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hj) with hji | hjP
      · rw [hji, Function.update_self, Function.update_self]
      · have hji : j ≠ i := fun h => hi (h ▸ hjP)
        rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hgg j hjP
    have hhc : ∀ j ∈ P, ∀ (g : Site → ℝ) (t : ℝ),
        |(∫ s, f (Function.update (Function.update g j t) i s) ∂ν) - ∫ s, f (Function.update g i s) ∂ν|
          ≤ c j * |t - g j| := by
      intro j hj g t
      have hji : j ≠ i := by rintro rfl; exact hi hj
      rw [← integral_sub (hsliceI _) (hsliceI _), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (μ := ν) (C := c j * |t - g j|)
        (Eventually.of_forall fun s => ?_)).trans_eq (by rw [probReal_univ, mul_one])
      rw [Function.update_comm hji, Real.norm_eq_abs]
      have h := hc j (Finset.mem_insert_of_mem hj) (Function.update g i s) t
      rwa [Function.update_of_ne hji] at h
    have h1 := ih hhm hhM hhdep hhc
    have h2 := (integral_update_field ν i hf hM).2
    have hsqM : ∀ {q : (Site → ℝ) → ℝ}, (∀ g, |q g| ≤ M) → ∀ g, |q g ^ 2| ≤ M ^ 2 := fun hq g => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hq g) 2
    have h3 : ∫ g, f g ^ 2 ∂fieldLaw ν
        ≤ ∫ g, (∫ t, f (Function.update g i t) ∂ν) ^ 2 ∂fieldLaw ν + c i ^ 2 := by
      have h4 := integral_update_field ν i (H := fun g => f g ^ 2) (hf.pow_const 2) (hsqM hM)
      have h5 : Integrable (fun g : Site → ℝ => (∫ t, f (Function.update g i t) ∂ν) ^ 2) (fieldLaw ν) :=
        Integrable.of_bound (hhm.pow_const 2).aestronglyMeasurable (M ^ 2)
          (Eventually.of_forall (hsqM hhM))
      have h6 : ∫ g, ((∫ t, f (Function.update g i t) ∂ν) ^ 2 + c i ^ 2) ∂fieldLaw ν
          = ∫ g, (∫ t, f (Function.update g i t) ∂ν) ^ 2 ∂fieldLaw ν + c i ^ 2 := by
        rw [integral_add h5 (integrable_const _)]
        simp
      rw [h4.2, ← h6]
      refine integral_mono h4.1 (h5.add (integrable_const _)) fun g => ?_
      refine one_field_variance_le ν hint hvar (hslice g) (fun t => hM _) fun t => ?_
      have h := hc i (Finset.mem_insert_self i P) (Function.update g i 0) t
      rwa [Function.update_idem, Function.update_self, sub_zero] at h
    rw [Finset.sum_insert hi, h2]
    linarith

end RandomFieldIsing
