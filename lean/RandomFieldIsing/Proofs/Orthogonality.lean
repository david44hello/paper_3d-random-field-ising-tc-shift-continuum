-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Proofs.FieldLaw
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality of the multilinear expansion

In the product of two monomials, every coordinate in exactly one of the
two indexing sets contributes a centered factor. No fourth moment of
the original field is required.
-/

public section

namespace RandomFieldIsing
open MeasureTheory Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem field_tanh_centered (ν : Measure ℝ)
    (hsymm : ν.map (fun x => -x) = ν) (ε : ℝ) :
    (∫ x, Real.tanh (ε * x) ∂ν) = 0 := by
  have hcont : Continuous (fun x : ℝ => Real.tanh (ε * x)) :=
    field_tanh_continuous.comp (continuous_const.mul continuous_id')
  have h := integral_map (μ := ν) (φ := fun x : ℝ => -x)
    measurable_neg.aemeasurable hcont.aestronglyMeasurable
  simp only [hsymm, mul_neg, Real.tanh_neg, integral_neg] at h
  linarith

private noncomputable def siteFactor (ε : ℝ) (S : Finset V) (i : V) (x : ℝ) :=
  if i ∈ S then Real.tanh (ε * x) else 1

private theorem siteFactor_prod (ε : ℝ) (S : Finset V) (g : V → ℝ) :
    (∏ i, siteFactor ε S i (g i)) = ∏ i ∈ S, Real.tanh (ε * g i) := by
  unfold siteFactor
  rw [← prod_filter]
  simp

omit [Fintype V] in
private theorem siteFactor_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ε : ℝ) (S T : Finset V) (i : V) :
    Integrable (fun x => siteFactor ε S i x * siteFactor ε T i x) ν := by
  have hc (U : Finset V) : Continuous (siteFactor ε U i) := by
    unfold siteFactor
    by_cases hi : i ∈ U
    · simp only [hi, ite_true]
      exact field_tanh_continuous.comp (continuous_const.mul continuous_id')
    · simp [hi, continuous_const]
  have hb (U : Finset V) (x : ℝ) : ‖siteFactor ε U i x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    unfold siteFactor
    split
    · exact (Real.abs_tanh_lt_one _).le
    · simp
  refine (integrable_const (1 : ℝ)).mono' ((hc S).mul (hc T)).aestronglyMeasurable ?_
  refine .of_forall fun x => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb T x)).trans (hb S x)

private theorem field_pair (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (ε : ℝ) (S T : Finset V) :
    (∏ i, ∫ x, siteFactor ε S i x * siteFactor ε T i x ∂ν) =
      if S = T then (∫ x, Real.tanh (ε * x) ^ 2 ∂ν) ^ S.card else 0 := by
  split
  next h =>
    subst T
    calc
      _ = ∏ i : V, if i ∈ S then (∫ x, Real.tanh (ε * x) ^ 2 ∂ν) else 1 := by
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S <;> simp [siteFactor, hi, sq]
      _ = _ := by rw [← prod_filter]; simp
  next h =>
    obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.ext h)
    apply prod_eq_zero (mem_univ i)
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
      simp [siteFactor, hiS, hiT, field_tanh_centered ν hsymm] at hi ⊢

theorem eq_39_orthogonality_proof (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (ε : ℝ) (𝒮 : Finset (Finset V)) (c : Finset V → ℝ) :
    ∫ g, (∑ S ∈ 𝒮, c S * ∏ i ∈ S, Real.tanh (ε * g i)) ^ 2 ∂(Measure.pi fun _ : V => ν) =
      ∑ S ∈ 𝒮, c S ^ 2 * (∫ x, Real.tanh (ε * x) ^ 2 ∂ν) ^ S.card := by
  let P := Measure.pi fun _ : V => ν
  let F := fun (S : Finset V) (g : V → ℝ) => c S * ∏ i ∈ S, Real.tanh (ε * g i)
  have hprod (S T : Finset V) (g : V → ℝ) : F S g * F T g =
      c S * c T * ∏ i, (siteFactor ε S i (g i) * siteFactor ε T i (g i)) := by
    rw [prod_mul_distrib, siteFactor_prod, siteFactor_prod]
    unfold F
    ring
  have hint (S T : Finset V) : Integrable (fun g => F S g * F T g) P := by
    simp_rw [hprod]
    exact (Integrable.fintype_prod (μ := fun _ : V => ν)
      (f := fun i x => siteFactor ε S i x * siteFactor ε T i x)
      (siteFactor_integrable ν ε S T)).const_mul _
  have hpair (S T : Finset V) :
      (∫ g, F S g * F T g ∂P) =
        if S = T then c S ^ 2 * (∫ x, Real.tanh (ε * x) ^ 2 ∂ν) ^ S.card else 0 := by
    simp_rw [hprod]
    unfold P
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (fun i x => siteFactor ε S i x * siteFactor ε T i x), field_pair ν hsymm]
    by_cases h : S = T <;> simp [h, sq]
  change (∫ g, (∑ S ∈ 𝒮, F S g) ^ 2 ∂P) = _
  simp_rw [sq (∑ _ ∈ 𝒮, _), sum_mul, mul_sum]
  rw [integral_finsetSum _ (fun S _ => integrable_finsetSum _ (fun T _ => hint S T))]
  refine sum_congr rfl fun S hS => ?_
  rw [integral_finsetSum _ (fun T _ => hint S T)]
  simp [hpair, hS]

end RandomFieldIsing
