-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A second-moment bound for functions of independent fields

Condition on one coordinate at a time. The remaining mean changes by at
most the same coordinate bound as the original variable. Comparing that
mean with its value at zero bounds its variance by the squared coordinate
constant. This gives constant one in the variance bound.
-/

public section

namespace RandomFieldIsing
open MeasureTheory

private theorem field_integrable_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (h2 : Integrable (fun x => f x ^ 2) P) : Integrable f P := by
  refine (h2.add (integrable_const 1)).mono' hf.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  change |f x| ≤ f x ^ 2 + 1
  nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x), abs_nonneg (f x)]

private theorem variance_step {Ω : Type*} [MeasurableSpace Ω] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (F : ℝ × Ω → ℝ) (hm : Measurable F) (a B : ℝ)
    (hlip : ∀ x y, |F (x, y) - F (0, y)| ≤ a * |x|)
    (hcond : ∀ x, Integrable (fun y => F (x, y) ^ 2) P ∧
      (∫ y, F (x, y) ^ 2 ∂P) ≤ B + (∫ y, F (x, y) ∂P) ^ 2) :
    Integrable (fun z => F z ^ 2) (ν.prod P) ∧
      (∫ z, F z ^ 2 ∂ν.prod P) ≤ (a ^ 2 + B) + (∫ z, F z ∂ν.prod P) ^ 2 := by
  have hi : Integrable (fun z => F z ^ 2) (ν.prod P) := by
    have hmajor := ((h2.comp_fst P).const_mul (2 * a ^ 2)).add
      (((hcond 0).1.comp_snd ν).const_mul 2)
    refine hmajor.mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases z with ⟨x, y⟩
    change F (x, y) ^ 2 ≤ 2 * a ^ 2 * x ^ 2 + 2 * F (0, y) ^ 2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hlip x y) 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    nlinarith [sq_nonneg (F (x, y) - 2 * F (0, y))]
  refine ⟨hi, ?_⟩
  let G := fun x => ∫ y, F (x, y) ∂P
  have hFi (x : ℝ) : Integrable (fun y => F (x, y)) P :=
    field_integrable_of_sq (hm.comp (measurable_const.prodMk measurable_id)) (hcond x).1
  have hG (x : ℝ) : |G x - G 0| ≤ a * |x| := by
    unfold G
    rw [← integral_sub (hFi x) (hFi 0), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h := integral_mono ((hFi x).sub (hFi 0)).norm (integrable_const (a * |x|))
      (fun y => by simpa [Real.norm_eq_abs] using hlip x y)
    simpa using h
  have hF := field_integrable_of_sq hm hi
  have hGi : Integrable G ν := hF.integral_prod_left
  rw [integral_prod _ hi, integral_prod _ hF]
  let K := B - G 0 ^ 2
  calc
    _ ≤ ∫ x, K + 2 * G 0 * G x + a ^ 2 * x ^ 2 ∂ν := by
      refine integral_mono hi.integral_prod_left
        (((integrable_const K).add (hGi.const_mul (2 * G 0))).add (h2.const_mul _)) ?_
      intro x
      have hs := pow_le_pow_left₀ (abs_nonneg _) (hG x) 2
      rw [sq_abs, mul_pow, sq_abs] at hs
      refine (hcond x).2.trans ?_
      change B + G x ^ 2 ≤ K + 2 * G 0 * G x + a ^ 2 * x ^ 2
      unfold K
      linarith
    _ ≤ _ := by
      have hlin : Integrable (fun x => K + 2 * G 0 * G x) ν :=
        (integrable_const K).add (hGi.const_mul _)
      rw [integral_add hlin (h2.const_mul _),
        integral_add (integrable_const K) (hGi.const_mul _), integral_const_mul,
        integral_const_mul, hvar, integral_const]
      simp only [probReal_univ, one_smul, mul_one]
      change K + 2 * G 0 * (∫ x, G x ∂ν) + a ^ 2 ≤ a ^ 2 + B + (∫ x, G x ∂ν) ^ 2
      unfold K
      linarith [sq_nonneg (G 0 - ∫ x, G x ∂ν)]

/-- Tensorization by splitting off the first coordinate. The right side is
the sum of the individual squared sensitivities plus the squared mean. -/
theorem field_second_moment {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (Y : (Fin m → ℝ) → ℝ) (hY : Measurable Y) (c : Fin m → ℝ)
    (hlip : ∀ (g : Fin m → ℝ) (i : Fin m) (x : ℝ),
      |Y (Function.update g i x) - Y g| ≤ c i * |x - g i|) :
    Integrable (fun g => Y g ^ 2) (Measure.pi fun _ : Fin m => ν) ∧
      (∫ g, Y g ^ 2 ∂(Measure.pi fun _ : Fin m => ν)) ≤
        (∑ i, c i ^ 2) + (∫ g, Y g ∂(Measure.pi fun _ : Fin m => ν)) ^ 2 := by
  induction m with
  | zero =>
    have he : Y = fun _ => Y 0 := funext fun g => congrArg Y (Subsingleton.elim g 0)
    rw [he]
    simp
  | succ n ih =>
    let P := Measure.pi fun _ : Fin n => ν
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hem : MeasurePreserving e (ν.prod P) (Measure.pi fun _ : Fin (n+1) => ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
    have he (x : ℝ) (y : Fin n → ℝ) : e (x, y) = Fin.cons x y := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero']
    rw [← hem.integrable_comp_emb e.measurableEmbedding, ← hem.integral_comp',
      ← hem.integral_comp', Fin.sum_univ_succ]
    refine variance_step ν P h2 hvar (Y ∘ e) (hY.comp e.measurable) (c 0)
      (∑ i : Fin n, c i.succ ^ 2) ?_ ?_
    · intro x y
      simpa only [Function.comp_apply, he, Fin.update_cons_zero, Fin.cons_zero, sub_zero] using
        hlip (Fin.cons (0 : ℝ) y) 0 x
    · intro x
      refine ih (fun y => Y (e (x, y)))
        (hY.comp (e.measurable.comp (measurable_const.prodMk measurable_id)))
        (fun i => c i.succ) ?_
      intro g i t
      simpa only [he, Fin.cons_update, Fin.cons_succ] using hlip (Fin.cons x g) i.succ t

theorem lemma_5_1_second_moment_proof {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (Y : (Fin m → ℝ) → ℝ) (hY : Measurable Y)
    (hmean : ∫ g, Y g ∂(Measure.pi fun _ : Fin m => ν) = 0) (c : Fin m → ℝ)
    (hlip : ∀ (g : Fin m → ℝ) (i : Fin m) (x : ℝ),
      |Y (Function.update g i x) - Y g| ≤ c i * |x - g i|) :
    Integrable (fun g => Y g ^ 2) (Measure.pi fun _ : Fin m => ν) ∧
      ∫ g, Y g ^ 2 ∂(Measure.pi fun _ : Fin m => ν) ≤ ∑ i, c i ^ 2 := by
  obtain ⟨hi, hb⟩ := field_second_moment ν h2 hvar Y hY c hlip
  refine ⟨hi, hb.trans ?_⟩
  rw [hmean, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]

end RandomFieldIsing
