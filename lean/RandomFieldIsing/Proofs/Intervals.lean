-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Proofs.FieldLaw
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A step test for arbitrary nonconstant disorder

Center the response at the cut point. The integrand is then nonnegative
on both sides, and on the lower interval the gain is proportional to the
mass of the upper tail. This avoids moment assumptions on the field.
-/

public section

namespace RandomFieldIsing
open MeasureTheory Set Real

theorem nonconstant_two_intervals_proof (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ c : ℝ, ν {c} < 1) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, b₁ < a₂ ∧ 0 < ν (Set.Icc a₁ b₁) ∧ 0 < ν (Set.Icc a₂ b₂) := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support (μ := ν) (by exact NeZero.ne _)
  have hpos : 0 < ν ({x}ᶜ) := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _)]
    exact tsub_pos_of_lt (hν x)
  obtain ⟨y, hyx, hy⟩ := Measure.nonempty_inter_support_of_pos hpos
  have sep (s t : ℝ) (hs : s ∈ ν.support) (ht : t ∈ ν.support) (hst : s < t) :
      ∃ a₁ b₁ a₂ b₂ : ℝ, b₁ < a₂ ∧ 0 < ν (Icc a₁ b₁) ∧ 0 < ν (Icc a₂ b₂) := by
    obtain ⟨b, hsb, hbt⟩ := exists_between hst
    obtain ⟨a, hba, hat⟩ := exists_between hbt
    exact ⟨s - 1, b, a, t + 1, hba,
      (Measure.mem_support_iff_forall s).mp hs _ (Icc_mem_nhds (by linarith) hsb),
      (Measure.mem_support_iff_forall t).mp ht _ (Icc_mem_nhds hat (by linarith))⟩
  rcases lt_or_gt_of_ne (show y ≠ x from hyx) with h | h
  · exact sep y x hy hx h
  · exact sep x y hx hy h

private theorem tanh_gain {b m U r : ℝ} (hbm : b < m) (hU : 0 ≤ U) (hr : 0 < r) :
    ∃ d > 0, ∀ ρ ∈ Ioc (0 : ℝ) r, ∀ u : ℝ, |u| ≤ U →
      d * ρ ≤ Real.tanh (u + ρ * m) - Real.tanh (u + ρ * b) := by
  let B := U + r * (|b| + |m|)
  have hB : 0 ≤ B := by unfold B; positivity
  have hc := Real.cosh_pos B
  refine ⟨(1 / Real.cosh B) ^ 2 * (m - b), mul_pos (by positivity) (sub_pos.mpr hbm), ?_⟩
  intro ρ hρ u hu
  have hρ0 := hρ.1
  have hlt : u + ρ * b < u + ρ * m := by gcongr
  obtain ⟨z, hz, hderiv⟩ := exists_hasDerivAt_eq_slope Real.tanh
    (fun t => (1 / Real.cosh t) ^ 2) hlt field_tanh_continuous.continuousOn
    (fun t _ => field_tanh_deriv t)
  have endpoint (x : ℝ) (hx : |x| ≤ |b| + |m|) : |u + ρ * x| ≤ B := by
    refine (abs_add_le _ _).trans (add_le_add hu ?_)
    rw [abs_mul, abs_of_pos hρ0]
    exact mul_le_mul hρ.2 hx (abs_nonneg _) hr.le
  have hzB : |z| ≤ B := abs_le.mpr
    ⟨(abs_le.mp (endpoint b (le_add_of_nonneg_right (abs_nonneg _)))).1.trans hz.1.le,
      hz.2.le.trans (abs_le.mp (endpoint m (le_add_of_nonneg_left (abs_nonneg _)))).2⟩
  have hcosh : Real.cosh z ≤ Real.cosh B :=
    Real.cosh_le_cosh.mpr (hzB.trans (le_abs_self _))
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / Real.cosh B)
    (one_div_le_one_div_of_le (Real.cosh_pos z) hcosh) 2
  rw [hderiv, le_div_iff₀ (sub_pos.mpr hlt)] at hs
  convert hs using 1
  ring

private theorem step_test_lower (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b m : ℝ}
    (hb : b < m) {f : ℝ → ℝ} (hfi : Integrable f ν) (hf : Monotone f) :
    ν.real (Icc a b) * (ν.real (Ici m) * (f m - f b)) ≤
      ∫ x, ((if m ≤ x then (1 : ℝ) else 0) - ν.real (Ici m)) * f x ∂ν := by
  let p := ν.real (Ici m)
  let ψ := fun x : ℝ => (if m ≤ x then (1 : ℝ) else 0) - p
  have hp : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hψ : ψ = fun x => (Ici m).indicator (fun _ => (1 : ℝ)) x - p := by
    ext x
    simp [ψ, Set.indicator]
  have hi : Integrable ψ ν := by
    rw [hψ]
    exact ((integrable_const _).indicator measurableSet_Ici).sub (integrable_const _)
  have hzero : ∫ x, ψ x ∂ν = 0 := by
    rw [hψ, integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _),
      integral_indicator_const _ measurableSet_Ici]
    simp [p]
  have hint : Integrable (fun x => ψ x * f x) ν := by
    refine hfi.bdd_mul (c := 1) hi.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    unfold ψ
    split <;> exact abs_le.mpr (by constructor <;> linarith)
  have hcenter : (∫ x, ψ x * f x ∂ν) = ∫ x, ψ x * f x - ψ x * f m ∂ν := by
    rw [integral_sub hint (hi.mul_const _), integral_mul_const, hzero, zero_mul, sub_zero]
  change _ ≤ ∫ x, ψ x * f x ∂ν
  rw [hcenter, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Icc]
  refine integral_mono ((integrable_const _).indicator measurableSet_Icc)
    (hint.sub (hi.mul_const _)) ?_
  intro x
  change (Icc a b).indicator (fun _ => p * (f m - f b)) x ≤ ψ x * f x - ψ x * f m
  rw [← mul_sub]
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx, show ψ x = -p by simp [ψ, not_le.mpr (hx.2.trans_lt hb)]]
    rw [neg_mul, ← mul_neg, neg_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hf hx.2) _) hp
  · rw [indicator_of_notMem hx]
    by_cases h : m ≤ x
    · simp only [ψ, ite_eq_left h]
      exact mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr (hf h))
    · simp only [ψ, ite_eq_right h, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp)
        (sub_nonpos.mpr (hf (le_of_not_ge h)))

theorem two_interval_lower_bound_proof (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a₁ b₁ a₂ b₂ m U ρmax : ℝ} (hb₁ : b₁ < m) (ha₂ : m ≤ a₂)
    (h₁ : 0 < ν (Set.Icc a₁ b₁)) (h₂ : 0 < ν (Set.Icc a₂ b₂)) (hU : 0 ≤ U) (hρ : 0 < ρmax) :
    ∃ c > 0, ∀ ρ ∈ Set.Ioc 0 ρmax, ∀ u : ℝ, |u| ≤ U → ∀ D : ℝ, 0 ≤ D → ∀ K : ℝ,
      c * ρ * D ≤ ∫ x, ((if m ≤ x then (1 : ℝ) else 0) - ν.real (Set.Ici m)) *
        (K + D / 2 * Real.tanh (u + ρ * x)) ∂ν := by
  obtain ⟨d, hd, hgain⟩ := tanh_gain hb₁ hU hρ
  have hA : 0 < ν.real (Icc a₁ b₁) :=
    ENNReal.toReal_pos h₁.ne' (measure_ne_top _ _)
  have hB : 0 < ν.real (Ici m) :=
    ENNReal.toReal_pos (lt_of_lt_of_le h₂ (measure_mono
      (show Icc a₂ b₂ ⊆ Ici m from fun x hx => ha₂.trans hx.1))).ne' (measure_ne_top _ _)
  refine ⟨ν.real (Icc a₁ b₁) * ν.real (Ici m) * d / 2, by positivity, ?_⟩
  intro ρ hρ' u hu D hD K
  let t := fun x : ℝ => Real.tanh (u + ρ * x)
  let f := fun x : ℝ => K + D / 2 * t x
  have ht : Continuous t :=
    field_tanh_continuous.comp (continuous_const.add (continuous_const.mul continuous_id'))
  have hi : Integrable f ν := by
    have hit : Integrable t ν :=
      (integrable_const (1 : ℝ)).mono' ht.aestronglyMeasurable
        (.of_forall fun x => by rw [Real.norm_eq_abs]; exact (abs_tanh_lt_one _).le)
    exact (integrable_const K).add (hit.const_mul _)
  have hm : Monotone Real.tanh := monotone_of_hasDerivAt_nonneg field_tanh_deriv
    (fun _ => sq_nonneg _)
  have hmono : Monotone f := fun x y hxy =>
    add_le_add_right (mul_le_mul_of_nonneg_left
      (hm (add_le_add_right (mul_le_mul_of_nonneg_left hxy hρ'.1.le) _)) (by positivity)) _
  refine le_trans ?_ (step_test_lower (a := a₁) ν hb₁ hi hmono)
  have hineq : D / 2 * (d * ρ) ≤ f m - f b₁ := by
    unfold f t
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hgain ρ hρ' u hu) (by positivity)
  calc
    _ = ν.real (Icc a₁ b₁) * (ν.real (Ici m) * (D / 2 * (d * ρ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hineq hB.le) hA.le

end RandomFieldIsing
