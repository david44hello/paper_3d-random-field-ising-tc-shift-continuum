-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A bounded continuous function of random vectors that are close in the second mean
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- Let `Ψ` be bounded and continuous on `ℝ^d`.  If the second moments of `s` are at most `A` and the mean square distance of
`s` and `s'` is small enough, then the mean distance of `Ψ s` and `Ψ s'` is small. -/
theorem exists_mean_dist_le {d : Type*} [Fintype d] {Ψ : (d → ℝ) → ℝ} (hΨ : Continuous Ψ) {M : ℝ} (hM : ∀ y, |Ψ y| ≤ M)
    (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (s s' : Ω → d → ℝ),
      Measurable s → Measurable s' → (∀ a, Integrable (fun ω => s ω a ^ 2) P) → (∀ a, ∫ ω, s ω a ^ 2 ∂P ≤ A) →
      (∀ a, Integrable (fun ω => (s ω a - s' ω a) ^ 2) P) → (∀ a, ∫ ω, (s ω a - s' ω a) ^ 2 ∂P ≤ θ) →
        ∫ ω, |Ψ (s ω) - Ψ (s' ω)| ∂P ≤ η := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set n : ℝ := (Fintype.card d : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  -- the size of the cube
  set T : ℝ := 8 * M * n * |A| / η + 1 with hT
  have hT1 : 1 ≤ T := by
    have : 0 ≤ 8 * M * n * |A| / η := by positivity
    linarith
  set k : ℝ := √T with hk
  have hk0 : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hk2 : k ^ 2 = T := Real.sq_sqrt (by linarith)
  -- uniform continuity on the larger cube
  have hcomp : IsCompact (Metric.closedBall (0 : d → ℝ) (k + 1)) := isCompact_closedBall _ _
  obtain ⟨ρ₀, hρ₀, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hΨ.continuousOn) (η / 4) (by positivity)
  set ρ : ℝ := min ρ₀ 1 / 2 with hρ
  have hρ0 : 0 < ρ := by have := lt_min hρ₀ one_pos; positivity
  have hρ1 : ρ < ρ₀ := by have h1 := min_le_left ρ₀ 1; have h2 := lt_min hρ₀ one_pos; linarith
  have hρ2 : ρ ≤ 1 := by have h1 := min_le_right ρ₀ 1; linarith
  refine ⟨η * ρ ^ 2 / (8 * M * n + 1), by positivity, fun {Ω} _ P _ s s' hs hs' hi hA hi' hθ => ?_⟩
  set θ : ℝ := η * ρ ^ 2 / (8 * M * n + 1) with hθdef
  -- the bound at every point
  have hpt : ∀ ω, |Ψ (s ω) - Ψ (s' ω)|
      ≤ η / 4 + (2 * M / k ^ 2) * ∑ a, s ω a ^ 2 + (2 * M / ρ ^ 2) * ∑ a, (s ω a - s' ω a) ^ 2 := fun ω => by
    have hS : 0 ≤ (2 * M / k ^ 2) * ∑ a, s ω a ^ 2 := mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have hS' : 0 ≤ (2 * M / ρ ^ 2) * ∑ a, (s ω a - s' ω a) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have htriv : |Ψ (s ω) - Ψ (s' ω)| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM (s ω), hM (s' ω)])
    -- one large coordinate makes the sum large
    have hlarge : ∀ {c : ℝ} {u : d → ℝ} (_ : 0 < c) (a : d), c < |u a| → 2 * M ≤ (2 * M / c ^ 2) * ∑ a, u a ^ 2 :=
      fun {c} {u} hc a ha => by
        have h1 : c ^ 2 ≤ ∑ a, u a ^ 2 := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun a => u a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a))
          rw [← sq_abs (u a)]
          exact pow_le_pow_left₀ hc.le ha.le 2
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    by_cases h1 : ∀ a, |s ω a| ≤ k
    · by_cases h2 : ∀ a, |s ω a - s' ω a| ≤ ρ
      · have h3 : dist (s ω) (s' ω) ≤ ρ := (dist_pi_le_iff hρ0.le).mpr fun a => by rw [Real.dist_eq]; exact h2 a
        have h4 : s ω ∈ Metric.closedBall (0 : d → ℝ) (k + 1) := by
          rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
          exact fun a => (h1 a).trans (by linarith)
        have h5 : s' ω ∈ Metric.closedBall (0 : d → ℝ) (k + 1) := by
          rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
          intro a
          have h6 := abs_sub_abs_le_abs_sub (s' ω a) (s ω a)
          rw [abs_sub_comm] at h6
          rw [Real.norm_eq_abs]
          linarith [h1 a, h2 a]
        have h7 := hcont _ h4 _ h5 (h3.trans_lt hρ1)
        rw [Real.dist_eq] at h7
        linarith
      · push Not at h2
        obtain ⟨a, ha⟩ := h2
        have h3 := hlarge (u := fun a => s ω a - s' ω a) hρ0 a ha
        have : 0 < η / 4 := by positivity
        linarith
    · push Not at h1
      obtain ⟨a, ha⟩ := h1
      have h3 := hlarge (u := s ω) hk0 a ha
      have : 0 < η / 4 := by positivity
      linarith
  have hint1 : Integrable (fun ω => ∑ a, s ω a ^ 2) P := integrable_finsetSum _ fun a _ => hi a
  have hint2 : Integrable (fun ω => ∑ a, (s ω a - s' ω a) ^ 2) P := integrable_finsetSum _ fun a _ => hi' a
  have hI1 : ∫ ω, ∑ a, s ω a ^ 2 ∂P ≤ n * |A| := by
    rw [integral_finsetSum _ fun a _ => hi a]
    refine (Finset.sum_le_sum fun a _ => (hA a).trans (le_abs_self A)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hI2 : ∫ ω, ∑ a, (s ω a - s' ω a) ^ 2 ∂P ≤ n * θ := by
    rw [integral_finsetSum _ fun a _ => hi' a]
    refine (Finset.sum_le_sum fun a _ => hθ a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc1 : Integrable (fun _ : Ω => η / 4) P := integrable_const _
  have hc2 := hint1.const_mul (2 * M / k ^ 2)
  have hc3 := hint2.const_mul (2 * M / ρ ^ 2)
  calc ∫ ω, |Ψ (s ω) - Ψ (s' ω)| ∂P
      ≤ ∫ ω, (η / 4 + (2 * M / k ^ 2) * ∑ a, s ω a ^ 2 + (2 * M / ρ ^ 2) * ∑ a, (s ω a - s' ω a) ^ 2) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) ((hc1.add hc2).add hc3)
          (Eventually.of_forall hpt)
    _ = η / 4 + (2 * M / k ^ 2) * ∫ ω, ∑ a, s ω a ^ 2 ∂P + (2 * M / ρ ^ 2) * ∫ ω, ∑ a, (s ω a - s' ω a) ^ 2 ∂P := by
        have hc12 : Integrable (fun ω => η / 4 + (2 * M / k ^ 2) * ∑ a, s ω a ^ 2) P := hc1.add hc2
        rw [integral_add hc12 hc3, integral_add hc1 hc2, integral_const_mul, integral_const_mul]
        simp
    _ ≤ η / 4 + (2 * M / k ^ 2) * (n * |A|) + (2 * M / ρ ^ 2) * (n * θ) := by
        have h1 := mul_le_mul_of_nonneg_left hI1 (show 0 ≤ 2 * M / k ^ 2 by positivity)
        have h2 := mul_le_mul_of_nonneg_left hI2 (show 0 ≤ 2 * M / ρ ^ 2 by positivity)
        linarith
    _ ≤ η := by
        have h1 : (2 * M / k ^ 2) * (n * |A|) ≤ η / 4 := by
          rw [hk2, div_mul_eq_mul_div, div_le_iff₀ (by linarith), hT]
          have h3 : η / 4 * (8 * M * n * |A| / η + 1) = 2 * M * (n * |A|) + η / 4 := by
            field_simp
            ring
          rw [h3]
          linarith
        have h2 : (2 * M / ρ ^ 2) * (n * θ) ≤ η / 4 := by
          have h3 : (2 * M / ρ ^ 2) * (n * θ) = η / 4 * (8 * M * n / (8 * M * n + 1)) := by
            rw [hθdef]
            field_simp
            ring
          rw [h3]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [div_le_one (by positivity)]
          linarith
        linarith

end RandomFieldIsing
