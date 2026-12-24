-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Paper.Theorem15

/-!
# The disconnected correlations decay exponentially beyond the crossover scale

This is Lemma 5.2 (2) of the paper with the bound in part (1), and the statement of the abstract on the disconnected
correlations.  The connected correlations are a part of Theorem 1.3.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-- **Lemma 5.2 (2), the decay of the disconnected correlations.**  Let the fields be `ε g x` with independent `g x` of a common
symmetric law `ν` of variance one, in the critical model, with `ε = b_R / R^(3/2)`.  There are `c, C > 0` such that for all
large `R` and every site `x` the mean over the fields of `⟨σ_0⟩ ⟨σ_x⟩` is not negative and at most `C A_R exp (-c |x| / R)`, with
`⌊R⌋` for `R` in `A_R`.  The product `⟨σ_0⟩ ⟨σ_x⟩` is an integrable function of the fields. -/
theorem disconnected_decay (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ x : Site,
      Integrable (fun g => (∫ σ, spin (σ 0) ∂(disorderedState (crossoverStrength R) g : Measure (Site → Bool)))
        * ∫ σ, spin (σ x) ∂(disorderedState (crossoverStrength R) g : Measure (Site → Bool))) (fieldLaw ν) ∧
      0 ≤ disconnectedKernel ν (crossoverStrength R) x ∧
      disconnectedKernel ν (crossoverStrength R) x
        ≤ C * cubeAverage criticalCorr ⌊R⌋₊ * Real.exp (-c * (dist x 0 / R)) := by
  have hβ : 0 ≤ criticalCoupling := (criticalCoupling_pos hratio).le
  obtain ⟨e, K, hA⟩ := exists_criticalBounds hβ hpair hratio hplus
  have hlim := hA.tendsto_plusMean
  have hν : IsNoiseLaw ν := ⟨inferInstance, hsymm, hint, hvar⟩
  obtain ⟨c, C, hc, hC, hev⟩ := exists_disconnected_bound hA hpair hratio hodds hosc hν
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hev
  obtain ⟨θ, Θ, hθ, -, hbounds⟩ := exists_strength_bounds hβ hA.toAvgBounds
  refine ⟨c, (C + 1) / θ, max 1 R₁, hc, by positivity, le_max_left _ _, fun R hR x =>
    ⟨(kernels_integrable hβ hlim ν _ x).2, ?_⟩⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hb := pow_pos (bOf_pos hβ hR1) 2
  have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR1)
  have havg := avg_pos hβ hn
  have h0 := scaledDisconnected_nonneg hβ hlim hν hR0.le x
  have h1 := (le_abs_self _).trans (hR₁ R ((le_max_right _ _).trans hR) x)
  rw [scaledDisconnected_critical ν hR0.le x] at h0 h1
  refine ⟨nonneg_of_mul_nonneg_right h0 hb, ?_⟩
  -- `θ ≤ b_R² A_R`
  have h2 : θ ≤ bOf criticalCoupling R ^ 2 * avg criticalCoupling ⌊R⌋₊ := by
    refine (hbounds R hR1).1.trans ?_
    rw [strength_sq criticalCoupling hR0.le, chi_eq criticalCoupling hn]
    have h3 : ((⌊R⌋₊ : ℝ)) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hR0.le) 3
    have h4 : (R ^ 3)⁻¹ * (⌊R⌋₊ : ℝ) ^ 3 ≤ 1 := by
      rw [inv_mul_le_iff₀ (pow_pos hR0 3), mul_one]
      exact h3
    calc bOf criticalCoupling R ^ 2 * (R ^ 3)⁻¹ * ((⌊R⌋₊ : ℝ) ^ 3 * avg criticalCoupling ⌊R⌋₊)
        = (R ^ 3)⁻¹ * (⌊R⌋₊ : ℝ) ^ 3 * (bOf criticalCoupling R ^ 2 * avg criticalCoupling ⌊R⌋₊) := by ring
      _ ≤ 1 * (bOf criticalCoupling R ^ 2 * avg criticalCoupling ⌊R⌋₊) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := one_mul _
  have hexp : Real.exp (-(c * ‖x‖ / R)) = Real.exp (-c * (dist x 0 / R)) := by
    rw [dist_zero_right]
    congr 1
    ring
  rw [hexp] at h1
  have hE := Real.exp_pos (-c * (dist x 0 / R))
  refine le_of_mul_le_mul_left (h1.trans ?_) hb
  calc C * Real.exp (-c * (dist x 0 / R)) ≤ (C + 1) / θ * θ * Real.exp (-c * (dist x 0 / R)) := by
        rw [div_mul_cancel₀ _ hθ.ne']
        exact mul_le_mul_of_nonneg_right (by linarith) hE.le
    _ ≤ (C + 1) / θ * (bOf criticalCoupling R ^ 2 * avg criticalCoupling ⌊R⌋₊) * Real.exp (-c * (dist x 0 / R)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hE.le
    _ = bOf criticalCoupling R ^ 2 * ((C + 1) / θ * avg criticalCoupling ⌊R⌋₊ * Real.exp (-c * (dist x 0 / R))) := by ring

end RandomFieldIsing
