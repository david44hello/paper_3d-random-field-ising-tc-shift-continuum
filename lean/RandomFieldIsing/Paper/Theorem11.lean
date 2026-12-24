-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.AlmostSure
public import RandomFieldIsing.Field.Coexistence

/-!
# Theorem 1.1: random fields lower the ordering temperature

Two printed results of T. C. Huang, Hexagon 2612.02399v1, on the critical model without a field are
hypotheses: `AverageRatioBound` is (7.12), `ConditionalOdds` is Corollary 14.7 with (14.19).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- **Theorem 1.1.** Let the fields be independent with a common law `ν` that is not a point mass.  No
moment, no symmetry and no smallness is assumed.  They may be multiplied by a function `lam` of the
inverse temperature `β` that is continuous and positive at `β_c`, for example `lam β = β`.  There are
`δ, c, C > 0` such that for `|β - β_c| < δ`

* the mean over the fields of the influence of `∂Q_r` on the central spin is at most `C exp (-c r)`
  for all real `r ≥ 1`, with `Q_r = Q_⌊r⌋`,
* for almost all fields there is exactly one infinite-volume Gibbs measure.

The influence is a bounded continuous function of the fields, so the integral is its mean. -/
theorem theorem_1_1 (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1)
    (lam : ℝ → ℝ) (hlam : ContinuousAt lam criticalCoupling) (hpos : 0 < lam criticalCoupling) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ β : ℝ, |β - criticalCoupling| < δ →
      (∀ r : ℝ, 1 ≤ r →
        ∫ g, influence β (fun x => lam β * g x) ⌊r⌋₊ ∂fieldLaw ν ≤ C * Real.exp (-c * r)) ∧
      ∀ᵐ g ∂fieldLaw ν, ∃! μ, IsGibbsMeasure β (fun x => lam β * g x) μ := by
  obtain ⟨δ, c, C, hδ, hc, hC, h⟩ := exists_decay hratio hodds ν hν lam hlam hpos
  refine ⟨δ, c, C * Real.exp c, hδ, hc, by positivity, fun β hβ => ?_⟩
  obtain ⟨hβ0, hdecay⟩ := h β hβ
  constructor
  · intro r hr
    have hn : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hr)
    refine (hdecay ⌊r⌋₊ hn).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    have := (Nat.lt_floor_add_one r).le
    nlinarith
  · filter_upwards [ae_tendsto_influence hβ0 ν hc hdecay] with g hg
    exact existsUnique_gibbs hβ0 _ hg

/-- **Any random field lowers the critical temperature** (Section 1 and the end of Section 2.4).  For
every law `ν` that is not a point mass there is a `δ > 0` such that

* for every `0 ≤ β < β_c + δ`, for almost all fields, there is exactly one infinite-volume Gibbs measure,
* for every `β > β_c` the model without a field has at least two.

So for `β_c < β < β_c + δ` the phases that coexist without a field do not coexist in the random field.
The fields may be multiplied by a function `lam` of `β` as in Theorem 1.1.  In the second clause
(7.12) is used only to know that `0 < β_c`, so that the set in the definition of `criticalCoupling` is
not empty. -/
theorem random_field_lowers_critical_temperature (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1)
    (lam : ℝ → ℝ) (hlam : ContinuousAt lam criticalCoupling) (hpos : 0 < lam criticalCoupling) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ β : ℝ, 0 ≤ β → β < criticalCoupling + δ →
        ∀ᵐ g ∂fieldLaw ν, ∃! μ, IsGibbsMeasure β (fun x => lam β * g x) μ) ∧
      ∀ β : ℝ, criticalCoupling < β → ∃ μ μ' : ProbabilityMeasure (Site → Bool),
        IsGibbsMeasure β (fun _ => 0) μ ∧ IsGibbsMeasure β (fun _ => 0) μ' ∧ μ ≠ μ' := by
  obtain ⟨δ, c, C, hδ, hc, _, h⟩ := exists_decay hratio hodds ν hν lam hlam hpos
  refine ⟨δ, hδ, fun β hβ hlt => ?_, fun β hβ => zero_field_coexistence hratio hβ⟩
  rcases lt_or_ge β criticalCoupling with hbelow | habove
  · exact Eventually.of_forall fun g => existsUnique_gibbs hβ _ fun x =>
      tendsto_influence_of_lt hβ hbelow fun y => lam β * g (x + y)
  · have hnear : |β - criticalCoupling| < δ := by
      rw [abs_of_nonneg (by linarith)]; linarith
    filter_upwards [ae_tendsto_influence hβ ν hc (h β hnear).2] with g hg
    exact existsUnique_gibbs hβ _ hg

end RandomFieldIsing
