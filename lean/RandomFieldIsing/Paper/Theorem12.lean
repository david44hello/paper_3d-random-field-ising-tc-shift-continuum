-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.BoxStep
public import RandomFieldIsing.Weak.Crossover
public import RandomFieldIsing.Paper.Theorem11

/-!
# Theorem 1.2: a window of order `ε²` without order

Five printed results of T. C. Huang, Hexagon 2612.02399v1, on the critical model without a field are
hypotheses: `PairAverageBound` is (4.20), `AverageRatioBound` is (7.12), `PlusBoundaryBound` is the
upper bound of Theorem 14.4, `ConditionalOdds` is Corollary 14.7 with (14.19), `UniformSaturation` is
Theorem 15.2, (15.4).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- **Theorem 1.2.**  Let the fields be `ε g x` with independent `g x` of a common symmetric law `ν` of variance one.
There are `c, ε₀ > 0` such that for `0 < ε < ε₀`

* there are `c', C' > 0`, which may depend on `ε`, such that for all `β` with `0 ≤ β - β_c ≤ c ε²` the mean over the
  fields of the influence of `∂Q_r` on the central spin is at most `C' exp (-c' r)` for all real `r ≥ 1`, with
  `Q_r = Q_⌊r⌋`,
* for every `0 ≤ β ≤ β_c + c ε²`, for almost all fields, there is exactly one infinite-volume Gibbs measure. -/
theorem theorem_1_2 (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hsat : UniformSaturation criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ β : ℝ, 0 ≤ β - criticalCoupling → β - criticalCoupling ≤ c * ε ^ 2 →
        ∀ r : ℝ, 1 ≤ r → ∫ g, influence β (fun x => ε * g x) ⌊r⌋₊ ∂fieldLaw ν ≤ C' * Real.exp (-c' * r)) ∧
      ∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling + c * ε ^ 2 →
        ∀ᵐ g ∂fieldLaw ν, ∃! μ, IsGibbsMeasure β (fun x => ε * g x) μ := by
  have hβ : 0 ≤ criticalCoupling := (criticalCoupling_pos hratio).le
  obtain ⟨e, K, hA⟩ := exists_criticalBounds hβ hpair hratio hplus
  obtain ⟨θ, Θ, hθ, hΘ, hcross⟩ := exists_crossover_bounds hβ hA.toAvgBounds
  obtain ⟨N₁, κ₀, hN₁, hκ₀, hstep⟩ := exists_box_step hA hratio hodds hsat ν hsymm hint hvar hθ hΘ
  obtain ⟨ε₁, hε₁, hscale⟩ := exists_crossover_scale hβ hA.toAvgBounds
  obtain ⟨ε₂, hε₂, hlarge⟩ := exists_crossover_large hβ hA.toAvgBounds N₁
  refine ⟨κ₀ / Θ, min 1 (min ε₁ ε₂), by positivity, by positivity, fun ε hε0 hεlt => ?_⟩
  have hε1 : ε ≤ 1 := (hεlt.trans_le (min_le_left _ _)).le
  -- the crossover scale of `ε`
  obtain ⟨R, hR, hεR⟩ := hscale ε hε0 (hεlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hN : N₁ ≤ ⌊R⌋₊ := hlarge R hR (by
    rw [← hεR]; exact hεlt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hlow, hup⟩ := hcross R hR
  rw [← hεR, ← chi_eq criticalCoupling (hN₁.trans hN)] at hlow hup
  obtain ⟨L, hL, hhalf⟩ := hstep ⌊R⌋₊ hN
  obtain ⟨c', C', hc', hC', hdecay⟩ :=
    decay_of_step ν (D := 24) (by norm_num) hL (criticalCoupling + κ₀ / Θ * ε ^ 2)
  have hmain : ∀ β : ℝ, 0 ≤ β - criticalCoupling → β - criticalCoupling ≤ κ₀ / Θ * ε ^ 2 → ∀ r : ℕ, 1 ≤ r →
      ∫ g, influence β (fun x => ε * g x) r ∂fieldLaw ν ≤ C' * Real.exp (-c' * r) := by
    intro β hβ0 hβ1
    have hshift : (β - criticalCoupling) * chi criticalCoupling ⌊R⌋₊ ≤ κ₀ := by
      calc (β - criticalCoupling) * chi criticalCoupling ⌊R⌋₊
          ≤ κ₀ / Θ * ε ^ 2 * chi criticalCoupling ⌊R⌋₊ :=
            mul_le_mul_of_nonneg_right hβ1 (zero_le_one.trans (one_le_chi hβ _))
        _ = κ₀ / Θ * (ε ^ 2 * chi criticalCoupling ⌊R⌋₊) := by ring
        _ ≤ κ₀ / Θ * Θ := mul_le_mul_of_nonneg_left hup (by positivity)
        _ = κ₀ := by field_simp
    refine hdecay β ε (by linarith) (by linarith) fun Λ x m a F h1 h2 h3 _ h5 => ?_
    have h := hhalf ε (β - criticalCoupling) hε0 hε1 hlow hup hβ0 hshift Λ x m a F h1 h2 h3 h5
    rw [add_sub_cancel] at h
    exact_mod_cast h
  refine ⟨⟨c', C' * Real.exp c', hc', by positivity, fun β hβ0 hβ1 r hr => ?_⟩, fun β hβ0 hβ1 => ?_⟩
  · -- real radii
    refine (hmain β hβ0 hβ1 ⌊r⌋₊ (Nat.le_floor (by exact_mod_cast hr))).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC'.le
    have h1 := (Nat.lt_floor_add_one r).le
    nlinarith
  · -- uniqueness
    rcases lt_or_ge β criticalCoupling with hbelow | habove
    · exact Eventually.of_forall fun g => existsUnique_gibbs hβ0 _ fun x =>
        tendsto_influence_of_lt hβ0 hbelow fun y => ε * g (x + y)
    · filter_upwards [ae_tendsto_influence hβ0 ν hc' (hmain β (by linarith) (by linarith))] with g hg
      exact existsUnique_gibbs hβ0 _ hg

end RandomFieldIsing
