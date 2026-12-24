-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Sums

/-!
# The bounds on the critical model, with one constant
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The bounds for the averages `A_r`, for the plus means and for the sum of squares of the pair function,
all with the same constant `K`. -/
structure CriticalBounds (β ε K : ℝ) : Prop extends AvgBounds β ε K where
  nonneg : 0 ≤ β
  plus_le : ∀ r : ℕ, 1 ≤ r → plusMean β r ≤ K * √(avg β r)
  sq_le : ∀ l : ℕ, 1 ≤ l → ∑ x ∈ cube l, stateCorr β 2 ![0, x] ^ 2 ≤ K * ((l : ℝ) ^ 3 * avg β l ^ 2)

/-- The bounds follow from the printed ones. -/
theorem exists_criticalBounds {β : ℝ} (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hplus : PlusBoundaryBound (stateCorr β) (plusMean β)) :
    ∃ ε K : ℝ, CriticalBounds β ε K := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hpair hratio
  obtain ⟨C, hC⟩ := hplus
  obtain ⟨C', hC', hsq⟩ := exists_sum_sq_pair_le hβ hpair hratio
  have h1 : K ≤ max K (max C C') := le_max_left _ _
  have h2 : C ≤ max K (max C C') := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : C' ≤ max K (max C C') := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ε, max K (max C C'), ⟨hA.eps_pos, hA.eps_le, hA.one_le.trans h1, fun r L hr hL => ?_,
    fun r L hr hL => ?_, fun x r hr hx => ?_, fun x r hr hx => ?_⟩, hβ, fun r hr => ?_, fun l hl => ?_⟩
  · refine (hA.decay r L hr hL).trans (mul_le_mul_of_nonneg_right ?_ (avg_pos hβ hr).le)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine (hA.growth r L hr hL).trans (mul_le_mul_of_nonneg_right ?_ (avg_pos hβ (hr.trans hL)).le)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · exact (hA.pair_le x r hr hx).trans (mul_le_mul_of_nonneg_right h1 (avg_pos hβ hr).le)
  · exact (hA.le_pair x r hr hx).trans (mul_le_mul_of_nonneg_right h1 (stateCorr_nonneg hβ _))
  · exact (hC r hr).trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  · have hAl := avg_pos hβ hl
    exact (hsq l hl).trans (mul_le_mul_of_nonneg_right h3 (by positivity))

namespace CriticalBounds

variable {β ε K : ℝ} (hA : CriticalBounds β ε K)

include hA

/-- The average at a radius `r ≥ q L` against the one at radius `L`. -/
theorem sqrt_avg_le {r L q : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) (hL : L ≤ q * r) :
    √(avg β r) ≤ K * q * √(avg β L) := by
  have hK := hA.K_pos hA.nonneg
  have hK1 := hA.one_le
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hAL := avg_pos hA.nonneg (hr.trans hrL)
  have hq1 : (1 : ℝ) ≤ q := by
    have : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · omega
      · exact h
    exact_mod_cast this
  have hquot : (L : ℝ) / r ≤ q := by rw [div_le_iff₀ hr0]; exact_mod_cast hL
  have h1 : ((L : ℝ) / r) ^ (3 / 2 : ℝ) ≤ (q : ℝ) ^ 2 := by
    calc ((L : ℝ) / r) ^ (3 / 2 : ℝ) ≤ (q : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hquot (by norm_num)
      _ ≤ (q : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ = (q : ℝ) ^ 2 := by norm_cast
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hAL.le]
  refine (hA.growth r L hr hrL).trans (mul_le_mul_of_nonneg_right ?_ hAL.le)
  calc K * ((L : ℝ) / r) ^ (3 / 2 : ℝ) ≤ K * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 hK.le
    _ ≤ K ^ 2 * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (K * q) ^ 2 := by ring

/-- The plus means tend to zero. -/
theorem tendsto_plusMean : Tendsto (plusMean β) atTop (𝓝 0) := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hA1 := avg_pos hβ le_rfl
  have hlim : Tendsto (fun r : ℕ => K * √(K * avg β 1 * (1 / (r : ℝ)))) atTop (𝓝 0) := by
    have h1 := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K * avg β 1)).sqrt.const_mul K
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with r using plusMean_nonneg hβ r
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    refine (hA.plus_le r hr).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK.le)
    have h1 := hA.decay 1 r le_rfl hr
    rw [Nat.cast_one] at h1
    refine h1.trans ?_
    have h2 : (1 / (r : ℝ)) ^ (1 + ε) ≤ 1 / (r : ℝ) := by
      have h3 : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one hr0]; exact_mod_cast hr
      calc (1 / (r : ℝ)) ^ (1 + ε) ≤ (1 / (r : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) h3 (by linarith [hA.eps_pos])
        _ = _ := Real.rpow_one _
    calc K * (1 / (r : ℝ)) ^ (1 + ε) * avg β 1 ≤ K * (1 / (r : ℝ)) * avg β 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK.le) hA1.le
      _ = _ := by ring

end CriticalBounds

end RandomFieldIsing
