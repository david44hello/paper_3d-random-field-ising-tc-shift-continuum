-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Paper.Theorem15

/-!
# The second-moment correlation lengths at the critical crossover

This is the last display of Theorem 5.4 of the paper.  It follows from the first four limits of Theorem 1.5.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

private theorem tendsto_correlationLength {κ : ℝ → Site → ℝ} {ε : ℝ → ℝ} {χ m : ℝ} (hχ : 0 < χ)
    (h1 : Tendsto (fun R : ℝ => ε R ^ 2 * ∑' x, κ R x) atTop (𝓝 χ))
    (h2 : Tendsto (fun R : ℝ => ε R ^ 2 / R ^ 2 * ∑' x, euclidSq x * κ R x) atTop (𝓝 m)) :
    Tendsto (fun R => correlationLength (κ R) / R) atTop (𝓝 √(m / (6 * χ))) := by
  have h3 := (h2.div (h1.const_mul 6) (by positivity)).sqrt
  refine h3.congr' ?_
  filter_upwards [h1.eventually_const_lt hχ, eventually_gt_atTop 0] with R hR hR0
  have hε : ε R ^ 2 ≠ 0 := fun h => by
    rw [h, zero_mul] at hR
    exact lt_irrefl _ hR
  have h4 : correlationLength (κ R) / R = √((∑' x, euclidSq x * κ R x) / (6 * ∑' x, κ R x) / R ^ 2) := by
    rw [Real.sqrt_div' _ (sq_nonneg R), Real.sqrt_sq hR0.le, correlationLength]
  rw [h4]
  congr 1
  have h5 : ε R ^ 2 / R ^ 2 * ∑' x, euclidSq x * κ R x = ε R ^ 2 * ((∑' x, euclidSq x * κ R x) / R ^ 2) := by ring
  have h6 : 6 * (ε R ^ 2 * ∑' x, κ R x) = ε R ^ 2 * (6 * ∑' x, κ R x) := by ring
  simp only [Pi.div_apply]
  rw [h5, h6, mul_div_mul_left _ _ hε, div_right_comm]

/-- **The correlation lengths.**  There are two positive constants, the same for all symmetric laws `ν` of variance one, such
that the second-moment correlation lengths of the connected and of the disconnected kernel of the critical model in the
fields `ε g`, `ε = b_R / R^(3/2)`, divided by `R`, tend to them as `R → ∞`.  By the definition of the lengths and the first four limits of
Theorem 1.5 they are `√(mc / (6 χc))` and `√(md / (6 χd))`. -/
theorem correlation_lengths {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ ξc ξd : ℝ, 0 < ξc ∧ 0 < ξd ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 →
        Tendsto (fun R : ℝ => correlationLength (connectedKernel ν (crossoverStrength R)) / R) atTop (𝓝 ξc) ∧
          Tendsto (fun R : ℝ => correlationLength (disconnectedKernel ν (crossoverStrength R)) / R) atTop (𝓝 ξd) := by
  obtain ⟨χc, χd, mc, md, q, hc, hd, hmc, hmd, -, h⟩ := theorem_1_5 hmom hpair hratio hplus hodds hosc
  refine ⟨√(mc / (6 * χc)), √(md / (6 * χd)), Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity),
    fun ν _ hsymm hint hvar => ?_⟩
  obtain ⟨-, ⟨-, h1, h2, h3, h4⟩, -⟩ := h ν hsymm hint hvar
  exact ⟨tendsto_correlationLength hc h1 h3, tendsto_correlationLength hd h2 h4⟩

end RandomFieldIsing
