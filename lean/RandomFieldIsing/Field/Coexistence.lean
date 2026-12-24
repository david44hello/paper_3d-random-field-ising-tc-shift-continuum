-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Existence
public import RandomFieldIsing.Field.Critical
public import RandomFieldIsing.Lattice.StateBounds

/-!
# Without a field there are two Gibbs measures above the critical coupling
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The finite mean of the central spin with a constant boundary condition. -/
theorem kernelMean_const (β : ℝ) {r : ℕ} (hr : 1 ≤ r) (b : Bool) :
    kernelMean β (openCube 0 r) (fun _ => 0) (fun σ => spin (σ 0)) (fun _ => b)
      = spin b * plusMean β r := by
  have h0 : (0 : Site) ∈ openCube 0 r := self_mem_openCube 0 hr
  have h1 : kernelMean β (openCube 0 r) (fun _ => 0) (fun σ => spin (σ 0)) (fun _ => b)
      = spinMean (fun u v : openCube 0 r => coupling β u v)
        (fun u => boundaryField β (openCube 0 r) (fun _ => spin b) u) ⟨0, h0⟩ := by
    simp only [kernelMean, spinMean, zero_add, patch, h0, dite_true]
  rw [h1, plusMean, boxMean_of_mem _ _ h0]
  cases b
  · have h2 : ∀ u : openCube 0 r, boundaryField β (openCube 0 r) (fun _ => spin false) u
        = -boundaryField β (openCube 0 r) (fun _ => 1) u := fun u => by
      simp [spin, boundaryField]
    simp only [h2, spinMean_neg]
    simp [spin]
  · simp [spin]

/-- **Phase coexistence without a field.**  Above the critical coupling the model without a field has two
different infinite-volume Gibbs measures.  `hratio` is used only to know that `0 < β_c`, so that an ordered
coupling exists at all: `criticalCoupling` would be `0` in Lean if there were none. -/
theorem zero_field_coexistence (hratio : AverageRatioBound criticalCorr) {β : ℝ}
    (hβ : criticalCoupling < β) :
    ∃ μ μ' : ProbabilityMeasure (Site → Bool), IsGibbsMeasure β (fun _ => 0) μ ∧
      IsGibbsMeasure β (fun _ => 0) μ' ∧ μ ≠ μ' := by
  have hne : {b : ℝ | 0 ≤ b ∧ ∃ c > 0, ∀ r, c ≤ plusMean b r}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have := criticalCoupling_pos hratio
    rw [criticalCoupling, h, Real.sInf_empty] at this
    exact lt_irrefl _ this
  obtain ⟨β', ⟨hβ', c, hc, hplus⟩, hlt⟩ := exists_lt_of_csInf_lt hne hβ
  have hle : ∀ r, c ≤ plusMean β r := fun r => (hplus r).trans (plusMean_mono hβ' hlt.le r)
  obtain ⟨φ, μ, hφ, hμ, hlim⟩ := exists_gibbs_limit β (fun _ => 0) fun _ => true
  obtain ⟨φ', μ', hφ', hμ', hlim'⟩ := exists_gibbs_limit β (fun _ => 0) fun _ => false
  refine ⟨μ, μ', hμ, hμ', fun h => ?_⟩
  have h1 : c ≤ ∫ σ, spin (σ 0) ∂(μ : Measure (Site → Bool)) := by
    refine ge_of_tendsto (hlim _ (isLocal_spin 0)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [kernelMean_const β (hn.trans (hφ.le_apply)) true]
    simpa [spin] using hle (φ n)
  have h2 : ∫ σ, spin (σ 0) ∂(μ' : Measure (Site → Bool)) ≤ -c := by
    refine le_of_tendsto (hlim' _ (isLocal_spin 0)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [kernelMean_const β (hn.trans (hφ'.le_apply)) false]
    have := hle (φ' n)
    simp only [spin]
    norm_num
    linarith
  rw [h] at h1
  linarith

end RandomFieldIsing
