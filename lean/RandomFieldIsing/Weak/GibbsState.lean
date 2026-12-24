-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.AlmostSure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The infinite-volume state is the Gibbs measure

If the plus means of the model without a field tend to zero, then for EVERY real field the limit of the free
cubes is the only infinite-volume Gibbs measure.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- Boundary fields vanish on each fixed cube once the ambient cube is sufficiently large. -/
private theorem gibbsState_tendsto_boxExpect_boundary {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (g : Site → ℝ) (τ : ℕ → Site → ℝ)
    {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Tendsto
      (fun n => boxExpect β (cube n)
        (fun x => g x + boundaryField β (cube n) (τ n) x) F)
      atTop (𝓝 (∫ σ, F σ ∂(fieldState β g : Measure (Site → Bool)))) := by
  refine tendsto_boxExpect hβ hplus g (fun m => eventually_cube_subset m) ?_ hF
  intro m
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  intro y hy
  have hy' : y ∈ openCube 0 (m + 1) := by
    simpa only [openCube_succ] using hy
  rw [boundaryField_interior β hn (τ n) hy', add_zero]

/-- For each exterior configuration, the kernels converge on local observables. -/
private theorem gibbsState_tendsto_kernelMean {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (η : Site → Bool) :
    Tendsto (fun n => kernelMean β (cube n) g F η) atTop
      (𝓝 (∫ σ, F σ ∂(fieldState β g : Measure (Site → Bool)))) := by
  have hbox := gibbsState_tendsto_boxExpect_boundary hβ hplus g
    (fun (_ : ℕ) (y : Site) => spin (η y)) hF.continuous
  rcases hF with ⟨m, hm⟩
  apply hbox.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  have hFn : DependsOn F (cube n : Set Site) := by
    intro σ ξ hσξ
    apply hm
    intro x hx
    exact hσξ x (cube_mono hn hx)
  first
  | exact (kernelMean_eq_boxExpect β g hFn η).symm
  | exact kernelMean_eq_boxExpect β g hFn η

/-- DLR and dominated convergence identify a constant pointwise limit of local kernels. -/
private theorem gibbsState_integral_eq_of_kernelMean_tendsto
    (β : ℝ) (g : Site → ℝ) {μ : ProbabilityMeasure (Site → Bool)}
    (h : IsGibbsMeasure β g μ)
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) {c : ℝ}
    (hlim : ∀ η : Site → Bool,
      Tendsto (fun n => kernelMean β (cube n) g F η) atTop (𝓝 c)) :
    (∫ σ, F σ ∂(μ : Measure (Site → Bool))) = c := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hFmeas : Measurable F := hF.continuous.measurable
  obtain ⟨m, hm⟩ := hF
  have hmeas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (kernelMean β (cube n) g F)
        (μ : Measure (Site → Bool)) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    have hFn : DependsOn F (cube n : Set Site) := by
      intro σ ξ hσξ
      apply hm
      intro x hx
      exact hσξ x (cube_mono hn hx)
    exact (isLocal_kernelMean β g hFn).continuous.aestronglyMeasurable
  have hbound : ∀ (n : ℕ) (η : Site → Bool),
      ‖kernelMean β (cube n) g F η‖ ≤ M := by
    intro n η
    rw [Real.norm_eq_abs]
    exact abs_gibbsMean_le _ _ _ M (fun σ => hM (patch (cube n) σ η))
  have hint :
      Tendsto
        (fun n : ℕ =>
          ∫ η, kernelMean β (cube n) g F η ∂(μ : Measure (Site → Bool)))
        atTop (𝓝 c) := by
    simpa using
      (tendsto_integral_filter_of_dominated_convergence
        (μ := (μ : Measure (Site → Bool)))
        (F := fun (n : ℕ) (η : Site → Bool) => kernelMean β (cube n) g F η)
        (f := fun _ : Site → Bool => c)
        (fun _ : Site → Bool => M)
        hmeas
        (Eventually.of_forall fun n => Eventually.of_forall (hbound n))
        (integrable_const M)
        (Eventually.of_forall hlim))
  have hDLR (n : ℕ) :
      (∫ η, kernelMean β (cube n) g F η ∂(μ : Measure (Site → Bool))) =
        ∫ σ, F σ ∂(μ : Measure (Site → Bool)) :=
    h (cube n) F hFmeas ⟨M, hM⟩
  have hconst :
      Tendsto
        (fun _ : ℕ => ∫ σ, F σ ∂(μ : Measure (Site → Bool)))
        atTop (𝓝 c) := by
    simpa only [hDLR] using hint
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- Every infinite-volume Gibbs measure in the field `g` is the limit of the laws of the free cubes. -/
theorem eq_fieldState_of_isGibbsMeasure {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (g : Site → ℝ) {μ : ProbabilityMeasure (Site → Bool)} (h : IsGibbsMeasure β g μ) :
    μ = fieldState β g := by
  apply law_ext_of_local
  intro F hF
  exact gibbsState_integral_eq_of_kernelMean_tendsto β g h hF
    (fun η => gibbsState_tendsto_kernelMean hβ hplus g hF η)

/-- The limit of the laws of the free cubes is an infinite-volume Gibbs measure. -/
theorem isGibbsMeasure_fieldState {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (g : Site → ℝ) : IsGibbsMeasure β g (fieldState β g) := by
  obtain ⟨μ, hμ⟩ := exists_gibbs β g
  exact (eq_fieldState_of_isGibbsMeasure hβ hplus g hμ) ▸ hμ

end RandomFieldIsing
