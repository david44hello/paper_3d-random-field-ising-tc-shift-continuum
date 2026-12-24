-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.GibbsState
public import RandomFieldIsing.Field.SingleSite

/-!
# The infinite-volume state is a continuous function of the external field

The mean of a function of finitely many spins in the infinite-volume state is a uniform limit of the means in cubes, which are
continuous functions of the field.  By compactness the state itself depends continuously on the field, for the product topology of
the fields and weak convergence of the laws.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The mean of a function of finitely many spins depends continuously on the field. -/
theorem continuous_integral_fieldState {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    Continuous fun k : Site → ℝ => ∫ σ, F σ ∂(fieldState β k : Measure (Site → Bool)) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hFc := hF.continuous
  obtain ⟨m, hm⟩ := hF
  have hunif : TendstoUniformly (fun (r : ℕ) (k : Site → ℝ) => boxExpect β (cube (r + m)) k F)
      (fun k : Site → ℝ => ∫ σ, F σ ∂(fieldState β k : Measure (Site → Bool))) atTop := by
    have hsmall : Tendsto (fun r => 6 * ((cube m).card * M) * plusMean β r) atTop (𝓝 0) := by
      simpa using hplus.const_mul (6 * ((cube m).card * M))
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hsmall.eventually_lt_const hε] with r hr k
    refine lt_of_le_of_lt ?_ hr
    rw [Real.dist_eq]
    have hlim := (tendsto_boxExpect_cube hβ hplus k hFc).sub_const (boxExpect β (cube (r + m)) k F)
    refine le_of_tendsto hlim.abs ((eventually_ge_atTop (r + m)).mono fun n hn => ?_)
    have h := abs_boxExpect_sub_le_of_bounded hβ hm hM (Nat.le_add_left m r) (cube_mono hn) subset_rfl
      (g₁ := k) (g₂ := k) fun y _ => rfl
    rwa [Nat.add_sub_cancel] at h
  exact hunif.continuous (Eventually.of_forall fun r => continuous_boxExpect β _ F).frequently

/-- **The state is a continuous function of the field.** -/
theorem continuous_fieldState : Continuous (fieldState β) := by
  rw [continuous_iff_continuousAt]
  intro k₀
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun k => Set.mem_univ _) fun μ _ hμ => ?_
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  refine law_ext_of_local fun F hF => ?_
  obtain ⟨M, hM⟩ := hF.exists_bound
  let Fb : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup F hF.continuous M hM
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) Fb
  have h2 : Tendsto (fun k => ∫ σ, F σ ∂(fieldState β k : Measure (Site → Bool))) U
      (𝓝 (∫ σ, F σ ∂(fieldState β k₀ : Measure (Site → Bool)))) :=
    ((continuous_integral_fieldState hβ hplus hF).tendsto k₀).mono_left hU
  exact tendsto_nhds_unique h1 h2

end RandomFieldIsing
