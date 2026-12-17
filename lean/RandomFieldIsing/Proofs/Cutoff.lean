-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Removal of spatial cutoffs

The cutoff-dependent error constant can grow arbitrarily fast.
Only after choosing a cutoff do we take the mesh limit.
-/

public section

namespace RandomFieldIsing
open Filter
open scoped Topology

theorem thm_5_4_cutoff_limit_proof {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {G err D : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ L in atTop, Tendsto (g L) atTop (𝓝 (G L)))
    (herr : Tendsto err atTop (𝓝 0))
    (hclose : ∀ᶠ L in atTop, ∀ᶠ R in atTop, |f R - g L R| ≤ err L + D L / R)
    (hpos : ∀ᶠ R in atTop, c ≤ f R) :
    ∃ q > 0, Tendsto f atTop (𝓝 q) ∧ Tendsto G atTop (𝓝 q) := by
  have approx (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ L in atTop, ∀ᶠ R in atTop, dist (f R) (G L) < δ := by
    have hd : 0 < δ / 3 := by positivity
    filter_upwards [hg, hclose, herr.eventually (gt_mem_nhds hd)] with L hL hE he
    have hD : Tendsto (fun R : ℝ => D L / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [hE, hD.eventually (gt_mem_nhds hd), Metric.tendsto_nhds.mp hL _ hd]
      with R hR hdR hdist
    rw [← Real.dist_eq] at hR
    linarith [dist_triangle (f R) (g L R) (G L)]
  have hG : CauchySeq G := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨L, hL⟩ := eventually_atTop.1 (approx (ε / 2) (half_pos hε))
    refine ⟨L, fun m hm n hn => ?_⟩
    obtain ⟨R, hRm, hRn⟩ := ((hL m hm).and (hL n hn)).exists
    rw [dist_comm] at hRm
    linarith [dist_triangle (G m) (f R) (G n)]
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hG
  have hf : Tendsto f atTop (𝓝 q) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨L, hL, hqL⟩ := ((approx _ (half_pos hε)).and
      (Metric.tendsto_nhds.mp hq _ (half_pos hε))).exists
    filter_upwards [hL] with R hR
    linarith [dist_triangle (f R) (G L) q]
  exact ⟨q, hc.trans_le (ge_of_tendsto hf hpos), hf, hq⟩

end RandomFieldIsing
