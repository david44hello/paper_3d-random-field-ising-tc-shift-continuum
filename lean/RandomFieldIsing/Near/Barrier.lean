-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A first exit argument

Finitely many functions whose derivatives are bounded as long as all of them stay below a barrier.
-/

@[expose] public section

namespace RandomFieldIsing

/-- If the derivatives are at most `D i` while all functions are at most `B i`, and `f i 0 + D i S < B i`, then the
functions never reach the barrier on `[0, S]` and grow at most linearly. -/
theorem le_add_mul_of_barrier {ι : Type*} [Finite ι] {f f' : ι → ℝ → ℝ} {S : ℝ} {D B : ι → ℝ}
    (hderiv : ∀ i, ∀ s ∈ Set.Icc 0 S, HasDerivAt (f i) (f' i s) s)
    (hstep : ∀ s ∈ Set.Icc 0 S, (∀ i, f i s ≤ B i) → ∀ i, f' i s ≤ D i) (hD : ∀ i, 0 ≤ D i)
    (hroom : ∀ i, f i 0 + D i * S < B i) : ∀ s ∈ Set.Icc 0 S, ∀ i, f i s ≤ f i 0 + D i * s := by
  -- below the barrier the functions grow at most linearly
  have hlin : ∀ s ∈ Set.Icc 0 S, (∀ t ∈ Set.Icc 0 s, ∀ i, f i t ≤ B i) → ∀ i, f i s ≤ f i 0 + D i * s := by
    intro s hs hB i
    have hsub : ∀ t ∈ Set.Icc 0 s, t ∈ Set.Icc 0 S := fun t ht => ⟨ht.1, ht.2.trans hs.2⟩
    have hanti : AntitoneOn (fun t => f i t - D i * t) (Set.Icc 0 s) := by
      have hd : ∀ t ∈ Set.Icc 0 s, HasDerivAt (fun t => f i t - D i * t) (f' i t - D i) t := fun t ht => by
        have h1 := (hderiv i t (hsub t ht)).sub ((hasDerivAt_id' t).const_mul (D i))
        rwa [mul_one] at h1
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => ((hd t (interior_subset ht)).differentiableAt).differentiableWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      linarith [hstep t (hsub t ht') (hB t ht') i]
    have h1 := hanti (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1) hs.1
    simp only [mul_zero, sub_zero] at h1
    linarith
  -- the set of times up to which all functions stay below the barrier
  set G : Set ℝ := {s | ∀ t ∈ Set.Icc 0 s, ∀ i, f i t ≤ B i} with hG
  have hstrict : ∀ s ∈ Set.Icc 0 S, s ∈ G → ∀ i, f i s < B i := fun s hs hsG i =>
    ((hlin s hs hsG i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (hD i)))).trans_lt (hroom i)
  intro s hs
  have hS : 0 ≤ S := hs.1.trans hs.2
  have hall : Set.Icc 0 S ⊆ G := by
    by_contra hnot
    obtain ⟨u, hu, huG⟩ := Set.not_subset.mp hnot
    -- the first time at which the barrier is passed
    have hne : ({t | t ∈ Set.Icc 0 S ∧ ∃ i, B i < f i t} : Set ℝ).Nonempty := by
      simp only [hG, Set.mem_setOf_eq, not_forall, not_le] at huG
      obtain ⟨t, ht, i, hi⟩ := huG
      exact ⟨t, ⟨ht.1, ht.2.trans hu.2⟩, i, hi⟩
    set T := sInf {t | t ∈ Set.Icc 0 S ∧ ∃ i, B i < f i t} with hT
    have hbdd : BddBelow {t | t ∈ Set.Icc 0 S ∧ ∃ i, B i < f i t} := ⟨0, fun t ht => ht.1.1⟩
    have hT0 : 0 ≤ T := le_csInf hne fun t ht => ht.1.1
    have hTS : T ≤ S := by
      obtain ⟨t, ht⟩ := hne
      exact (csInf_le hbdd ht).trans ht.1.2
    have hbefore : ∀ t, 0 ≤ t → t < T → ∀ i, f i t ≤ B i := fun t ht0 htT i => by
      by_contra h
      exact absurd (csInf_le hbdd ⟨⟨ht0, htT.le.trans hTS⟩, i, not_le.mp h⟩) (not_le.mpr htT)
    have hTG : T ∈ G := by
      intro t ht i
      rcases ht.2.lt_or_eq with h | h
      · exact hbefore t ht.1 h i
      · subst h
        rcases hT0.eq_or_lt with h0 | h0
        · rw [← h0]
          exact (le_add_of_nonneg_right (mul_nonneg (hD i) hS)).trans (hroom i).le
        · have hc := (hderiv i T ⟨hT0, hTS⟩).continuousAt.continuousWithinAt (s := Set.Iio T)
          refine le_of_tendsto hc ?_
          filter_upwards [Ioo_mem_nhdsLT h0] with t ht
          exact hbefore t ht.1.le ht.2 i
    -- just after `T` all functions are still below the barrier
    have hafter : ∀ᶠ t in nhds T, ∀ i, f i t < B i := Filter.eventually_all.mpr fun i =>
      (hderiv i T ⟨hT0, hTS⟩).continuousAt.eventually_lt continuousAt_const (hstrict T ⟨hT0, hTS⟩ hTG i)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hafter
    obtain ⟨t, ht, htδ⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right T hδ)
    have hTt : T ≤ t := csInf_le hbdd ht
    obtain ⟨-, i, hi⟩ := ht
    have h1 := hball (y := t) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith) i
    linarith
  exact hlin s hs (hall hs)

end RandomFieldIsing
