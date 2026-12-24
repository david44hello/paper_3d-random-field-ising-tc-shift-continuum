-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Geometry
public import RandomFieldIsing.Lattice.LocalLimit
public import RandomFieldIsing.Lattice.DingSongSun

/-!
# The influence of a distant boundary
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

theorem boundaryField_neg (β : ℝ) (D : Finset Site) (v : Site) :
    boundaryField β D (fun _ => -1) v = -boundaryField β D (fun _ => 1) v := by
  simp only [boundaryField, Finset.sum_neg_distrib, mul_neg]

theorem openCube_succ (n : ℕ) : openCube 0 (n + 1) = cube n := by
  ext y
  rw [mem_openCube, mem_cube]
  refine forall_congr' fun i => ?_
  rw [Pi.zero_apply, abs_le]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> omega
  · rintro ⟨h1, h2⟩; constructor <;> omega

/-- Spins outside a cube exert no field on the sites of a smaller cube. -/
theorem boundaryField_openCube (β : ℝ) {r s : ℕ} (h : r < s) (τ : Site → ℝ) {y : Site}
    (hy : y ∈ openCube 0 r) : boundaryField β (openCube 0 s) τ y = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [openCube_succ]
  exact boundaryField_interior β (by omega) τ hy

theorem influence_eq (β : ℝ) (g : Site → ℝ) (r : ℕ) : influence β g r
    = boxMean β (openCube 0 r) (fun x => g x + boundaryField β (openCube 0 r) (fun _ => 1) x) 0
      - boxMean β (openCube 0 r) (fun x => g x - boundaryField β (openCube 0 r) (fun _ => 1) x) 0 := by
  simp only [influence, boundaryField_neg, sub_eq_add_neg]

/-- The influence of a distant boundary is nonnegative and does not increase with the distance. -/
theorem influence_antitone {β : ℝ} (hβ : 0 ≤ β) (g : Site → ℝ) :
    (∀ r, 1 ≤ r → 0 ≤ influence β g r) ∧ ∀ r s, 1 ≤ r → r ≤ s → influence β g s ≤ influence β g r := by
  constructor
  · intro r hr
    rw [influence_eq, sub_nonneg]
    refine boxMean_mono hβ _ (fun y _ => ?_) (self_mem_openCube 0 hr)
    have := boundaryField_nonneg hβ (openCube 0 r) y
    linarith
  · intro r s hr hrs
    rcases hrs.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hsub : openCube 0 r ⊆ openCube 0 s := fun y hy => mem_openCube.mpr fun i => by
      have := mem_openCube.mp hy i
      rw [Pi.zero_apply] at this ⊢
      constructor <;> omega
    rw [influence_eq, influence_eq]
    have h1 := boxMean_le_plus hβ hr hsub
      fun x => g x + boundaryField β (openCube 0 s) (fun _ => 1) x
    have h2 := minus_le_boxMean hβ hr hsub
      fun x => g x - boundaryField β (openCube 0 s) (fun _ => 1) x
    have e1 : boxMean β (openCube 0 r) (fun y => g (0 + y)
        + boundaryField β (openCube 0 s) (fun _ => 1) (0 + y)
        + boundaryField β (openCube 0 r) (fun _ => 1) y) 0
        = boxMean β (openCube 0 r) (fun x => g x + boundaryField β (openCube 0 r) (fun _ => 1) x) 0 :=
      boxExpect_congr_field β (fun y hy => by
        rw [zero_add, boundaryField_openCube β hlt _ hy, add_zero]) _
    have e2 : boxMean β (openCube 0 r) (fun y => g (0 + y)
        - boundaryField β (openCube 0 s) (fun _ => 1) (0 + y)
        - boundaryField β (openCube 0 r) (fun _ => 1) y) 0
        = boxMean β (openCube 0 r) (fun x => g x - boundaryField β (openCube 0 r) (fun _ => 1) x) 0 :=
      boxExpect_congr_field β (fun y hy => by
        rw [zero_add, boundaryField_openCube β hlt _ hy, sub_zero]) _
    rw [e1] at h1
    rw [e2] at h2
    linarith

/-- The inequality of Ding, Song and Sun: the influence is largest without a field. -/
theorem influence_le_plusMean {β : ℝ} (hβ : 0 ≤ β) (g : Site → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    influence β g r ≤ 2 * plusMean β r := by
  have h0 : (0 : Site) ∈ openCube 0 r := self_mem_openCube 0 hr
  have h := dingSongSunComparison (openCube 0 r) (fun u v => coupling β u v)
    (fun u v => coupling_comm β u v) (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ u v)
    (fun u => g u) (fun u => boundaryField β (openCube 0 r) (fun _ => 1) u)
    (fun u => boundaryField_nonneg hβ _ _) ⟨0, h0⟩
  rw [spinMean_neg] at h
  rw [influence_eq, plusMean, boxMean_of_mem _ _ h0, boxMean_of_mem _ _ h0, boxMean_of_mem _ _ h0]
  linarith

theorem influence_zero_field (β : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    influence β (fun _ => 0) r = 2 * plusMean β r := by
  have h0 : (0 : Site) ∈ openCube 0 r := self_mem_openCube 0 hr
  rw [influence_eq, plusMean, boxMean_of_mem _ _ h0, boxMean_of_mem _ _ h0, boxMean_of_mem _ _ h0]
  simp only [zero_add, zero_sub]
  rw [spinMean_neg]
  ring

/-- Below the critical coupling the plus mean tends to zero. -/
theorem tendsto_plusMean_of_lt {β : ℝ} (hβ : 0 ≤ β) (hlt : β < criticalCoupling) :
    Tendsto (plusMean β) atTop (𝓝 0) := by
  obtain ⟨hnn, hanti⟩ := influence_antitone hβ fun _ => 0
  have hnn' : ∀ r, 1 ≤ r → 0 ≤ plusMean β r := fun r hr => by
    have := hnn r hr
    rw [influence_zero_field β hr] at this
    linarith
  have hanti' : ∀ r s, 1 ≤ r → r ≤ s → plusMean β s ≤ plusMean β r := fun r s hr hrs => by
    have := hanti r s hr hrs
    rw [influence_zero_field β hr, influence_zero_field β (hr.trans hrs)] at this
    linarith
  have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ ∃ c > 0, ∀ r, c ≤ plusMean β r} := ⟨0, fun _ h => h.1⟩
  have hnot := notMem_of_lt_csInf hlt hbdd
  rw [Metric.tendsto_atTop]
  intro c hc
  obtain ⟨r, hr⟩ : ∃ r, plusMean β r < c := by
    by_contra hne
    push Not at hne
    exact hnot ⟨hβ, c, hc, hne⟩
  refine ⟨max r 1, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := (le_max_right _ _).trans hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn' s hs1)]
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · rw [plusMean_zero] at hr
    exact ((abs_le.mp (abs_boxMean_le_one β _ _ 0)).2).trans_lt hr
  · exact (hanti' r s hr1 ((le_max_left _ _).trans hs)).trans_lt hr

/-- Below the critical coupling the influence of the boundary tends to zero in every field, by the
inequality of Ding, Song and Sun. -/
theorem tendsto_influence_of_lt {β : ℝ} (hβ : 0 ≤ β) (hlt : β < criticalCoupling) (g : Site → ℝ) :
    Tendsto (fun r => influence β g r) atTop (𝓝 0) := by
  have h := (tendsto_plusMean_of_lt hβ hlt).const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with r hr using (influence_antitone hβ g).1 r hr
  · filter_upwards [eventually_ge_atTop 1] with r hr using influence_le_plusMean hβ g hr

end RandomFieldIsing
