-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.ShiftBound

/-!
# The directions of the shifts

For a set `D` of one or two coordinates there are a reflection and a translation that belong to the direction with the
coordinates `D` and satisfy the shift bound.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace RandomFieldIsing

variable {β : ℝ}

/-- The sum of the coordinates in `D`. -/
def height (D : Finset (Fin 3)) (z : Site) : ℤ := ∑ c ∈ D, z c

theorem height_sub (D : Finset (Fin 3)) (u w : Site) : height D (u - w) = height D u - height D w := by
  simp [height, Finset.sum_sub_distrib]

theorem abs_height_le {D : Finset (Fin 3)} (hD : D.card ≤ 2) (z : Site) :
    |(height D z : ℝ)| ≤ 2 * ‖z‖ := by
  have h1 : |(height D z : ℝ)| ≤ ∑ c ∈ D, |(z c : ℝ)| := by
    rw [height]
    push_cast
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ c ∈ D, |(z c : ℝ)| ≤ ∑ _c ∈ D, ‖z‖ := Finset.sum_le_sum fun c _ => by
    rw [← Int.norm_eq_abs]
    exact norm_le_pi_norm z c
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg z)))

/-- A reflection `θ` and a translation `v` that belong to the direction with the coordinates `D`. -/
structure IsDirection (β : ℝ) (D : Finset (Fin 3)) (θ : Site → Site) (v : Site) : Prop where
  shift : ∀ h, IsShiftReflection β h θ v {z | 0 ≤ height D z}
  height_reflect : ∀ z, height D (θ z) = -height D z
  norm_le : ∀ u w, ‖θ u - θ w‖ ≤ ‖u - w‖
  step : ∀ c, v c = if c ∈ D then 1 else 0

theorem IsDirection.le_norm {D : Finset (Fin 3)} {θ : Site → Site} {v : Site}
    (hθ : IsDirection β D θ v) (u w : Site) : ‖u - w‖ ≤ ‖θ u - θ w‖ := by
  have h := hθ.norm_le (θ u) (θ w)
  rwa [(hθ.shift 0).involutive u, (hθ.shift 0).involutive w] at h

theorem exists_direction (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {D : Finset (Fin 3)} (hne : D.Nonempty) (hD : D.card ≤ 2) :
    ∃ θ v, IsDirection β D θ v := by
  have hcases : D.card = 1 ∨ D.card = 2 := by
    have := hne.card_pos
    omega
  rcases hcases with h | h
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h
    have hheight : ∀ z, height {c} z = z c := fun z => Finset.sum_singleton _ _
    refine ⟨coordReflect c, Pi.single c 1, fun h => ?_, fun z => ?_, fun u w => ?_, fun d => ?_⟩
    · simp only [hheight]
      exact isShiftReflection_coord hβ hplus h c
    · simp [hheight, coordReflect]
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun d => ?_
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (u - w) d)
      by_cases hd : d = c
      · simp only [Pi.sub_apply, coordReflect, hd, if_true]
        rw [neg_sub_neg, norm_sub_rev]
      · simp only [Pi.sub_apply, coordReflect, hd, if_false]
    · by_cases hd : d = c
      · subst hd; simp
      · simp [hd]
  · obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp h
    have hheight : ∀ z, height {c, d} z = z c + z d := fun z => Finset.sum_pair hcd
    refine ⟨swapNegReflect c d, Pi.single c 1 + Pi.single d 1, fun h => ?_, fun z => ?_,
      fun u w => ?_, fun e => ?_⟩
    · simp only [hheight]
      exact isShiftReflection_add hβ hplus h hcd
    · simp only [hheight, swapNegReflect, if_true, hcd.symm, if_false]
      ring
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => ?_
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (u - w) (Equiv.swap c d e))
      have h1 := abs_swapNegReflect_sub hcd u w e
      rw [Int.norm_eq_abs, Int.norm_eq_abs, Pi.sub_apply, Pi.sub_apply]
      exact_mod_cast h1
    · by_cases h1 : e = c
      · subst h1
        simp [hcd]
      · by_cases h2 : e = d
        · subst h2
          simp [hcd]
        · simp [h1, h2]

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c, 0 < c ∧ ∀ i, c ≤ f i := by
  have h : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c ≤ f i := eventually_all.mpr fun i =>
    eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds (hf i)).mono fun _ h => h.le)
  obtain ⟨c, hc, hc0⟩ := (h.and eventually_mem_nhdsWithin).exists
  exact ⟨c, hc0, hc⟩

end RandomFieldIsing
