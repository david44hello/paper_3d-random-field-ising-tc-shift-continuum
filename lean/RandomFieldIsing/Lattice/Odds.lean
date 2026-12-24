-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.Averages

/-!
# Conditional odds across a shell

The three printed bounds of `ConditionalOdds`, put into the form that the shell estimate (3.4)
needs: for a set in a cube of radius `a ≤ L` and a patch of radius `d` on a shell of radius between
`3 L` and `4 L`, the logarithm of the odds is at most a constant times `A_L / √(A_a A_d)`, for all
`a ≤ L`.  For a set of radius at most `L` and any set outside radius `3 L` it is bounded.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β ε K : ℝ}

theorem logOdds_comm (μ : Measure (Site → Bool)) (B D : Finset Site) (τ : Site → Bool) :
    logOdds μ B D τ = logOdds μ D B τ := by
  rw [logOdds, logOdds, Finset.union_comm, mul_comm]

theorem disjoint_of_dist {B D : Finset Site} {x : Site} {a b : ℝ} (hB : ∀ y ∈ B, dist y x ≤ a)
    (hD : ∀ y ∈ D, b ≤ dist y x) (hab : a < b) : Disjoint B D :=
  Finset.disjoint_left.mpr fun y hy hy' => by linarith [hB y hy, hD y hy']

/-- **Odds across a shell.** -/
theorem exists_odds_bounds (hA : AvgBounds β ε K) (hβ : 0 ≤ β)
    (hodds : ConditionalOdds β (avg β)) : ∃ K₀ C c : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ 0 ≤ c ∧
    (∀ (x z : Site) (a L v d : ℕ) (B T : Finset Site), 1 ≤ a → a ≤ L → 1 ≤ d → K₀ * d < L →
      3 * L ≤ v → v ≤ 4 * L → B ⊆ closedCube x a → dist z x = v → T ⊆ closedCube z d →
      OddsBound β B T (C * (avg β L / √(avg β a * avg β d)))) ∧
    ∀ (x : Site) (L : ℕ) (B S : Finset Site), 1 ≤ L → B ⊆ closedCube x L →
      (∀ y ∈ S, 3 * (L : ℝ) ≤ dist y x) → OddsBound β B S c := by
  obtain ⟨K₁, C₁, h₁⟩ := hodds.exterior
  obtain ⟨K₂, C₂, h₂⟩ := hodds.two_cubes
  obtain ⟨C₃, h₃⟩ := hodds.bounded_ratio 2 2 two_pos two_pos
  have hK := hA.K_pos hβ
  set K₀ := max 1 (max K₁ K₂) with hK₀
  have hK₀1 : 1 ≤ K₀ := le_max_left _ _
  have hK₁ : K₁ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : K₂ ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K₀, max C₂ 0 * K + max C₁ 0 * (K * K₀) + 1, max C₃ 0, hK₀1, by positivity,
    le_max_right _ _, ?_, ?_⟩
  · intro x z a L v d B T ha haL hd hdL hv3 hv4 hB hz hT Λ T' g τ hT' hBΛ hTΛ
    have hL : 1 ≤ L := ha.trans haL
    have hv : 1 ≤ v := by omega
    have hAa := avg_pos hβ ha
    have hAd := avg_pos hβ hd
    have hAL := avg_pos hβ hL
    have hAv := avg_pos hβ hv
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have haL' : (a : ℝ) ≤ L := by exact_mod_cast haL
    have hv3' : 3 * (L : ℝ) ≤ v := by exact_mod_cast hv3
    have hdL' : (d : ℝ) < L := lt_of_le_of_lt (by nlinarith) hdL
    have hs : 0 < √(avg β a * avg β d) := Real.sqrt_pos.mpr (mul_pos hAa hAd)
    have hBx : ∀ b ∈ B, dist b x ≤ a := fun b hb => mem_closedCube.mp (hB hb)
    have hTz : ∀ y ∈ T', dist y z ≤ d := fun y hy => mem_closedCube.mp (hT (hT' hy))
    have hBz : ∀ b ∈ B, ((2 * L : ℕ) : ℝ) ≤ dist b z := fun b hb => by
      have := dist_triangle_left z x b
      rw [hz] at this
      push_cast
      linarith [hBx b hb]
    have hdisj : Disjoint B T' := by
      refine (disjoint_of_dist (x := z) hTz hBz ?_).symm
      push_cast
      linarith
    have hq : 0 ≤ avg β L / √(avg β a * avg β d) := by positivity
    rcases lt_or_ge (K₀ * a) v with hcase | hcase
    · -- both sets are small
      have hbound := h₂ Λ B T' g τ hBΛ hTΛ hdisj x z a d v ha hd
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK₂ ha0.le) hcase)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK₂ hd0.le) (by linarith))
        (by rw [dist_comm, hz]) hBx hTz
      have h1 : C₂ * avg β v / √(avg β a * avg β d)
          ≤ max C₂ 0 * K * (avg β L / √(avg β a * avg β d)) := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hs.le
        calc C₂ * avg β v ≤ max C₂ 0 * avg β v :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hAv.le
          _ ≤ max C₂ 0 * (K * avg β L) :=
              mul_le_mul_of_nonneg_left (hA.avg_le hβ hL (by omega)) (le_max_right _ _)
          _ = max C₂ 0 * K * avg β L := by ring
      refine hbound.trans (h1.trans (mul_le_mul_of_nonneg_right ?_ hq))
      have : 0 ≤ max C₁ 0 * (K * K₀) := by positivity
      linarith
    · -- `a` is comparable to `L`
      have hbound := h₁ Λ T' B g τ hTΛ hBΛ hdisj.symm z d (2 * L) hd (by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK₁ hd0.le) ?_
        push_cast
        linarith) hTz hBz
      rw [logOdds_comm] at hbound
      have hratio : avg β a ≤ K * K₀ ^ 2 * avg β L := by
        refine (hA.growth a L ha haL).trans (mul_le_mul_of_nonneg_right ?_ hAL.le)
        refine mul_le_mul_of_nonneg_left ?_ hK.le
        have hLa : (L : ℝ) / a ≤ K₀ := by
          rw [div_le_iff₀ ha0]; linarith
        have hLa1 : 1 ≤ (L : ℝ) / a := by rw [le_div_iff₀ ha0, one_mul]; exact haL'
        calc ((L : ℝ) / a) ^ (3 / 2 : ℝ) ≤ ((L : ℝ) / a) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hLa1 (by norm_num)
          _ = ((L : ℝ) / a) ^ 2 := by norm_cast
          _ ≤ K₀ ^ 2 := by gcongr
      have h2L := hA.avg_le hβ hL (by omega : L ≤ 2 * L)
      have h1 : C₁ * √(avg β (2 * L) / avg β d)
          ≤ max C₁ 0 * (K * K₀) * (avg β L / √(avg β a * avg β d)) := by
        have h3 : √(avg β (2 * L) / avg β d) ≤ K * K₀ * (avg β L / √(avg β a * avg β d)) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [mul_pow, div_pow, Real.sq_sqrt (mul_pos hAa hAd).le, div_le_iff₀ hAd]
          have h4 : (K * K₀) ^ 2 * (avg β L ^ 2 / (avg β a * avg β d)) * avg β d
              = (K * K₀) ^ 2 * avg β L ^ 2 / avg β a := by field_simp
          rw [h4, le_div_iff₀ hAa]
          calc avg β (2 * L) * avg β a ≤ K * avg β L * (K * K₀ ^ 2 * avg β L) :=
                mul_le_mul h2L hratio hAa.le (by positivity)
            _ = (K * K₀) ^ 2 * avg β L ^ 2 := by ring
        calc C₁ * √(avg β (2 * L) / avg β d) ≤ max C₁ 0 * √(avg β (2 * L) / avg β d) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
          _ ≤ max C₁ 0 * (K * K₀ * (avg β L / √(avg β a * avg β d))) :=
              mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
          _ = _ := by ring
      refine hbound.trans (h1.trans (mul_le_mul_of_nonneg_right ?_ hq))
      have : 0 ≤ max C₂ 0 * K := by positivity
      linarith
  · intro x L B S hL hB hS Λ S' g τ hS' hBΛ hSΛ
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hBx : ∀ b ∈ B, dist b x ≤ L := fun b hb => mem_closedCube.mp (hB hb)
    have hSx : ∀ y ∈ S', 3 * (L : ℝ) ≤ dist y x := fun y hy => hS y (hS' hy)
    refine (h₃ Λ B S' g τ hBΛ hSΛ (disjoint_of_dist hBx hSx (by linarith)) L hL
      (fun b hb b' hb' => ?_) fun b hb y hy => ?_).trans (le_max_left _ _)
    · have := dist_triangle_right b b' x
      linarith [hBx b hb, hBx b' hb']
    · have := dist_triangle_left y x b
      linarith [hBx b hb, hSx y hy]

end RandomFieldIsing
