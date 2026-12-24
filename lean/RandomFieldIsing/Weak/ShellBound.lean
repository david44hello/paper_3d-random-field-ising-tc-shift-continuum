-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Patches
public import RandomFieldIsing.Weak.Mean

/-!
# A shell of patches

`stateRange_le_shell`: the range on a set inside a shell is bounded by the sum of the ranges on the patches of
the shell, for every field (paper, (8)).
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β ε K : ℝ}

/-- The first bound of `exists_odds_bounds`. -/
def ShellOdds (β K₀ C : ℝ) : Prop :=
  ∀ (x z : Site) (a L v d : ℕ) (B T : Finset Site), 1 ≤ a → a ≤ L → 1 ≤ d → K₀ * d < L →
    3 * L ≤ v → v ≤ 4 * L → B ⊆ closedCube x a → dist z x = v → T ⊆ closedCube z d →
    OddsBound β B T (C * (avg β L / √(avg β a * avg β d)))

/-- The second bound of `exists_odds_bounds`. -/
def FarOdds (β c : ℝ) : Prop :=
  ∀ (x : Site) (L : ℕ) (B S : Finset Site), 1 ≤ L → B ⊆ closedCube x L →
    (∀ y ∈ S, 3 * (L : ℝ) ≤ dist y x) → OddsBound β B S c

theorem inside_not_mem_shell {x y : Site} {v : ℕ} (hy : y ∈ sphere x v) :
    y ∉ {u : Site | dist u x < v} := by
  rw [mem_sphere] at hy
  simp [hy]

theorem dependsOn_mono_set {F : (Site → Bool) → ℝ} {S T : Set Site} (hST : S ⊆ T)
    (hF : DependsOn F S) : DependsOn F T := fun _ _ h => hF fun x hx => h x (hST hx)

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus hA

/-- (3.4): the range on a set of radius `a ≤ L` against the ranges on the patches of a shell of
radius between `3 L` and `4 L`. -/
theorem stateRange_le_shell {K₀ C c : ℝ} (hC : 0 < C) (hshell : ShellOdds β K₀ C)
    (hfar : FarOdds β c) (g : Site → ℝ) {x : Site} {a L d v : ℕ} (ha : 1 ≤ a) (haL : a ≤ L) (hd : 1 ≤ d)
    (hdL : K₀ * d < L) (hdL' : d ≤ L) (h3 : 3 * L ≤ v) (h4 : v ≤ 4 * L) {B : Finset Site}
    (hB : B ⊆ closedCube x a) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) :
    stateRange β g B F
      ≤ 2 * Real.exp c * Real.exp (C * K) * C * (avg β L / √(avg β a * avg β d))
        * ∑ k ∈ shellKeys x d v, stateRange β g (shellPatch x d v k) F := by
  have hL : 1 ≤ L := ha.trans haL
  have hAa := avg_pos hβ ha
  have hAd := avg_pos hβ hd
  have hAL := avg_pos hβ hL
  have hK := hA.K_pos hβ
  set b : ℝ := C * (avg β L / √(avg β a * avg β d)) with hb
  have hb0 : 0 ≤ b := by positivity
  have hbK : b ≤ C * K := by
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hAa hAd))]
    have h1 := hA.avg_le hβ ha haL
    have h2 := hA.avg_le hβ hd hdL'
    have h5 : avg β L / K ≤ √(avg β a * avg β d) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc avg β L ^ 2 = avg β L * avg β L := sq _
        _ ≤ K * avg β a * (K * avg β d) := mul_le_mul h1 h2 hAL.le (by positivity)
        _ = avg β a * avg β d * K ^ 2 := by ring
    rw [div_le_iff₀ hK] at h5
    linarith
  have hexp : Real.exp b - 1 ≤ b * Real.exp (C * K) := by
    have h1 : Real.exp b - 1 ≤ b * Real.exp b := by
      have h2 := Real.add_one_le_exp (-b)
      have h3 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos b]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbK) hb0)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hv3 : 3 * (L : ℝ) ≤ v := by exact_mod_cast h3
  have hv4 : (v : ℝ) ≤ 4 * L := by exact_mod_cast h4
  have haL' : (a : ℝ) ≤ L := by exact_mod_cast haL
  have hreveal := stateRange_le_reveal hβ hplus g (B := B) (S := sphere x v)
    (I := {u : Site | dist u x < v})
    (fun y hy => by
      have := mem_closedCube.mp (hB hy)
      show dist y x < v
      linarith)
    (fun y hy => inside_not_mem_shell hy) (fun u hu w huw => ball_boundary hu huw)
    (shellKeys x d v) (shellPatch x d v) (fun k _ => patch_subset_sphere x d v k)
    (fun y hy => exists_mem_patch d hy) (b := fun _ => b) (c := c) (fun _ _ => hb0)
    (fun k hk => hshell x (patchCentre x d v k) a L v d B (shellPatch x d v k) ha haL hd hdL h3 h4 hB
      (dist_patchCentre hk) (patch_subset_closedCube hd hk))
    (hfar x L B (sphere x v) hL (hB.trans (closedCube_mono x haL)) fun y hy => by
      rw [mem_sphere.mp hy]; exact hv3)
    hF.continuous hmono (dependsOn_mono_set (fun y hy => ?_) hdep)
  · refine hreveal.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_
      (stateRange_nonneg hβ hplus _ _ hF.continuous hmono)
    calc 2 * (Real.exp c * (Real.exp b - 1)) ≤ 2 * (Real.exp c * (b * Real.exp (C * K))) := by
          gcongr
      _ = _ := by rw [hb]; ring
  · intro hy'
    refine hy (mem_coe.mpr (mem_closedCube.mpr ?_))
    have : dist y x < v := hy'
    push_cast
    linarith

end State

end RandomFieldIsing
