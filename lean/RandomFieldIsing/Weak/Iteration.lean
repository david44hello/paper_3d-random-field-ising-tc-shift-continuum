-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.MeanShell

/-!
# Iteration of the contraction

* `meanRange_cube_le`: paper, (9), the mean range on a cube of radius `8 L` against the mean ranges on cubes of
  radius `L` with centres at distance `24 L`.
* `meanRange_decay`: after `k` steps the mean range on a set is at most `2 ^ (-k)` times a bound for the mean ranges
  on cubes of radius `L` far from the support (paper, (15)).
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (ν : Measure ℝ) [IsProbabilityMeasure ν]

include hβ hplus

/-- Paper, (7), for the means. -/
theorem meanRange_cube_le {c : ℝ} (hc : 0 ≤ c) (hfar : FarOdds β c) (m a : Site → ℝ) (x : Site)
    {L : ℕ} (hL : 1 ≤ L) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (32 * L) : Finset Site) : Set Site)ᶜ) {Y : ℝ}
    (hY : ∀ z, dist z x = ((24 * L : ℕ) : ℝ) → meanRange β ν m a (closedCube z L) F ≤ Y) (hY0 : 0 ≤ Y) :
    meanRange β ν m a (closedCube x (8 * L)) F
      ≤ 96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) * Y := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hodds : ∀ S ⊆ sphere x (24 * L), OddsBound β (closedCube x (8 * L)) S c := fun S hS =>
    hfar x (8 * L) _ S (by omega) Subset.rfl fun y hy => by
      rw [mem_sphere.mp (hS hy)]; push_cast; linarith
  have hexp : 0 ≤ Real.exp c * (Real.exp c - 1) :=
    mul_nonneg (Real.exp_pos c).le (by linarith [Real.add_one_le_exp c])
  have hi : ∀ k ∈ shellKeys x L (24 * L), Integrable (fun g => 2 * (Real.exp c * (Real.exp c - 1))
      * stateRange β (mixedField m a g) (shellPatch x L (24 * L) k) F) (fieldLaw ν) := fun k _ =>
    (integrable_stateRange hβ hplus ν m a _ hF).const_mul _
  have h := integral_mono (integrable_stateRange hβ hplus ν m a (closedCube x (8 * L)) hF)
    (integrable_finsetSum _ hi) fun g => stateRange_le_reveal hβ hplus (mixedField m a g)
      (B := closedCube x (8 * L)) (S := sphere x (24 * L))
      (I := {u : Site | dist u x < ((24 * L : ℕ) : ℝ)})
      (fun y hy => by
        have := mem_closedCube.mp hy
        show dist y x < ((24 * L : ℕ) : ℝ)
        push_cast at this ⊢
        linarith)
      (fun y hy => inside_not_mem_shell hy) (fun u hu w huw => ball_boundary hu huw)
      (shellKeys x L (24 * L)) (shellPatch x L (24 * L)) (fun k _ => patch_subset_sphere x L _ k)
      (fun y hy => exists_mem_patch L hy) (b := fun _ => c) (c := c) (fun _ _ => hc)
      (fun k _ => hodds _ (patch_subset_sphere x L _ k)) (hodds _ Subset.rfl)
      hF.continuous hmono (dependsOn_mono_set (fun y hy hy' => by
        refine hy (mem_coe.mpr (mem_closedCube.mpr ?_))
        have : dist y x < ((24 * L : ℕ) : ℝ) := hy'
        push_cast at this ⊢
        linarith) hdep)
  rw [integral_finsetSum _ hi] at h
  refine h.trans ?_
  have hterm : ∀ k ∈ shellKeys x L (24 * L),
      ∫ g, 2 * (Real.exp c * (Real.exp c - 1)) * stateRange β (mixedField m a g)
          (shellPatch x L (24 * L) k) F ∂fieldLaw ν
        ≤ 2 * (Real.exp c * (Real.exp c - 1)) * Y := fun k hk => by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((meanRange_mono hβ hplus ν m a (patch_subset_closedCube hL hk)
      hF hmono).trans (hY _ (dist_patchCentre hk))) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_shellKeys_le (x := x) (d := L) (v := 24 * L) hL (by omega)
  have h96 : (4 * ((24 * L : ℕ) : ℝ) / L) ^ 3 = 96 ^ 3 := by
    push_cast
    congr 1
    field_simp
    norm_num
  rw [h96] at hcard
  rw [mul_assoc (96 ^ 3 : ℝ)]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- One step of the iteration. -/
theorem meanRange_step {c : ℝ} (hc : 0 ≤ c) (hfar : FarOdds β c) {η : ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hη : 0 ≤ η) (hηC : η * (96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 2)
    {m a : Site → ℝ} {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F) {x : Site}
    (hdep : DependsOn F ((closedCube x (32 * L) : Finset Site) : Set Site)ᶜ) {u : ℕ} {B : Finset Site}
    (hcontr : meanRange β ν m a B F
      ≤ η * √(avg β L / avg β u) * meanRange β ν m a (closedCube x (8 * L)) F) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ z, dist z x = ((24 * L : ℕ) : ℝ) → meanRange β ν m a (closedCube z L) F ≤ Y) :
    meanRange β ν m a B F ≤ 1 / 2 * √(avg β L / avg β u) * Y := by
  have h2 := meanRange_cube_le hβ hplus ν hc hfar m a x hL hF hmono hdep hY hY0
  have hs := Real.sqrt_nonneg (avg β L / avg β u)
  calc _ ≤ _ := hcontr
    _ ≤ η * √(avg β L / avg β u) * (96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) * Y) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = η * (96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) * (√(avg β L / avg β u) * Y) := by ring
    _ ≤ 1 / 2 * (√(avg β L / avg β u) * Y) := mul_le_mul_of_nonneg_right hηC (by positivity)
    _ = _ := by ring

/-- **The iteration** (paper, (15)).  `F` depends on the spins in `U`, `ρ` is the distance from `U` at which the mean
ranges on cubes of radius `L` are at most `Y`, and the fields within distance `24 (k + 1) L + 8 L` of `x` are
random. -/
theorem meanRange_decay {c : ℝ} (hc : 0 ≤ c) (hfar : FarOdds β c) {η ε : ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hη : 0 ≤ η) (hηC : η * (96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1)))) ≤ 1 / 2)
    (hcontr : ∀ (x : Site) (m a : Site → ℝ), (∀ y ∈ closedCube x (8 * L), m y = 0 ∧ a y = ε) →
      ∀ (u : ℕ) (B : Finset Site) (F : (Site → Bool) → ℝ), 1 ≤ u → u ≤ L →
      B ⊆ closedCube x u → IsLocal F → Monotone F →
      DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ →
      meanRange β ν m a B F
        ≤ η * √(avg β L / avg β u) * meanRange β ν m a (closedCube x (8 * L)) F)
    (m a : Site → ℝ) {F : (Site → Bool) → ℝ} (hmono : Monotone F) {U : Finset Site}
    (hU : DependsOn F (U : Set Site)) {ρ : ℝ} (hρ : 32 * (L : ℝ) < ρ) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : ∀ z, (∀ u ∈ U, ρ ≤ dist u z) → meanRange β ν m a (closedCube z L) F ≤ Y)
    (k : ℕ) {x : Site} (hx : ∀ u ∈ U, ρ + 24 * (k + 1) * L ≤ dist u x)
    (hfield : ∀ y, dist y x ≤ 24 * (k + 1) * L + 8 * L → m y = 0 ∧ a y = ε) {u : ℕ} (hu : 1 ≤ u)
    (huL : u ≤ L) {B : Finset Site} (hB : B ⊆ closedCube x u) :
    meanRange β ν m a B F ≤ √(avg β L / avg β u) * ((1 / 2) ^ (k + 1) * Y) := by
  have hF : IsLocal F := isLocal_of_dependsOn hU
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hdep : ∀ (n : ℝ), n ≤ 32 * L → ∀ x : Site, (∀ u ∈ U, ρ ≤ dist u x) → ∀ r : ℕ, (r : ℝ) = n →
      DependsOn F ((closedCube x r : Finset Site) : Set Site)ᶜ := fun n hn x hx r hr =>
    dependsOn_mono_set (fun u hu hmem => by
      have h1 := mem_closedCube.mp (mem_coe.mp hmem)
      have h2 := hx u hu
      rw [hr] at h1
      linarith) hU
  have hdep32 : ∀ x : Site, (∀ u ∈ U, ρ ≤ dist u x) →
      DependsOn F ((closedCube x (32 * L) : Finset Site) : Set Site)ᶜ := fun x hx =>
    hdep (32 * L) le_rfl x hx _ (by push_cast; ring)
  have hdep8 : ∀ x : Site, (∀ u ∈ U, ρ ≤ dist u x) →
      DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ := fun x hx =>
    hdep (8 * L) (by linarith) x hx _ (by push_cast; ring)
  have hstep : ∀ (z x : Site), dist z x = ((24 * L : ℕ) : ℝ) → ∀ r : ℝ,
      (∀ u ∈ U, r + 24 * L ≤ dist u x) → ∀ u ∈ U, r ≤ dist u z := fun z x hz r hr u hu => by
    have h1 := dist_triangle u z x
    rw [hz] at h1
    push_cast at h1
    linarith [hr u hu]
  have hnear : ∀ (x : Site) (j : ℕ), (∀ y, dist y x ≤ 24 * j * L + 8 * L → m y = 0 ∧ a y = ε) →
      ∀ y ∈ closedCube x (8 * L), m y = 0 ∧ a y = ε := fun x j h y hy => h y (by
    have h1 := mem_closedCube.mp hy
    push_cast at h1
    have h2 : 0 ≤ 24 * (j : ℝ) * L := by positivity
    linarith)
  have hcubes : ∀ (k : ℕ) (x : Site), (∀ u ∈ U, ρ + 24 * k * L ≤ dist u x) →
      (∀ y, dist y x ≤ 24 * k * L + 8 * L → m y = 0 ∧ a y = ε) →
      meanRange β ν m a (closedCube x L) F ≤ (1 / 2) ^ k * Y := by
    intro k
    induction k with
    | zero => intro x hx _; simpa using hY x (by simpa using hx)
    | succ k ih =>
      intro x hx hf
      have hx' : ∀ u ∈ U, ρ + 24 * k * L + 24 * L ≤ dist u x := fun u hu =>
        le_trans (le_of_eq (by push_cast; ring)) (hx u hu)
      have hxρ : ∀ u ∈ U, ρ ≤ dist u x := fun u hu =>
        le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL0.le]) (hx' u hu)
      have h1 := meanRange_step hβ hplus ν hc hfar hL hη hηC hF hmono (hdep32 x hxρ)
        (hcontr x m a (hnear x (k + 1) hf) L (closedCube x L) F hL le_rfl Subset.rfl hF hmono (hdep8 x hxρ))
        (Y := (1 / 2) ^ k * Y) (by positivity) fun z hz => ih z (hstep z x hz _ hx') fun y hy => hf y (by
          have h2 := dist_triangle y z x
          rw [hz] at h2
          push_cast at h2 ⊢
          linarith)
      rw [div_self (avg_pos hβ hL).ne', Real.sqrt_one, mul_one] at h1
      exact h1.trans (le_of_eq (by rw [pow_succ]; ring))
  have hx' : ∀ u ∈ U, ρ + 24 * k * L + 24 * L ≤ dist u x := fun u hu =>
    le_trans (le_of_eq (by ring)) (hx u hu)
  have hxρ : ∀ u ∈ U, ρ ≤ dist u x := fun u hu =>
    le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL0.le]) (hx' u hu)
  have h1 := meanRange_step hβ hplus ν hc hfar hL hη hηC hF hmono (hdep32 x hxρ)
    (hcontr x m a (hnear x (k + 1) (by push_cast; exact hfield)) u B F hu huL hB hF hmono (hdep8 x hxρ))
    (Y := (1 / 2) ^ k * Y) (by positivity) fun z hz => hcubes k z (hstep z x hz _ hx') fun y hy =>
      hfield y (by
        have h2 := dist_triangle y z x
        rw [hz] at h2
        push_cast at h2
        linarith)
  exact h1.trans (le_of_eq (by rw [pow_succ]; ring))

end State

end RandomFieldIsing
