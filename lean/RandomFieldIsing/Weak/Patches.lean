-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Shell

/-!
# Patches of a cubic shell

The shell of radius `v` about a site is cut by a grid of cells of side `d`.  Every patch lies in a
cube of radius `d` about one of its sites.  Two counts are needed: the number of patches of a shell,
and the number of patches of all shells whose centre is near a given site.
-/

@[expose] public section

open Finset

namespace RandomFieldIsing

/-- The cell of a site in the grid of side `d` with corner `x`. -/
def cellKey (x : Site) (d : ℕ) (y : Site) : Site := fun i => (y i - x i) / (d : ℤ)

/-- The cells that meet the shell. -/
noncomputable def shellKeys (x : Site) (d v : ℕ) : Finset Site := (sphere x v).image (cellKey x d)

/-- The part of the shell in the cell `k`. -/
noncomputable def shellPatch (x : Site) (d v : ℕ) (k : Site) : Finset Site := (sphere x v).filter fun y => cellKey x d y = k

open scoped Classical in
/-- A site of the patch. -/
noncomputable def patchCentre (x : Site) (d v : ℕ) (k : Site) : Site :=
  if h : (shellPatch x d v k).Nonempty then h.choose else x

private theorem patches_mem_closedCube_iff {x y : Site} {r : ℕ} :
    y ∈ closedCube x r ↔ ∀ i, |y i - x i| ≤ (r : ℤ) := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h i
    rcases h i with ⟨hl, hu⟩
    exact abs_le.mpr ⟨by omega, by omega⟩
  · intro h i
    rcases abs_le.mp (h i) with ⟨hl, hu⟩
    exact ⟨by omega, by omega⟩

theorem patchCentre_mem {x : Site} {d v : ℕ} {k : Site} (hk : k ∈ shellKeys x d v) :
    patchCentre x d v k ∈ shellPatch x d v k := by
  classical
  rcases Finset.mem_image.mp hk with ⟨y, hy, hyk⟩
  have hp : (shellPatch x d v k).Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨hy, hyk⟩⟩
  simpa only [patchCentre, dif_pos hp] using hp.choose_spec

theorem dist_patchCentre {x : Site} {d v : ℕ} {k : Site} (hk : k ∈ shellKeys x d v) :
    dist (patchCentre x d v k) x = v := by
  exact mem_sphere.mp (Finset.mem_filter.mp (patchCentre_mem hk)).1

theorem patch_subset_sphere (x : Site) (d v : ℕ) (k : Site) : shellPatch x d v k ⊆ sphere x v := by
  intro y hy
  exact (Finset.mem_filter.mp hy).1

theorem exists_mem_patch {x : Site} (d : ℕ) {v : ℕ} {y : Site} (hy : y ∈ sphere x v) :
    ∃ k ∈ shellKeys x d v, y ∈ shellPatch x d v k := by
  refine ⟨cellKey x d y, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  · exact Finset.mem_filter.mpr ⟨hy, rfl⟩

private theorem patches_abs_sub_le_of_ediv_eq {a b m : ℤ} (hm : 0 < m)
    (h : a / m = b / m) : |a - b| ≤ m := by
  have ha_lo : a / m * m ≤ a := Int.ediv_mul_le _ (by omega)
  have ha_hi : a < (a / m + 1) * m := Int.lt_ediv_add_one_mul_self _ hm
  have hb_lo : b / m * m ≤ b := Int.ediv_mul_le _ (by omega)
  have hb_hi : b < (b / m + 1) * m := Int.lt_ediv_add_one_mul_self _ hm
  rw [h] at ha_lo ha_hi
  apply abs_le.mpr
  constructor <;> nlinarith

theorem patch_subset_closedCube {x : Site} {d v : ℕ} (hd : 1 ≤ d) {k : Site}
    (hk : k ∈ shellKeys x d v) : shellPatch x d v k ⊆ closedCube (patchCentre x d v k) d := by
  intro y hy
  have hykey : cellKey x d y = k := (Finset.mem_filter.mp hy).2
  have hckey : cellKey x d (patchCentre x d v k) = k :=
    (Finset.mem_filter.mp (patchCentre_mem hk)).2
  apply patches_mem_closedCube_iff.mpr
  intro i
  have hq :
      (y i - x i) / (d : ℤ) =
        (patchCentre x d v k i - x i) / (d : ℤ) :=
    congrFun (hykey.trans hckey.symm) i
  have hd' : 0 < (d : ℤ) := by omega
  have hbound := patches_abs_sub_le_of_ediv_eq hd' hq
  have hcancel :
      (y i - x i) - (patchCentre x d v k i - x i) =
        y i - patchCentre x d v k i := by
    ring
  rwa [hcancel] at hbound

private theorem patches_ediv_mono {a b m : ℤ} (hm : 0 < m) (hab : a ≤ b) :
    a / m ≤ b / m := by
  have ha : a / m * m ≤ a := Int.ediv_mul_le _ (by omega)
  have hb : b < (b / m + 1) * m := Int.lt_ediv_add_one_mul_self _ hm
  by_contra h
  have hq : b / m + 1 ≤ a / m := by omega
  have hmul := mul_le_mul_of_nonneg_right hq hm.le
  omega

private theorem patches_card_quotient_interval_le (a : ℤ) {d r : ℕ}
    (hd : 1 ≤ d) (hr : d ≤ r) :
    ((Finset.Icc ((a - (r : ℤ)) / (d : ℤ))
      ((a + (r : ℤ)) / (d : ℤ))).card : ℝ) ≤ 4 * (r : ℝ) / (d : ℝ) := by
  let l : ℤ := (a - (r : ℤ)) / (d : ℤ)
  let u : ℤ := (a + (r : ℤ)) / (d : ℤ)
  have hdZ : 0 < (d : ℤ) := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hdZ
  have hdr : (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlu : l ≤ u :=
    patches_ediv_mono hdZ (by omega)
  have hcardZ : ((Finset.Icc l u).card : ℤ) = u + 1 - l := by
    rw [Int.card_Icc]
    omega
  have hcardR : ((Finset.Icc l u).card : ℝ) = (u : ℝ) + 1 - (l : ℝ) := by
    exact_mod_cast hcardZ
  have huZ : u * (d : ℤ) ≤ a + (r : ℤ) :=
    Int.ediv_mul_le _ (by omega)
  have hlZ : a - (r : ℤ) < (l + 1) * (d : ℤ) :=
    Int.lt_ediv_add_one_mul_self _ hdZ
  have huR : (u : ℝ) * (d : ℝ) ≤ (a : ℝ) + (r : ℝ) := by
    exact_mod_cast huZ
  have hlR : (a : ℝ) - (r : ℝ) < ((l : ℝ) + 1) * (d : ℝ) := by
    exact_mod_cast hlZ
  change ((Finset.Icc l u).card : ℝ) ≤ 4 * (r : ℝ) / (d : ℝ)
  rw [hcardR]
  apply (le_div_iff₀ hdR).mpr
  nlinarith

private def patches_keyBox (a : Site) (d r : ℕ) : Finset Site :=
  Fintype.piFinset fun i =>
    Finset.Icc ((a i - (r : ℤ)) / (d : ℤ)) ((a i + (r : ℤ)) / (d : ℤ))

private theorem patches_card_keyBox_le (a : Site) {d r : ℕ}
    (hd : 1 ≤ d) (hr : d ≤ r) :
    ((patches_keyBox a d r).card : ℝ) ≤ (4 * (r : ℝ) / (d : ℝ)) ^ 3 := by
  unfold patches_keyBox
  rw [Fintype.card_piFinset]
  push_cast
  calc
    (∏ i : Fin 3,
        ((Finset.Icc ((a i - (r : ℤ)) / (d : ℤ))
          ((a i + (r : ℤ)) / (d : ℤ))).card : ℝ))
        ≤ ∏ _i : Fin 3, (4 * (r : ℝ) / (d : ℝ)) := by
          apply Finset.prod_le_prod₀
          · intro i hi
            positivity
          · intro i hi
            exact patches_card_quotient_interval_le (a i) hd hr
    _ = (4 * (r : ℝ) / (d : ℝ)) ^ 3 := by simp [div_pow]

private theorem patches_card_keys_near_le (s : Finset Site) (x z : Site) {d r : ℕ}
    (hd : 1 ≤ d) (hr : d ≤ r)
    (hs : ∀ k ∈ s, ∃ c : Site, cellKey x d c = k ∧ dist c z ≤ (r : ℝ)) :
    (s.card : ℝ) ≤ (4 * (r : ℝ) / (d : ℝ)) ^ 3 := by
  have hdZ : 0 < (d : ℤ) := by omega
  have hsub : s ⊆ patches_keyBox (z - x) d r := by
    intro k hk
    obtain ⟨c, hck, hc⟩ := hs k hk
    have hcoords := patches_mem_closedCube_iff.mp (mem_closedCube.mpr hc)
    rw [← hck]
    change cellKey x d c ∈ Fintype.piFinset
      (fun i : Fin 3 =>
        Finset.Icc (((z - x) i - (r : ℤ)) / (d : ℤ))
          (((z - x) i + (r : ℤ)) / (d : ℤ)))
    rw [Fintype.mem_piFinset]
    intro i
    apply Finset.mem_Icc.mpr
    change
      (z i - x i - (r : ℤ)) / (d : ℤ) ≤ (c i - x i) / (d : ℤ) ∧
        (c i - x i) / (d : ℤ) ≤ (z i - x i + (r : ℤ)) / (d : ℤ)
    rcases abs_le.mp (hcoords i) with ⟨hlo, hhi⟩
    constructor
    · exact patches_ediv_mono hdZ (by omega)
    · exact patches_ediv_mono hdZ (by omega)
  calc
    (s.card : ℝ) ≤ ((patches_keyBox (z - x) d r).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub)
    _ ≤ (4 * (r : ℝ) / (d : ℝ)) ^ 3 :=
      patches_card_keyBox_le (z - x) hd hr

/-- The number of patches of one shell. -/
theorem card_shellKeys_le {x : Site} {d v : ℕ} (hd : 1 ≤ d) (hdv : d ≤ v) :
    ((shellKeys x d v).card : ℝ) ≤ (4 * v / d) ^ 3 := by
  apply patches_card_keys_near_le (shellKeys x d v) x x hd hdv
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨c, hc, hck⟩
  exact ⟨c, hck, (mem_sphere.mp hc).le⟩

/-- The number of patches of all shells whose centre has distance at most `r` from a given site. -/
theorem sum_near_patches_le (x y : Site) {d r : ℕ} (hd : 1 ≤ d) (hr : d ≤ r) (radii : Finset ℕ) :
    ((∑ v ∈ radii, ((shellKeys x d v).filter fun k => dist y (patchCentre x d v k) ≤ r).card : ℕ) : ℝ)
      ≤ (2 * r + 1) * (4 * r / d) ^ 3 := by
  classical
  let near : ℕ → Finset Site := fun v =>
    (shellKeys x d v).filter fun k => dist y (patchCentre x d v k) ≤ (r : ℝ)
  let active : Finset ℕ := radii.filter fun v => (near v).Nonempty
  let M : ℝ := (4 * (r : ℝ) / (d : ℝ)) ^ 3
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hone (v : ℕ) : ((near v).card : ℝ) ≤ M := by
    apply patches_card_keys_near_le (near v) x y hd hr
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hks, hkc⟩
    refine ⟨patchCentre x d v k, (Finset.mem_filter.mp (patchCentre_mem hks)).2, ?_⟩
    calc
      dist (patchCentre x d v k) y = dist y (patchCentre x d v k) := dist_comm _ _
      _ ≤ (r : ℝ) := hkc
  have hcentre (v : ℕ) (hv : v ∈ active) :
      ∃ c : Site, dist c x = (v : ℝ) ∧ dist y c ≤ (r : ℝ) := by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hv).2
    rcases Finset.mem_filter.mp hk with ⟨hks, hkc⟩
    exact ⟨patchCentre x d v k, dist_patchCentre hks, hkc⟩
  have hspan {v w : ℕ} (hv : v ∈ active) (hw : w ∈ active) :
      v ≤ w + 2 * r := by
    obtain ⟨c, hcx, hyc⟩ := hcentre v hv
    obtain ⟨e, hex, hye⟩ := hcentre w hw
    have hcy : dist c y ≤ (r : ℝ) := by
      simpa only [dist_comm] using hyc
    have ht : dist c x ≤ dist c y + (dist y e + dist e x) := by
      linarith [dist_triangle c y x, dist_triangle y e x]
    rw [hcx, hex] at ht
    have hvw : (v : ℝ) ≤ (w : ℝ) + 2 * (r : ℝ) := by
      linarith
    exact_mod_cast hvw
  have hactive_card : active.card ≤ 2 * r + 1 := by
    by_cases ha : active.Nonempty
    · let v₀ : ℕ := active.min' ha
      have hv₀ : v₀ ∈ active := Finset.min'_mem active ha
      have hsub : active ⊆ Finset.Icc v₀ (v₀ + 2 * r) := by
        intro v hv
        apply Finset.mem_Icc.mpr
        exact ⟨Finset.min'_le active v hv, hspan hv hv₀⟩
      calc
        active.card ≤ (Finset.Icc v₀ (v₀ + 2 * r)).card :=
          Finset.card_le_card hsub
        _ = 2 * r + 1 := by
          rw [Nat.card_Icc]
          omega
    · have he : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
      simp [he]
  have hactive_cardR : (active.card : ℝ) ≤ 2 * (r : ℝ) + 1 := by
    exact_mod_cast hactive_card
  have hsum :
      (∑ v ∈ radii, ((near v).card : ℝ)) =
        ∑ v ∈ active, ((near v).card : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hnot
    have hn : ¬ (near v).Nonempty := by
      intro hn
      exact hnot (Finset.mem_filter.mpr ⟨hv, hn⟩)
    have he : near v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he]
  change ((∑ v ∈ radii, (near v).card : ℕ) : ℝ) ≤ (2 * (r : ℝ) + 1) * M
  push_cast
  rw [hsum]
  calc
    (∑ v ∈ active, ((near v).card : ℝ)) ≤ ∑ _v ∈ active, M := by
      apply Finset.sum_le_sum
      intro v hv
      exact hone v
    _ = (active.card : ℝ) * M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (r : ℝ) + 1) * M :=
      mul_le_mul_of_nonneg_right hactive_cardR hM

end RandomFieldIsing
