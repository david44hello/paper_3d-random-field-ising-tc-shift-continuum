-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Shell
public import RandomFieldIsing.Lattice.Averages

/-!
# Sums of powers of the averages over a cube
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-! ### Counting -/

/-- A sphere of radius `j ≥ 1` has at most `26 j²` sites. -/
theorem card_sphere_le (z : Site) {j : ℕ} (hj : 1 ≤ j) : ((sphere z j).card : ℝ) ≤ 26 * (j : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hsub : sphere z (k + 1) ⊆ closedCube z (k + 1) \ closedCube z k := fun y hy => by
    rw [mem_sphere] at hy
    rw [Finset.mem_sdiff, mem_closedCube, mem_closedCube, hy]
    push_cast
    exact ⟨le_rfl, fun h => by linarith⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (closedCube_mono z (Nat.le_succ k)), card_closedCube,
    card_closedCube] at h1
  have h2 : (sphere z (k + 1)).card ≤ 26 * (k + 1) ^ 2 := by
    have h3 : (2 * (k + 1) + 1) ^ 3 = (2 * k + 1) ^ 3 + (24 * k ^ 2 + 48 * k + 26) := by ring
    rw [h3, Nat.add_sub_cancel_left] at h1
    nlinarith
  exact_mod_cast h2

/-- A sum over the sites between two cubes, sphere by sphere. -/
theorem sum_shells (z : Site) (d l : ℕ) (f : Site → ℝ) :
    ∑ x ∈ closedCube z l \ closedCube z d, f x = ∑ j ∈ Finset.Ioc d l, ∑ x ∈ sphere z j, f x := by
  classical
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    obtain ⟨n, hn⟩ := exists_nat_dist x z
    simp only [Finset.mem_sdiff, mem_closedCube, Finset.mem_biUnion, Finset.mem_Ioc, mem_sphere, hn,
      Nat.cast_le, Nat.cast_inj, not_le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨n, ⟨h2, h1⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨h2, h1⟩
  · intro v _ w _ hvw
    refine Finset.disjoint_left.mpr fun y hy hy' => hvw ?_
    have := (mem_sphere.mp hy).symm.trans (mem_sphere.mp hy')
    exact_mod_cast this

/-- The sum of `j^(s-1)` for `0 < s ≤ 1`. -/
theorem sum_rpow_sub_one_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (s - 1) ≤ (n : ℝ) ^ s / s := by
  induction n with
  | zero => simp [Real.zero_rpow hs.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hp : 0 < ((n : ℝ) + 1) ^ s := Real.rpow_pos_of_pos hn s
    have h1 : ((n : ℝ) / (n + 1)) ^ s ≤ 1 - s / (n + 1) := by
      have h0 : -1 ≤ -1 / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ hn]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h := rpow_one_add_le_one_add_mul_self h0 hs.le hs1
      have e : 1 + -1 / ((n : ℝ) + 1) = n / (n + 1) := by field_simp; ring
      rw [e] at h
      exact h.trans_eq (by ring)
    rw [Real.div_rpow (Nat.cast_nonneg n) hn.le, div_le_iff₀ hp] at h1
    push_cast
    rw [Real.rpow_sub_one hn.ne']
    have h3 : (n : ℝ) ^ s / s + ((n : ℝ) + 1) ^ s / (n + 1) ≤ ((n : ℝ) + 1) ^ s / s := by
      rw [le_div_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
      calc (n : ℝ) ^ s + ((n : ℝ) + 1) ^ s / (n + 1) * s
          ≤ (1 - s / (n + 1)) * ((n : ℝ) + 1) ^ s + ((n : ℝ) + 1) ^ s / (n + 1) * s :=
            add_le_add h1 le_rfl
        _ = ((n : ℝ) + 1) ^ s := by field_simp; ring
    linarith

/-! ### The growth of the averages -/

/-- The upper bound in (7.12) with an exponent strictly between `1` and `3/2` and a constant at least one. -/
theorem exists_strict_growth {β : ℝ} (hβ : 0 ≤ β) (hratio : AverageRatioBound (stateCorr β)) :
    ∃ ξ C : ℝ, 0 < ξ ∧ ξ ≤ 1 / 2 ∧ 1 ≤ C ∧ ∀ r L : ℕ, 1 ≤ r → r ≤ L →
      avg β r ≤ C * ((L : ℝ) / r) ^ (3 / 2 - ξ) * avg β L := by
  obtain ⟨ε, ξ, c, C, -, hξ, -, h⟩ := hratio
  refine ⟨min ξ (1 / 2), max C 1, lt_min hξ (by norm_num), min_le_right _ _, le_max_right _ _,
    fun r L hr hL => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hAL := avg_pos hβ (hr.trans hL)
  have h1 := (h r L hr hL).2
  have hq : (1 : ℝ) ≤ (L : ℝ) / r := by
    rw [le_div_iff₀ hr0, one_mul]
    exact_mod_cast hL
  rw [div_le_iff₀ hAL] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hAL.le)
  have h2 : ((L : ℝ) / r) ^ (3 / 2 - ξ) ≤ ((L : ℝ) / r) ^ (3 / 2 - min ξ (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hq (by have := min_le_left ξ (1 / 2); linarith)
  exact mul_le_mul (le_max_left _ _) h2 (by positivity) (le_trans zero_le_one (le_max_right _ _))

/-- The powers that meet in the sum over the spheres. -/
private theorem sphere_weight_eq {l j : ℝ} (hl : 0 < l) (hj : 0 < j) (ξ : ℝ) :
    j ^ 2 * ((l / j) ^ (3 / 2 - ξ)) ^ 2 = l ^ (3 - 2 * ξ) * j ^ (2 * ξ - 1) := by
  have h1 : ((l / j) ^ (3 / 2 - ξ)) ^ 2 = l ^ (3 - 2 * ξ) / j ^ (3 - 2 * ξ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.div_rpow hl.le hj.le]
    congr 1
    push_cast
    ring
  have h2 : j ^ (2 * ξ - 1) = j ^ 2 / j ^ (3 - 2 * ξ) := by
    rw [← Real.rpow_natCast j 2, ← Real.rpow_sub hj]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  ring

/-- **The sum of the squares of the pair function** (paper, second display of Section 2.1): it is at most a constant
times `l³ A_l²`, because the growth exponent in (7.12) is strictly below `3/2`. -/
theorem exists_sum_sq_pair_le {β : ℝ} (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 1 ≤ l →
      ∑ x ∈ cube l, stateCorr β 2 ![0, x] ^ 2 ≤ C * ((l : ℝ) ^ 3 * avg β l ^ 2) := by
  classical
  obtain ⟨ξ, C₁, hξ, hξ2, hC₁, hgrow⟩ := exists_strict_growth hβ hratio
  obtain ⟨c, C₂, -, hC₂⟩ := hpair
  refine ⟨C₁ ^ 2 + 26 * C₂ ^ 2 * C₁ ^ 2 / (2 * ξ), by positivity, fun l hl => ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hAl := avg_pos hβ hl
  have hcube : cube l = insert (0 : Site) (closedCube 0 l \ closedCube 0 0) := by
    ext x
    rw [mem_cube_iff_norm, Finset.mem_insert, Finset.mem_sdiff, mem_closedCube, mem_closedCube,
      dist_zero_right, Nat.cast_zero, norm_le_zero_iff]
    constructor
    · intro h
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
    · rintro (rfl | h)
      · simp
      · exact h.1
  have hnot : (0 : Site) ∉ closedCube 0 l \ closedCube 0 0 := fun h =>
    (Finset.mem_sdiff.mp h).2 (self_mem_closedCube 0 0)
  rw [hcube, Finset.sum_insert hnot, sum_shells, pair_self hβ]
  -- the centre
  have h0 : (1 : ℝ) ^ 2 ≤ C₁ ^ 2 * ((l : ℝ) ^ 3 * avg β l ^ 2) := by
    have h1 : 1 ≤ avg β 1 := by
      have := one_le_chi hβ 1
      rwa [chi_eq β le_rfl, Nat.cast_one, one_pow, one_mul] at this
    have h2 := hgrow 1 l le_rfl hl
    rw [Nat.cast_one, div_one] at h2
    have h3 : (l : ℝ) ^ (3 / 2 - ξ) ≤ (l : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
    have h4 : (1 : ℝ) ≤ C₁ * (l : ℝ) ^ (3 / 2 : ℝ) * avg β l :=
      (h1.trans h2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3 (by linarith)) hAl.le)
    have h5 : ((l : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (l : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, ← Real.rpow_natCast]
      norm_num
    calc (1 : ℝ) ^ 2 ≤ (C₁ * (l : ℝ) ^ (3 / 2 : ℝ) * avg β l) ^ 2 := pow_le_pow_left₀ zero_le_one h4 2
      _ = C₁ ^ 2 * ((l : ℝ) ^ 3 * avg β l ^ 2) := by rw [mul_pow, mul_pow, h5]; ring
  -- one sphere
  have hsph : ∀ j ∈ Finset.Icc 1 l, ∑ x ∈ sphere 0 j, stateCorr β 2 ![0, x] ^ 2
      ≤ 26 * C₂ ^ 2 * C₁ ^ 2 * avg β l ^ 2 * (l : ℝ) ^ (3 - 2 * ξ) * (j : ℝ) ^ (2 * ξ - 1) := by
    intro j hj
    obtain ⟨hj1, hjl⟩ := Finset.mem_Icc.mp hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hAj := avg_pos hβ hj1
    have h1 : ∀ x ∈ sphere 0 j, stateCorr β 2 ![0, x] ^ 2 ≤ (C₂ * avg β j) ^ 2 := fun x hx => by
      refine pow_le_pow_left₀ (stateCorr_nonneg hβ _) (hC₂ x j hj1 ?_).2 2
      rw [← dist_zero_right]
      exact mem_sphere.mp hx
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    have h2 : avg β j ^ 2 ≤ (C₁ * ((l : ℝ) / j) ^ (3 / 2 - ξ) * avg β l) ^ 2 :=
      pow_le_pow_left₀ hAj.le (hgrow j l hj1 hjl) 2
    calc ((sphere 0 j).card : ℝ) * (C₂ * avg β j) ^ 2
        ≤ 26 * (j : ℝ) ^ 2 * (C₂ ^ 2 * (C₁ * ((l : ℝ) / j) ^ (3 / 2 - ξ) * avg β l) ^ 2) := by
          rw [mul_pow C₂]
          exact mul_le_mul (card_sphere_le 0 hj1) (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
            (by positivity) (by positivity)
      _ = 26 * C₂ ^ 2 * C₁ ^ 2 * avg β l ^ 2 * ((j : ℝ) ^ 2 * (((l : ℝ) / j) ^ (3 / 2 - ξ)) ^ 2) := by
          ring
      _ = _ := by rw [sphere_weight_eq hl0 hj0]; ring
  have hsum := sum_rpow_sub_one_le (s := 2 * ξ) (by linarith) (by linarith) l
  have hpow : (l : ℝ) ^ (3 - 2 * ξ) * (l : ℝ) ^ (2 * ξ) = (l : ℝ) ^ 3 := by
    rw [← Real.rpow_add hl0, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hIoc : Finset.Ioc 0 l = Finset.Icc 1 l := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hIoc, add_mul]
  refine add_le_add h0 ((Finset.sum_le_sum hsph).trans ?_)
  rw [← Finset.mul_sum]
  calc 26 * C₂ ^ 2 * C₁ ^ 2 * avg β l ^ 2 * (l : ℝ) ^ (3 - 2 * ξ)
        * ∑ j ∈ Finset.Icc 1 l, (j : ℝ) ^ (2 * ξ - 1)
      ≤ 26 * C₂ ^ 2 * C₁ ^ 2 * avg β l ^ 2 * (l : ℝ) ^ (3 - 2 * ξ) * ((l : ℝ) ^ (2 * ξ) / (2 * ξ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 26 * C₂ ^ 2 * C₁ ^ 2 / (2 * ξ) * (((l : ℝ) ^ (3 - 2 * ξ) * (l : ℝ) ^ (2 * ξ)) * avg β l ^ 2) := by
        ring
    _ = _ := by rw [hpow]

/-- The square root of the average at a small radius, compared with the one at radius `d`. -/
private theorem sqrt_avg_min_le {β : ℝ} (hβ : 0 ≤ β) {ξ C : ℝ} (hξ : 0 < ξ) (hC : 1 ≤ C)
    (hgrow : ∀ r L : ℕ, 1 ≤ r → r ≤ L → avg β r ≤ C * ((L : ℝ) / r) ^ (3 / 2 - ξ) * avg β L)
    {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    √(avg β (min d m)) ≤ √C * √(avg β d) * ((d : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ ((1 / 4 : ℝ) - 1) + 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hAd := avg_pos hβ hd
  have hC0 : 0 ≤ C := by linarith
  have hsC : 1 ≤ √C := by rw [Real.one_le_sqrt]; exact hC
  have hw : 0 ≤ (d : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ ((1 / 4 : ℝ) - 1) := by positivity
  rcases le_total d m with h | h
  · rw [min_eq_left h]
    have h1 : 1 * √(avg β d) ≤ √C * √(avg β d) := mul_le_mul_of_nonneg_right hsC (Real.sqrt_nonneg _)
    nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg (avg β d))) hw]
  · rw [min_eq_right h]
    have hq : (1 : ℝ) ≤ (d : ℝ) / m := by
      rw [le_div_iff₀ hm0, one_mul]
      exact_mod_cast h
    have h1 : avg β m ≤ C * avg β d * (((d : ℝ) / m) ^ (3 / 4 : ℝ)) ^ 2 := by
      refine (hgrow m d hm h).trans ?_
      have h2 : ((d : ℝ) / m) ^ (3 / 2 - ξ) ≤ (((d : ℝ) / m) ^ (3 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (((d : ℝ) / m) ^ (3 / 4 : ℝ)), ← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hq (by push_cast; linarith)
      calc C * ((d : ℝ) / m) ^ (3 / 2 - ξ) * avg β d
          ≤ C * (((d : ℝ) / m) ^ (3 / 4 : ℝ)) ^ 2 * avg β d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) hAd.le
        _ = _ := by ring
    have h3 : ((d : ℝ) / m) ^ (3 / 4 : ℝ) = (d : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ ((1 / 4 : ℝ) - 1) := by
      rw [Real.div_rpow hd0.le hm0.le, show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num,
        Real.rpow_neg hm0.le, div_eq_mul_inv]
    calc √(avg β m) ≤ √(C * avg β d * (((d : ℝ) / m) ^ (3 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √C * √(avg β d) * ((d : ℝ) / m) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC0, Real.sqrt_sq (by positivity)]
      _ ≤ _ := by
          rw [h3]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The sum over the sites outside a cube of radius `d`** of the square root of the average at the distance to
the cube, cut off at `d` (end of the proof of Lemma 2.2). -/
theorem exists_sum_sqrt_avg_le {β : ℝ} (hβ : 0 ≤ β) (hratio : AverageRatioBound (stateCorr β)) (H : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Site) (d : ℕ), 1 ≤ d →
      ∑ i ∈ closedCube z (H * d) \ closedCube z d, √(avg β (min d (⌊dist i z⌋₊ - d)))
        ≤ C * ((d : ℝ) ^ 3 * √(avg β d)) := by
  classical
  obtain ⟨ξ, C₁, hξ, -, hC₁, hgrow⟩ := exists_strict_growth hβ hratio
  refine ⟨26 * (H : ℝ) ^ 2 * √C₁ * (4 * (H : ℝ) ^ (1 / 4 : ℝ) + H) + 1, by positivity,
    fun z d hd => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set φ : ℕ → ℝ := fun m => (d : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ ((1 / 4 : ℝ) - 1) + 1 with hφ
  have hφ0 : ∀ m, 0 ≤ φ m := fun m => by rw [hφ]; positivity
  set W : ℝ := 26 * ((H : ℝ) * d) ^ 2 * (√C₁ * √(avg β d)) with hW
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  rw [sum_shells]
  have hsph : ∀ j ∈ Finset.Ioc d (H * d), ∑ i ∈ sphere z j, √(avg β (min d (⌊dist i z⌋₊ - d)))
      ≤ W * φ (j - d) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.mp hj
    have h1 : ∀ i ∈ sphere z j, √(avg β (min d (⌊dist i z⌋₊ - d))) ≤ √C₁ * √(avg β d) * φ (j - d) := by
      intro i hi
      rw [mem_sphere.mp hi, Nat.floor_natCast]
      exact sqrt_avg_min_le hβ hξ hC₁ hgrow hd (by omega)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, hW, mul_assoc (26 * ((H : ℝ) * d) ^ 2)]
    refine mul_le_mul_of_nonneg_right ((card_sphere_le z (by omega)).trans ?_)
      (mul_nonneg (by positivity) (hφ0 _))
    have h2 : (j : ℝ) ≤ H * d := by exact_mod_cast hj2
    gcongr
  have hre : ∑ j ∈ Finset.Ioc d (H * d), φ (j - d) ≤ ∑ m ∈ Finset.Icc 1 (H * d), φ m := by
    rw [← Finset.sum_image (f := φ) (s := Finset.Ioc d (H * d)) (g := fun j => j - d)
      (fun a ha b hb hab => by
        have ha' := Finset.mem_Ioc.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hb)
        have hab' : a - d = b - d := hab
        omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => hφ0 m
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    have := Finset.mem_Ioc.mp hj
    exact Finset.mem_Icc.mpr (by omega)
  have hsum : ∑ m ∈ Finset.Icc 1 (H * d), φ m ≤ (4 * (H : ℝ) ^ (1 / 4 : ℝ) + H) * d := by
    rw [hφ]
    simp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      Nat.add_sub_cancel]
    have h1 := sum_rpow_sub_one_le (s := 1 / 4) (by norm_num) (by norm_num) (H * d)
    have h2 : (d : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) = d := by
      rw [← Real.rpow_add hd0]
      norm_num
    calc (d : ℝ) ^ (3 / 4 : ℝ) * ∑ m ∈ Finset.Icc 1 (H * d), (m : ℝ) ^ ((1 / 4 : ℝ) - 1)
          + ((H * d : ℕ) : ℝ)
        ≤ (d : ℝ) ^ (3 / 4 : ℝ) * (((H * d : ℕ) : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) + ((H * d : ℕ) : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) le_rfl
      _ = 4 * (H : ℝ) ^ (1 / 4 : ℝ) * ((d : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) + H * d := by
          push_cast
          rw [Real.mul_rpow (Nat.cast_nonneg H) hd0.le]
          ring
      _ = _ := by rw [h2]; ring
  calc ∑ j ∈ Finset.Ioc d (H * d), ∑ i ∈ sphere z j, √(avg β (min d (⌊dist i z⌋₊ - d)))
      ≤ ∑ j ∈ Finset.Ioc d (H * d), W * φ (j - d) := Finset.sum_le_sum hsph
    _ = W * ∑ j ∈ Finset.Ioc d (H * d), φ (j - d) := (Finset.mul_sum _ _ _).symm
    _ ≤ W * ((4 * (H : ℝ) ^ (1 / 4 : ℝ) + H) * d) := mul_le_mul_of_nonneg_left (hre.trans hsum) hW0
    _ = 26 * (H : ℝ) ^ 2 * √C₁ * (4 * (H : ℝ) ^ (1 / 4 : ℝ) + H) * ((d : ℝ) ^ 3 * √(avg β d)) := by
        rw [hW]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end RandomFieldIsing
