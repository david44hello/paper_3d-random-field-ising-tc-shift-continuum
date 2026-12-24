-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Bounds

/-!
# Sums of the profile `√(A_l)` over the distance to a boundary
-/

@[expose] public section

namespace RandomFieldIsing

variable {β e K : ℝ}

/-- The sum of `√(A_l)` over the radii up to `r`. -/
theorem exists_sum_sqrt_le (hA : CriticalBounds β e K) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
    ∑ l ∈ Finset.Icc 1 r, √(avg β l) ≤ C * (r * √(avg β r)) := by
  have hK := hA.K_pos hA.nonneg
  refine ⟨4 * √K, by positivity, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hAr := avg_pos hA.nonneg hr
  have hterm : ∀ l ∈ Finset.Icc 1 r, √(avg β l)
      ≤ √K * √(avg β r) * (r : ℝ) ^ (3 / 4 : ℝ) * (l : ℝ) ^ ((1 / 4 : ℝ) - 1) := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
    have h1 : ((r : ℝ) / l) ^ (3 / 2 : ℝ) = (((r : ℝ) / l) ^ (3 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (((r : ℝ) / l) ^ (3 / 4 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : ((r : ℝ) / l) ^ (3 / 4 : ℝ) = (r : ℝ) ^ (3 / 4 : ℝ) * (l : ℝ) ^ ((1 / 4 : ℝ) - 1) := by
      rw [Real.div_rpow hr0.le hl0.le, show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num,
        Real.rpow_neg hl0.le, div_eq_mul_inv]
    calc √(avg β l) ≤ √(K * avg β r * (((r : ℝ) / l) ^ (3 / 4 : ℝ)) ^ 2) := by
          refine Real.sqrt_le_sqrt ((hA.growth l r hl1 hl2).trans (le_of_eq ?_))
          rw [h1]
          ring
      _ = √K * √(avg β r) * ((r : ℝ) / l) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK.le, Real.sqrt_sq (by positivity)]
      _ = _ := by rw [h3]; ring
  have hpow : (r : ℝ) ^ (3 / 4 : ℝ) * (r : ℝ) ^ (1 / 4 : ℝ) = r := by
    rw [← Real.rpow_add hr0]
    norm_num
  calc ∑ l ∈ Finset.Icc 1 r, √(avg β l)
      ≤ ∑ l ∈ Finset.Icc 1 r, √K * √(avg β r) * (r : ℝ) ^ (3 / 4 : ℝ) * (l : ℝ) ^ ((1 / 4 : ℝ) - 1) :=
        Finset.sum_le_sum hterm
    _ = √K * √(avg β r) * (r : ℝ) ^ (3 / 4 : ℝ) * ∑ l ∈ Finset.Icc 1 r, (l : ℝ) ^ ((1 / 4 : ℝ) - 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ √K * √(avg β r) * (r : ℝ) ^ (3 / 4 : ℝ) * ((r : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_sub_one_le (s := 1 / 4) (by norm_num) (by norm_num) r) (by positivity)
    _ = 4 * √K * √(avg β r) * ((r : ℝ) ^ (3 / 4 : ℝ) * (r : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = _ := by rw [hpow]; ring

/-- The distance to the inner boundary of a shell runs through each value once. -/
private theorem sum_inner_le (a b : ℕ) :
    ∑ j ∈ Finset.Ioc a b, √(avg β (max 1 (j - a))) ≤ ∑ l ∈ Finset.Icc 1 b, √(avg β l) := by
  have h1 : ∑ j ∈ Finset.Ioc a b, √(avg β (max 1 (j - a)))
      = ∑ l ∈ (Finset.Ioc a b).image fun j => j - a, √(avg β (max 1 l)) := by
    rw [Finset.sum_image fun x hx y hy hxy => ?_]
    have hx' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hy)
    have hxy' : x - a = y - a := hxy
    omega
  rw [h1]
  have h2 : ∑ l ∈ Finset.Icc 1 b, √(avg β l) = ∑ l ∈ Finset.Icc 1 b, √(avg β (max 1 l)) :=
    Finset.sum_congr rfl fun l hl => by rw [max_eq_right (Finset.mem_Icc.mp hl).1]
  rw [h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Real.sqrt_nonneg _
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
  have := Finset.mem_Ioc.mp hj
  exact Finset.mem_Icc.mpr (by omega)

/-- The distance to the outer boundary of a shell runs through each value once. -/
private theorem sum_outer_le (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∑ j ∈ Finset.Ioc a b, √(avg β (max 1 (b - j))) ≤ 2 * ∑ l ∈ Finset.Icc 1 b, √(avg β l) := by
  have h1 : ∑ j ∈ Finset.Ioc a b, √(avg β (max 1 (b - j)))
      = ∑ l ∈ (Finset.Ioc a b).image fun j => b - j, √(avg β (max 1 l)) := by
    rw [Finset.sum_image fun x hx y hy hxy => ?_]
    have hx' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hy)
    have hxy' : b - x = b - y := hxy
    omega
  have h2 : ∑ l ∈ Finset.Icc 1 b, √(avg β l) = ∑ l ∈ Finset.Icc 1 b, √(avg β (max 1 l)) :=
    Finset.sum_congr rfl fun l hl => by rw [max_eq_right (Finset.mem_Icc.mp hl).1]
  have h3 : √(avg β 1) ≤ ∑ l ∈ Finset.Icc 1 b, √(avg β l) :=
    Finset.single_le_sum (f := fun l => √(avg β l)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_Icc.mpr ⟨le_rfl, hb⟩)
  rw [h1]
  calc ∑ l ∈ (Finset.Ioc a b).image fun j => b - j, √(avg β (max 1 l))
      ≤ ∑ l ∈ insert 0 (Finset.Icc 1 b), √(avg β (max 1 l)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Real.sqrt_nonneg _
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        have := Finset.mem_Ioc.mp hj
        rw [Finset.mem_insert, Finset.mem_Icc]
        omega
    _ = √(avg β 1) + ∑ l ∈ Finset.Icc 1 b, √(avg β l) := by
        rw [Finset.sum_insert (by simp), ← h2]
        rfl
    _ ≤ _ := by linarith

/-- A radial function over a shell. -/
private theorem sum_shell_le (a b : ℕ) (φ : ℕ → ℝ) (hφ : ∀ j, 0 ≤ φ j) :
    ∑ x ∈ closedCube 0 b \ closedCube 0 a, φ ⌊‖x‖⌋₊ ≤ 26 * (b : ℝ) ^ 2 * ∑ j ∈ Finset.Ioc a b, φ j := by
  rw [sum_shells, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.mp hj
  have h1 : ∀ x ∈ sphere (0 : Site) j, φ ⌊‖x‖⌋₊ = φ j := fun x hx => by
    rw [← dist_zero_right, mem_sphere.mp hx, Nat.floor_natCast]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((card_sphere_le 0 (by omega)).trans ?_) (hφ j)
  have h2 : (j : ℝ) ≤ b := by exact_mod_cast hj2
  gcongr

/-- The boundary profile of a cube of radius `r` against the pair function from its centre. -/
theorem exists_sum_profile_mul_pair_le (hA : CriticalBounds β e K) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
    ∑ x ∈ cube r, √(avg β (max 1 (r - ⌊‖x‖⌋₊))) * stateCorr β 2 ![0, x] ≤ C * (chi β r * √(avg β r)) := by
  classical
  have hK := hA.K_pos hA.nonneg
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sum_sqrt_le hA
  refine ⟨2 * K + 4 * K ^ 4 * (52 * C₁), by positivity, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hAr := avg_pos hA.nonneg hr
  set ψ : ℕ → ℝ := fun j => √(avg β (max 1 (r - j))) with hψ
  have hψ0 : ∀ j, 0 ≤ ψ j := fun j => Real.sqrt_nonneg _
  have hcube : cube r = closedCube 0 r := by
    ext x
    rw [mem_cube_iff_norm, mem_closedCube, dist_zero_right]
  have hterm : ∀ x ∈ cube r, ψ ⌊‖x‖⌋₊ * stateCorr β 2 ![0, x]
      ≤ 2 * K * √(avg β r) * stateCorr β 2 ![0, x]
        + 4 * K ^ 4 * avg β r * (if x ∈ closedCube 0 0 then 0 else ψ ⌊‖x‖⌋₊) := by
    intro x hx
    have hG := stateCorr_nonneg hA.nonneg ![0, x]
    obtain ⟨j, hj⟩ := exists_nat_dist x 0
    rw [dist_zero_right] at hj
    have hjr : j ≤ r := by
      have := mem_cube_iff_norm.mp hx
      rw [hj] at this
      exact_mod_cast this
    rw [hj, Nat.floor_natCast]
    have hite : 0 ≤ (if x ∈ closedCube 0 0 then 0 else ψ j) := by
      split_ifs
      · exact le_rfl
      · exact hψ0 j
    by_cases h2 : 2 * j ≤ r
    · have h3 : ψ j ≤ K * (2 : ℕ) * √(avg β r) :=
        hA.sqrt_avg_le (le_max_left _ _) (max_le hr (Nat.sub_le r j)) (by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 hG
      push_cast at h4
      have h5 : 0 ≤ 4 * K ^ 4 * avg β r * (if x ∈ closedCube 0 0 then 0 else ψ j) :=
        mul_nonneg (by positivity) hite
      linarith
    · have hj1 : 1 ≤ j := by omega
      have h0 : x ∉ closedCube 0 0 := by
        rw [mem_closedCube, dist_zero_right, hj, Nat.cast_le]
        omega
      rw [if_neg h0]
      have h3 : √(avg β j) ≤ K * (2 : ℕ) * √(avg β r) := hA.sqrt_avg_le hj1 hjr (by omega)
      have h4 : avg β j ≤ 4 * K ^ 2 * avg β r := by
        calc avg β j = √(avg β j) ^ 2 := (Real.sq_sqrt (avg_pos hA.nonneg hj1).le).symm
          _ ≤ (K * (2 : ℕ) * √(avg β r)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
          _ = _ := by rw [mul_pow, Real.sq_sqrt hAr.le]; push_cast; ring
      have h5 : stateCorr β 2 ![0, x] ≤ 4 * K ^ 4 * avg β r := by
        refine (hA.pair_far_le hA.nonneg hj1 (le_of_eq hj.symm)).trans ?_
        calc K ^ 2 * avg β j ≤ K ^ 2 * (4 * K ^ 2 * avg β r) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by ring
      have h6 := mul_le_mul_of_nonneg_left h5 (hψ0 j)
      have h7 : 0 ≤ 2 * K * √(avg β r) * stateCorr β 2 ![0, x] := mul_nonneg (by positivity) hG
      linarith
  have hshell : ∑ x ∈ cube r, (if x ∈ closedCube 0 0 then 0 else ψ ⌊‖x‖⌋₊)
      ≤ 26 * (r : ℝ) ^ 2 * (2 * (C₁ * (r * √(avg β r)))) := by
    rw [hcube, ← Finset.sum_filter_add_sum_filter_not (closedCube 0 r) (fun x => x ∈ closedCube (0 : Site) 0),
      Finset.sum_eq_zero fun x hx => if_pos (Finset.mem_filter.mp hx).2, zero_add,
      Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_filter.mp hx).2, Finset.filter_notMem_eq_sdiff]
    refine (sum_shell_le 0 r ψ hψ0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (sum_outer_le 0 hr).trans (mul_le_mul_of_nonneg_left (h₁ r hr) zero_le_two)
  calc _ ≤ ∑ x ∈ cube r, (2 * K * √(avg β r) * stateCorr β 2 ![0, x]
        + 4 * K ^ 4 * avg β r * (if x ∈ closedCube 0 0 then 0 else ψ ⌊‖x‖⌋₊)) := Finset.sum_le_sum hterm
    _ = 2 * K * √(avg β r) * chi β r
        + 4 * K ^ 4 * avg β r * ∑ x ∈ cube r, (if x ∈ closedCube 0 0 then 0 else ψ ⌊‖x‖⌋₊) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, chi]
    _ ≤ 2 * K * √(avg β r) * chi β r
        + 4 * K ^ 4 * avg β r * (26 * (r : ℝ) ^ 2 * (2 * (C₁ * (r * √(avg β r))))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hshell (by positivity))
    _ = _ := by rw [chi_eq β hr]; ring

/-- The two profiles of a shell between the radii `a` and `b`, whose width is a fixed fraction of `b`. -/
theorem exists_sum_two_profiles_le (hA : CriticalBounds β e K) (q : ℕ) (hq : 1 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ a b : ℕ, a < b → b ≤ q * (b - a) →
      ∑ x ∈ closedCube 0 b \ closedCube 0 a,
        √(avg β (max 1 (⌊‖x‖⌋₊ - a))) * √(avg β (max 1 (b - ⌊‖x‖⌋₊))) ≤ C * chi β b := by
  have hK := hA.K_pos hA.nonneg
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sum_sqrt_le hA
  refine ⟨156 * (K * q * C₁), by positivity, fun a b hab hb => ?_⟩
  have hb1 : 1 ≤ b := by omega
  have hAb := avg_pos hA.nonneg hb1
  set ψ : ℕ → ℝ := fun j => √(avg β (max 1 (j - a))) with hψ
  set φ : ℕ → ℝ := fun j => √(avg β (max 1 (b - j))) with hφ
  have hψ0 : ∀ j, 0 ≤ ψ j := fun j => Real.sqrt_nonneg _
  have hφ0 : ∀ j, 0 ≤ φ j := fun j => Real.sqrt_nonneg _
  set T : ℝ := K * (2 * q : ℕ) * √(avg β b) with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hterm : ∀ x ∈ closedCube (0 : Site) b \ closedCube 0 a, ψ ⌊‖x‖⌋₊ * φ ⌊‖x‖⌋₊
      ≤ T * (ψ ⌊‖x‖⌋₊ + φ ⌊‖x‖⌋₊) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨j, hj⟩ := exists_nat_dist x 0
    rw [mem_closedCube, hj, Nat.cast_le] at hx1 hx2
    rw [dist_zero_right] at hj
    rw [hj, Nat.floor_natCast]
    have hψj := hψ0 j
    have hφj := hφ0 j
    rcases le_total (b - a) (2 * (j - a)) with h | h
    · have h2 : ψ j ≤ T := hA.sqrt_avg_le (le_max_left _ _) (max_le hb1 (by omega)) (by
        calc b ≤ q * (b - a) := hb
          _ ≤ q * (2 * (j - a)) := Nat.mul_le_mul_left q h
          _ = 2 * q * (j - a) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _))
      nlinarith [mul_nonneg hT0 hψj, mul_le_mul_of_nonneg_right h2 hφj]
    · have h2 : φ j ≤ T := hA.sqrt_avg_le (le_max_left _ _) (max_le hb1 (by omega)) (by
        calc b ≤ q * (b - a) := hb
          _ ≤ q * (2 * (b - j)) := Nat.mul_le_mul_left q (by omega)
          _ = 2 * q * (b - j) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _))
      nlinarith [mul_nonneg hT0 hφj, mul_le_mul_of_nonneg_left h2 hψj]
  have hsum := h₁ b hb1
  calc _ ≤ ∑ x ∈ closedCube (0 : Site) b \ closedCube 0 a, T * (ψ ⌊‖x‖⌋₊ + φ ⌊‖x‖⌋₊) := Finset.sum_le_sum hterm
    _ = T * (∑ x ∈ closedCube (0 : Site) b \ closedCube 0 a, ψ ⌊‖x‖⌋₊
        + ∑ x ∈ closedCube (0 : Site) b \ closedCube 0 a, φ ⌊‖x‖⌋₊) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ T * (26 * (b : ℝ) ^ 2 * (C₁ * (b * √(avg β b))) + 26 * (b : ℝ) ^ 2 * (2 * (C₁ * (b * √(avg β b))))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hT0
        · exact (sum_shell_le a b ψ hψ0).trans
            (mul_le_mul_of_nonneg_left ((sum_inner_le a b).trans hsum) (by positivity))
        · exact (sum_shell_le a b φ hφ0).trans (mul_le_mul_of_nonneg_left
            ((sum_outer_le a hb1).trans (mul_le_mul_of_nonneg_left hsum zero_le_two)) (by positivity))
    _ = 156 * (K * q * C₁) * ((b : ℝ) ^ 3 * √(avg β b) ^ 2) := by rw [hT]; push_cast; ring
    _ = _ := by rw [Real.sq_sqrt hAb.le, chi_eq β hb1]

end RandomFieldIsing
