-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.PlusNear

/-!
# The two local bounds on the model at a coupling `β` near the critical coupling `β₀`

All estimates of Section 2 use the coupling of the model only through the mean of a spin in a cube with plus boundary and
through the covariances of two spins.  `NearBounds β₀ β K M` compares both with the critical averages `A_r` and the
critical pair function up to the distance `M`.
-/

@[expose] public section

namespace RandomFieldIsing

/-- Bounds at the coupling `β` in terms of the critical model, for distances up to `M`. -/
structure NearBounds (β₀ β K : ℝ) (M : ℕ) : Prop where
  nonneg : 0 ≤ β
  one_le : 1 ≤ K
  plus_le : ∀ r : ℕ, 1 ≤ r → r ≤ M → plusMean β r ≤ K * √(avg β₀ r)
  cov_le : ∀ (Λ : Finset Site) (g : Site → ℝ) (x y : Site), dist x y ≤ M →
    boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y)) ≤ K * stateCorr β₀ 2 ![x, y]

variable {β₀ e K : ℝ}

/-- At the critical coupling the bounds hold at all distances. -/
theorem CriticalBounds.nearBounds (hA : CriticalBounds β₀ e K) (M : ℕ) : NearBounds β₀ β₀ K M :=
  ⟨hA.nonneg, hA.one_le, fun r hr _ => hA.plus_le r hr, fun Λ g x y _ =>
    (boxCov_spin_le hA.nonneg Λ g x y).trans
      (le_mul_of_one_le_left (stateCorr_nonneg hA.nonneg _) hA.one_le)⟩

/-- The covariance of two spins in a box in any field is at most the pair function of the free box without a field. -/
theorem boxCov_spin_le_boxPair {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (x y : Λ) :
    boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y)) ≤ boxPair β Λ x y := by
  have h := spin_cov_le (V := Λ) (fun u v => coupling β u v) (fun u v => coupling_comm β u v)
    (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ _ _) (fun u => g u) x y
  have h1 : boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y))
      = gibbsMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) (fun σ => spin (σ x) * spin (σ y))
        - spinMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) x
          * spinMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) y := by
    simp only [boxCov, boxExpect, spinMean, extend, x.2, y.2, dite_true, Subtype.coe_eta]
  rw [h1]
  exact h

theorem abs_boxMean_le_abs {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (k : Site → ℝ) {x : Site} (hx : x ∈ Λ) :
    |boxMean β Λ k x| ≤ boxMean β Λ (fun u => |k u|) x := by
  have h1 : boxMean β Λ (fun u => -|k u|) x = -boxMean β Λ (fun u => |k u|) x := by
    rw [boxMean_of_mem β _ hx, boxMean_of_mem β _ hx]
    exact spinMean_neg (fun u v : Λ => coupling β u v) (fun u => |k u|) ⟨x, hx⟩
  rw [abs_le, ← h1]
  exact ⟨boxMean_mono hβ Λ (fun u _ => neg_abs_le (k u)) hx, boxMean_mono hβ Λ (fun u _ => le_abs_self (k u)) hx⟩

/-- The pair function of a free box is at most the largest mean of the product in the part of the box inside `Q`, over
all assignments outside. -/
private theorem boxPair_le_of_conditional {β : ℝ} (Λ Q : Finset Site) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hxQ : x ∈ Q) (hyQ : y ∈ Q) {c : ℝ}
    (h : ∀ k : Site → ℝ, (∀ u, neighbours u ⊆ Q → u ∈ Q → k u = 0) →
      boxExpect β (Λ ∩ Q) k (fun σ => spin (σ x) * spin (σ y)) ≤ c) :
    boxPair β Λ ⟨x, hx⟩ ⟨y, hy⟩ ≤ c := by
  classical
  have hQ : Λ ∩ Q ⊆ Λ := Finset.inter_subset_left
  have hx1 : x ∈ Λ ∩ Q := Finset.mem_inter.mpr ⟨hx, hxQ⟩
  have hy1 : y ∈ Λ ∩ Q := Finset.mem_inter.mpr ⟨hy, hyQ⟩
  have h1 : boxPair β Λ ⟨x, hx⟩ ⟨y, hy⟩ = gibbsMean (fun u v : Λ => coupling β u v) (fun _ => 0) fun σ =>
      (fun ξ : {v : Λ // (v : Site) ∈ Λ ∩ Q} → Bool => (fun σ : Site → Bool => spin (σ x) * spin (σ y))
        (extend (Λ ∩ Q) fun q => ξ ⟨⟨q, hQ q.2⟩, q.2⟩)) fun v => σ v := by
    rw [boxPair]
    congr 1
    funext σ
    simp only [extend, hx1, hy1, dite_true]
  rw [h1]
  refine gibbsMean_le_of_conditional (fun v : Λ => (v : Site) ∈ Λ ∩ Q) (fun u v : Λ => coupling β u v)
    (fun u v => coupling_comm β u v) (fun _ => 0) (fun ξ => (fun σ : Site → Bool => spin (σ x) * spin (σ y))
      (extend (Λ ∩ Q) fun q => ξ ⟨⟨q, hQ q.2⟩, q.2⟩)) c fun η => ?_
  let k : Site → ℝ := fun u => ∑ v : {v : Λ // ¬ (v : Site) ∈ Λ ∩ Q}, coupling β u v * spin (η v)
  have h2 : inducedField (fun v : Λ => (v : Site) ∈ Λ ∩ Q) (fun u v : Λ => coupling β u v) (fun _ => 0) η
      = fun u : {v : Λ // (v : Site) ∈ Λ ∩ Q} => k u := funext fun u => by rw [inducedField, zero_add]
  rw [h2, gibbsMean_inside_eq β hQ k fun σ => spin (σ x) * spin (σ y)]
  refine h k fun u hu _ => Finset.sum_eq_zero fun v _ => ?_
  have h3 : ¬ Adjacent u v := fun h4 =>
    v.2 (Finset.mem_inter.mpr ⟨v.1.2, hu (mem_neighbours.mpr h4)⟩)
  rw [coupling, if_neg h3, zero_mul]

/-- **The bounds persist** at `β₀ + s`, if `s χ_{2M}` is small. -/
theorem exists_nearBounds (hA : CriticalBounds β₀ e K) : ∃ K' lam : ℝ, 1 ≤ K' ∧ 0 < lam ∧ ∀ (M : ℕ) (s : ℝ), 1 ≤ M →
    0 ≤ s → s * chi β₀ (2 * M) ≤ lam → NearBounds β₀ (β₀ + s) K' M := by
  classical
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hA1 := avg_pos hβ le_rfl
  obtain ⟨C₁, lam₁, hC₁, hlam₁, h₁⟩ := exists_plusMean_near hA
  obtain ⟨C₂, lam₂, hC₂, hlam₂, h₂⟩ := exists_boxPair_near hA
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = K ^ 2 + K * avg β₀ 1 := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = 1 + (C₂ * lam₂ * K + (C₁ * (K * 2)) ^ 2) * c₀ := ⟨_, rfl⟩
  have hC₃0 : 0 < C₃ := by rw [hC₃]; positivity
  refine ⟨C₁ + C₃, min lam₁ lam₂, by linarith, lt_min hlam₁ hlam₂, fun M s hM hs hsM => ?_⟩
  have hβs : 0 ≤ β₀ + s := by linarith
  have hplus := h₁ (2 * M) s (by omega) hs (hsM.trans (min_le_left _ _))
  have hAM := avg_pos hβ hM
  refine ⟨hβs, by linarith, fun r hr hrM => (hplus r hr (by omega)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)), fun Λ g x y hxy => ?_⟩
  have hG := stateCorr_nonneg hβ ![x, y]
  by_cases hx : x ∈ Λ
  swap
  · have h3 : boxCov (β₀ + s) Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y)) = 0 := by
      simp only [boxCov, boxExpect, extend, hx, dite_false]
      rw [show spin true = 1 by norm_num [spin]]
      simp only [one_mul, gibbsMean_const, sub_self]
    rw [h3]
    exact mul_nonneg (by linarith) hG
  by_cases hy : y ∈ Λ
  swap
  · have h3 : boxCov (β₀ + s) Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y)) = 0 := by
      simp only [boxCov, boxExpect, extend, hy, dite_false]
      rw [show spin true = 1 by norm_num [spin]]
      simp only [mul_one, gibbsMean_const, sub_self]
    rw [h3]
    exact mul_nonneg (by linarith) hG
  obtain ⟨n, hn⟩ := exists_nat_dist x y
  have hnM : n ≤ M := by rw [hn] at hxy; exact_mod_cast hxy
  have hpairM : avg β₀ M ≤ c₀ * stateCorr β₀ 2 ![x, y] := by
    rw [pair_eq_sub hβ, hc₀]
    refine hA.avg_le_pair hM ?_
    rw [← dist_eq_norm, dist_comm]
    exact hxy
  refine (boxCov_spin_le_boxPair hβs Λ g ⟨x, hx⟩ ⟨y, hy⟩).trans
    ((boxPair_le_of_conditional Λ (openCube x (2 * M)) hx hy (self_mem_openCube x (by omega)) ?_ fun k hk => ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith : C₃ ≤ C₁ + C₃) hG))
  · refine mem_openCube_of_dist ?_
    rw [dist_comm]
    refine hxy.trans_lt ?_
    exact_mod_cast (by omega : M < 2 * M)
  · have hxQ : x ∈ Λ ∩ openCube x (2 * M) := Finset.mem_inter.mpr ⟨hx, self_mem_openCube x (by omega)⟩
    have hyQ : y ∈ Λ ∩ openCube x (2 * M) := Finset.mem_inter.mpr ⟨hy, mem_openCube_of_dist (by
      rw [dist_comm]
      refine hxy.trans_lt ?_
      exact_mod_cast (by omega : M < 2 * M))⟩
    -- the field vanishes near both sites
    have hzero : ∀ u : Site, dist u x < 2 * M - 1 → k u = 0 := fun u hu => by
      refine hk u (fun w hw => mem_openCube_of_dist ?_) (mem_openCube_of_dist ?_)
      · have h3 := dist_le_dist_add_one (z := x) (mem_neighbours.mp hw)
        push_cast
        linarith
      · push_cast
        linarith
    have hprofile : ∀ (w : Site) (l : ℕ), w ∈ Λ ∩ openCube x (2 * M) → l ≤ 2 * M → M ≤ 2 * max 1 l →
        (∀ u ∈ openCube w l, k u = 0) →
        |boxMean (β₀ + s) (Λ ∩ openCube x (2 * M)) k w| ≤ C₁ * (K * 2) * √(avg β₀ M) := by
      intro w l hw hl hl2 hkw
      refine (abs_boxMean_le_abs hβs _ k hw).trans ((boxMean_le_profile hA hβs hC₁ hplus (fun u => abs_nonneg (k u)) hw hl
        fun u hu => by rw [hkw u hu, abs_zero]).trans ?_)
      have h3 := hA.sqrt_avg_le_mul hM (le_max_left 1 l) (by norm_num : 1 ≤ 2) hl2
      push_cast at h3
      calc C₁ * √(avg β₀ (max 1 l)) ≤ C₁ * (K * 2 * √(avg β₀ M)) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = _ := by ring
    have hmx := hprofile x (2 * M - 1) hxQ (by omega) (by omega) fun u hu => hzero u (by
      have h3 := dist_lt_of_mem_openCube hu
      rw [Nat.cast_sub (by omega)] at h3
      push_cast at h3
      exact h3)
    have hmy := hprofile y (2 * M - 1 - n) hyQ (by omega) (by omega) fun u hu => hzero u (by
      have h3 := dist_lt_of_mem_openCube hu
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h3
      push_cast at h3
      have h4 := dist_triangle u y x
      rw [dist_comm y x, hn] at h4
      linarith)
    have hprod : boxMean (β₀ + s) (Λ ∩ openCube x (2 * M)) k x * boxMean (β₀ + s) (Λ ∩ openCube x (2 * M)) k y
        ≤ (C₁ * (K * 2)) ^ 2 * avg β₀ M := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc _ ≤ C₁ * (K * 2) * √(avg β₀ M) * (C₁ * (K * 2) * √(avg β₀ M)) :=
            mul_le_mul hmx hmy (abs_nonneg _) (by positivity)
        _ = (C₁ * (K * 2)) ^ 2 * √(avg β₀ M) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hAM.le]
    have hcov := boxCov_spin_le_boxPair hβs (Λ ∩ openCube x (2 * M)) k ⟨x, hxQ⟩ ⟨y, hyQ⟩
    have hfree := h₂ (2 * M) s (by omega) hs (hsM.trans (min_le_right _ _)) x (Λ ∩ openCube x (2 * M))
      (fun u hu => mem_closedCube.mpr (dist_lt_of_mem_openCube (Finset.mem_inter.mp hu).2).le) x hxQ y hyQ
    have hbox : boxExpect (β₀ + s) (Λ ∩ openCube x (2 * M)) (fun _ => 0) (fun σ => spin (σ x) * spin (σ y))
        = boxPair (β₀ + s) (Λ ∩ openCube x (2 * M)) ⟨x, hxQ⟩ ⟨y, hyQ⟩ := by
      simp only [boxExpect, boxPair, extend, hxQ, hyQ, dite_true]
    rw [hbox] at hfree
    have hA2 : C₂ * (s * chi β₀ (2 * M)) * avg β₀ (2 * M) ≤ C₂ * lam₂ * (K * avg β₀ M) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hsM.trans (min_le_right _ _)) hC₂.le)
        (hA.avg_le hβ hM (by omega)) (avg_pos hβ (by omega)).le (by positivity)
    have hsplit : boxExpect (β₀ + s) (Λ ∩ openCube x (2 * M)) k (fun σ => spin (σ x) * spin (σ y))
        = boxCov (β₀ + s) (Λ ∩ openCube x (2 * M)) k (fun σ => spin (σ x)) (fun σ => spin (σ y))
          + boxMean (β₀ + s) (Λ ∩ openCube x (2 * M)) k x * boxMean (β₀ + s) (Λ ∩ openCube x (2 * M)) k y := by
      simp only [boxCov, boxMean]
      ring
    have hlast := mul_le_mul_of_nonneg_left hpairM
      (by positivity : 0 ≤ C₂ * lam₂ * K + (C₁ * (K * 2)) ^ 2)
    rw [hsplit]
    calc _ ≤ stateCorr β₀ 2 ![x, y] + (C₂ * lam₂ * K + (C₁ * (K * 2)) ^ 2) * avg β₀ M := by
          simp only at hcov
          linarith
      _ ≤ stateCorr β₀ 2 ![x, y] + (C₂ * lam₂ * K + (C₁ * (K * 2)) ^ 2) * (c₀ * stateCorr β₀ 2 ![x, y]) :=
          add_le_add le_rfl hlast
      _ = _ := by rw [hC₃]; ring

end RandomFieldIsing
