-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.PairInequalities
public import RandomFieldIsing.Near.CouplingDerivative
public import RandomFieldIsing.Near.Barrier
public import RandomFieldIsing.Weak.Bounds

/-!
# The pair function slightly below the critical temperature

Section 3 of the paper, (17).  `β₀` is the critical coupling, `s ≥ 0` and `s χ_M` is small.
-/

@[expose] public section

namespace RandomFieldIsing

variable {β₀ e K : ℝ}

set_option maxRecDepth 4096 in
private theorem card_neighbours_zero : (neighbours (0 : Site)).card = 6 := by
  decide

/-- A site has six nearest neighbours. -/
theorem card_neighbours_le (u : Site) : (neighbours u).card ≤ 6 := by
  rw [← card_neighbours_zero]
  refine Finset.card_le_card_of_injOn (fun v => v - u) (fun v hv => ?_) fun v _ w _ h => sub_left_injective h
  have h1 := (adjacent_sub u v u).mpr (mem_neighbours.mp (Finset.mem_coe.mp hv))
  rw [sub_self] at h1
  exact Finset.mem_coe.mpr (mem_neighbours.mpr h1)

/-- The adjacency of two sites as a number. -/
noncomputable def bond (u v : Site) : ℝ := if Adjacent u v then 1 else 0

theorem bond_nonneg (u v : Site) : 0 ≤ bond u v := by unfold bond; split_ifs <;> norm_num

theorem bond_comm (u v : Site) : bond u v = bond v u := by
  unfold bond
  exact if_congr (adjacent_comm u v) rfl rfl

theorem mul_bond (t : ℝ) (u v : Site) : t * bond u v = coupling t u v := by
  unfold bond coupling
  split_ifs <;> ring

theorem sum_bond_le (Λ : Finset Site) (u : Site) : ∑ v : Λ, bond u v ≤ 6 := by
  have h1 : ∑ v : Λ, bond u v = ∑ v ∈ Λ, bond u v := Finset.sum_coe_sort Λ fun v => bond u v
  have h2 : Λ.filter (Adjacent u) ⊆ neighbours u := fun v hv => mem_neighbours.mpr (Finset.mem_filter.mp hv).2
  unfold bond at h1 ⊢
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card h2).trans (card_neighbours_le u)

/-- The pair function of a free box. -/
noncomputable def boxPair (β : ℝ) (Λ : Finset Site) (x y : Λ) : ℝ :=
  gibbsMean (fun u v : Λ => coupling β u v) (fun _ => 0) fun σ => spin (σ x) * spin (σ y)

theorem boxPair_nonneg {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (x y : Λ) : 0 ≤ boxPair β Λ x y := by
  have h := gibbsMean_spinProd_nonneg (fun u v : Λ => coupling β u v) (fun u v => coupling_nonneg hβ u v) (fun _ => 0)
    (fun _ => le_rfl) (Pi.single x 1 + Pi.single y 1)
  have h1 : spinProd (Pi.single x 1 + Pi.single y 1 : Λ → ℕ) = fun σ => spin (σ x) * spin (σ y) := funext fun σ => by
    rw [spinProd_add, spinProd_single, spinProd_single]
  rwa [h1] at h

theorem boxPair_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (x y : Λ) :
    boxPair β Λ x y ≤ stateCorr β 2 ![(x : Site), y] := by
  have h := boxCov_spin_le hβ Λ (fun _ => 0) x y
  have h1 : ∀ z : Λ, boxExpect β Λ (fun _ => 0) (fun σ => spin (σ z)) = 0 := fun z => by
    have h2 : gibbsMean (fun u v : Λ => coupling β u v) (fun _ => 0) (fun σ => spin (σ z)) = 0 :=
      spinMean_zero_field _ z
    simpa only [boxExpect, extend, z.2, dite_true, Subtype.coe_eta] using h2
  rw [boxCov, h1, zero_mul, sub_zero] at h
  simpa only [boxPair, boxExpect, extend, x.2, y.2, dite_true, Subtype.coe_eta] using h

/-- The derivative of the pair function in the coupling. -/
private theorem exists_hasDerivAt_boxPair {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (x y : Λ) :
    ∃ D : ℝ, HasDerivAt (fun t => boxPair t Λ x y) D β ∧
      D ≤ 3 * ∑ u, boxPair β Λ x u ^ 2 + 3 * ∑ u, boxPair β Λ y u ^ 2 := by
  have h := hasDerivAt_gibbsMean_coupling (fun u v : Λ => bond u v) (fun _ => 0) (fun _ => 0)
    (fun σ => spin (σ x) * spin (σ y)) β
  have h0 : ∀ t : ℝ, (fun _ : Λ => (0 : ℝ) + t * 0) = fun _ => 0 := fun t => funext fun _ => by ring
  simp only [mul_bond, h0, zero_mul, Finset.sum_const_zero, add_zero] at h
  refine ⟨_, h, ?_⟩
  have hterm : ∀ u v : Λ, bond u v * (gibbsMean (fun u v : Λ => coupling β u v) (fun _ => 0)
          (fun σ => spin (σ x) * spin (σ y) * (spin (σ u) * spin (σ v)))
        - gibbsMean (fun u v : Λ => coupling β u v) (fun _ => 0) (fun σ => spin (σ x) * spin (σ y))
          * gibbsMean (fun u v : Λ => coupling β u v) (fun _ => 0) fun σ => spin (σ u) * spin (σ v))
      ≤ bond u v * ((boxPair β Λ x u ^ 2 + boxPair β Λ y u ^ 2) / 2)
        + bond v u * ((boxPair β Λ x v ^ 2 + boxPair β Λ y v ^ 2) / 2) := by
    intro u v
    rw [bond_comm v u, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (bond_nonneg u v)
    refine (gibbsMean_four_sub_le (fun u v : Λ => coupling β u v) (fun u v => coupling_comm β u v)
      (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ u v) x y u v).trans ?_
    change boxPair β Λ x u * boxPair β Λ y v + boxPair β Λ x v * boxPair β Λ y u ≤ _
    nlinarith [sq_nonneg (boxPair β Λ x u - boxPair β Λ y v), sq_nonneg (boxPair β Λ x v - boxPair β Λ y u)]
  have hrow : ∑ u : Λ, ∑ v : Λ, bond u v * ((boxPair β Λ x u ^ 2 + boxPair β Λ y u ^ 2) / 2)
      ≤ 3 * ∑ u, boxPair β Λ x u ^ 2 + 3 * ∑ u, boxPair β Λ y u ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_mul]
    have h1 := mul_le_mul_of_nonneg_right (sum_bond_le Λ u)
      (by positivity : 0 ≤ (boxPair β Λ x u ^ 2 + boxPair β Λ y u ^ 2) / 2)
    linarith
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset Λ)) =>
    Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset Λ)) => hterm u v
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun u v : Λ => bond v u * ((boxPair β Λ x v ^ 2 + boxPair β Λ y v ^ 2) / 2))] at hsum
  linarith

/-- The critical pair function is square summable over a box of radius `M`. -/
private theorem sum_sq_stateCorr_le (hA : CriticalBounds β₀ e K) {M : ℕ} (hM : 1 ≤ M) {z : Site} {Λ : Finset Site}
    (hΛ : Λ ⊆ closedCube z M) {x : Site} (hx : x ∈ Λ) :
    ∑ u : Λ, stateCorr β₀ 2 ![x, u] ^ 2 ≤ 8 * K ^ 3 * ((M : ℝ) ^ 3 * avg β₀ M ^ 2) := by
  classical
  have hK := hA.K_pos hA.nonneg
  have h1 : ∑ u : Λ, stateCorr β₀ 2 ![x, u] ^ 2 = ∑ u ∈ Λ, stateCorr β₀ 2 ![x, u] ^ 2 :=
    Finset.sum_coe_sort Λ fun u => stateCorr β₀ 2 ![x, u] ^ 2
  have h2 : ∑ u ∈ Λ, stateCorr β₀ 2 ![x, u] ^ 2 = ∑ w ∈ Λ.image fun u => u - x, stateCorr β₀ 2 ![0, w] ^ 2 := by
    rw [Finset.sum_image fun u _ v _ h => sub_left_injective h]
    exact Finset.sum_congr rfl fun u _ => by rw [pair_eq_sub hA.nonneg x u]
  have h3 : (Λ.image fun u => u - x) ⊆ cube (2 * M) := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_cube_iff_norm, ← dist_eq_norm]
    have h4 := dist_triangle_right u x z
    have h5 := mem_closedCube.mp (hΛ hu)
    have h6 := mem_closedCube.mp (hΛ hx)
    push_cast
    linarith
  have hM2 := hA.avg_le hA.nonneg hM (by omega : M ≤ 2 * M)
  have hA2 := avg_pos hA.nonneg (by omega : 1 ≤ 2 * M)
  rw [h1, h2]
  calc _ ≤ ∑ w ∈ cube (2 * M), stateCorr β₀ 2 ![0, w] ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => sq_nonneg _
    _ ≤ K * (((2 * M : ℕ) : ℝ) ^ 3 * avg β₀ (2 * M) ^ 2) := hA.sq_le (2 * M) (by omega)
    _ ≤ K * (((2 * M : ℕ) : ℝ) ^ 3 * (K * avg β₀ M) ^ 2) := by gcongr
    _ = _ := by push_cast; ring

/-- In a free box inside a cube of radius `M` the pair function at `β₀ + s` exceeds the critical one at most by a
constant times `s χ_M A_M`. -/
theorem exists_boxPair_near (hA : CriticalBounds β₀ e K) : ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ ∀ (M : ℕ) (s : ℝ), 1 ≤ M →
    0 ≤ s → s * chi β₀ M ≤ lam → ∀ (z : Site) (Λ : Finset Site), Λ ⊆ closedCube z M → ∀ x ∈ Λ, ∀ y ∈ Λ,
      boxExpect (β₀ + s) Λ (fun _ => 0) (fun σ => spin (σ x) * spin (σ y))
        ≤ stateCorr β₀ 2 ![x, y] + C * (s * chi β₀ M) * avg β₀ M := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 6 * (16 * K ^ 3 + 216) := ⟨_, rfl⟩
  have hC₀pos : 0 < C₀ := by rw [hC₀]; positivity
  refine ⟨C₀, 1 / C₀, hC₀pos, by positivity, fun M s hM hs hsM z Λ hΛ x hx y hy => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hAM := avg_pos hβ hM
  have hchi := chi_eq β₀ hM
  have hcard : (Λ.card : ℝ) ≤ 27 * (M : ℝ) ^ 3 := by
    have h1 := Finset.card_le_card hΛ
    rw [card_closedCube] at h1
    have h2 : (Λ.card : ℝ) ≤ (2 * M + 1) ^ 3 := by exact_mod_cast h1
    calc (Λ.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ 3 := h2
      _ ≤ (3 * (M : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = _ := by ring
  have hbarrier := le_add_mul_of_barrier (ι := Λ × Λ) (f := fun p t => boxPair (β₀ + t) Λ p.1 p.2)
    (f' := fun p t => deriv (fun t => boxPair (β₀ + t) Λ p.1 p.2) t) (S := s)
    (D := fun _ => C₀ * chi β₀ M * avg β₀ M)
    (B := fun p => stateCorr β₀ 2 ![(p.1 : Site), p.2] + 2 * avg β₀ M) ?_ ?_ ?_ ?_ s ⟨hs, le_rfl⟩ (⟨x, hx⟩, ⟨y, hy⟩)
  · have h0 := boxPair_le hβ Λ ⟨x, hx⟩ ⟨y, hy⟩
    simp only [add_zero] at hbarrier
    have h1 : boxExpect (β₀ + s) Λ (fun _ => 0) (fun σ => spin (σ x) * spin (σ y))
        = boxPair (β₀ + s) Λ ⟨x, hx⟩ ⟨y, hy⟩ := by
      simp only [boxExpect, boxPair, extend, hx, hy, dite_true]
    rw [h1]
    refine hbarrier.trans ?_
    have h2 : C₀ * chi β₀ M * avg β₀ M * s = C₀ * (s * chi β₀ M) * avg β₀ M := by ring
    rw [h2]
    exact add_le_add h0 le_rfl
  · intro p t ht
    obtain ⟨D, hD, -⟩ := exists_hasDerivAt_boxPair (by linarith [ht.1] : 0 ≤ β₀ + t) Λ p.1 p.2
    exact (HasDerivAt.comp_const_add β₀ t hD).differentiableAt.hasDerivAt
  · intro t ht hall p
    have hβt : 0 ≤ β₀ + t := by linarith [ht.1]
    obtain ⟨D, hD, hDle⟩ := exists_hasDerivAt_boxPair hβt Λ p.1 p.2
    rw [(HasDerivAt.comp_const_add β₀ t hD).deriv]
    have hsq : ∀ a : Λ, ∑ u, boxPair (β₀ + t) Λ a u ^ 2 ≤ (16 * K ^ 3 + 216) * ((M : ℝ) ^ 3 * avg β₀ M ^ 2) := by
      intro a
      have h1 : ∀ u : Λ, boxPair (β₀ + t) Λ a u ^ 2 ≤ 2 * stateCorr β₀ 2 ![(a : Site), u] ^ 2 + 8 * avg β₀ M ^ 2 := by
        intro u
        have h2 := hall (a, u)
        have h3 := boxPair_nonneg hβt Λ a u
        have h4 : boxPair (β₀ + t) Λ a u ^ 2 ≤ (stateCorr β₀ 2 ![(a : Site), u] + 2 * avg β₀ M) ^ 2 :=
          pow_le_pow_left₀ h3 h2 2
        nlinarith [sq_nonneg (stateCorr β₀ 2 ![(a : Site), u] - 2 * avg β₀ M)]
      refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have h5 := sum_sq_stateCorr_le hA hM hΛ a.2
      have h6 := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8 * avg β₀ M ^ 2)
      linarith
    refine hDle.trans ?_
    have h7 : C₀ * chi β₀ M * avg β₀ M = 6 * ((16 * K ^ 3 + 216) * ((M : ℝ) ^ 3 * avg β₀ M ^ 2)) := by
      rw [hC₀, hchi]; ring
    rw [h7]
    linarith [hsq p.1, hsq p.2]
  · intro _
    exact mul_nonneg (mul_nonneg hC₀pos.le (zero_le_one.trans (one_le_chi hβ M))) hAM.le
  · intro p
    simp only [add_zero]
    have h0 := boxPair_le hβ Λ p.1 p.2
    have h1 : C₀ * chi β₀ M * avg β₀ M * s ≤ 1 * avg β₀ M := by
      have h2 : C₀ * (s * chi β₀ M) ≤ 1 := by
        have h3 := mul_le_mul_of_nonneg_left hsM hC₀pos.le
        rwa [mul_one_div_cancel hC₀pos.ne'] at h3
      calc C₀ * chi β₀ M * avg β₀ M * s = C₀ * (s * chi β₀ M) * avg β₀ M := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 hAM.le
    linarith

end RandomFieldIsing
