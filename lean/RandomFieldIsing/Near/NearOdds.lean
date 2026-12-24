-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.PlusNear
public import RandomFieldIsing.Lattice.Odds
public import RandomFieldIsing.Weak.BlockRestore

/-!
# Odds bounds slightly below the critical temperature

The bounds of Huang for the log odds at the critical coupling `β₀` persist at `β₀ + s` with an additional error of
order `s χ_b`, where `b` is the outer radius of the shell between the two sets (Section 3.2 of the paper).
-/

@[expose] public section

namespace RandomFieldIsing

variable {β₀ e K : ℝ}

theorem dist_le_of_adjacent {x y : Site} (h : Adjacent x y) : dist x y ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).mpr fun i => ?_
  rw [Int.dist_eq]
  have h1 : |x i - y i| ≤ ∑ j, |x j - y j| :=
    Finset.single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [h] at h1
  exact_mod_cast h1

/-- The outer layer of a cube of radius `b - 1` has distance `b` from the centre. -/
theorem dist_of_mem_outerLayer {z y : Site} {b : ℕ} (hb : 1 ≤ b) (hy : y ∈ outerLayer (closedCube z (b - 1))) :
    dist y z = b := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp h1
  obtain ⟨n, hn⟩ := exists_nat_dist y z
  have h3 : dist x y ≤ 1 := dist_le_of_adjacent (Finset.mem_filter.mp hxy).2
  have h4 := mem_closedCube.mp hx
  have h5 := dist_triangle y x z
  rw [dist_comm y x] at h5
  rw [mem_closedCube, hn, not_le] at h2
  have h6 : b - 1 < n := by exact_mod_cast h2
  have h7 : (n : ℝ) ≤ ((1 + (b - 1) : ℕ) : ℝ) := by push_cast [Nat.cast_sub hb] at h4 ⊢; rw [← hn]; linarith
  have h8 : n ≤ 1 + (b - 1) := by exact_mod_cast h7
  rw [hn]
  congr 1
  omega

/-- **Odds across a shell slightly below the critical temperature.** -/
theorem exists_oddsBound_near (hA : CriticalBounds β₀ e K) (q : ℕ) (hq : 1 ≤ q) : ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
    ∀ (M : ℕ) (s : ℝ), 1 ≤ M → 0 ≤ s → s * chi β₀ M ≤ lam → ∀ (z : Site) (a b : ℕ), a + 2 ≤ b → b ≤ M →
      b ≤ q * (b - a) → ∀ (B D : Finset Site) (c : ℝ), (∀ x ∈ B, dist x z ≤ a) → (∀ x ∈ D, (b : ℝ) ≤ dist x z) →
        (∀ B' D' : Finset Site, (∀ x ∈ B', dist x z ≤ a) → (∀ x ∈ D', dist x z = b) → OddsBound β₀ B' D' c) →
        OddsBound (β₀ + s) B D (8 * c + C * (s * chi β₀ b)) := by
  classical
  obtain ⟨C, lam, hC, hlam, h⟩ := exists_shellLog_near hA q hq
  refine ⟨4 * C, lam, by positivity, hlam, fun M s hM hs hsM z a b hab hbM hbq B D c hB hD hcrit => ?_⟩
  have hβ := hA.nonneg
  have hb1 : 1 ≤ b := by omega
  set I := closedCube z a with hI
  set I' := closedCube z (b - 1) with hI'
  have hII : I ⊆ I' := closedCube_mono z (by omega)
  have hsep : ∀ x ∈ I, ∀ y ∈ outerLayer I', ¬ Adjacent x y := fun x hx y hy hxy => by
    have h1 := mem_closedCube.mp hx
    have h2 := dist_of_mem_outerLayer hb1 hy
    have h3 := dist_triangle_left y z x
    have h4 := dist_le_of_adjacent hxy
    have h5 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
    linarith
  have hD' : Disjoint D I' := Finset.disjoint_left.mpr fun y hy hy' => by
    have h1 := mem_closedCube.mp hy'
    have h2 := hD y hy
    have h3 : ((b - 1 : ℕ) : ℝ) < b := by exact_mod_cast (by omega : b - 1 < b)
    linarith
  have h4 : 8 * c + 4 * C * (s * chi β₀ b) = 4 * (2 * c + C * (s * chi β₀ b)) := by ring
  rw [h4]
  refine oddsBound_of_shellLog (by linarith) (I := I) (fun x hx => mem_closedCube.mpr (hB x hx)) hII hsep hD'
    fun Λ => ?_
  have h5 := h M s hM hs hsM z a b (by omega) hbM hbq (Λ ∩ (I' \ I)) (Λ ∩ I) (Λ ∩ outerLayer I')
    (fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2
      rw [mem_closedCube] at h1 h2
      have h3 : ((b - 1 : ℕ) : ℝ) < b := by exact_mod_cast (by omega : b - 1 < b)
      exact ⟨not_le.mp h2, h1.trans_lt h3⟩)
    (fun x hx => mem_closedCube.mp (Finset.mem_inter.mp hx).2)
    (fun x hx => (dist_of_mem_outerLayer hb1 (Finset.mem_inter.mp hx).2).ge)
  refine h5.trans (add_le_add ?_ le_rfl)
  have h6 := shellLog_le_of_oddsBound hβ (I := Λ ∩ I) (I' := I') (b := c) (Finset.inter_subset_right.trans hII)
    (fun x hx => hsep x (Finset.mem_inter.mp hx).2)
    (hcrit _ _ (fun x hx => mem_closedCube.mp (Finset.mem_inter.mp hx).2) fun x hx => dist_of_mem_outerLayer hb1 hx)
    Λ Finset.inter_subset_left
  have h7 : Λ ∩ (I' \ (Λ ∩ I)) = Λ ∩ (I' \ I) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rwa [h7] at h6

/-- The two odds bounds that the shell argument needs, at `β₀ + s`: a cube of radius `L` against a small cube of radius
`d` at distance between `3 L` and `4 L`, and two sets separated by a shell of fixed relative width. -/
theorem exists_odds_near (hA : CriticalBounds β₀ e K) (hodds : ConditionalOdds β₀ (avg β₀)) :
    ∃ K₀ C c lam : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ 0 ≤ c ∧ 0 < lam ∧ ∀ (M : ℕ) (s : ℝ), 1 ≤ M → 0 ≤ s → s * chi β₀ M ≤ lam →
      (∀ (x z : Site) (L v d : ℕ) (B T : Finset Site), 1 ≤ d → K₀ * d < L → L ≤ M → 3 * L ≤ v →
        B ⊆ closedCube x L → dist z x = v → T ⊆ closedCube z d →
        OddsBound (β₀ + s) B T (C * (√(avg β₀ L / avg β₀ d) + s * chi β₀ L))) ∧
      ∀ (x : Site) (L : ℕ) (B S : Finset Site), 1 ≤ L → 3 * L ≤ M → B ⊆ closedCube x L →
        (∀ y ∈ S, 2 * (L : ℝ) ≤ dist y x ∧ 3 ≤ dist y x) → OddsBound (β₀ + s) B S c := by
  have hβ := hA.nonneg
  obtain ⟨K₁, C₁, h₁⟩ := hodds.exterior
  obtain ⟨C₃, h₃⟩ := hodds.bounded_ratio 1 2 one_pos two_pos
  obtain ⟨C₂, lam, hC₂, hlam, h⟩ := exists_oddsBound_near hA 3 (by norm_num)
  have hC10 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC30 : 0 ≤ max C₃ 0 := le_max_right _ _
  refine ⟨max 3 K₁, 8 * max C₁ 0 + C₂, 8 * max C₃ 0 + C₂ * lam, lam, le_trans (by norm_num) (le_max_left _ _),
    by positivity, by positivity, hlam, fun M s hM hs hsM => ⟨?_, ?_⟩⟩
  · intro x z L v d B T hd hdL hLM hv hB hz hT Λ T' g τ hT' hBΛ hTΛ
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hd3 : 3 * (d : ℝ) < L := (mul_le_mul_of_nonneg_right (le_max_left _ _) hd0.le).trans_lt hdL
    have hd3' : 3 * d < L := by exact_mod_cast hd3
    have hd1 : K₁ * d < L := (mul_le_mul_of_nonneg_right (le_max_right _ _) hd0.le).trans_lt hdL
    have hv' : 3 * (L : ℝ) ≤ v := by exact_mod_cast hv
    have hcrit : ∀ B' D' : Finset Site, (∀ y ∈ B', dist y z ≤ d) → (∀ y ∈ D', dist y z = L) →
        OddsBound β₀ B' D' (max C₁ 0 * √(avg β₀ L / avg β₀ d)) := by
      intro B' D' hB' hD' Λ D'' g τ hD'' hBΛ hDΛ
      have hdisj : Disjoint B' D'' :=
        disjoint_of_dist (x := z) hB' (fun y hy => (hD' y (hD'' hy)).ge) (by linarith)
      refine (h₁ Λ B' D'' g τ hBΛ hDΛ hdisj z d L hd hd1 hB' fun y hy => (hD' y (hD'' hy)).ge).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    have h2 := h M s hM hs hsM z d L (by omega) hLM (by omega) T' B _
      (fun y hy => mem_closedCube.mp (hT (hT' hy))) (fun y hy => by
        have h3 := dist_triangle_left z x y
        have h4 := mem_closedCube.mp (hB hy)
        rw [hz] at h3
        linarith) hcrit Λ B g τ Finset.Subset.rfl hTΛ hBΛ
    rw [logOdds_comm] at h2
    refine h2.trans ?_
    have h5 := Real.sqrt_nonneg (avg β₀ L / avg β₀ d)
    have h6 : 0 ≤ s * chi β₀ L := mul_nonneg hs (zero_le_one.trans (one_le_chi hβ L))
    nlinarith [mul_nonneg hC₂.le h5, mul_nonneg hC10 h6]
  · intro x L B S hL hLM hB hS
    set b := max (2 * L) 3 with hb
    have hb1 : 2 * L ≤ b := le_max_left _ _
    have hb2 : 3 ≤ b := le_max_right _ _
    have hb3 : b ≤ 3 * L := max_le (by omega) (by omega)
    have hcrit : ∀ B' D' : Finset Site, (∀ y ∈ B', dist y x ≤ L) → (∀ y ∈ D', dist y x = b) →
        OddsBound β₀ B' D' (max C₃ 0) := by
      intro B' D' hB' hD' Λ D'' g τ hD'' hBΛ hDΛ
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
      have hb1' : 2 * (L : ℝ) ≤ b := by exact_mod_cast hb1
      have hdisj : Disjoint B' D'' :=
        disjoint_of_dist (x := x) hB' (fun y hy => (hD' y (hD'' hy)).ge) (by linarith)
      refine (h₃ Λ B' D'' g τ hBΛ hDΛ hdisj L hL (fun y hy y' hy' => ?_) fun y hy y' hy' => ?_).trans
        (le_max_left _ _)
      · linarith [dist_triangle_right y y' x, hB' y hy, hB' y' hy']
      · have h3 := dist_triangle_left y' x y
        rw [hD' y' (hD'' hy')] at h3
        linarith [hB' y hy]
    have h2 := h M s hM hs hsM x L b (by omega) (hb3.trans hLM) (by omega) B S _
      (fun y hy => mem_closedCube.mp (hB hy)) (fun y hy => by
        rw [hb, Nat.cast_max]
        push_cast
        exact max_le (hS y hy).1 (hS y hy).2) hcrit
    have h4 : s * chi β₀ b ≤ lam :=
      (mul_le_mul_of_nonneg_left (chi_mono hβ (hb3.trans hLM)) hs).trans hsM
    intro Λ D' g τ hD' hBΛ hDΛ
    refine (h2 Λ D' g τ hD' hBΛ hDΛ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 hC₂.le))

end RandomFieldIsing
