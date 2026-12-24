-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.SingleSite
public import RandomFieldIsing.Lattice.Averages

/-!
# Revealing a shell, and moving a cube
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- Neighbours have distance at most one. -/
theorem dist_le_one_of_adjacent {u v : Site} (h : Adjacent u v) : dist v u ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  intro i
  have h1 : |u i - v i| ≤ ∑ j, |u j - v j| :=
    Finset.single_le_sum (f := fun j => |u j - v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ j, |u j - v j| = 1 := h
  rw [h2] at h1
  rw [dist_comm, Int.dist_eq]
  exact_mod_cast h1

/-- Distances of sites are natural numbers. -/
theorem exists_nat_dist (x y : Site) : ∃ n : ℕ, dist x y = n := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => dist (x i) (y i)) Finset.univ_nonempty
  refine ⟨(x i - y i).natAbs, ?_⟩
  have h : dist (x i) (y i) = ((x i - y i).natAbs : ℝ) := by
    rw [Int.dist_eq, Nat.cast_natAbs]; push_cast; rfl
  rw [← h]
  refine le_antisymm ?_ (dist_le_pi_dist x y i)
  exact (dist_pi_le_iff dist_nonneg).mpr fun j => hi j (Finset.mem_univ j)

theorem mem_sphere {x y : Site} {r : ℕ} : y ∈ sphere x r ↔ dist y x = r := by
  rw [sphere, Finset.mem_filter, mem_closedCube]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- A neighbour of a site at distance less than `v` is at distance less than `v` or on the sphere. -/
theorem ball_boundary {x u w : Site} {v : ℕ} (hu : dist u x < v) (h : Adjacent u w) :
    dist w x < v ∨ w ∈ sphere x v := by
  obtain ⟨n, hn⟩ := exists_nat_dist u x
  obtain ⟨m, hm⟩ := exists_nat_dist w x
  have h1 := dist_triangle w u x
  have h2 := dist_le_one_of_adjacent h
  rw [hn] at hu h1
  rw [hm] at h1
  have h3 : n < v := by exact_mod_cast hu
  have h4 : (m : ℝ) ≤ 1 + n := by linarith
  have h5 : m ≤ 1 + n := by exact_mod_cast h4
  rw [mem_sphere, hm]
  rcases Nat.lt_or_ge m v with h6 | h6
  · exact Or.inl (by exact_mod_cast h6)
  · right
    have : m = v := by omega
    rw [this]

/-- **The shell estimate** (Section 2.3), summed over the shells of radius `3 L < v ≤ 4 L`. -/
theorem mul_boxRange_le_sum {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {x : Site} {L : ℕ} (hL : 1 ≤ L)
    (hΛ : closedCube x (4 * L) ⊆ Λ) {b c : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ z : Site, 3 * (L : ℝ) < dist z x → dist z x ≤ 4 * L → OddsBound β (closedCube x L) {z} b)
    (hc : ∀ v : ℕ, 3 * L < v → v ≤ 4 * L → OddsBound β (closedCube x L) (sphere x v) c)
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Monotone F)
    (hFx : DependsOn F ((closedCube x (4 * L) : Set Site)ᶜ)) :
    (L : ℝ) * boxRange β Λ g (closedCube x L) F
      ≤ 2 * (Real.exp c * (Real.exp b - 1))
        * ∑ i ∈ closedCube x (4 * L) \ closedCube x (3 * L), boxRange β Λ g {i} F := by
  classical
  have hK : 0 ≤ 2 * (Real.exp c * (Real.exp b - 1)) :=
    mul_nonneg two_pos.le (mul_nonneg (Real.exp_pos c).le (sub_nonneg.mpr (Real.one_le_exp hb0)))
  have hstep : ∀ v ∈ Finset.Ioc (3 * L) (4 * L), boxRange β Λ g (closedCube x L) F
      ≤ ∑ z ∈ sphere x v, 2 * (Real.exp c * (Real.exp b - 1)) * boxRange β Λ g {z} F := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_Ioc.mp hv
    have hv1' : 3 * (L : ℝ) < v := by exact_mod_cast hv1
    have hv2' : (v : ℝ) ≤ 4 * L := by exact_mod_cast hv2
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h := boxRange_le_reveal hβ (Λ := Λ) (B := closedCube x L) (S := sphere x v)
      (I := {y | dist y x < v}) ((closedCube_mono x (by omega)).trans hΛ)
      (fun y hy => hΛ (mem_closedCube.mpr (by rw [mem_sphere.mp hy]; exact_mod_cast hv2)))
      (fun y hy => by
        have := mem_closedCube.mp (Finset.mem_coe.mp hy)
        change dist y x < v
        linarith)
      (fun y hy hyI => by
        have h1 : dist y x < v := hyI
        rw [mem_sphere.mp hy] at h1
        exact lt_irrefl _ h1)
      (fun u hu w huw => ball_boundary hu huw) (sphere x v) (fun z => {z})
      (fun z hz => Finset.singleton_subset_iff.mpr hz)
      (fun z hz => ⟨z, hz, Finset.mem_singleton_self z⟩) (b := fun _ => b) (c := c)
      (fun _ _ => hb0)
      (fun z hz => hb z (by rw [mem_sphere.mp hz]; exact hv1') (by rw [mem_sphere.mp hz]; exact hv2'))
      (hc v hv1 hv2) g hF
      (hFx.mono (Set.compl_subset_compl.mpr fun y hy => by
        have h1 : dist y x < v := hy
        refine Finset.mem_coe.mpr (mem_closedCube.mpr ?_)
        push_cast
        linarith))
    simpa only [Finset.coe_singleton] using h
  have hcard : (L : ℝ) * boxRange β Λ g (closedCube x L) F
      = ∑ _v ∈ Finset.Ioc (3 * L) (4 * L), boxRange β Λ g (closedCube x L) F := by
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    congr 2
    omega
  have hdisj : ((Finset.Ioc (3 * L) (4 * L) : Finset ℕ) : Set ℕ).PairwiseDisjoint (sphere x) := by
    intro v _ w _ hvw
    refine Finset.disjoint_left.mpr fun y hy hy' => hvw ?_
    have := (mem_sphere.mp hy).symm.trans (mem_sphere.mp hy')
    exact_mod_cast this
  rw [hcard]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_biUnion hdisj, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ =>
    boxRange_nonneg hβ Λ g _ hF) hK
  intro y hy
  obtain ⟨v, hv, hyv⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hv1, hv2⟩ := Finset.mem_Ioc.mp hv
  rw [Finset.mem_sdiff, mem_closedCube, mem_closedCube, mem_sphere.mp hyv]
  exact ⟨by exact_mod_cast hv2, fun h => by
    have : v ≤ 3 * L := by exact_mod_cast h
    omega⟩

private theorem exists_grid_nonneg {d : ℤ} {L : ℕ} (hL : 1 ≤ L) (h0 : 0 ≤ d) (hd : d ≤ 8 * L) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 8 ∧ L * k ≤ d ∧ d ≤ L * k + L ∧ (d = 8 * L → k = 8) := by
  have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := Int.mul_ediv_add_emod d L
  have h2 := Int.emod_nonneg d hL0.ne'
  have h3 := Int.emod_lt_of_pos d hL0
  have h4 : 0 ≤ d / L := Int.ediv_nonneg h0 hL0.le
  refine ⟨d / L, h4, ?_, by linarith, by linarith, fun h => ?_⟩
  · by_contra h5
    have h6 : 9 ≤ d / L := by omega
    nlinarith
  · rw [h]; exact Int.mul_ediv_cancel 8 hL0.ne'

private theorem exists_grid {d : ℤ} {L : ℕ} (hL : 1 ≤ L) (hd : |d| ≤ 8 * L) :
    ∃ k : ℤ, k ∈ Finset.Icc (-8 : ℤ) 8 ∧ |d - L * k| ≤ L ∧ |L * k| ≤ 8 * L ∧
      (|d| = 8 * L → |L * k| = 8 * L) := by
  have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
  rcases le_total 0 d with h0 | h0
  · rw [abs_of_nonneg h0] at hd ⊢
    obtain ⟨k, h1, h2, h3, h4, h5⟩ := exists_grid_nonneg hL h0 hd
    refine ⟨k, Finset.mem_Icc.mpr ⟨by linarith, h2⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [abs_of_nonneg (mul_nonneg hL0.le h1)]; nlinarith
    · intro h; rw [h5 h, abs_of_nonneg (mul_nonneg hL0.le (by norm_num))]; ring
  · rw [abs_of_nonpos h0] at hd ⊢
    obtain ⟨k, h1, h2, h3, h4, h5⟩ := exists_grid_nonneg hL (neg_nonneg.mpr h0) hd
    have h6 : (L : ℤ) * -k = -(L * k) := by ring
    refine ⟨-k, Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · rw [h6]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [h6, abs_neg, abs_of_nonneg (mul_nonneg hL0.le h1)]; nlinarith
    · intro h; rw [h6, abs_neg, h5 h, abs_of_nonneg (mul_nonneg hL0.le (by norm_num))]; ring

/-- The cubes of radius `L` around the centres cover the sphere of radius `8 L`. -/
theorem exists_centre {x y : Site} {L : ℕ} (hL : 1 ≤ L) (hy : dist y x = 8 * L) :
    ∃ z ∈ centres x L, dist y z ≤ L := by
  have hd : ∀ i, |y i - x i| ≤ 8 * L := fun i => by
    have h := dist_le_pi_dist y x i
    rw [hy, Int.dist_eq] at h
    exact_mod_cast h
  choose k hk1 hk2 hk3 hk4 using fun i => exists_grid hL (hd i)
  have hk : k ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-8 : ℤ) 8 := by
    rw [Fintype.mem_piFinset]
    exact hk1
  have hdist : dist (fun i => x i + L * k i) x = 8 * L := by
    refine le_antisymm ?_ ?_
    · refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
      rw [Int.dist_eq]
      have h := hk3 i
      have h' : |((L : ℤ) * k i : ℝ)| ≤ 8 * L := by exact_mod_cast h
      simpa using h'
    · obtain ⟨i, hi⟩ : ∃ i, |y i - x i| = 8 * L := by
        by_contra hne
        push Not at hne
        have hlt : dist y x < 8 * L := by
          refine (dist_pi_lt_iff (by have : (1 : ℝ) ≤ L := by exact_mod_cast hL
                                     linarith)).mpr fun i => ?_
          rw [Int.dist_eq]
          exact_mod_cast lt_of_le_of_ne (hd i) (hne i)
        exact hlt.ne hy
      have h := hk4 i hi
      have h' : |((L : ℤ) * k i : ℝ)| = 8 * L := by exact_mod_cast h
      calc (8 : ℝ) * L = dist (x i + L * k i) (x i) := by
            rw [Int.dist_eq, ← h']; congr 1; push_cast; ring
        _ ≤ _ := dist_le_pi_dist (fun i => x i + L * k i) x i
  refine ⟨fun i => x i + L * k i, ?_, ?_⟩
  · unfold centres
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (fun (k : Fin 3 → ℤ) i => x i + L * k i) hk, hdist⟩
  · refine (dist_pi_le_iff (Nat.cast_nonneg L)).mpr fun i => ?_
    rw [Int.dist_eq]
    have h := hk2 i
    have h' : |((y i - x i - L * k i : ℤ) : ℝ)| ≤ L := by exact_mod_cast h
    refine le_of_eq_of_le ?_ h'
    congr 1; push_cast; ring

/-- **Moving a cube** (Section 2.3): the range over the cube of radius `4 L` is controlled by the ranges
over cubes of radius `L` centred at distance `8 L`. -/
theorem boxRange_le_centres {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {x : Site} {L : ℕ} (hL : 1 ≤ L)
    (hΛ : closedCube x (8 * L) ⊆ Λ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : OddsBound β (closedCube x (4 * L)) (sphere x (8 * L)) c)
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Monotone F)
    (hFx : DependsOn F ((closedCube x (8 * L) : Set Site)ᶜ)) :
    boxRange β Λ g (closedCube x (4 * L)) F
      ≤ 2 * (Real.exp c * (Real.exp c - 1)) * ∑ z ∈ centres x L, boxRange β Λ g (closedCube z L) F := by
  classical
  have hK : 0 ≤ 2 * (Real.exp c * (Real.exp c - 1)) :=
    mul_nonneg two_pos.le (mul_nonneg (Real.exp_pos c).le (sub_nonneg.mpr (Real.one_le_exp hc0)))
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h := boxRange_le_reveal hβ (Λ := Λ) (B := closedCube x (4 * L)) (S := sphere x (8 * L))
    (I := {y | dist y x < (8 * L : ℕ)}) ((closedCube_mono x (by omega)).trans hΛ)
    (fun y hy => hΛ (mem_closedCube.mpr (mem_sphere.mp hy).le))
    (fun y hy => by
      have := mem_closedCube.mp (Finset.mem_coe.mp hy)
      change dist y x < (8 * L : ℕ)
      push_cast at this ⊢
      linarith)
    (fun y hy hyI => by
      have h1 : dist y x < (8 * L : ℕ) := hyI
      rw [mem_sphere.mp hy] at h1
      exact lt_irrefl _ h1)
    (fun u hu w huw => ball_boundary hu huw) (centres x L)
    (fun z => (sphere x (8 * L)).filter fun y => dist y z ≤ L)
    (fun z _ => Finset.filter_subset _ _)
    (fun y hy => by
      obtain ⟨z, hz, hyz⟩ := exists_centre hL (y := y) (x := x)
        (by rw [mem_sphere.mp hy]; push_cast; rfl)
      exact ⟨z, hz, Finset.mem_filter.mpr ⟨hy, hyz⟩⟩) (b := fun _ => c) (c := c)
    (fun _ _ => hc0)
    (fun z _ Λ' D' g' τ h1 => hc Λ' D' g' τ (h1.trans (Finset.filter_subset _ _)))
    hc g hF
    (hFx.mono (Set.compl_subset_compl.mpr fun y hy => by
      have h1 : dist y x < (8 * L : ℕ) := hy
      exact Finset.mem_coe.mpr (mem_closedCube.mpr h1.le)))
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (boxRange_mono hβ Λ g ?_ hF) hK
  exact fun y hy => Finset.mem_coe.mpr (mem_closedCube.mpr
    (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2)

end RandomFieldIsing
