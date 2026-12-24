-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Multilinear.Universal

/-!
# A criterion for the approximation by step kernels

A kernel is close to step kernels in mean square (`StepApprox`) if

* on sets of `j` sites whose distances from each other and from finitely many marked points are at least `η R`, it is
  uniformly close to a function of the boxes of the sites,
* for every `j` its `p`-th power has a bounded sum over the sets of `j` sites, for one `p > 2`,
* the sets with many sites contribute little.

The sets with two sites, or a site and a marked point, at distance less than `ρ R` have a share of order `ρ³`, and the bound on
the `p`-th powers controls the kernel there.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The sites of `S` have distance at least `η R` from each other and from the points `R u`, `u ∈ U`. -/
def Separated (η R : ℝ) (U : Finset (Fin 3 → ℝ)) (S : Finset Site) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ k, η * R ≤ |(i k : ℝ) - j k|) ∧ ∀ i ∈ S, ∀ u ∈ U, ∃ k, η * R ≤ |(i k : ℝ) - R * u k|

/-- The same for boxes of side `1 / m`, with a margin for the place of a site in its box. -/
def BoxSeparated (η : ℝ) (m : ℕ) (U : Finset (Fin 3 → ℝ)) (T : Finset Site) : Prop :=
  (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ k, η * m + 1 ≤ |(a k : ℝ) - b k|) ∧
    ∀ a ∈ T, ∀ u ∈ U, ∃ k, η * m + 1 ≤ |(a k : ℝ) - m * u k|

/-- Two sites of `S`, or a site and a point `R u`, have distance at most `ρ R`. -/
def HasClosePair (ρ R : ℝ) (U : Finset (Fin 3 → ℝ)) (S : Finset Site) : Prop :=
  ∃ i ∈ S, (∃ j ∈ S, j ≠ i ∧ ∀ k, |(i k : ℝ) - j k| ≤ ρ * R) ∨ ∃ u ∈ U, ∀ k, |(i k : ℝ) - R * u k| ≤ ρ * R

theorem abs_box_sub_le {m : ℕ} {R : ℝ} (hR : 0 < R) (i : Site) (k : Fin 3) :
    0 ≤ (m : ℝ) * i k / R - boxOf m R i k ∧ (m : ℝ) * i k / R - boxOf m R i k < 1 := by
  rw [boxOf]
  constructor
  · linarith [Int.floor_le ((m : ℝ) * i k / R)]
  · linarith [Int.lt_floor_add_one ((m : ℝ) * i k / R)]

/-- Sites in separated boxes are separated. -/
theorem Separated.of_box {η : ℝ} {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {U : Finset (Fin 3 → ℝ)} {S : Finset Site}
    (hinj : Set.InjOn (boxOf m R) S) (h : BoxSeparated η m U (S.image (boxOf m R))) : Separated η R U S := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i hi j hj hij => ?_, fun i hi u hu => ?_⟩
  · obtain ⟨k, hk⟩ := h.1 _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj) fun h' => hij (hinj hi hj h')
    refine ⟨k, ?_⟩
    obtain ⟨h1, h2⟩ := abs_box_sub_le (m := m) hR i k
    obtain ⟨h3, h4⟩ := abs_box_sub_le (m := m) hR j k
    have h5 : (m : ℝ) * i k / R - m * j k / R = m / R * ((i k : ℝ) - j k) := by ring
    have h6 : η * m ≤ m / R * |(i k : ℝ) - j k| := by
      rw [← abs_of_pos (show 0 < (m : ℝ) / R by positivity), ← abs_mul, ← h5]
      rcases le_abs.mp hk with h7 | h7
      · exact le_abs.mpr (Or.inl (by linarith))
      · exact le_abs.mpr (Or.inr (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ hR] at h6
    nlinarith
  · obtain ⟨k, hk⟩ := h.2 _ (Finset.mem_image_of_mem _ hi) u hu
    refine ⟨k, ?_⟩
    obtain ⟨h1, h2⟩ := abs_box_sub_le (m := m) hR i k
    have h5 : (m : ℝ) * i k / R - m * u k = m / R * ((i k : ℝ) - R * u k) := by
      field_simp
    have h6 : η * m ≤ m / R * |(i k : ℝ) - R * u k| := by
      rw [← abs_of_pos (show 0 < (m : ℝ) / R by positivity), ← abs_mul, ← h5]
      rcases le_abs.mp hk with h7 | h7
      · exact le_abs.mpr (Or.inl (by linarith))
      · exact le_abs.mpr (Or.inr (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ hR] at h6
    nlinarith

/-- If the boxes are not separated, or two sites share a box, then there is a close pair. -/
theorem hasClosePair_of_box {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (hηm : 2 ≤ η * m) {R : ℝ} (hR : 0 < R)
    {U : Finset (Fin 3 → ℝ)} {S : Finset Site}
    (h : ¬ (Set.InjOn (boxOf m R) S ∧ BoxSeparated η m U (S.image (boxOf m R)))) : HasClosePair (2 * η) R U S := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmR : 0 < (m : ℝ) / R := by positivity
  -- from a bound for the boxes to a bound for the sites
  have hback : ∀ {x : ℝ}, (m : ℝ) / R * |x| ≤ η * m + 2 → |x| ≤ 2 * η * R := fun {x} hx => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR] at hx
    have h1 : (m : ℝ) * |x| ≤ m * (2 * η * R) := hx.trans (by nlinarith)
    exact le_of_mul_le_mul_left h1 hm0
  by_cases hinj : Set.InjOn (boxOf m R) S
  · have hsep : ¬ BoxSeparated η m U (S.image (boxOf m R)) := fun h' => h ⟨hinj, h'⟩
    rw [BoxSeparated, not_and_or] at hsep
    rcases hsep with hsep | hsep
    · push Not at hsep
      obtain ⟨a, ha, b, hb, hab, hk⟩ := hsep
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨i, hi, Or.inl ⟨j, hj, fun hji => hab (by rw [hji]), fun k => hback ?_⟩⟩
      obtain ⟨h1, h2⟩ := abs_box_sub_le (m := m) hR i k
      obtain ⟨h3, h4⟩ := abs_box_sub_le (m := m) hR j k
      have h5 : (m : ℝ) * i k / R - m * j k / R = m / R * ((i k : ℝ) - j k) := by ring
      have h6 := abs_lt.mp (hk k)
      rw [← abs_of_pos hmR, ← abs_mul, ← h5, abs_le]
      constructor <;> linarith [h6.1, h6.2]
    · push Not at hsep
      obtain ⟨a, ha, u, hu, hk⟩ := hsep
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨i, hi, Or.inr ⟨u, hu, fun k => hback ?_⟩⟩
      obtain ⟨h1, h2⟩ := abs_box_sub_le (m := m) hR i k
      have h5 : (m : ℝ) * i k / R - m * u k = m / R * ((i k : ℝ) - R * u k) := by
        field_simp
      have h6 := abs_lt.mp (hk k)
      rw [← abs_of_pos hmR, ← abs_mul, ← h5, abs_le]
      constructor <;> linarith [h6.1, h6.2]
  · rw [Set.InjOn] at hinj
    push Not at hinj
    obtain ⟨i, hi, j, hj, hij, hne⟩ := hinj
    refine ⟨i, hi, Or.inl ⟨j, hj, fun h' => hne h'.symm, fun k => hback ?_⟩⟩
    obtain ⟨h1, h2⟩ := abs_box_sub_le (m := m) hR i k
    obtain ⟨h3, h4⟩ := abs_box_sub_le (m := m) hR j k
    have h5 : (m : ℝ) * i k / R - m * j k / R = m / R * ((i k : ℝ) - j k) := by ring
    rw [← hij] at h3 h4
    rw [← abs_of_pos hmR, ← abs_mul, ← h5, abs_le]
    constructor <;> nlinarith

/-! ### Counting -/

/-- The number of sites of the window. -/
theorem card_window_le (L : ℕ) {R : ℝ} (hR : 1 ≤ R) : ((window L R).card : ℝ) ≤ ((2 * L + 1) * R) ^ 3 := by
  rw [window, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Ico]
  push_cast
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
  have h1 : ((⌈(L : ℝ) * R⌉ - ⌈-((L : ℝ) * R)⌉).toNat : ℝ) = (⌈(L : ℝ) * R⌉ : ℝ) - ⌈-((L : ℝ) * R)⌉ := by
    have h2 : ⌈-((L : ℝ) * R)⌉ ≤ ⌈(L : ℝ) * R⌉ := Int.ceil_le_ceil (by have : (0 : ℝ) ≤ L * R := by positivity
                                                                       linarith)
    have h3 : (((⌈(L : ℝ) * R⌉ - ⌈-((L : ℝ) * R)⌉).toNat : ℤ) : ℝ) = ((⌈(L : ℝ) * R⌉ - ⌈-((L : ℝ) * R)⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
    rw [Int.cast_sub] at h3
    exact h3
  rw [h1]
  have h4 := Int.ceil_lt_add_one ((L : ℝ) * R)
  have h5 := Int.le_ceil (-((L : ℝ) * R))
  nlinarith

/-- The sites at distance at most `d` from a point. -/
noncomputable def nearSites (x : Fin 3 → ℝ) (d : ℝ) : Finset Site :=
  Fintype.piFinset fun k => Finset.Icc ⌈x k - d⌉ ⌊x k + d⌋

theorem mem_nearSites {x : Fin 3 → ℝ} {d : ℝ} {i : Site} : i ∈ nearSites x d ↔ ∀ k, |(i k : ℝ) - x k| ≤ d := by
  rw [nearSites, Fintype.mem_piFinset]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem card_nearSites_le (x : Fin 3 → ℝ) {d : ℝ} (hd : 1 ≤ d) : ((nearSites x d).card : ℝ) ≤ 27 * d ^ 3 := by
  have hone : ∀ k, ((Finset.Icc ⌈x k - d⌉ ⌊x k + d⌋).card : ℝ) ≤ 3 * d := fun k => by
    rw [Int.card_Icc]
    have h1 : (((⌊x k + d⌋ + 1 - ⌈x k - d⌉).toNat : ℤ) : ℝ) = ((⌊x k + d⌋ + 1 - ⌈x k - d⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg]
      have h2 : ⌈x k - d⌉ ≤ ⌊x k + d⌋ + 1 := by
        have h3 : (⌈x k - d⌉ : ℝ) < (⌊x k + d⌋ + 1 : ℤ) + 1 := by
          push_cast
          linarith [Int.ceil_lt_add_one (x k - d), Int.lt_floor_add_one (x k + d)]
        exact Int.lt_add_one_iff.mp (by exact_mod_cast h3)
      linarith
    push_cast at h1
    rw [h1]
    linarith [Int.floor_le (x k + d), Int.le_ceil (x k - d)]
  rw [nearSites, Fintype.card_piFinset]
  push_cast
  calc ∏ k, ((Finset.Icc ⌈x k - d⌉ ⌊x k + d⌋).card : ℝ) ≤ ∏ _k : Fin 3, 3 * d := by
        gcongr with k
        exact hone k
    _ = 27 * d ^ 3 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- The number of sets of `j + 1` sites of the window with a close pair. -/
theorem card_closePair_le (L j : ℕ) (U : Finset (Fin 3 → ℝ)) {ρ R : ℝ} (hR : 1 ≤ R) (hρR : 1 ≤ ρ * R) :
    open Classical in
    ((((window L R).powersetCard (j + 1)).filter fun S => HasClosePair ρ R U S).card : ℝ)
      ≤ ((2 * L + 1) * R) ^ (3 * j) * ((j + U.card) * (27 * (ρ * R) ^ 3)) := by
  classical
  set near : Finset Site → Finset Site := fun S =>
    (S.biUnion fun i => nearSites (fun k => i k) (ρ * R)) ∪ U.biUnion fun u => nearSites (fun k => R * u k) (ρ * R) with hnear
  have hsub : (((window L R).powersetCard (j + 1)).filter fun S => HasClosePair ρ R U S)
      ⊆ ((window L R).powersetCard j).biUnion fun S₀ => (near S₀).image fun i => insert i S₀ := by
    intro S hS
    obtain ⟨hS, hclose⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSΛ, hScard⟩ := Finset.mem_powersetCard.mp hS
    have herase : ∀ i ∈ S, S.erase i ∈ (window L R).powersetCard j := fun i hi =>
      Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hSΛ, by rw [Finset.card_erase_of_mem hi]; omega⟩
    obtain ⟨i, hi, ⟨i', hi', hne, hk⟩ | ⟨u, hu, hk⟩⟩ := hclose
    · refine Finset.mem_biUnion.mpr ⟨S.erase i, herase i hi, Finset.mem_image.mpr ⟨i, ?_, Finset.insert_erase hi⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i', Finset.mem_erase.mpr ⟨hne, hi'⟩, mem_nearSites.mpr hk⟩)
    · refine Finset.mem_biUnion.mpr ⟨S.erase i, herase i hi, Finset.mem_image.mpr ⟨i, ?_, Finset.insert_erase hi⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, mem_nearSites.mpr hk⟩)
  have hnearcard : ∀ S₀ ∈ (window L R).powersetCard j, ((near S₀).card : ℝ) ≤ (j + U.card) * (27 * (ρ * R) ^ 3) := by
    intro S₀ hS₀
    have h1 : ((S₀.biUnion fun i => nearSites (fun k => i k) (ρ * R)).card : ℝ) ≤ j * (27 * (ρ * R) ^ 3) := by
      calc ((S₀.biUnion fun i => nearSites (fun k => i k) (ρ * R)).card : ℝ)
          ≤ ∑ i ∈ S₀, ((nearSites (fun k => (i k : ℝ)) (ρ * R)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ S₀, 27 * (ρ * R) ^ 3 := Finset.sum_le_sum fun i _ => card_nearSites_le _ hρR
        _ = _ := by rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS₀).2, nsmul_eq_mul]
    have h2 : ((U.biUnion fun u => nearSites (fun k => R * u k) (ρ * R)).card : ℝ) ≤ U.card * (27 * (ρ * R) ^ 3) := by
      calc ((U.biUnion fun u => nearSites (fun k => R * u k) (ρ * R)).card : ℝ)
          ≤ ∑ u ∈ U, ((nearSites (fun k => R * u k) (ρ * R)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U, 27 * (ρ * R) ^ 3 := Finset.sum_le_sum fun i _ => card_nearSites_le _ hρR
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : ((near S₀).card : ℝ) ≤ ((S₀.biUnion fun i => nearSites (fun k => i k) (ρ * R)).card : ℝ)
        + ((U.biUnion fun u => nearSites (fun k => R * u k) (ρ * R)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    calc ((near S₀).card : ℝ) ≤ _ := h3
      _ ≤ j * (27 * (ρ * R) ^ 3) + U.card * (27 * (ρ * R) ^ 3) := add_le_add h1 h2
      _ = _ := by ring
  have hd0 : 0 ≤ (j + U.card : ℝ) * (27 * (ρ * R) ^ 3) := by positivity
  calc ((((window L R).powersetCard (j + 1)).filter fun S => HasClosePair ρ R U S).card : ℝ)
      ≤ ((((window L R).powersetCard j).biUnion fun S₀ => (near S₀).image fun i => insert i S₀).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ S₀ ∈ (window L R).powersetCard j, (((near S₀).image fun i => insert i S₀).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _S₀ ∈ (window L R).powersetCard j, (j + U.card) * (27 * (ρ * R) ^ 3) :=
        Finset.sum_le_sum fun S₀ hS₀ => (Nat.cast_le.mpr Finset.card_image_le).trans (hnearcard S₀ hS₀)
    _ = (((window L R).card.choose j : ℕ) : ℝ) * ((j + U.card) * (27 * (ρ * R) ^ 3)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    _ ≤ ((2 * L + 1) * R) ^ (3 * j) * ((j + U.card) * (27 * (ρ * R) ^ 3)) := by
        refine mul_le_mul_of_nonneg_right ?_ hd0
        calc (((window L R).card.choose j : ℕ) : ℝ) ≤ ((window L R).card : ℝ) ^ j := by
              exact_mod_cast Nat.choose_le_pow _ _
          _ ≤ (((2 * L + 1) * R) ^ 3) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_window_le L hR) j
          _ = _ := by rw [← pow_mul]

end RandomFieldIsing
