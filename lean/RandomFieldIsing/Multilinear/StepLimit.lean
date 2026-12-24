-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Multilinear.Criterion

/-!
# The criterion for the approximation by step kernels: the proof
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The share of the sets with a close pair. -/
theorem share_closePair_le (L j : ℕ) (U : Finset (Fin 3 → ℝ)) {η R : ℝ} (hη : 0 < η) (hR : 1 ≤ R)
    (hηR : 1 ≤ 2 * η * R) :
    open Classical in
    ((((window L R).powersetCard j).filter fun S => HasClosePair (2 * η) R U S).card : ℝ) * ((R ^ 3)⁻¹) ^ j
      ≤ ((2 * L + 1 : ℝ) ^ 3) ^ j * ((j + U.card) * 216) * η ^ 3 := by
  classical
  have hR0 : 0 < R := by linarith
  have hR3 : 0 < R ^ 3 := by positivity
  rcases j with _ | j
  · have h0 : (((window L R).powersetCard 0).filter fun S => HasClosePair (2 * η) R U S) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun S hS => ?_
      rw [Finset.powersetCard_zero, Finset.mem_singleton] at hS
      subst hS
      rintro ⟨i, hi, _⟩
      exact Finset.notMem_empty _ hi
    rw [h0, Finset.card_empty]
    push_cast
    rw [zero_mul]
    positivity
  · have h1 := card_closePair_le L j U hR hηR
    have hA : (1 : ℝ) ≤ (2 * L + 1 : ℝ) ^ 3 := one_le_pow₀ (by
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      linarith)
    calc _ ≤ ((2 * L + 1) * R) ^ (3 * j) * ((j + U.card) * (27 * (2 * η * R) ^ 3)) * ((R ^ 3)⁻¹) ^ (j + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((2 * L + 1 : ℝ) ^ 3) ^ j * ((j + U.card) * 216) * η ^ 3 * ((R ^ 3) ^ (j + 1) * ((R ^ 3)⁻¹) ^ (j + 1)) := by
          rw [mul_pow, pow_mul, pow_mul, pow_succ (R ^ 3) j]
          ring
      _ = ((2 * L + 1 : ℝ) ^ 3) ^ j * ((j + U.card) * 216) * η ^ 3 := by
          rw [← mul_pow, mul_inv_cancel₀ hR3.ne', one_pow, mul_one]
      _ ≤ ((2 * L + 1 : ℝ) ^ 3) ^ (j + 1) * (((j + 1 : ℕ) + U.card) * 216) * η ^ 3 := by
          have h5 := pow_le_pow_right₀ hA (Nat.le_succ j)
          have h6 : ((j : ℝ) + U.card) * 216 ≤ ((j + 1 : ℕ) + U.card) * 216 := by push_cast; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul h5 h6 (by positivity) (by positivity)) (by positivity)

/-- The share of all sets of `j` sites of the window. -/
theorem share_window_le (L j : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    (((window L R).powersetCard j).card : ℝ) * ((R ^ 3)⁻¹) ^ j ≤ ((2 * L + 1 : ℝ) ^ 3) ^ j := by
  have hR3 : 0 < R ^ 3 := by positivity
  rw [Finset.card_powersetCard]
  calc (((window L R).card.choose j : ℕ) : ℝ) * ((R ^ 3)⁻¹) ^ j
      ≤ ((window L R).card : ℝ) ^ j * ((R ^ 3)⁻¹) ^ j :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    _ ≤ (((2 * L + 1) * R) ^ 3) ^ j * ((R ^ 3)⁻¹) ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_window_le L hR) j) (by positivity)
    _ = _ := by
        rw [mul_pow, mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hR3.ne', one_pow, mul_one]

/-- A square is at most `M²` plus a small multiple of the `p`-th power. -/
theorem sq_le_add_rpow {p M t : ℝ} (hp : 2 < p) (hM : 0 < M) (ht : 0 ≤ t) : t ^ 2 ≤ M ^ 2 + M ^ (2 - p) * t ^ p := by
  rcases le_or_gt t M with h | h
  · have h1 : 0 ≤ M ^ (2 - p) * t ^ p := by positivity
    nlinarith
  · have ht0 : 0 < t := hM.trans h
    have h1 : t ^ p = t ^ 2 * t ^ (p - 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]
      congr 1
      push_cast
      ring
    have h2 : 1 ≤ M ^ (2 - p) * t ^ (p - 2) := by
      rw [show 2 - p = -(p - 2) by ring, Real.rpow_neg hM.le, inv_mul_eq_div, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hM.le h.le (by linarith)
    rw [h1]
    nlinarith [sq_nonneg M, mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

variable {L : ℕ} {κ : ℝ → Finset Site → ℝ} {U : Finset (Fin 3 → ℝ)}

/-- The approximation for sets with `j` sites. -/
theorem exists_step_degree {p : ℝ} (hp : 2 < p) (j : ℕ)
    (hlim : ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∃ c : Finset Site → ℝ, ∀ᶠ R : ℝ in atTop,
      ∀ S ⊆ window L R, S.card = j → Set.InjOn (boxOf m R) S → Separated η R U S →
        |κ R S - c (S.image (boxOf m R))| ≤ δ)
    (hLp : ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∑ S ∈ (window L R).powersetCard j, |κ R S| ^ p * ((R ^ 3)⁻¹) ^ j ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∃ c : Finset Site → ℝ, ∀ᶠ R : ℝ in atTop,
      ∑ S ∈ (window L R).powersetCard j, (κ R S - stepKernel L m c R S) ^ 2 * ((R ^ 3)⁻¹) ^ j ≤ δ := by
  classical
  obtain ⟨C, hC⟩ := hLp
  set C' : ℝ := |C| + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  -- the level at which the kernel is cut
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ M ^ (2 - p) * C' ≤ δ / 3 := by
    have h1 := (tendsto_rpow_neg_atTop (show 0 < p - 2 by linarith)).mul_const C'
    rw [zero_mul] at h1
    obtain ⟨M, hM1, hM2⟩ := ((h1.eventually_lt_const (show 0 < δ / 3 by positivity)).and (eventually_gt_atTop 0)).exists
    refine ⟨M, hM2, ?_⟩
    rw [show 2 - p = -(p - 2) by ring]
    exact hM1.le
  set A : ℝ := ((2 * L + 1 : ℝ) ^ 3) ^ j with hA
  have hA0 : 0 < A := by positivity
  set B : ℝ := A * ((j + U.card) * 216) with hB
  have hB0 : 0 ≤ B := by positivity
  set η : ℝ := min 1 (δ / (3 * (M ^ 2 * B + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hηB : M ^ 2 * (B * η ^ 3) ≤ δ / 3 := by
    have h1 : η ^ 3 ≤ η := by
      have h2 : η ≤ 1 := min_le_left _ _
      calc η ^ 3 = η * η ^ 2 := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hη0.le h2) hη0.le
        _ = η := mul_one η
    have h3 : η ≤ δ / (3 * (M ^ 2 * B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : 0 ≤ M ^ 2 * B := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h4]
  set δ' : ℝ := √(δ / (3 * A)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'A : δ' ^ 2 * A = δ / 3 := by
    rw [hδ', Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨m₁, hm₁, hstep⟩ := hlim η δ' hη0 hδ'0
  refine ⟨m₁ + ⌈2 / η⌉₊, by omega, fun m hm => ?_⟩
  obtain ⟨c, hc⟩ := hstep m (by omega)
  have hm1 : 1 ≤ m := by omega
  have hηm : 2 ≤ η * m := by
    have h1 : (2 / η : ℝ) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / η⌉₊ ≤ m))
    rw [div_le_iff₀ hη0] at h1
    linarith
  refine ⟨fun T => if BoxSeparated η m U T then c T else 0, ?_⟩
  filter_upwards [hc, hC, eventually_ge_atTop 1, eventually_ge_atTop (1 / (2 * η))] with R hR1 hR2 hR hRη
  have hR0 : 0 < R := by linarith
  have hηR : 1 ≤ 2 * η * R := by
    rw [div_le_iff₀ (by positivity)] at hRη
    linarith
  have hw : 0 ≤ ((R ^ 3)⁻¹) ^ j := by positivity
  -- the bound for one set
  have hone : ∀ S ∈ (window L R).powersetCard j,
      (κ R S - stepKernel L m (fun T => if BoxSeparated η m U T then c T else 0) R S) ^ 2
        ≤ δ' ^ 2 + (if HasClosePair (2 * η) R U S then M ^ 2 else 0) + M ^ (2 - p) * |κ R S| ^ p := by
    intro S hS
    obtain ⟨hSΛ, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hlast : 0 ≤ M ^ (2 - p) * |κ R S| ^ p := by positivity
    have hmem : S.image (boxOf m R) ⊆ boxes L m := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact boxOf_mem_boxes hm1 hR0 (hSΛ hi)
    by_cases hgood : Set.InjOn (boxOf m R) S ∧ BoxSeparated η m U (S.image (boxOf m R))
    · have h1 := hR1 S hSΛ hScard hgood.1 (Separated.of_box hm1 hR0 hgood.1 hgood.2)
      rw [stepKernel, if_pos ⟨hgood.1, hmem⟩, if_pos hgood.2]
      have h2 : (κ R S - c (S.image (boxOf m R))) ^ 2 ≤ δ' ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : 0 ≤ (if HasClosePair (2 * η) R U S then M ^ 2 else 0) := by split_ifs <;> positivity
      linarith
    · have h1 : stepKernel L m (fun T => if BoxSeparated η m U T then c T else 0) R S = 0 := by
        rw [stepKernel]
        by_cases hinj : Set.InjOn (boxOf m R) S
        · rw [if_pos ⟨hinj, hmem⟩, if_neg fun h => hgood ⟨hinj, h⟩]
        · rw [if_neg fun h => hinj h.1]
      rw [h1, sub_zero, if_pos (hasClosePair_of_box hη0 hm1 hηm hR0 hgood), ← sq_abs]
      have h2 := sq_le_add_rpow hp hM0 (abs_nonneg (κ R S))
      have h3 : 0 ≤ δ' ^ 2 := by positivity
      linarith
  calc ∑ S ∈ (window L R).powersetCard j,
        (κ R S - stepKernel L m (fun T => if BoxSeparated η m U T then c T else 0) R S) ^ 2 * ((R ^ 3)⁻¹) ^ j
      ≤ ∑ S ∈ (window L R).powersetCard j, (δ' ^ 2 + (if HasClosePair (2 * η) R U S then M ^ 2 else 0)
          + M ^ (2 - p) * |κ R S| ^ p) * ((R ^ 3)⁻¹) ^ j :=
        Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (hone S hS) hw
    _ = δ' ^ 2 * ((((window L R).powersetCard j).card : ℝ) * ((R ^ 3)⁻¹) ^ j)
        + M ^ 2 * ((((window L R).powersetCard j).filter fun S => HasClosePair (2 * η) R U S).card
            * ((R ^ 3)⁻¹) ^ j)
        + M ^ (2 - p) * ∑ S ∈ (window L R).powersetCard j, |κ R S| ^ p * ((R ^ 3)⁻¹) ^ j := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · rw [Finset.sum_const, nsmul_eq_mul]
            ring
          · rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ δ' ^ 2 * A + M ^ 2 * (B * η ^ 3) + M ^ (2 - p) * C' := by
        have h1 := share_window_le L j hR
        have h2 := share_closePair_le L j U hη0 hR hηR
        have h3 : C ≤ C' := by linarith [le_abs_self C]
        have h4 : 0 ≤ M ^ (2 - p) := by positivity
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))) (mul_le_mul_of_nonneg_left (hR2.trans h3) h4)
    _ ≤ δ := by linarith

/-- **The criterion for the approximation by step kernels.** -/
theorem stepApprox_of_limits {p : ℝ} (hp : 2 < p)
    (hlim : ∀ (j : ℕ) (η δ : ℝ), 0 < η → 0 < δ → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∃ c : Finset Site → ℝ,
      ∀ᶠ R : ℝ in atTop, ∀ S ⊆ window L R, S.card = j → Set.InjOn (boxOf m R) S → Separated η R U S →
        |κ R S - c (S.image (boxOf m R))| ≤ δ)
    (hLp : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ R : ℝ in atTop,
      ∑ S ∈ (window L R).powersetCard j, |κ R S| ^ p * ((R ^ 3)⁻¹) ^ j ≤ C)
    (htail : ∀ δ : ℝ, 0 < δ → ∃ J : ℕ, ∀ᶠ R : ℝ in atTop,
      ∑ S ∈ (window L R).powerset.filter (fun S => ¬ S.card < J), κ R S ^ 2 * ((R ^ 3)⁻¹) ^ S.card ≤ δ) :
    StepApprox L κ := by
  classical
  intro δ hδ
  obtain ⟨J, hJ⟩ := htail (δ / 2) (by positivity)
  have hδJ : 0 < δ / (2 * (J + 1)) := by positivity
  choose m₀ hm₀ hdeg using fun j => exists_step_degree hp j (hlim j) (hLp j) hδJ
  refine ⟨1 + ∑ j ∈ Finset.range J, m₀ j, by omega, fun m hm => ?_⟩
  have hmj : ∀ j ∈ Finset.range J, m₀ j ≤ m := fun j hj => by
    have := Finset.single_le_sum (f := m₀) (fun j _ => Nat.zero_le _) hj
    omega
  have hex : ∀ j, ∃ c : Finset Site → ℝ, j < J → ∀ᶠ R : ℝ in atTop,
      ∑ S ∈ (window L R).powersetCard j, (κ R S - stepKernel L m c R S) ^ 2 * ((R ^ 3)⁻¹) ^ j ≤ δ / (2 * (J + 1)) := by
    intro j
    by_cases hj : j < J
    · obtain ⟨c, hc⟩ := hdeg j m (hmj j (Finset.mem_range.mpr hj))
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => 0, fun h => absurd h hj⟩
  choose c hc using hex
  have hall : ∀ᶠ R : ℝ in atTop, ∀ j ∈ Finset.range J, ∑ S ∈ (window L R).powersetCard j,
      (κ R S - stepKernel L m (c j) R S) ^ 2 * ((R ^ 3)⁻¹) ^ j ≤ δ / (2 * (J + 1)) :=
    (Finset.eventually_all _).mpr fun j hj => hc j (Finset.mem_range.mp hj)
  refine ⟨fun T => if T.card < J then c T.card T else 0, ?_⟩
  filter_upwards [hall, hJ] with R hR1 hR2
  set c' : Finset Site → ℝ := fun T => if T.card < J then c T.card T else 0 with hc'
  have hsmall : ∀ S : Finset Site, S.card < J → stepKernel L m c' R S = stepKernel L m (c S.card) R S := fun S hS => by
    rw [stepKernel, stepKernel]
    by_cases h : Set.InjOn (boxOf m R) S ∧ S.image (boxOf m R) ⊆ boxes L m
    · have hcard : (S.image (boxOf m R)).card = S.card := Finset.card_image_of_injOn h.1
      rw [if_pos h, if_pos h, hc']
      simp only
      rw [hcard, if_pos hS]
    · rw [if_neg h, if_neg h]
  have hlarge : ∀ S : Finset Site, ¬ S.card < J → stepKernel L m c' R S = 0 := fun S hS => by
    rw [stepKernel]
    by_cases h : Set.InjOn (boxOf m R) S ∧ S.image (boxOf m R) ⊆ boxes L m
    · have hcard : (S.image (boxOf m R)).card = S.card := Finset.card_image_of_injOn h.1
      rw [if_pos h, hc']
      simp only
      rw [hcard, if_neg hS]
    · rw [if_neg h]
  rw [← Finset.sum_filter_add_sum_filter_not _ fun S : Finset Site => S.card < J]
  have h1 : ∑ S ∈ (window L R).powerset.filter (fun S => S.card < J),
      (κ R S - stepKernel L m c' R S) ^ 2 * ((R ^ 3)⁻¹) ^ S.card ≤ δ / 2 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (window L R).powerset.filter fun S => S.card < J)
      (t := Finset.range J) (g := Finset.card)
      (fun S hS => Finset.mem_range.mpr (Finset.mem_filter.mp hS).2)
      (fun S => (κ R S - stepKernel L m c' R S) ^ 2 * ((R ^ 3)⁻¹) ^ S.card)
    rw [← hfib]
    have hterm : ∀ j ∈ Finset.range J, ∑ S ∈ ((window L R).powerset.filter fun S => S.card < J).filter fun S => S.card = j,
        (κ R S - stepKernel L m c' R S) ^ 2 * ((R ^ 3)⁻¹) ^ S.card ≤ δ / (2 * (J + 1)) := fun j hj => by
      refine le_trans (le_of_eq ?_) (hR1 j hj)
      have hset : ((window L R).powerset.filter fun S => S.card < J).filter (fun S => S.card = j)
          = (window L R).powersetCard j := by
        ext S
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, by rw [h.2]; exact Finset.mem_range.mp hj⟩, h.2⟩
      rw [hset]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hScard := (Finset.mem_powersetCard.mp hS).2
      rw [hsmall S (by rw [hScard]; exact Finset.mem_range.mp hj), hScard]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : ∑ S ∈ (window L R).powerset.filter (fun S => ¬ S.card < J),
      (κ R S - stepKernel L m c' R S) ^ 2 * ((R ^ 3)⁻¹) ^ S.card ≤ δ / 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun S hS => ?_)) hR2
    rw [hlarge S (Finset.mem_filter.mp hS).2, sub_zero]
  linarith

end RandomFieldIsing
