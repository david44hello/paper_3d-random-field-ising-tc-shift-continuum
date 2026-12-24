-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.BoxMean
public import RandomFieldIsing.Near.BoxRestore
public import RandomFieldIsing.Near.BoxTilt
public import RandomFieldIsing.Near.CleanOscillation
public import RandomFieldIsing.Weak.Oscillation

/-!
# Lemma 2.2 at a coupling near `β₀`, in a finite box

The argument of `Weak/Oscillation.lean` at the coupling `β₀ + s`.  All estimates hold in every box that contains the large
cube, with constants that depend neither on the box nor on `s`, as long as `(ε² + s) χ_{H d}` is small.  The averages
and the block spin are those of the critical model.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β₀ e K K' : ℝ}

/-- The constant of the one-spin estimate is bounded for bounded couplings. -/
theorem inv_one_sub_tanh_sq_le {β βmax : ℝ} (hβ : 0 ≤ β) (hβm : β ≤ βmax) :
    0 < 1 - Real.tanh (6 * β + 1) ^ 2 ∧
      (1 - Real.tanh (6 * β + 1) ^ 2)⁻¹ ≤ (1 - Real.tanh (6 * βmax + 1) ^ 2)⁻¹ := by
  have h0 : 0 ≤ Real.tanh (6 * β + 1) := by
    have := tanh_mono (show (0 : ℝ) ≤ 6 * β + 1 by linarith)
    rwa [Real.tanh_zero] at this
  have h1 : Real.tanh (6 * β + 1) ≤ Real.tanh (6 * βmax + 1) := tanh_mono (by linarith)
  have h2 : Real.tanh (6 * βmax + 1) < 1 := Real.tanh_lt_one _
  have h3 : 0 < 1 - Real.tanh (6 * βmax + 1) ^ 2 := by nlinarith
  exact ⟨by nlinarith, inv_anti₀ h3 (by nlinarith)⟩

/-- The mean of a spin with plus boundary at distance `H d`, against the average at the scale `d`. -/
theorem NearBounds.plus_le_of_le (hA : CriticalBounds β₀ e K) {β : ℝ} {M : ℕ} (hN : NearBounds β₀ β K' M) {d n : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hnM : n ≤ M) : plusMean β n ≤ K' * K * √(avg β₀ d) := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hK' : 0 < K' := by linarith [hN.one_le]
  have hAd := avg_pos hβ hd
  refine (hN.plus_le _ (hd.trans hdn) hnM).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) hK'.le
  rw [mul_pow, Real.sq_sqrt hAd.le]
  exact (hA.avg_le hβ hd hdn).trans (mul_le_mul_of_nonneg_right (by nlinarith [hA.one_le]) hAd.le)

/-- **The transfer of the range over the pinned block** from the field that vanishes on `H B` to the restored field. -/
theorem exists_box_range_transfer (hA : CriticalBounds β₀ e K) (hK' : 1 ≤ K')
    (hratio : AverageRatioBound (stateCorr β₀)) (βmax : ℝ) (H : ℕ) (hH : 1 ≤ H) {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (M : ℕ), NearBounds β₀ β K' M → β ≤ βmax →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (z : Site) (d : ℕ), 1 ≤ d → H * d ≤ M →
      ε ^ 2 * chi β₀ d ≤ Θ → ∀ m a₀ : Site → ℝ, (∀ x, |a₀ x| ≤ |ε|) →
      (∀ x ∈ closedCube z (H * d), a₀ x = 0) → (∀ x, x ∉ closedCube z (2 * (H * d)) → a₀ x = 0) →
      (∀ x ∈ closedCube z (2 * (H * d)), m x = 0) → ∀ F : (Site → Bool) → ℝ, Monotone F →
      DependsOn F ((closedCube z (2 * (H * d)) : Finset Site) : Set Site)ᶜ →
      ∀ Λ : Finset Site, closedCube z (2 * (H * d)) ⊆ Λ →
      |boxMeanRange β Λ ν m (restored a₀ ε (closedCube z (H * d))) (closedCube z d) F
          - boxMeanRange β Λ ν m a₀ (closedCube z d) F|
        ≤ C * (ε ^ 2 * chi β₀ d) * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
  classical
  have hβ₀ := hA.nonneg
  have hK := hA.K_pos hβ₀
  have hK'0 : 0 < K' := by linarith
  obtain ⟨Cs, hCs, hs⟩ := exists_small_mean_near hA hK' hΘ
  obtain ⟨Cl, hCl, hsum⟩ := exists_sum_sqrt_avg_le hβ₀ hratio H
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (1 - Real.tanh (6 * |βmax| + 1) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hT0 : 0 < T := by
    rw [hT]
    exact inv_pos.mpr (inv_one_sub_tanh_sq_le (abs_nonneg βmax) le_rfl).1
  refine ⟨2 * (T * (2 * (K' * K)) * (Cs * Cl)), by positivity, ?_⟩
  intro β M hN hβm ν _ hsymm hint hvar ε z d hd hHM hε m a₀ ha₀ ha₀H ha₀o hm F hmono hdep Λ hΛ
  have hβ := hN.nonneg
  obtain ⟨hden, hTle⟩ := inv_one_sub_tanh_sq_le hβ (hβm.trans (le_abs_self βmax))
  rw [← hT] at hTle
  obtain ⟨M', hM'⟩ := exists_bound_of_monotone hmono
  have hAd := avg_pos hβ₀ hd
  have hdn : d ≤ H * d := Nat.le_mul_of_pos_left d hH
  have hBH : closedCube z d ⊆ closedCube z (H * d) := closedCube_mono z hdn
  set W := closedCube z (H * d) \ closedCube z d with hW
  set l : Site → ℕ := fun i => min d (⌊dist i z⌋₊ - d) with hl
  have hpm := hN.plus_le_of_le hA hd hdn hHM
  have hR := boxRange_nonneg hβ Λ m ((closedCube z (2 * (H * d)) : Finset Site) : Set Site) hmono
  -- one constant pin
  have hpin : ∀ b : Bool,
      |∫ g, boxPin β Λ (mixedField m (restored a₀ ε (closedCube z (H * d))) g) (closedCube z d)
            (fun _ => b) F ∂fieldLaw ν
          - ∫ g, boxPin β Λ (mixedField m a₀ g) (closedCube z d) (fun _ => b) F ∂fieldLaw ν|
        ≤ T * (2 * (K' * K)) * (Cs * Cl)
          * (ε ^ 2 * chi β₀ d) * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
    intro b
    have hpinfield : ∀ g : Site → ℝ,
        boxPin β Λ (mixedField m (restored a₀ ε (closedCube z (H * d))) g) (closedCube z d) (fun _ => b) F
          = boxPin β Λ (mixedField m (restored a₀ ε W) g) (closedCube z d) (fun _ => b) F := fun g =>
      boxPin_congr_field β (B := ((closedCube z d : Finset Site) : Set Site)) (fun x _ hxB => by
        have hxB' : x ∉ closedCube z d := hxB
        have h1 : restored a₀ ε (closedCube z (H * d)) x = restored a₀ ε W x := by
          by_cases hx : x ∈ closedCube z (H * d)
          · rw [restored_of_mem a₀ ε hx, restored_of_mem a₀ ε (Finset.mem_sdiff.mpr ⟨hx, hxB'⟩)]
          · rw [restored_of_notMem a₀ ε hx, restored_of_notMem a₀ ε fun h => hx (Finset.mem_sdiff.mp h).1]
        simp only [mixedField, h1]) _ F
    simp only [hpinfield]
    have hdist : ∀ i ∈ W, ∃ n : ℕ, dist i z = n ∧ d < n := fun i hi => by
      obtain ⟨n, hn⟩ := exists_nat_dist i z
      refine ⟨n, hn, ?_⟩
      have h1 := (Finset.mem_sdiff.mp hi).2
      rw [mem_closedCube, hn] at h1
      exact_mod_cast not_le.mp h1
    have h := abs_integral_block_sub_le_near hA hβ (L := M) hΘ (hs β M hN) ν hsymm hint hvar (n := H * d) hd hdn
      (hdn.trans hHM) hε hΛ hBH
      (W := W) Finset.sdiff_subset Finset.sdiff_disjoint (fun _ => b) (m := m) ha₀
      (fun x hx => ha₀H x (Finset.mem_sdiff.mp hx).1) ha₀o (τ := 0) zero_le_one
      (fun x hx => by rw [hm x hx, abs_zero]) l
      (fun i hi => by
        obtain ⟨n, hn, hdn'⟩ := hdist i hi
        simp only [hl, hn, Nat.floor_natCast]
        omega)
      (fun i hi => Finset.disjoint_left.mpr fun y hy hy' => by
        obtain ⟨n, hn, hdn'⟩ := hdist i hi
        have h1 := mem_closedCube.mp hy
        have h2 := dist_lt_of_mem_openCube hy'
        have h3 := dist_triangle i y z
        rw [dist_comm i y, hn] at h3
        have h4 : (n : ℝ) < ((l i / 2 : ℕ) : ℝ) + d := by linarith
        have h5 : n < l i / 2 + d := by exact_mod_cast h4
        simp only [hl, hn, Nat.floor_natCast] at h5
        omega)
      (fun i _ => by rw [zero_mul]; exact Real.sqrt_nonneg _) hM' hmono hdep
    refine h.trans ?_
    have h1 : ∑ i ∈ W, Cs * √(avg β₀ (l i)) ≤ Cs * (Cl * ((d : ℝ) ^ 3 * √(avg β₀ d))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum z d hd) hCs.le
    have h2 : ε ^ 2 / (1 - Real.tanh (6 * β + 1) ^ 2)
          * (2 * plusMean β (H * d) * boxRange β Λ m (closedCube z (2 * (H * d))) F)
        ≤ ε ^ 2 * T * (2 * (K' * K * √(avg β₀ d)) * boxRange β Λ m (closedCube z (2 * (H * d))) F) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hTle (sq_nonneg ε))
        (mul_le_mul_of_nonneg_right (by linarith) hR)
        (mul_nonneg (mul_nonneg two_pos.le (plusMean_nonneg hβ _)) hR) (by positivity)
    refine (mul_le_mul h2 h1 (Finset.sum_nonneg fun i _ => by positivity) (by positivity)).trans
      (le_of_eq ?_)
    have h3 : √(avg β₀ d) * √(avg β₀ d) = avg β₀ d := Real.mul_self_sqrt hAd.le
    rw [chi_eq β₀ hd]
    calc _ = T * (2 * (K' * K)) * (Cs * Cl)
          * (ε ^ 2 * ((d : ℝ) ^ 3 * (√(avg β₀ d) * √(avg β₀ d))))
          * boxRange β Λ m (closedCube z (2 * (H * d))) F := by ring
      _ = _ := by rw [h3]
  -- the range is the difference of two pins
  have hcont : ∀ (a : Site → ℝ) (b : Bool), Integrable (fun g : Site → ℝ =>
      boxPin β Λ (mixedField m a g) (closedCube z d) (fun _ => b) F) (fieldLaw ν) := fun a b =>
    integrable_of_continuous_bounded ν
      ((continuous_boxPin β Λ (closedCube z d) (fun _ => b) F).comp (continuous_mixedField m a))
      fun g => abs_boxPin_le hβ Λ _ _ _ hM'
  have hsplit : ∀ a : Site → ℝ, boxMeanRange β Λ ν m a (closedCube z d) F
      = ∫ g, boxPin β Λ (mixedField m a g) (closedCube z d) (fun _ => true) F ∂fieldLaw ν
        - ∫ g, boxPin β Λ (mixedField m a g) (closedCube z d) (fun _ => false) F ∂fieldLaw ν := fun a => by
    rw [← integral_sub (hcont a true) (hcont a false)]
    rfl
  rw [hsplit, hsplit]
  have h1 := abs_le.mp (hpin true)
  have h2 := abs_le.mp (hpin false)
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- The mean of `F` under a tilt by the block spin, before and after the fields on `H B` are restored. -/
theorem exists_box_tilt_transfer (hA : CriticalBounds β₀ e K) (hK' : 1 ≤ K') (βmax : ℝ) (H : ℕ) (hH : 1 ≤ H) {Θ : ℝ}
    (hΘ : 0 < Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (M : ℕ), NearBounds β₀ β K' M → β ≤ βmax →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (z : Site) (d : ℕ), 1 ≤ d → H * d ≤ M →
      ε ^ 2 * chi β₀ d ≤ Θ → ∀ m a₀ : Site → ℝ, (∀ x, |a₀ x| ≤ |ε|) →
      (∀ x ∈ closedCube z (H * d), a₀ x = 0) → (∀ x, x ∉ closedCube z (2 * (H * d)) → a₀ x = 0) →
      (∀ x ∈ closedCube z (2 * (H * d)), m x = 0) → ∀ F : (Site → Bool) → ℝ, Monotone F →
      DependsOn F ((closedCube z (2 * (H * d)) : Finset Site) : Set Site)ᶜ →
      ∀ Λ : Finset Site, closedCube z (2 * (H * d)) ⊆ Λ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |∫ g, boxExpect β Λ (raise (mixedField m (restored a₀ ε (closedCube z (H * d))) g) (closedCube z d)
            (t * ((closedCube z d).card * √(avg β₀ d))⁻¹)) F ∂fieldLaw ν
          - ∫ g, boxExpect β Λ (raise (mixedField m a₀ g) (closedCube z d)
            (t * ((closedCube z d).card * √(avg β₀ d))⁻¹)) F ∂fieldLaw ν|
        ≤ C * (ε ^ 2 * chi β₀ d) * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
  classical
  have hβ₀ := hA.nonneg
  have hK := hA.K_pos hβ₀
  have hK'0 : 0 < K' := by linarith
  obtain ⟨Cs, hCs, hs⟩ := exists_small_mean_near hA hK' hΘ
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (1 - Real.tanh (6 * |βmax| + 1) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hT0 : 0 < T := by
    rw [hT]
    exact inv_pos.mpr (inv_one_sub_tanh_sq_le (abs_nonneg βmax) le_rfl).1
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  refine ⟨T * (2 * (K' * K)) * (Cs * (27 * (H : ℝ) ^ 3)), by positivity, ?_⟩
  intro β M hN hβm ν _ hsymm hint hvar ε z d hd hHM hε m a₀ ha₀ ha₀H ha₀o hm F hmono hdep Λ hΛ t ht0 ht1
  have hβ := hN.nonneg
  obtain ⟨hden, hTle⟩ := inv_one_sub_tanh_sq_le hβ (hβm.trans (le_abs_self βmax))
  rw [← hT] at hTle
  obtain ⟨M', hM'⟩ := exists_bound_of_monotone hmono
  have hAd := avg_pos hβ₀ hd
  have hdn : d ≤ H * d := Nat.le_mul_of_pos_left d hH
  have hn : 1 ≤ H * d := hd.trans hdn
  have hBB : closedCube z d ⊆ closedCube z (2 * (H * d)) := closedCube_mono z (by omega)
  obtain ⟨hw0, hw1, hwχ⟩ := hA.coefficient_bounds hd z
  set w := ((closedCube z d).card * √(avg β₀ d))⁻¹ with hw
  have hpm := hN.plus_le_of_le hA hd hdn hHM
  have hfield : ∀ (a g : Site → ℝ), raise (mixedField m a g) (closedCube z d) (t * w)
      = mixedField (raise m (closedCube z d) (t * w)) a g := fun a g => funext fun x => by
    simp only [raise, mixedField]; ring
  have hval : ∀ k : Site → ℝ, boxExpect β Λ k F
      = boxPin β Λ k ((∅ : Finset Site) : Set Site) (fun _ => true) F := fun k => by
    rw [Finset.coe_empty, boxPin_empty]
  simp only [hfield, hval]
  have hsw : 0 ≤ t * w := mul_nonneg ht0 hw0
  have hsw1 : t * w ≤ w := mul_le_of_le_one_left hw0 ht1
  have h := abs_integral_block_sub_le_near hA hβ (L := M) hΘ (hs β M hN) ν hsymm hint hvar (n := H * d) hd hdn
    (hdn.trans hHM) hε hΛ
    (P := ∅) (Finset.empty_subset _) (W := closedCube z (H * d)) Finset.Subset.rfl
    (Finset.disjoint_empty_right _) (fun _ => true) (m := raise m (closedCube z d) (t * w)) ha₀ ha₀H ha₀o
    (τ := t * w) (hsw1.trans hw1)
    (fun x hx => by
      rw [raise, hm x hx, zero_add]
      by_cases hxB : x ∈ closedCube z d
      · rw [if_pos hxB, mul_one, abs_of_nonneg hsw]
      · rw [if_neg hxB, mul_zero, abs_zero]; exact hsw)
    (fun _ => d) (fun _ _ => ⟨hd, le_rfl⟩) (fun _ _ => Finset.disjoint_empty_left _)
    (fun _ _ => (mul_le_mul_of_nonneg_right hsw1 (zero_le_one.trans (one_le_chi hβ₀ d))).trans hwχ)
    hM' hmono hdep
  refine h.trans ?_
  have hrange : boxRange β Λ (raise m (closedCube z d) (t * w)) (closedCube z (2 * (H * d))) F
      = boxRange β Λ m (closedCube z (2 * (H * d))) F :=
    boxRange_congr β hΛ (fun x _ hx => by
      rw [raise, if_neg fun h => hx (hBB h), mul_zero, add_zero]) F
  rw [hrange]
  have hR := boxRange_nonneg hβ Λ m ((closedCube z (2 * (H * d)) : Finset Site) : Set Site) hmono
  have h1 : ∑ i ∈ closedCube z (H * d), Cs * √(avg β₀ d)
      ≤ Cs * (27 * (H : ℝ) ^ 3) * ((d : ℝ) ^ 3 * √(avg β₀ d)) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_closedCube]
    have hn1 : (1 : ℝ) ≤ (H : ℝ) * d := by exact_mod_cast hn
    have h2 : (((2 * (H * d) + 1) ^ 3 : ℕ) : ℝ) ≤ 27 * (H : ℝ) ^ 3 * (d : ℝ) ^ 3 := by
      push_cast
      calc (2 * ((H : ℝ) * d) + 1) ^ 3 ≤ (3 * ((H : ℝ) * d)) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ 27 * (H : ℝ) ^ 3 * (d : ℝ) ^ 3 * (Cs * √(avg β₀ d)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have h2 : ε ^ 2 / (1 - Real.tanh (6 * β + 1) ^ 2)
        * (2 * plusMean β (H * d) * boxRange β Λ m (closedCube z (2 * (H * d))) F)
      ≤ ε ^ 2 * T * (2 * (K' * K * √(avg β₀ d)) * boxRange β Λ m (closedCube z (2 * (H * d))) F) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hTle (sq_nonneg ε))
      (mul_le_mul_of_nonneg_right (by linarith) hR)
      (mul_nonneg (mul_nonneg two_pos.le (plusMean_nonneg hβ _)) hR) (by positivity)
  refine (mul_le_mul h2 h1 (Finset.sum_nonneg fun i _ => by positivity) (by positivity)).trans
    (le_of_eq ?_)
  have h3 : √(avg β₀ d) * √(avg β₀ d) = avg β₀ d := Real.mul_self_sqrt hAd.le
  rw [chi_eq β₀ hd]
  calc _ = T * (2 * (K' * K)) * (Cs * (27 * (H : ℝ) ^ 3))
        * (ε ^ 2 * ((d : ℝ) ^ 3 * (√(avg β₀ d) * √(avg β₀ d))))
        * boxRange β Λ m (closedCube z (2 * (H * d))) F := by ring
    _ = _ := by rw [h3]

/-- The arithmetic of the forward difference with step `t`. -/
private theorem forward_difference_arith {C V t q R c₁ c₂ p₁ p₂ r₁ r₂ : ℝ} (hC : 0 < C) (hV : 0 < V) (ht : 0 < t)
    (hq : 0 ≤ q) (hR : 0 ≤ R) (h1 : |p₁ - r₁ - t * c₁| ≤ V * t ^ 2 * R) (h2 : |p₂ - r₂ - t * c₂| ≤ V * t ^ 2 * R)
    (h3 : |p₁ - p₂| ≤ C * q * R) (h4 : |r₁ - r₂| ≤ C * q * R) :
    |c₁ - c₂| ≤ (2 * C + 2 * V) * (t + q / t) * R := by
  obtain ⟨h11, h12⟩ := abs_le.mp h1
  obtain ⟨h21, h22⟩ := abs_le.mp h2
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  obtain ⟨h41, h42⟩ := abs_le.mp h4
  have h5 : t * |c₁ - c₂| ≤ 2 * C * (q * R) + 2 * V * (t ^ 2 * R) := by
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> rw [mul_sub] <;> linarith
  have h6 : t * ((2 * C + 2 * V) * (t + q / t) * R) = (2 * C + 2 * V) * (t ^ 2 * R + q * R) := by field_simp
  refine le_of_mul_le_mul_left (h5.trans ?_) ht
  rw [h6]
  have h7 : 0 ≤ C * (t ^ 2 * R) := by positivity
  have h8 : 0 ≤ V * (q * R) := by positivity
  linarith

/-- **The transfer of the covariance with the block spin,** by a forward difference of step `t`. -/
theorem exists_box_covar_transfer (hA : CriticalBounds β₀ e K) (hK' : 1 ≤ K') (βmax : ℝ) (H : ℕ) (hH : 2 ≤ H) {Θ : ℝ}
    (hΘ : 0 < Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (M : ℕ), NearBounds β₀ β K' M → β ≤ βmax →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (z : Site) (d : ℕ), 1 ≤ d → H * d ≤ M →
      ε ^ 2 * chi β₀ d ≤ Θ → ∀ m a₀ : Site → ℝ, (∀ x, |a₀ x| ≤ |ε|) →
      (∀ x ∈ closedCube z (H * d), a₀ x = 0) → (∀ x, x ∉ closedCube z (2 * (H * d)) → a₀ x = 0) →
      (∀ x ∈ closedCube z (2 * (H * d)), m x = 0) → ∀ F : (Site → Bool) → ℝ, Monotone F →
      DependsOn F ((closedCube z (2 * (H * d)) : Finset Site) : Set Site)ᶜ →
      ∀ Λ : Finset Site, closedCube z (2 * (H * d)) ⊆ Λ → ∀ t : ℝ, 0 < t → t ≤ 1 →
      |boxMeanCovar β Λ ν m (restored a₀ ε (closedCube z (H * d))) F (blockSpin (closedCube z d) (avg β₀ d))
          - boxMeanCovar β Λ ν m a₀ F (blockSpin (closedCube z d) (avg β₀ d))|
        ≤ C * (t + ε ^ 2 * chi β₀ d / t) * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
  classical
  have hβ₀ := hA.nonneg
  have hK := hA.K_pos hβ₀
  have hK'0 : 0 < K' := by linarith
  obtain ⟨C, hC, htilt⟩ := exists_box_tilt_transfer hA hK' βmax H (by omega) hΘ
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = K' * (4 * K) := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hV]; positivity
  refine ⟨2 * C + 2 * V, by positivity, ?_⟩
  intro β M hN hβm ν _ hsymm hint hvar ε z d hd hHM hε m a₀ ha₀ ha₀H ha₀o hm F hmono hdep Λ hΛ t ht0 ht1
  have hβ := hN.nonneg
  obtain ⟨M₁, hM₁⟩ := exists_bound_of_monotone hmono
  have hdn : 2 * d ≤ H * d := Nat.mul_le_mul_right d hH
  have hBB : closedCube z d ⊆ closedCube z (2 * (H * d)) := closedCube_mono z (by omega)
  obtain ⟨hw0, hw1, hwχ⟩ := hA.coefficient_bounds hd z
  have hZ := hA.blockSpin_eq hβ₀ β₀ (closedCube z d) (avg β₀ d)
  set w := ((closedCube z d).card * √(avg β₀ d))⁻¹ with hw
  have hZmono : Monotone (blockSpin (closedCube z d) (avg β₀ d)) := by
    rw [hZ]; exact linearSum_mono _ fun _ _ => hw0
  have hvarZ : ∀ g : Site → ℝ,
      boxCov β Λ g (linearSum (closedCube z d) fun _ => w) (linearSum (closedCube z d) fun _ => w) ≤ V := fun g => by
    have h1 := hN.boxCov_linearSum_le Λ (closedCube z d) g (fun x hx y hy => by
      have h2 := dist_triangle_right x y z
      have h3 := mem_closedCube.mp hx
      have h4 := mem_closedCube.mp hy
      have h5 : 2 * (d : ℝ) ≤ M := by exact_mod_cast hdn.trans hHM
      linarith) (d := fun _ => w) fun _ _ => hw0
    have h2 := mul_le_mul_of_nonneg_left (hA.quadForm_blockSpin_le hβ₀ z hd) hK'0.le
    rw [hV]
    exact h1.trans h2
  have hR := boxRange_nonneg hβ Λ m ((closedCube z (2 * (H * d)) : Finset Site) : Set Site) hmono
  have hBΛ := hBB.trans hΛ
  -- the forward difference for one of the two laws of the fields
  have hone : ∀ a : Site → ℝ, (∀ x, x ∉ closedCube z (2 * (H * d)) → a x = 0) →
      |(∫ g, boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (t * w)) F ∂fieldLaw ν)
          - (∫ g, boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (0 * w)) F ∂fieldLaw ν)
          - t * boxMeanCovar β Λ ν m a F (blockSpin (closedCube z d) (avg β₀ d))|
        ≤ V * t ^ 2 * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
    intro a ha
    have hfield : ∀ (u : ℝ) (g : Site → ℝ), raise (mixedField m a g) (closedCube z d) (u * w)
        = mixedField (raise m (closedCube z d) (u * w)) a g := fun u g => funext fun x => by
      simp only [raise, mixedField]; ring
    have hi : ∀ u : ℝ, Integrable (fun g : Site → ℝ =>
        boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (u * w)) F) (fieldLaw ν) := fun u => by
      simp only [hfield]
      exact integrable_of_continuous_bounded ν
        ((continuous_boxExpect β Λ F).comp (continuous_mixedField _ a))
        fun g => abs_boxExpect_le β Λ _ hM₁
    have hic := integrable_boxCov_of_monotone Λ ν β m a hmono hZmono
    have hi2 : Integrable (fun g : Site → ℝ =>
        boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (t * w)) F
          - boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (0 * w)) F) (fieldLaw ν) :=
      (hi t).sub (hi 0)
    rw [boxMeanCovar, ← integral_sub (hi t) (hi 0), ← integral_const_mul, ← integral_sub hi2 (hic.const_mul t)]
    have hpt : ∀ g : Site → ℝ, ‖boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (t * w)) F
        - boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (0 * w)) F
        - t * boxCov β Λ (mixedField m a g) F (blockSpin (closedCube z d) (avg β₀ d))‖
        ≤ V * t ^ 2 * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
      intro g
      have h0 : raise (mixedField m a g) (closedCube z d) (0 * w) = mixedField m a g :=
        funext fun x => by simp [raise]
      rw [Real.norm_eq_abs, h0, hZ]
      refine (abs_boxExpect_raise_sub_le_of_var hβ hBΛ (mixedField m a g) hmono hvarZ hV0.le ht0.le).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (boxRange_mono hβ Λ _ (Finset.coe_subset.mpr hBB) hmono).trans (le_of_eq ?_)
      exact boxRange_congr β hΛ (fun x _ hx => by
        simp only [mixedField, ha x hx, zero_mul, add_zero]) F
    have h := norm_integral_le_of_norm_le_const (μ := fieldLaw ν) (Eventually.of_forall hpt)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hrest : ∀ x, x ∉ closedCube z (2 * (H * d)) → restored a₀ ε (closedCube z (H * d)) x = 0 :=
    fun x hx => by
      rw [restored_of_notMem a₀ ε fun h => hx (closedCube_mono z (by omega) h)]; exact ha₀o x hx
  exact forward_difference_arith hC hV0 ht0
    (mul_nonneg (sq_nonneg ε) (zero_le_one.trans (one_le_chi hβ₀ d))) hR (hone _ hrest) (hone a₀ ha₀o)
    (htilt β M hN hβm ν hsymm hint hvar ε z d hd hHM hε m a₀ ha₀ ha₀H ha₀o hm F hmono hdep Λ hΛ t ht0.le ht1)
    (htilt β M hN hβm ν hsymm hint hvar ε z d hd hHM hε m a₀ ha₀ ha₀H ha₀o hm F hmono hdep Λ hΛ 0 le_rfl
      zero_le_one)

end RandomFieldIsing
