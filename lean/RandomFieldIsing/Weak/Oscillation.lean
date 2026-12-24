-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.BlockRestore
public import RandomFieldIsing.Weak.Tilt

/-!
# Lemma 2.2: pinning a block against tilting it, in a weak random field
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The range over the spins of `B` does not see the fields on `B`. -/
theorem stateRange_congr {k k' : Site → ℝ} {B : Finset Site} (h : ∀ x, x ∉ B → k x = k' x)
    {F : (Site → Bool) → ℝ} (hF : Continuous F) : stateRange β k B F = stateRange β k' B F := by
  refine tendsto_nhds_unique (tendsto_boxRange_cube hβ hplus k B hF)
    ((tendsto_boxRange_cube hβ hplus k' B hF).congr' ?_)
  obtain ⟨N, hN⟩ := exists_cube_superset B
  filter_upwards [eventually_ge_atTop N] with n hn
  exact boxRange_congr β (hN n hn) (fun x _ hx => (h x hx).symm) F

/-- (15.9) for every field that vanishes on the large cube, by cutting the field off far away. -/
theorem oscillation_of_vanishing {H : ℕ} {δ M : ℝ}
    (hbound : ∀ (z : Site) (d : ℕ), 1 ≤ d →
      ∀ g : Site → ℝ, g.support.Finite → (∀ x ∈ closedCube z (H * d), g x = 0) →
      ∀ F : (Site → Bool) → ℝ, Monotone F →
        (∃ T : Finset Site, DependsOn F T ∧ Disjoint T (closedCube z (H * d))) →
        pinnedRange (fieldState β g) F (closedCube z d)
          ≤ δ * pinnedRange (fieldState β g) F (closedCube z (H * d))
            + M * ProbabilityTheory.covariance F (blockSpin (closedCube z d) (avg β d))
                (fieldState β g : Measure (Site → Bool)))
    {z : Site} {d : ℕ} (hd : 1 ≤ d) {k : Site → ℝ} (hk : ∀ x ∈ closedCube z (H * d), k x = 0)
    {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ)
    (hZ : IsLocal (blockSpin (closedCube z d) (avg β d))) :
    stateRange β k (closedCube z d) F ≤ δ * stateRange β k (closedCube z (H * d)) F
      + M * covar β k F (blockSpin (closedCube z d) (avg β d)) := by
  classical
  obtain ⟨m, hm⟩ := id hF
  have hdepT : DependsOn F ((cube m \ closedCube z (H * d) : Finset Site) : Set Site) := by
    intro σ τ hστ
    let ρ : Site → Bool := fun x => if x ∈ closedCube z (H * d) then σ x else τ x
    have h1 : F σ = F ρ := hm fun x hx => by
      by_cases hxQ : x ∈ closedCube z (H * d)
      · simp only [ρ, if_pos hxQ]
      · simp only [ρ, if_neg hxQ]; exact hστ x (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩)
    have h2 : F ρ = F τ := hdep fun x hx => by
      have hxQ : x ∉ closedCube z (H * d) := hx
      simp only [ρ, if_neg hxQ]
    exact h1.trans h2
  let G : ℕ → Site → ℝ := fun n x => if x ∈ cube n then k x else 0
  have hG : ∀ m, ∀ᶠ n in atTop, ∀ y ∈ cube m, G n y = k y := fun m =>
    (eventually_ge_atTop m).mono fun n hn y hy => if_pos (cube_mono hn hy)
  refine le_of_tendsto_of_tendsto' (tendsto_stateRange hβ hplus k hG (closedCube z d) hF)
    (((tendsto_stateRange hβ hplus k hG (closedCube z (H * d)) hF).const_mul _).add
      ((tendsto_covar hβ hplus k hG hF hZ).const_mul _)) fun n => ?_
  refine hbound z d hd (G n) ?_ (fun x hx => ?_) F hmono ⟨_, hdepT, Finset.sdiff_disjoint⟩
  · refine (cube n).finite_toSet.subset fun x hx => ?_
    by_contra hxn
    exact hx (if_neg hxn)
  · simp only [G, hk x hx, ite_self]

end State

/-! ### The two transfers -/

section Transfer

variable {e K : ℝ} (hA : CriticalBounds β e K)

include hA

/-- **The transfer of the range over the pinned block** from the field that vanishes on `H B` to the restored
field, in infinite volume. -/
theorem exists_range_transfer (hratio : AverageRatioBound (stateCorr β)) (H : ℕ) (hH : 1 ≤ H) {Θ : ℝ}
    (hΘ : 0 < Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (z : Site) (d : ℕ), 1 ≤ d →
      ε ^ 2 * chi β d ≤ Θ → ∀ m a₀ : Site → ℝ, (∀ x, |a₀ x| ≤ |ε|) →
      (∀ x ∈ closedCube z (H * d), a₀ x = 0) → (∀ x, x ∉ closedCube z (2 * (H * d)) → a₀ x = 0) →
      (∀ x ∈ closedCube z (2 * (H * d)), m x = 0) → ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
      DependsOn F ((closedCube z (2 * (H * d)) : Finset Site) : Set Site)ᶜ →
      |meanRange β ν m (restored a₀ ε (closedCube z (H * d))) (closedCube z d) F
          - meanRange β ν m a₀ (closedCube z d) F|
        ≤ C * (ε ^ 2 * chi β d) * stateRange β m (closedCube z (2 * (H * d))) F := by
  classical
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hK := hA.K_pos hβ
  obtain ⟨Cs, hCs, hs⟩ := exists_small_mean hA hΘ
  obtain ⟨Cl, hCl, hsum⟩ := exists_sum_sqrt_avg_le hβ hratio H
  have ht : Real.tanh (6 * β + 1) ∈ Set.Ioo (-1 : ℝ) 1 := Real.tanh_bijOn.mapsTo (Set.mem_univ _)
  have hden : 0 < 1 - Real.tanh (6 * β + 1) ^ 2 := by nlinarith [ht.1, ht.2]
  refine ⟨2 * ((1 - Real.tanh (6 * β + 1) ^ 2)⁻¹ * (2 * (K * (K * 1))) * (Cs * Cl)), by positivity, ?_⟩
  intro ν _ hsymm hint hvar ε z d hd hε m a₀ ha₀ ha₀H ha₀o hm F hF hmono hdep
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hAd := avg_pos hβ hd
  have hdn : d ≤ H * d := Nat.le_mul_of_pos_left d hH
  have hn : 1 ≤ H * d := hd.trans hdn
  have hBH : closedCube z d ⊆ closedCube z (H * d) := closedCube_mono z hdn
  set W := closedCube z (H * d) \ closedCube z d with hW
  set l : Site → ℕ := fun i => min d (⌊dist i z⌋₊ - d) with hl
  -- the plus mean
  have hpm : plusMean β (H * d) ≤ K * (K * 1) * √(avg β d) := by
    refine (hA.plus_le _ hn).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [mul_one]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hAd.le]
    exact (hA.avg_le hβ hd hdn).trans (mul_le_mul_of_nonneg_right (by nlinarith [hA.one_le]) hAd.le)
  -- one constant pin in a box
  have hpin : ∀ (Λ : Finset Site), closedCube z (2 * (H * d)) ⊆ Λ → ∀ b : Bool,
      |∫ g, boxPin β Λ (mixedField m (restored a₀ ε (closedCube z (H * d))) g) (closedCube z d)
            (fun _ => b) F ∂fieldLaw ν
          - ∫ g, boxPin β Λ (mixedField m a₀ g) (closedCube z d) (fun _ => b) F ∂fieldLaw ν|
        ≤ (1 - Real.tanh (6 * β + 1) ^ 2)⁻¹ * (2 * (K * (K * 1))) * (Cs * Cl)
          * (ε ^ 2 * chi β d) * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
    intro Λ hΛ b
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
    have h := abs_integral_block_sub_le hA hΘ hs ν hsymm hint hvar (n := H * d) hd hdn hε hΛ hBH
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
      (fun i _ => by rw [zero_mul]; exact Real.sqrt_nonneg _) hM hmono hdep
    refine h.trans ?_
    have hR := boxRange_nonneg hβ Λ m ((closedCube z (2 * (H * d)) : Finset Site) : Set Site) hmono
    have h1 : ∑ i ∈ W, Cs * √(avg β (l i)) ≤ Cs * (Cl * ((d : ℝ) ^ 3 * √(avg β d))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum z d hd) hCs.le
    have h2 : ε ^ 2 / (1 - Real.tanh (6 * β + 1) ^ 2)
          * (2 * plusMean β (H * d) * boxRange β Λ m (closedCube z (2 * (H * d))) F)
        ≤ ε ^ 2 / (1 - Real.tanh (6 * β + 1) ^ 2)
          * (2 * (K * (K * 1) * √(avg β d)) * boxRange β Λ m (closedCube z (2 * (H * d))) F) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hR) (by positivity)
      linarith
    refine (mul_le_mul h2 h1 (Finset.sum_nonneg fun i _ => by positivity) (by positivity)).trans
      (le_of_eq ?_)
    have h3 : √(avg β d) * √(avg β d) = avg β d := Real.mul_self_sqrt hAd.le
    rw [chi_eq β hd]
    calc _ = (1 - Real.tanh (6 * β + 1) ^ 2)⁻¹ * (2 * (K * (K * 1))) * (Cs * Cl)
          * (ε ^ 2 * ((d : ℝ) ^ 3 * (√(avg β d) * √(avg β d))))
          * boxRange β Λ m (closedCube z (2 * (H * d))) F := by ring
      _ = _ := by rw [h3]
  -- the range in a box
  have hcont : ∀ (Λ : Finset Site) (a : Site → ℝ) (b : Bool), Integrable (fun g : Site → ℝ =>
      boxPin β Λ (mixedField m a g) (closedCube z d) (fun _ => b) F) (fieldLaw ν) := fun Λ a b =>
    integrable_of_continuous_bounded ν
      ((continuous_boxPin β Λ (closedCube z d) (fun _ => b) F).comp (continuous_mixedField m a))
      fun g => abs_boxPin_le hβ Λ _ _ _ hM
  have hbox : ∀ Λ : Finset Site, closedCube z (2 * (H * d)) ⊆ Λ →
      |∫ g, boxRange β Λ (mixedField m (restored a₀ ε (closedCube z (H * d))) g) (closedCube z d) F
            ∂fieldLaw ν
          - ∫ g, boxRange β Λ (mixedField m a₀ g) (closedCube z d) F ∂fieldLaw ν|
        ≤ 2 * ((1 - Real.tanh (6 * β + 1) ^ 2)⁻¹ * (2 * (K * (K * 1))) * (Cs * Cl))
          * (ε ^ 2 * chi β d) * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
    intro Λ hΛ
    simp only [boxRange]
    rw [integral_sub (hcont Λ _ true) (hcont Λ _ false), integral_sub (hcont Λ _ true) (hcont Λ _ false)]
    have h1 := abs_le.mp (hpin Λ hΛ true)
    have h2 := abs_le.mp (hpin Λ hΛ false)
    simp only [boxRange] at h1 h2
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  obtain ⟨N, hN⟩ := exists_cube_superset (closedCube z (2 * (H * d)))
  refine le_of_tendsto_of_tendsto
    (((tendsto_integral_boxRange hβ hplus ν m _ (closedCube z d) hF).sub
      (tendsto_integral_boxRange hβ hplus ν m a₀ (closedCube z d) hF)).abs)
    ((tendsto_boxRange_cube hβ hplus m (closedCube z (2 * (H * d))) hF.continuous).const_mul _) ?_
  filter_upwards [eventually_ge_atTop N] with n hn using hbox (cube n) (hN n hn)

/-- The coefficient of the block spin. -/
theorem CriticalBounds.coefficient_bounds {d : ℕ} (hd : 1 ≤ d) (z : Site) :
    0 ≤ ((closedCube z d).card * √(avg β d))⁻¹ ∧ ((closedCube z d).card * √(avg β d))⁻¹ ≤ 1 ∧
      ((closedCube z d).card * √(avg β d))⁻¹ * chi β d ≤ √(avg β d) := by
  have hβ := hA.nonneg
  have hAd := avg_pos hβ hd
  have hsA := Real.sqrt_pos.mpr hAd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hchi := one_le_chi hβ d
  rw [chi_eq β hd] at hchi ⊢
  have hcard : (d : ℝ) ^ 3 ≤ (closedCube z d).card := by
    rw [card_closedCube]
    push_cast
    gcongr
    linarith
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have hc0 : (0 : ℝ) < (closedCube z d).card := by linarith
  have hsq : √(avg β d) * √(avg β d) = avg β d := Real.mul_self_sqrt hAd.le
  refine ⟨by positivity, ?_, ?_⟩
  · refine inv_le_one_of_one_le₀ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard hsA.le)
    refine (one_le_sq_iff₀ (by positivity)).mp ?_
    calc (1 : ℝ) ≤ (d : ℝ) ^ 3 * avg β d := hchi
      _ ≤ (d : ℝ) ^ 3 * ((d : ℝ) ^ 3 * avg β d) := le_mul_of_one_le_left (by positivity) hd3
      _ = ((d : ℝ) ^ 3 * √(avg β d)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hAd.le]; ring
  · rw [inv_mul_le_iff₀ (by positivity)]
    calc (d : ℝ) ^ 3 * avg β d ≤ (closedCube z d).card * avg β d :=
          mul_le_mul_of_nonneg_right hcard hAd.le
      _ = (closedCube z d).card * √(avg β d) * √(avg β d) := by rw [mul_assoc, hsq]

/-- The mean of `F` under a tilt by the block spin, before and after the fields on `H B` are restored. -/
private theorem exists_tilt_transfer (H : ℕ) (hH : 1 ≤ H) {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (z : Site) (d : ℕ), 1 ≤ d →
      ε ^ 2 * chi β d ≤ Θ → ∀ m a₀ : Site → ℝ, (∀ x, |a₀ x| ≤ |ε|) →
      (∀ x ∈ closedCube z (H * d), a₀ x = 0) → (∀ x, x ∉ closedCube z (2 * (H * d)) → a₀ x = 0) →
      (∀ x ∈ closedCube z (2 * (H * d)), m x = 0) → ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
      DependsOn F ((closedCube z (2 * (H * d)) : Finset Site) : Set Site)ᶜ →
      ∀ Λ : Finset Site, closedCube z (2 * (H * d)) ⊆ Λ → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      |∫ g, boxExpect β Λ (raise (mixedField m (restored a₀ ε (closedCube z (H * d))) g) (closedCube z d)
            (s * ((closedCube z d).card * √(avg β d))⁻¹)) F ∂fieldLaw ν
          - ∫ g, boxExpect β Λ (raise (mixedField m a₀ g) (closedCube z d)
            (s * ((closedCube z d).card * √(avg β d))⁻¹)) F ∂fieldLaw ν|
        ≤ C * (ε ^ 2 * chi β d) * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
  classical
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  obtain ⟨Cs, hCs, hs⟩ := exists_small_mean hA hΘ
  have ht : Real.tanh (6 * β + 1) ∈ Set.Ioo (-1 : ℝ) 1 := Real.tanh_bijOn.mapsTo (Set.mem_univ _)
  have hden : 0 < 1 - Real.tanh (6 * β + 1) ^ 2 := by nlinarith [ht.1, ht.2]
  refine ⟨(1 - Real.tanh (6 * β + 1) ^ 2)⁻¹ * (2 * (K * (K * 1))) * (Cs * (27 * (H : ℝ) ^ 3)),
    by positivity, ?_⟩
  intro ν _ hsymm hint hvar ε z d hd hε m a₀ ha₀ ha₀H ha₀o hm F hF hmono hdep Λ hΛ s hs0 hs1
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hAd := avg_pos hβ hd
  have hdn : d ≤ H * d := Nat.le_mul_of_pos_left d hH
  have hn : 1 ≤ H * d := hd.trans hdn
  have hBH : closedCube z d ⊆ closedCube z (H * d) := closedCube_mono z hdn
  have hBB : closedCube z d ⊆ closedCube z (2 * (H * d)) := closedCube_mono z (by omega)
  obtain ⟨hw0, hw1, hwχ⟩ := hA.coefficient_bounds hd z
  set w := ((closedCube z d).card * √(avg β d))⁻¹ with hw
  have hpm : plusMean β (H * d) ≤ K * (K * 1) * √(avg β d) := by
    refine (hA.plus_le _ hn).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [mul_one]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hAd.le]
    exact (hA.avg_le hβ hd hdn).trans (mul_le_mul_of_nonneg_right (by nlinarith [hA.one_le]) hAd.le)
  have hfield : ∀ (a g : Site → ℝ), raise (mixedField m a g) (closedCube z d) (s * w)
      = mixedField (raise m (closedCube z d) (s * w)) a g := fun a g => funext fun x => by
    simp only [raise, mixedField]; ring
  have hval : ∀ k : Site → ℝ, boxExpect β Λ k F
      = boxPin β Λ k ((∅ : Finset Site) : Set Site) (fun _ => true) F := fun k => by
    rw [Finset.coe_empty, boxPin_empty]
  simp only [hfield, hval]
  have hsw : 0 ≤ s * w := mul_nonneg hs0 hw0
  have hsw1 : s * w ≤ w := mul_le_of_le_one_left hw0 hs1
  have h := abs_integral_block_sub_le hA hΘ hs ν hsymm hint hvar (n := H * d) hd hdn hε hΛ
    (P := ∅) (Finset.empty_subset _) (W := closedCube z (H * d)) Finset.Subset.rfl
    (Finset.disjoint_empty_right _) (fun _ => true) (m := raise m (closedCube z d) (s * w)) ha₀ ha₀H ha₀o
    (τ := s * w) (hsw1.trans hw1)
    (fun x hx => by
      rw [raise, hm x hx, zero_add]
      by_cases hxB : x ∈ closedCube z d
      · rw [if_pos hxB, mul_one, abs_of_nonneg hsw]
      · rw [if_neg hxB, mul_zero, abs_zero]; exact hsw)
    (fun _ => d) (fun _ _ => ⟨hd, le_rfl⟩) (fun _ _ => Finset.disjoint_empty_left _)
    (fun _ _ => (mul_le_mul_of_nonneg_right hsw1 (zero_le_one.trans (one_le_chi hβ d))).trans hwχ)
    hM hmono hdep
  refine h.trans ?_
  have hrange : boxRange β Λ (raise m (closedCube z d) (s * w)) (closedCube z (2 * (H * d))) F
      = boxRange β Λ m (closedCube z (2 * (H * d))) F :=
    boxRange_congr β hΛ (fun x _ hx => by
      rw [raise, if_neg fun h => hx (hBB h), mul_zero, add_zero]) F
  rw [hrange]
  have hR := boxRange_nonneg hβ Λ m ((closedCube z (2 * (H * d)) : Finset Site) : Set Site) hmono
  have h1 : ∑ i ∈ closedCube z (H * d), Cs * √(avg β d)
      ≤ Cs * (27 * (H : ℝ) ^ 3) * ((d : ℝ) ^ 3 * √(avg β d)) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_closedCube]
    have hn1 : (1 : ℝ) ≤ (H : ℝ) * d := by exact_mod_cast hn
    have h2 : (((2 * (H * d) + 1) ^ 3 : ℕ) : ℝ) ≤ 27 * (H : ℝ) ^ 3 * (d : ℝ) ^ 3 := by
      push_cast
      calc (2 * ((H : ℝ) * d) + 1) ^ 3 ≤ (3 * ((H : ℝ) * d)) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ 27 * (H : ℝ) ^ 3 * (d : ℝ) ^ 3 * (Cs * √(avg β d)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have h2 : ε ^ 2 / (1 - Real.tanh (6 * β + 1) ^ 2)
        * (2 * plusMean β (H * d) * boxRange β Λ m (closedCube z (2 * (H * d))) F)
      ≤ ε ^ 2 / (1 - Real.tanh (6 * β + 1) ^ 2)
        * (2 * (K * (K * 1) * √(avg β d)) * boxRange β Λ m (closedCube z (2 * (H * d))) F) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hR) (by positivity)
    linarith
  refine (mul_le_mul h2 h1 (Finset.sum_nonneg fun i _ => by positivity) (by positivity)).trans
    (le_of_eq ?_)
  have h3 : √(avg β d) * √(avg β d) = avg β d := Real.mul_self_sqrt hAd.le
  rw [chi_eq β hd]
  calc _ = (1 - Real.tanh (6 * β + 1) ^ 2)⁻¹ * (2 * (K * (K * 1))) * (Cs * (27 * (H : ℝ) ^ 3))
        * (ε ^ 2 * ((d : ℝ) ^ 3 * (√(avg β d) * √(avg β d))))
        * boxRange β Λ m (closedCube z (2 * (H * d))) F := by ring
    _ = _ := by rw [h3]

/-- **The transfer of the covariance with the block spin,** by a forward difference of step `s`. -/
theorem exists_covar_transfer (H : ℕ) (hH : 1 ≤ H) {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (z : Site) (d : ℕ), 1 ≤ d →
      ε ^ 2 * chi β d ≤ Θ → ∀ m a₀ : Site → ℝ, (∀ x, |a₀ x| ≤ |ε|) →
      (∀ x ∈ closedCube z (H * d), a₀ x = 0) → (∀ x, x ∉ closedCube z (2 * (H * d)) → a₀ x = 0) →
      (∀ x ∈ closedCube z (2 * (H * d)), m x = 0) → ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
      DependsOn F ((closedCube z (2 * (H * d)) : Finset Site) : Set Site)ᶜ → ∀ s : ℝ, 0 < s → s ≤ 1 →
      |meanCovar β ν m (restored a₀ ε (closedCube z (H * d))) F (blockSpin (closedCube z d) (avg β d))
          - meanCovar β ν m a₀ F (blockSpin (closedCube z d) (avg β d))|
        ≤ C * (s + ε ^ 2 * chi β d / s) * stateRange β m (closedCube z (2 * (H * d))) F := by
  classical
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hK := hA.K_pos hβ
  obtain ⟨C, hC, htilt⟩ := exists_tilt_transfer hA H hH hΘ
  refine ⟨2 * C + 8 * K, by positivity, ?_⟩
  intro ν _ hsymm hint hvar ε z d hd hε m a₀ ha₀ ha₀H ha₀o hm F hF hmono hdep s hs0 hs1
  obtain ⟨M, hM⟩ := hF.exists_bound
  have hdn : d ≤ H * d := Nat.le_mul_of_pos_left d hH
  have hBB : closedCube z d ⊆ closedCube z (2 * (H * d)) := closedCube_mono z (by omega)
  obtain ⟨hw0, hw1, hwχ⟩ := hA.coefficient_bounds hd z
  have hZ := hA.blockSpin_eq hβ β (closedCube z d) (avg β d)
  have hV := hA.quadForm_blockSpin_le hβ z hd
  set w := ((closedCube z d).card * √(avg β d))⁻¹ with hw
  have hZloc : IsLocal (blockSpin (closedCube z d) (avg β d)) := by
    rw [hZ]; exact isLocal_of_dependsOn (dependsOn_linearSum _ _)
  obtain ⟨M', hM'⟩ := hZloc.exists_bound
  have hbox : ∀ Λ : Finset Site, closedCube z (2 * (H * d)) ⊆ Λ →
      |∫ g, boxCov β Λ (mixedField m (restored a₀ ε (closedCube z (H * d))) g) F
            (blockSpin (closedCube z d) (avg β d)) ∂fieldLaw ν
          - ∫ g, boxCov β Λ (mixedField m a₀ g) F (blockSpin (closedCube z d) (avg β d)) ∂fieldLaw ν|
        ≤ (2 * C + 8 * K) * (s + ε ^ 2 * chi β d / s)
          * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
    intro Λ hΛ
    have hR := boxRange_nonneg hβ Λ m ((closedCube z (2 * (H * d)) : Finset Site) : Set Site) hmono
    have hBΛ := hBB.trans hΛ
    -- the forward difference for one of the two laws of the fields
    have hone : ∀ a : Site → ℝ, (∀ x, x ∉ closedCube z (2 * (H * d)) → a x = 0) →
        |(∫ g, boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (s * w)) F ∂fieldLaw ν)
            - (∫ g, boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (0 * w)) F ∂fieldLaw ν)
            - s * ∫ g, boxCov β Λ (mixedField m a g) F (blockSpin (closedCube z d) (avg β d)) ∂fieldLaw ν|
          ≤ 4 * K * s ^ 2 * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
      intro a ha
      have hfield : ∀ (u : ℝ) (g : Site → ℝ), raise (mixedField m a g) (closedCube z d) (u * w)
          = mixedField (raise m (closedCube z d) (u * w)) a g := fun u g => funext fun x => by
        simp only [raise, mixedField]; ring
      have hi : ∀ u : ℝ, Integrable (fun g : Site → ℝ =>
          boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (u * w)) F) (fieldLaw ν) := fun u => by
        simp only [hfield]
        exact integrable_of_continuous_bounded ν
          ((continuous_boxExpect β Λ F).comp (continuous_mixedField _ a))
          fun g => abs_boxExpect_le β Λ _ hM
      have hic : Integrable (fun g : Site → ℝ => boxCov β Λ (mixedField m a g) F
          (blockSpin (closedCube z d) (avg β d))) (fieldLaw ν) :=
        integrable_of_continuous_bounded ν
          ((continuous_boxCov β Λ F _).comp (continuous_mixedField m a)) fun g => abs_boxCov_le β Λ _ hM hM'
      have hi2 : Integrable (fun g : Site → ℝ =>
          boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (s * w)) F
            - boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (0 * w)) F) (fieldLaw ν) :=
        (hi s).sub (hi 0)
      rw [← integral_sub (hi s) (hi 0), ← integral_const_mul, ← integral_sub hi2 (hic.const_mul s)]
      have hpt : ∀ g : Site → ℝ, ‖boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (s * w)) F
          - boxExpect β Λ (raise (mixedField m a g) (closedCube z d) (0 * w)) F
          - s * boxCov β Λ (mixedField m a g) F (blockSpin (closedCube z d) (avg β d))‖
          ≤ 4 * K * s ^ 2 * boxRange β Λ m (closedCube z (2 * (H * d))) F := by
        intro g
        have h0 : raise (mixedField m a g) (closedCube z d) (0 * w) = mixedField m a g :=
          funext fun x => by simp [raise]
        rw [Real.norm_eq_abs, h0, hZ]
        refine (abs_boxExpect_raise_sub_le hβ hBΛ (mixedField m a g) hmono hw0 hV hs0.le).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (boxRange_mono hβ Λ _ (Finset.coe_subset.mpr hBB) hmono).trans (le_of_eq ?_)
        exact boxRange_congr β hΛ (fun x _ hx => by
          simp only [mixedField, ha x hx, zero_mul, add_zero]) F
      have h := norm_integral_le_of_norm_le_const (μ := fieldLaw ν) (Eventually.of_forall hpt)
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
    have hrest : ∀ x, x ∉ closedCube z (2 * (H * d)) → restored a₀ ε (closedCube z (H * d)) x = 0 :=
      fun x hx => by
        rw [restored_of_notMem a₀ ε fun h => hx (closedCube_mono z (by omega) h)]; exact ha₀o x hx
    have h1 := abs_le.mp (hone _ hrest)
    have h2 := abs_le.mp (hone a₀ ha₀o)
    have h3 := abs_le.mp (htilt ν hsymm hint hvar ε z d hd hε m a₀ ha₀ ha₀H ha₀o hm F hF hmono hdep Λ hΛ
      s hs0.le hs1)
    have h4 := abs_le.mp (htilt ν hsymm hint hvar ε z d hd hε m a₀ ha₀ ha₀H ha₀o hm F hF hmono hdep Λ hΛ
      0 le_rfl zero_le_one)
    have hχ : 0 ≤ ε ^ 2 * chi β d :=
      mul_nonneg (sq_nonneg ε) (zero_le_one.trans (one_le_chi hβ d))
    set R := boxRange β Λ m (closedCube z (2 * (H * d))) F
    set c₁ := ∫ g, boxCov β Λ (mixedField m (restored a₀ ε (closedCube z (H * d))) g) F
      (blockSpin (closedCube z d) (avg β d)) ∂fieldLaw ν
    set c₂ := ∫ g, boxCov β Λ (mixedField m a₀ g) F (blockSpin (closedCube z d) (avg β d)) ∂fieldLaw ν
    have h5 : s * |c₁ - c₂| ≤ (2 * C * (ε ^ 2 * chi β d) + 8 * K * s ^ 2) * R := by
      rw [← abs_of_pos hs0, ← abs_mul, abs_of_pos hs0]
      refine abs_le.mpr ⟨by nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2],
        by nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]⟩
    have h6 : (2 * C * (ε ^ 2 * chi β d) + 8 * K * s ^ 2) * R
        ≤ s * ((2 * C + 8 * K) * (s + ε ^ 2 * chi β d / s) * R) := by
      have h7 : s * ((2 * C + 8 * K) * (s + ε ^ 2 * chi β d / s) * R)
          = (2 * C + 8 * K) * (s ^ 2 + ε ^ 2 * chi β d) * R := by field_simp
      rw [h7]
      refine mul_le_mul_of_nonneg_right ?_ hR
      nlinarith [mul_nonneg hC.le (sq_nonneg s), mul_nonneg hK.le hχ]
    exact le_of_mul_le_mul_left (h5.trans h6) hs0
  obtain ⟨N, hN⟩ := exists_cube_superset (closedCube z (2 * (H * d)))
  refine le_of_tendsto_of_tendsto
    (((tendsto_integral_boxCov hβ hplus ν m _ hF hZloc).sub
      (tendsto_integral_boxCov hβ hplus ν m a₀ hF hZloc)).abs)
    ((tendsto_boxRange_cube hβ hplus m (closedCube z (2 * (H * d))) hF.continuous).const_mul _) ?_
  filter_upwards [eventually_ge_atTop N] with n hn using hbox (cube n) (hN n hn)

/-- **Lemma 2.2.**  Let the fields on the cube of radius `H d` be `ε g x`, with independent `g x` of a symmetric law
of variance one, and let all other fields be of the form `m x + a x * g x`.  If `ε² χ_{H d}` is small, the mean range
of an increasing function `F` of finitely many spins outside that cube over the spins of the cube of radius `d` is at
most a small multiple of its mean range over the large cube, plus a multiple of its mean covariance with the block spin. -/
theorem exists_weak_oscillation (hratio : AverageRatioBound (stateCorr β))
    (hosc : OscillationBound β (avg β)) :
    ∃ H : ℕ, 2 ≤ H ∧ ∀ δ : ℝ, 0 < δ → ∃ M κ : ℝ, 0 ≤ M ∧ 0 < κ ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (z : Site) (d : ℕ), 1 ≤ d →
      ε ^ 2 * chi β (H * d) ≤ κ → ∀ m a : Site → ℝ,
      (∀ x ∈ closedCube z (H * d), m x = 0 ∧ a x = ε) → ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
      DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
      meanRange β ν m a (closedCube z d) F
        ≤ δ * meanRange β ν m a (closedCube z (H * d)) F
          + M * meanCovar β ν m a F (blockSpin (closedCube z d) (avg β d)) := by
  classical
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨H, hH, hbound⟩ := hosc
  obtain ⟨C₁, hC₁, hrange⟩ := exists_range_transfer hA hratio H (by omega) one_pos
  obtain ⟨C₂, hC₂, hcovar⟩ := exists_covar_transfer hA H (by omega) one_pos
  refine ⟨2 * H, by omega, fun δ hδ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hbound (δ / 2) (by positivity)
  set M := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  set q : ℝ := δ / (8 * (M * C₂ + 1)) with hq
  have hMC : 0 ≤ M * C₂ := mul_nonneg hM0 hC₂.le
  have hq0 : 0 < q := by positivity
  set s : ℝ := min 1 q with hs
  have hs0 : 0 < s := lt_min one_pos hq0
  have hs1 : s ≤ 1 := min_le_left _ _
  have hMs : M * C₂ * s ≤ δ / 8 := by
    calc M * C₂ * s ≤ (M * C₂ + 1) * q := mul_le_mul (by linarith) (min_le_right _ _) hs0.le (by linarith)
      _ = δ / 8 := by rw [hq]; field_simp
  refine ⟨M, min 1 (min (δ / (8 * C₁)) (s * q)), hM0, by positivity, ?_⟩
  intro ν _ hsymm hint hvar ε z d hd hκ m a hfield F hF hmono hdep
  have hassoc : 2 * H * d = 2 * (H * d) := by ring
  rw [hassoc] at hκ hfield hdep ⊢
  have hHd : d ≤ H * d := Nat.le_mul_of_pos_left d (by omega)
  have hχ : ε ^ 2 * chi β d ≤ min 1 (min (δ / (8 * C₁)) (s * q)) :=
    (mul_le_mul_of_nonneg_left (chi_mono hβ (by omega)) (sq_nonneg ε)).trans hκ
  have hχ0 : 0 ≤ ε ^ 2 * chi β d := mul_nonneg (sq_nonneg ε) (zero_le_one.trans (one_le_chi hβ d))
  have hχ1 : ε ^ 2 * chi β d ≤ 1 := hχ.trans (min_le_left _ _)
  have hχ2 : C₁ * (ε ^ 2 * chi β d) ≤ δ / 8 := by
    have h1 := hχ.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C₁ * (ε ^ 2 * chi β d) ≤ C₁ * (δ / (8 * C₁)) := mul_le_mul_of_nonneg_left h1 hC₁.le
      _ = δ / 8 := by field_simp
  have hχ3 : M * C₂ * (ε ^ 2 * chi β d / s) ≤ δ / 8 := by
    have h1 : ε ^ 2 * chi β d / s ≤ q := by
      rw [div_le_iff₀ hs0, mul_comm q s]
      exact hχ.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc M * C₂ * (ε ^ 2 * chi β d / s) ≤ (M * C₂ + 1) * q :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ = δ / 8 := by rw [hq]; field_simp
  have hsub : closedCube z (H * d) ⊆ closedCube z (2 * (H * d)) := closedCube_mono z (by omega)
  have hZ := hA.blockSpin_eq hβ β (closedCube z d) (avg β d)
  have hZloc : IsLocal (blockSpin (closedCube z d) (avg β d)) := by
    rw [hZ]; exact isLocal_of_dependsOn (dependsOn_linearSum _ _)
  have hZmono : Monotone (blockSpin (closedCube z d) (avg β d)) := by
    rw [hZ]; exact linearSum_mono _ fun _ _ => by positivity
  obtain ⟨hr₁, R₁, hR₁⟩ := measurable_stateRange hβ hplus (closedCube z d) hF
  obtain ⟨hr₂, R₂, hR₂⟩ := measurable_stateRange hβ hplus (closedCube z (2 * (H * d))) hF
  obtain ⟨hc, R₃, hR₃⟩ := measurable_covar hβ hplus hF hZloc
  have hsplit : ∀ m' a' : Site → ℝ,
      ∫ g, (δ * stateRange β (mixedField m' a' g) (closedCube z (2 * (H * d))) F
        + M * covar β (mixedField m' a' g) F (blockSpin (closedCube z d) (avg β d))) ∂fieldLaw ν
      = δ * meanRange β ν m' a' (closedCube z (2 * (H * d))) F
        + M * meanCovar β ν m' a' F (blockSpin (closedCube z d) (avg β d)) := fun m' a' => by
    rw [integral_add ((integrable_stateRange hβ hplus ν m' a' _ hF).const_mul _)
      ((integrable_covar hβ hplus ν m' a' hF hZloc).const_mul _), integral_const_mul, integral_const_mul]
    rfl
  rw [← hsplit, meanRange]
  refine mean_le_of_conditional ν ((closedCube z (2 * (H * d)) : Finset Site) : Set Site) m a
    (f₁ := fun k => stateRange β k (closedCube z d) F)
    (f₂ := fun k => δ * stateRange β k (closedCube z (2 * (H * d))) F
      + M * covar β k F (blockSpin (closedCube z d) (avg β d)))
    hr₁ ((hr₂.const_mul δ).add (hc.const_mul M)) (M₂ := δ * R₂ + M * R₃) hR₁ (fun k => ?_) fun m' hm' => ?_
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left (hR₂ k) hδ.le
    · rw [abs_mul, abs_of_nonneg hM0]; exact mul_le_mul_of_nonneg_left (hR₃ k) hM0
  -- now the fields outside the cube of radius `2 H d` are fixed
  have hm0 : ∀ x ∈ closedCube z (2 * (H * d)), m' x = 0 := fun x hx =>
    (hm' x (Finset.mem_coe.mpr hx)).trans (hfield x hx).1
  set a₀ : Site → ℝ := fun x =>
    if x ∈ closedCube z (2 * (H * d)) \ closedCube z (H * d) then ε else 0 with ha₀
  have ha₀1 : ∀ x, |a₀ x| ≤ |ε| := fun x => by
    simp only [ha₀]; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg ε
  have ha₀2 : ∀ x ∈ closedCube z (H * d), a₀ x = 0 := fun x hx =>
    if_neg fun h => (Finset.mem_sdiff.mp h).2 hx
  have ha₀3 : ∀ x, x ∉ closedCube z (2 * (H * d)) → a₀ x = 0 := fun x hx =>
    if_neg fun h => hx (Finset.mem_sdiff.mp h).1
  have ha' : (fun x => @ite ℝ (x ∈ ((closedCube z (2 * (H * d)) : Finset Site) : Set Site))
        (Classical.propDecidable _) (a x) 0)
      = restored a₀ ε (closedCube z (H * d)) := by
    funext x
    by_cases hx : x ∈ closedCube z (H * d)
    · rw [restored_of_mem a₀ ε hx, if_pos (Finset.mem_coe.mpr (hsub hx)), (hfield x (hsub hx)).2]
    · rw [restored_of_notMem a₀ ε hx]
      by_cases hx2 : x ∈ closedCube z (2 * (H * d))
      · rw [if_pos (Finset.mem_coe.mpr hx2), (hfield x hx2).2]
        simp only [ha₀, if_pos (Finset.mem_sdiff.mpr ⟨hx2, hx⟩)]
      · rw [if_neg fun h => hx2 (Finset.mem_coe.mp h), ha₀3 x hx2]
  rw [ha', hsplit]
  set D := stateRange β m' (closedCube z (2 * (H * d))) F with hD
  have hD0 : 0 ≤ D := stateRange_nonneg hβ hplus m' _ hF.continuous hmono
  have hconst : ∀ a' : Site → ℝ, (∀ x, x ∉ closedCube z (2 * (H * d)) → a' x = 0) → ∀ g : Site → ℝ,
      stateRange β (mixedField m' a' g) (closedCube z (2 * (H * d))) F = D := fun a' ha g =>
    stateRange_congr hβ hplus (fun x hx => by
      simp only [mixedField, ha x hx, zero_mul, add_zero]) hF.continuous
  have hDmean : meanRange β ν m' (restored a₀ ε (closedCube z (H * d))) (closedCube z (2 * (H * d))) F
      = D := by
    have h1 := hconst (restored a₀ ε (closedCube z (H * d))) fun x hx => by
      rw [restored_of_notMem a₀ ε fun h => hx (hsub h), ha₀3 x hx]
    rw [meanRange]
    simp only [h1]
    rw [integral_const, probReal_univ, one_smul]
  -- the printed bound for the field that vanishes on `H B`
  have hprinted : meanRange β ν m' a₀ (closedCube z d) F
      ≤ δ / 2 * D + M * meanCovar β ν m' a₀ F (blockSpin (closedCube z d) (avg β d)) := by
    have hi1 := integrable_stateRange hβ hplus ν m' a₀ (closedCube z d) hF
    have hi2 := (integrable_covar hβ hplus ν m' a₀ hF hZloc).const_mul M
    have h1 := integral_mono hi1 ((integrable_const (δ / 2 * D)).add hi2) fun g => by
      have h2 := oscillation_of_vanishing hβ hplus hM₀ hd (k := mixedField m' a₀ g)
        (fun x hx => by simp only [mixedField, hm0 x (hsub hx), ha₀2 x hx, zero_mul, add_zero])
        hF hmono (hdep.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hsub))) hZloc
      have h3 : stateRange β (mixedField m' a₀ g) (closedCube z (H * d)) F ≤ D := by
        rw [← hconst a₀ ha₀3 g]
        exact stateRange_mono hβ hplus _ hsub hF.continuous hmono
      have h4 : M₀ * covar β (mixedField m' a₀ g) F (blockSpin (closedCube z d) (avg β d))
          ≤ M * covar β (mixedField m' a₀ g) F (blockSpin (closedCube z d) (avg β d)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (covar_nonneg hβ hplus _ hF.continuous hZloc.continuous hmono hZmono)
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ δ / 2)
      change stateRange β (mixedField m' a₀ g) (closedCube z d) F
        ≤ δ / 2 * D + M * covar β (mixedField m' a₀ g) F (blockSpin (closedCube z d) (avg β d))
      linarith
    refine h1.trans (le_of_eq ?_)
    have h6 : ∫ g, (δ / 2 * D
          + M * covar β (mixedField m' a₀ g) F (blockSpin (closedCube z d) (avg β d))) ∂fieldLaw ν
        = δ / 2 * D + M * meanCovar β ν m' a₀ F (blockSpin (closedCube z d) (avg β d)) := by
      rw [integral_add (integrable_const _) hi2, integral_const, probReal_univ, one_smul,
        integral_const_mul]
      rfl
    exact h6
  have h1 := abs_le.mp (hrange ν hsymm hint hvar ε z d hd hχ1 m' a₀ ha₀1 ha₀2 ha₀3 hm0 F hF hmono hdep)
  have h2 := abs_le.mp (hcovar ν hsymm hint hvar ε z d hd hχ1 m' a₀ ha₀1 ha₀2 ha₀3 hm0 F hF hmono hdep
    s hs0 hs1)
  rw [← hD] at h1 h2
  rw [hDmean]
  change meanRange β ν m' (restored a₀ ε (closedCube z (H * d))) (closedCube z d) F ≤ _
  have h3 := mul_le_mul_of_nonneg_left h2.1 hM0
  have h4 := mul_le_mul_of_nonneg_right hχ2 hD0
  have h5 := mul_le_mul_of_nonneg_right hMs hD0
  have h6 := mul_le_mul_of_nonneg_right hχ3 hD0
  have h7 := mul_nonneg hδ.le hD0
  have h8 : M * (C₂ * (s + ε ^ 2 * chi β d / s) * D)
      = M * C₂ * s * D + M * C₂ * (ε ^ 2 * chi β d / s) * D := by ring
  have h9 : M * -(C₂ * (s + ε ^ 2 * chi β d / s) * D)
      = -(M * (C₂ * (s + ε ^ 2 * chi β d / s) * D)) := by ring
  rw [h9, h8, mul_sub] at h3
  linarith [h1.2]

end Transfer

end RandomFieldIsing
