-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Oscillation
public import RandomFieldIsing.Weak.BlockTilt

/-!
# The mean of a block spin in a weak random field

Two steps in the proof of Lemma 2.3 for the normalized block spin `Z` of a cube of radius `d`, under a tilt `s Z`:

* `abs_boxExpect_blockSpin_sub_le`: fields outside the cube of radius `(M + 1) d` change the mean of `Z` at most by
  `2 K √(K / M)`,
* `exists_blockSpin_restore`: weak random fields on the cube of radius `M d` change the averaged mean of `Z` at
  most by a constant times `M³ ε² χ_d`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β e K : ℝ}

/-- The coefficient of the block spin times the number of its spins. -/
private theorem card_mul_coefficient (d : ℕ) (z : Site) (a : ℝ) :
    ((closedCube z d).card : ℝ) * ((closedCube z d).card * √a)⁻¹ = (√a)⁻¹ := by
  have hc : ((closedCube z d).card : ℝ) ≠ 0 := by
    rw [card_closedCube]; positivity
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- The plus mean at radius `M d` in terms of the average at radius `d`. -/
theorem CriticalBounds.plusMean_mul_le (hA : CriticalBounds β e K) {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    plusMean β (M * d) ≤ K * √(K / M) * √(avg β d) := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hAd := avg_pos hβ hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hle : d ≤ M * d := Nat.le_mul_of_pos_left d hM
  refine (hA.plus_le _ (hd.trans hle)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ((hA.decay d (M * d) hd hle).trans (mul_le_mul_of_nonneg_right ?_ hAd.le))
  rw [div_eq_mul_inv K]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  have h1 : (d : ℝ) / ((M * d : ℕ) : ℝ) = (M : ℝ)⁻¹ := by push_cast; field_simp
  rw [h1]
  have h2 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  calc ((M : ℝ)⁻¹) ^ (1 + e) ≤ ((M : ℝ)⁻¹) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h2 (by linarith [hA.eps_pos])
    _ = _ := Real.rpow_one _

/-- Fields far away hardly change the mean of the block spin. -/
theorem abs_boxExpect_blockSpin_sub_le (hA : CriticalBounds β e K) {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {z : Site} {Λ : Finset Site} (hΛ : closedCube z ((M + 1) * d) ⊆ Λ) {k k' : Site → ℝ}
    (hkk : ∀ x ∈ closedCube z ((M + 1) * d), k x = k' x) :
    |boxExpect β Λ k (blockSpin (closedCube z d) (avg β d))
        - boxExpect β Λ k' (blockSpin (closedCube z d) (avg β d))| ≤ 2 * K * √(K / M) := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hAd := avg_pos hβ hd
  have hsA := Real.sqrt_pos.mpr hAd
  rw [hA.blockSpin_eq hβ β, boxExpect_linearSum, boxExpect_linearSum, ← Finset.sum_sub_distrib]
  have hw : 0 ≤ ((closedCube z d).card * √(avg β d))⁻¹ := by positivity
  have h1 : ∀ x ∈ closedCube z d, |((closedCube z d).card * √(avg β d))⁻¹ * boxMean β Λ k x
      - ((closedCube z d).card * √(avg β d))⁻¹ * boxMean β Λ k' x|
      ≤ ((closedCube z d).card * √(avg β d))⁻¹ * (2 * plusMean β (M * d)) := by
    intro x hx
    have hsub : openCube x (M * d) ⊆ closedCube z ((M + 1) * d) := fun y hy => by
      have h2 := dist_lt_of_mem_openCube hy
      have h3 := mem_closedCube.mp hx
      have h4 := dist_triangle y x z
      refine mem_closedCube.mpr ?_
      push_cast at h2 ⊢
      linarith
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (abs_boxMean_sub_le dingSongSunComparison hβ Λ x (M * d)
      (hsub.trans hΛ) k k' fun y hy => hkk y (hsub hy)) hw
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, card_mul_coefficient, inv_mul_le_iff₀ hsA]
  have h5 := hA.plusMean_mul_le hd hM
  linarith

/-- The covariance of the block spin with one spin, in every field. -/
theorem abs_boxCov_blockSpin_spin_le (hA : CriticalBounds β e K) {d : ℕ} (hd : 1 ≤ d) (z : Site)
    (Λ : Finset Site) (k : Site → ℝ) (i : Site) :
    |boxCov β Λ k (blockSpin (closedCube z d) (avg β d)) fun σ => spin (σ i)|
      ≤ (1 + K ^ 2) * √(avg β d) := by
  classical
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hAd := avg_pos hβ hd
  have hsA := Real.sqrt_pos.mpr hAd
  obtain ⟨hw0, -, hwχ⟩ := hA.coefficient_bounds hd z
  have hcard := card_mul_coefficient d z (avg β d)
  rw [hA.blockSpin_eq hβ β]
  set w := ((closedCube z d).card * √(avg β d))⁻¹ with hw
  rw [abs_of_nonneg (boxCov_nonneg hβ Λ k (linearSum_mono _ fun _ _ => hw0) fun _ _ h => spin_mono (h i)),
    boxCov_linearSum_left, ← Finset.mul_sum]
  have h1 : ∀ y ∈ closedCube z d, boxCov β Λ k (fun σ => spin (σ y)) (fun σ => spin (σ i))
      ≤ (if i - y ∈ cube d then stateCorr β 2 ![0, i - y] else 0) + K ^ 2 * avg β d := by
    intro y _
    refine (boxCov_spin_le hβ Λ k y i).trans ?_
    rw [pair_eq_sub hβ y i]
    have h2 : 0 ≤ K ^ 2 * avg β d := by positivity
    by_cases hy : i - y ∈ cube d
    · rw [if_pos hy]; linarith
    · rw [if_neg hy, zero_add]
      refine hA.pair_far_le hβ hd ?_
      rw [mem_cube_iff_norm] at hy
      exact (not_le.mp hy).le
  have h3 : ∑ y ∈ closedCube z d, (if i - y ∈ cube d then stateCorr β 2 ![0, i - y] else 0) ≤ chi β d := by
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun y : Site => i - y) ((closedCube z d).filter fun y => i - y ∈ cube d) :=
      fun a _ b _ h => by simpa using h
    rw [← Finset.sum_image (f := fun x => stateCorr β 2 ![0, x]) hinj, chi]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => stateCorr_nonneg hβ _
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  calc w * ∑ y ∈ closedCube z d, boxCov β Λ k (fun σ => spin (σ y)) (fun σ => spin (σ i))
      ≤ w * (chi β d + (closedCube z d).card * (K ^ 2 * avg β d)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum h1).trans ?_) hw0
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        linarith
    _ = w * chi β d + (closedCube z d).card * w * (K ^ 2 * avg β d) := by ring
    _ ≤ √(avg β d) + (√(avg β d))⁻¹ * (K ^ 2 * avg β d) := by rw [hcard]; linarith
    _ = (1 + K ^ 2) * √(avg β d) := by
        have h4 : (√(avg β d))⁻¹ * (K ^ 2 * avg β d) = K ^ 2 * √(avg β d) := by
          rw [inv_mul_eq_iff_eq_mul₀ hsA.ne']
          calc K ^ 2 * avg β d = K ^ 2 * (√(avg β d) * √(avg β d)) := by rw [Real.mul_self_sqrt hAd.le]
            _ = _ := by ring
        rw [h4]; ring

/-- Weak random fields on the cube of radius `M d` hardly change the averaged mean of the block spin. -/
theorem exists_blockSpin_restore (hA : CriticalBounds β e K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (z : Site) (d M : ℕ), 1 ≤ d → 1 ≤ M →
      ε ^ 2 * chi β d ≤ 1 → ∀ Λ : Finset Site, closedCube z ((M + 1) * d) ⊆ Λ → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      |∫ g, boxExpect β Λ (raise (mixedField 0 (restored 0 ε (closedCube z (M * d))) g) (closedCube z d)
            (s * ((closedCube z d).card * √(avg β d))⁻¹)) (blockSpin (closedCube z d) (avg β d)) ∂fieldLaw ν
          - boxExpect β Λ (raise 0 (closedCube z d) (s * ((closedCube z d).card * √(avg β d))⁻¹))
              (blockSpin (closedCube z d) (avg β d))|
        ≤ C * (M : ℝ) ^ 3 * (ε ^ 2 * chi β d) := by
  classical
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  obtain ⟨Cs, hCs, hs⟩ := exists_small_mean hA one_pos
  have ht : Real.tanh (6 * β + 1) ∈ Set.Ioo (-1 : ℝ) 1 := Real.tanh_bijOn.mapsTo (Set.mem_univ _)
  have ht0 : 0 ≤ Real.tanh (6 * β + 1) := by
    have := tanh_mono (show (0 : ℝ) ≤ 6 * β + 1 by linarith)
    rwa [Real.tanh_zero] at this
  have hden : 0 < 1 - Real.tanh (6 * β + 1) ^ 2 := by nlinarith [ht.1, ht.2]
  refine ⟨(1 - Real.tanh (6 * β + 1) ^ 2)⁻¹ * (1 + K ^ 2) * (27 * Cs), by positivity, ?_⟩
  intro ν _ hsymm hint hvar ε z d M hd hM hε Λ hΛ s hs0 hs1
  have hAd := avg_pos hβ hd
  obtain ⟨hw0, hw1, hwχ⟩ := hA.coefficient_bounds hd z
  have hZ := hA.blockSpin_eq hβ β (closedCube z d) (avg β d)
  have hZloc : IsLocal (blockSpin (closedCube z d) (avg β d)) := by
    rw [hZ]; exact isLocal_of_dependsOn (dependsOn_linearSum _ _)
  obtain ⟨M', hM'⟩ := hZloc.exists_bound
  set w := ((closedCube z d).card * √(avg β d))⁻¹ with hw
  set Z := blockSpin (closedCube z d) (avg β d) with hZdef
  set m : Site → ℝ := raise 0 (closedCube z d) (s * w) with hm
  set W := closedCube z (M * d) with hW
  have hsw : 0 ≤ s * w := mul_nonneg hs0 hw0
  have hsw1 : s * w ≤ w := mul_le_of_le_one_left hw0 hs1
  have hmb : ∀ x, |m x| ≤ s * w := fun x => by
    rw [hm, raise, Pi.zero_apply, zero_add]
    by_cases hx : x ∈ closedCube z d
    · rw [if_pos hx, mul_one, abs_of_nonneg hsw]
    · rw [if_neg hx, mul_zero, abs_zero]; exact hsw
  have hfield : ∀ a g : Site → ℝ, raise (mixedField 0 a g) (closedCube z d) (s * w) = mixedField m a g :=
    fun a g => funext fun x => by simp only [hm, raise, mixedField, Pi.zero_apply]; ring
  have hWΛ : W ⊆ Λ := (closedCube_mono z (Nat.mul_le_mul_right d (Nat.le_succ M))).trans hΛ
  have hval : ∀ (k : Site → ℝ) (F : (Site → Bool) → ℝ), boxExpect β Λ k F
      = boxPin β Λ k ((∅ : Finset Site) : Set Site) (fun _ => true) F := fun k F => by
    rw [Finset.coe_empty, boxPin_empty]
  have hrest : ∀ T : Finset Site, ∀ x, |restored 0 ε T x| ≤ |ε| := fun T x => by
    by_cases hx : x ∈ T
    · rw [restored_of_mem 0 ε hx]
    · rw [restored_of_notMem 0 ε hx, Pi.zero_apply, abs_zero]; exact abs_nonneg ε
  have h := abs_integral_restored_sub_le hβ ν hsymm hint hvar Λ ∅ (fun _ => true) hM' m 0 ε hWΛ
    (fun _ _ => rfl) ht0 ht.2 (κ := (1 + K ^ 2) * √(avg β d)) (by positivity) (fun _ => Cs * √(avg β d))
    (fun T _ i hi hiT g => by
      refine (abs_boxPin_spin_le_tanh hβ (hWΛ hi) (Finset.notMem_empty i) _ _).trans (tanh_mono ?_)
      have h1 : mixedField m (restored 0 ε T) g i = m i := by
        simp only [mixedField, restored_of_notMem 0 ε hiT, Pi.zero_apply]; ring
      rw [h1]
      linarith [hmb i])
    (fun T _ i hi _ => by
      have hcube : openCube i (d / 2) ⊆ closedCube z ((M + 1) * d) := fun y hy => by
        have h1 := dist_lt_of_mem_openCube hy
        have h2 := mem_closedCube.mp hi
        have h3 := dist_triangle y i z
        have h4 : ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d 2
        refine mem_closedCube.mpr ?_
        push_cast at h2 ⊢
        linarith
      refine hs ν hsymm hint hvar ε d hd ?_ Λ ∅ (restored 0 ε T) m i _ (s * w) (hcube.trans hΛ)
        (Finset.disjoint_empty_left _) (hrest T) (fun x _ => hmb x) ?_
      · rwa [← chi_eq β hd]
      · exact (mul_le_mul_of_nonneg_right hsw1 (zero_le_one.trans (one_le_chi hβ d))).trans hwχ)
    (fun T _ i _ _ g => by
      rw [← hval, ← hval, ← hval]
      exact abs_boxCov_blockSpin_spin_le hA hd z Λ _ i)
  have hconst : ∫ g, boxPin β Λ (mixedField m 0 g) ((∅ : Finset Site) : Set Site) (fun _ => true) Z ∂fieldLaw ν
      = boxExpect β Λ m Z := by
    have h1 : ∀ g : Site → ℝ, mixedField m 0 g = m := fun g => funext fun x => by
      simp only [mixedField, Pi.zero_apply]; ring
    simp only [h1]
    rw [integral_const, probReal_univ, one_smul, ← hval]
  rw [hconst] at h
  simp only [← hval] at h
  simp only [hfield]
  refine h.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_closedCube]
  have hn1 : (1 : ℝ) ≤ (M : ℝ) * d := by exact_mod_cast hd.trans (Nat.le_mul_of_pos_left d hM)
  have h2 : (((2 * (M * d) + 1) ^ 3 : ℕ) : ℝ) ≤ 27 * (M : ℝ) ^ 3 * (d : ℝ) ^ 3 := by
    push_cast
    calc (2 * ((M : ℝ) * d) + 1) ^ 3 ≤ (3 * ((M : ℝ) * d)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have h3 : √(avg β d) * √(avg β d) = avg β d := Real.mul_self_sqrt hAd.le
  rw [chi_eq β hd]
  calc _ ≤ ε ^ 2 / (1 - Real.tanh (6 * β + 1) ^ 2) * ((1 + K ^ 2) * √(avg β d))
        * (27 * (M : ℝ) ^ 3 * (d : ℝ) ^ 3 * (Cs * √(avg β d))) := by gcongr
    _ = (1 - Real.tanh (6 * β + 1) ^ 2)⁻¹ * (1 + K ^ 2) * (27 * Cs) * (M : ℝ) ^ 3
        * (ε ^ 2 * ((d : ℝ) ^ 3 * (√(avg β d) * √(avg β d)))) := by ring
    _ = _ := by rw [h3]

end RandomFieldIsing
