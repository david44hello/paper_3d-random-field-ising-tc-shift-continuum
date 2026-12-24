-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Geometry
public import RandomFieldIsing.Lattice.Averages
public import RandomFieldIsing.Lattice.Griffiths

/-!
# The critical coupling is positive, and the plus mean increases with the coupling
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- At coupling zero and field zero two different spins are uncorrelated. -/
private theorem gibbsMean_pair_zero {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
    (hJ : ∀ u v, J u v = 0) {a b : V} (hab : a ≠ b) :
    gibbsMean J (fun _ => 0) (fun σ => spin (σ a) * spin (σ b)) = 0 := by
  have hw : ∀ σ : V → Bool, weight J (fun _ => 0) σ = 1 := fun σ => by
    simp [weight, interaction, hJ]
  have hinv : Function.Involutive fun σ : V → Bool => Function.update σ b (!σ b) := fun σ => by
    funext v
    by_cases hv : v = b
    · subst hv; simp
    · simp [Function.update_of_ne hv]
  have hsum : ∑ σ : V → Bool, spin (σ a) * spin (σ b) = 0 := by
    have h := Equiv.sum_comp (Function.Involutive.toPerm _ hinv) fun σ : V → Bool => spin (σ a) * spin (σ b)
    have h2 : ∀ σ : V → Bool, spin (Function.Involutive.toPerm _ hinv σ a) * spin (Function.Involutive.toPerm _ hinv σ b)
        = -(spin (σ a) * spin (σ b)) := fun σ => by
      change spin (Function.update σ b (!σ b) a) * spin (Function.update σ b (!σ b) b) = _
      rw [Function.update_of_ne hab, Function.update_self, spin_not]
      ring
    rw [Finset.sum_congr rfl fun σ _ => h2 σ, Finset.sum_neg_distrib] at h
    linarith
  rw [gibbsMean]
  simp only [hw, one_mul, hsum, zero_div]

private theorem stateCorr_zero_coupling {x : Site} (hx : x ≠ 0) : stateCorr 0 2 ![0, x] = 0 := by
  obtain ⟨N, hN⟩ := exists_cube ![0, x]
  refine tendsto_nhds_unique (tendsto_boxCorr le_rfl ![0, x]) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h0 : (0 : Site) ∈ cube n := hN n hn 0
  have h1 : x ∈ cube n := hN n hn 1
  symm
  have h := gibbsMean_pair_zero (J := fun u v : cube n => coupling 0 u v)
    (fun u v => by simp [coupling]) (a := ⟨0, h0⟩) (b := ⟨x, h1⟩)
    (fun h => hx (congrArg Subtype.val h).symm)
  refine Eq.trans ?_ h
  rw [boxCorr, boxExpect]
  congr 1
  funext σ
  simp [Fin.prod_univ_two, extend, h0, h1]

private theorem chi_zero_coupling (r : ℕ) : chi 0 r = 1 := by
  rw [chi, Finset.sum_eq_single 0 (fun x _ hx => stateCorr_zero_coupling hx)
    fun h => (h (zero_mem_cube r)).elim]
  exact pair_self le_rfl 0

/-- By (7.12) of Huang the critical coupling is positive: at coupling zero the spins are independent. -/
theorem criticalCoupling_pos (hratio : AverageRatioBound criticalCorr) : 0 < criticalCoupling := by
  have hnn : 0 ≤ criticalCoupling := Real.sInf_nonneg fun _ h => h.1
  refine lt_of_le_of_ne hnn fun h0 => ?_
  obtain ⟨ε, ξ, c, C, _, hξ, _, h⟩ := hratio
  have havg : ∀ L : ℕ, 1 ≤ L → cubeAverage criticalCorr L = ((L : ℝ) ^ 3)⁻¹ := fun L hL => by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have h1 := chi_eq 0 hL
    rw [chi_zero_coupling, avg] at h1
    rw [criticalCorr, ← h0]
    exact eq_inv_of_mul_eq_one_right h1.symm
  obtain ⟨L, hL⟩ := exists_nat_gt (max C 1)
  have hL1 : (1 : ℝ) < L := (le_max_right _ _).trans_lt hL
  have hLC : C < L := (le_max_left _ _).trans_lt hL
  have hL1' : 1 ≤ L := by exact_mod_cast hL1.le
  have h1 := (h 1 L le_rfl hL1').2
  rw [havg 1 le_rfl, havg L hL1'] at h1
  simp only [Nat.cast_one, one_pow, inv_one, div_one, one_div, inv_inv] at h1
  have hpos : (0 : ℝ) < (L : ℝ) ^ (3 / 2 - ξ) := Real.rpow_pos_of_pos (by linarith) _
  have hC : 0 < C := by
    by_contra hC
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hC) hpos.le
    have : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
    linarith
  have h2 : (L : ℝ) ^ (3 / 2 - ξ) ≤ (L : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by push_cast; linarith)
  have h3 : (L : ℝ) ^ 3 ≤ C * (L : ℝ) ^ 2 := h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
  have h4 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  nlinarith

/-- The mean of the central spin with plus boundary increases with the coupling (Griffiths). -/
theorem plusMean_mono {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') (r : ℕ) : plusMean β r ≤ plusMean β' r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [plusMean_zero, plusMean_zero]
  have h0 : (0 : Site) ∈ openCube 0 r := self_mem_openCube 0 hr
  rw [plusMean, plusMean, boxMean_of_mem _ _ h0, boxMean_of_mem _ _ h0, spinMean, spinMean]
  simp only [← spinProd_single]
  refine gibbsMean_spinProd_mono _ _ (fun u v => coupling_nonneg hβ _ _) (fun u v => ?_) _ _
    (fun v => boundaryField_nonneg hβ _ _) (fun v => ?_) _
  · unfold coupling
    split_ifs
    · exact h
    · exact le_rfl
  · unfold boundaryField
    exact mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => zero_le_one)

end RandomFieldIsing
