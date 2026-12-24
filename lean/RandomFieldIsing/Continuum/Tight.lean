-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.BoxClose

/-!
# Second moments of the two fields

For a test function `φ` with support in the ball of radius `n` the second moments of `W_R φ` and of `X_R φ`, the last one also in
the mean over the random field, are at most a constant times `∫ φ²`.  The constant depends on `n` and on the bound of the scaled
strength of the field, but not on `R`, on the law of the fields and on `φ`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The second moment of the disorder field. -/
theorem lintegral_disorder_sq_le {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∫ x, x ∂ν = 0)
    (h2 : Integrable (fun x => x ^ 2) ν) (h1 : ∫ x, x ^ 2 ∂ν = 1) {n : ℕ} (φ : TestFn n) {R : ℝ} (hR : 0 < R) :
    ∫⁻ g : Site → ℝ, ENNReal.ofReal ((cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n φ ^ 2) ∂fieldLaw ν
      ≤ ENNReal.ofReal (∫ x, φ x ^ 2) := by
  obtain ⟨i1, i2⟩ := integral_linear_sq (ν := ν) (f := fun x => x) ⟨measurable_id, h0, h2⟩ (cellRange R n)
    fun i => R ^ (3 / 2 : ℝ) * cellMass R φ i
  have heq : ∀ g : Site → ℝ, (cellField R fun i => R ^ (3 / 2 : ℝ) * g i).eval n φ
      = ∑ i ∈ cellRange R n, R ^ (3 / 2 : ℝ) * cellMass R φ i * g i := fun g => disorder_eval_eq_sum R φ subset_rfl g
  simp only [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun g => sq_nonneg _), i2, h1, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [mul_pow, rpow_sq_eq hR]
  rw [← Finset.mul_sum]
  calc R ^ 3 * ∑ i ∈ cellRange R n, cellMass R φ i ^ 2 ≤ R ^ 3 * ((∫ x, φ x ^ 2) * (R ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_cellMass_sq_le hR φ _) (by positivity)
    _ = ∫ x, φ x ^ 2 := by field_simp

theorem stateCorr_pair_comm (β : ℝ) (x y : Site) : stateCorr β 2 ![x, y] = stateCorr β 2 ![y, x] := by
  have h : ∀ n : ℕ, boxCorr β (cube n) ![x, y] = boxCorr β (cube n) ![y, x] := fun n => by
    unfold boxCorr
    refine congrArg _ (funext fun σ => ?_)
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    exact mul_comm _ _
  unfold stateCorr
  exact congrArg _ (funext h)

/-- A quadratic form with a symmetric kernel whose rows have bounded sums. -/
theorem sum_schur_le {J : Finset Site} {G : Site → Site → ℝ} (hG : ∀ x y, 0 ≤ G x y) (hsymm : ∀ x y, G x y = G y x) {D : ℝ}
    (hD : ∀ x, ∑ y ∈ J, G x y ≤ D) (a : Site → ℝ) : ∑ x ∈ J, ∑ y ∈ J, |a x| * |a y| * G x y ≤ D * ∑ x ∈ J, a x ^ 2 := by
  have h1 : ∑ x ∈ J, ∑ y ∈ J, |a x| * |a y| * G x y
      ≤ ∑ x ∈ J, ∑ y ∈ J, (a x ^ 2 / 2 * G x y + a y ^ 2 / 2 * G y x) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
      rw [hsymm y x, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hG x y)
      rw [← sq_abs (a x), ← sq_abs (a y)]
      nlinarith [sq_nonneg (|a x| - |a y|)]
  have h2 : ∑ x ∈ J, ∑ y ∈ J, a x ^ 2 / 2 * G x y ≤ D * (∑ x ∈ J, a x ^ 2) / 2 := by
    rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD x) (by positivity)
  refine h1.trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => a y ^ 2 / 2 * G y x)]
  linarith

/-- The second moment of a linear combination of spins in the state in the field `k`. -/
theorem integral_linear_spin_sq_le {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (k : Site → ℝ) (J : Finset Site)
    (a : Site → ℝ) {D : ℝ} (hD : ∀ x, ∑ y ∈ J, stateCorr β 2 ![x, y] ≤ D) :
    ∫ σ, (∑ i ∈ J, a i * spin (σ i)) ^ 2 ∂(fieldState β k : Measure (Site → Bool))
      ≤ D * ∑ i ∈ J, a i ^ 2 + (∑ i ∈ J, a i ^ 2) * ∑ i ∈ J, siteMean β k i ^ 2 := by
  have hc : ∀ x y : Site, Continuous fun σ : Site → Bool => spin (σ x) * spin (σ y) := fun x y =>
    (continuous_spin_apply x).mul (continuous_spin_apply y)
  have hexp : ∀ σ : Site → Bool, (∑ i ∈ J, a i * spin (σ i)) ^ 2 = ∑ x ∈ J, ∑ y ∈ J, a x * a y * (spin (σ x) * spin (σ y)) := fun σ => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [hexp]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (integrable_of_continuous (hc x y) _).const_mul _]
  have hin : ∀ x, ∫ σ, ∑ y ∈ J, a x * a y * (spin (σ x) * spin (σ y)) ∂(fieldState β k : Measure (Site → Bool))
      = ∑ y ∈ J, a x * a y * ∫ σ, spin (σ x) * spin (σ y) ∂(fieldState β k : Measure (Site → Bool)) := fun x => by
    rw [integral_finsetSum _ fun y _ => (integrable_of_continuous (hc x y) _).const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  simp only [hin]
  have hcov : ∀ x y, ∫ σ, spin (σ x) * spin (σ y) ∂(fieldState β k : Measure (Site → Bool))
      = covar β k (fun σ => spin (σ x)) (fun σ => spin (σ y)) + siteMean β k x * siteMean β k y := fun x y => by
    rw [covar_eq β k (continuous_spin_apply x) (continuous_spin_apply y)]
    unfold stateExpect siteMean
    ring
  simp only [hcov, mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
      (sum_schur_le (G := fun x y => stateCorr β 2 ![x, y]) (fun x y => stateCorr_nonneg hβ _) (stateCorr_pair_comm β) hD a)
    have h0 := covar_nonneg hβ hplus k (continuous_spin_apply x) (continuous_spin_apply y) (spin_monotone x) (spin_monotone y)
    have h1 := covar_spin_le hβ hplus k x y
    rw [← abs_mul]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) h0).trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  · have h1 : ∑ x ∈ J, ∑ y ∈ J, a x * a y * (siteMean β k x * siteMean β k y) = (∑ x ∈ J, a x * siteMean β k x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    exact Finset.sum_mul_sq_le_sq_mul_sq J a fun x => siteMean β k x

/-- **The second moment of the spin field** in a weak random field. -/
theorem exists_spinSum_sq_le {β e K : ℝ} (hA : CriticalBounds β e K) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hpair : PairAverageBound (stateCorr β)) (hratio : AverageRatioBound (stateCorr β)) (T : ℝ) (n : ℕ) :
    ∃ A : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ ε : ℝ, |ε| ≤ T * strength β R → ∀ φ : TestFn n,
        ∫⁻ g : Site → ℝ, ∫⁻ σ, ENNReal.ofReal (spinSum β R φ σ ^ 2) ∂(fieldState β (fun x => ε * g x) : Measure (Site → Bool))
          ∂fieldLaw ν ≤ ENNReal.ofReal (A * ∫ x, φ x ^ 2) := by
  have hβ := hA.nonneg
  obtain ⟨k, hk1, hk⟩ := exists_bOf_mul_plusMean_le hA hpair hratio one_pos
  obtain ⟨p, -, hav⟩ := exists_average_pairKernel_le hβ hpair hratio
  obtain ⟨D₁, hD₁, hav1⟩ := hav (n + k + 2)
  obtain ⟨D₂, hD₂, hav2⟩ := exists_average_sq_pairKernel_le hβ hpair hratio (n + k + 2)
  set L : ℕ := n + k + 2 with hL
  refine ⟨D₁ + (2 * L + 1) ^ 3 * (2 * (T ^ 2 * D₂) + 32), fun R hR2 ν _ hsymm hint hvar ε hε φ => ?_⟩
  have hR : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hb := bOf_pos hβ hR
  have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR)
  set I : ℝ := ∫ x, φ x ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  set J := cellRange R n with hJ
  set Q := window L R with hQ
  have hJQ : J ⊆ Q := cellRange_subset_window (by omega) hR2
  set mc : (Site → ℝ) → Site → ℝ := fun g x => siteMean β (cutField Q fun x => ε * g x) x with hmc
  have hS := sum_cellMass_sq_le hR0 φ J
  -- the mean of a spin in the field and in the field on the window
  have hcube : ∀ x ∈ J, openCube x (k * ⌊R⌋₊) ⊆ Q := fun x hx => by
    refine openCube_subset_window (m := (n + 1) * R) (fun j => abs_le_of_mem_cellRange hR2 hx j) ?_
    rw [hL]
    push_cast
    have h2 := Nat.floor_le hR0.le
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hsite : ∀ (g : Site → ℝ), ∀ x ∈ J, bOf β R ^ 2 * siteMean β (fun x => ε * g x) x ^ 2
      ≤ 2 * (bOf β R ^ 2 * mc g x ^ 2) + 32 := fun g x hx => by
    have h1 := abs_siteMean_sub_boxMean_le hβ hplus (fun x => ε * g x) x (k * ⌊R⌋₊)
    have h2 := abs_siteMean_sub_boxMean_le hβ hplus (cutField Q fun x => ε * g x) x (k * ⌊R⌋₊)
    have h3 : boxMean β (openCube x (k * ⌊R⌋₊)) (cutField Q fun x => ε * g x) x
        = boxMean β (openCube x (k * ⌊R⌋₊)) (fun x => ε * g x) x :=
      boxExpect_congr_field β (fun y hy => by rw [cutField, if_pos (hcube x hx hy)]) _
    rw [h3] at h2
    have h4 : |siteMean β (fun x => ε * g x) x - mc g x| ≤ 4 * plusMean β (k * ⌊R⌋₊) := by
      have h5 : siteMean β (fun x => ε * g x) x - mc g x
          = (siteMean β (fun x => ε * g x) x - boxMean β (openCube x (k * ⌊R⌋₊)) (fun x => ε * g x) x)
            - (mc g x - boxMean β (openCube x (k * ⌊R⌋₊)) (fun x => ε * g x) x) := by ring
      rw [h5]
      refine (abs_sub _ _).trans ?_
      linarith
    have h6 : (bOf β R * (siteMean β (fun x => ε * g x) x - mc g x)) ^ 2 ≤ 4 ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hb]
      refine pow_le_pow_left₀ (mul_nonneg hb.le (abs_nonneg _)) ?_ 2
      have h7 := mul_le_mul_of_nonneg_left h4 hb.le
      linarith [hk R hR]
    nlinarith [sq_nonneg (bOf β R * (siteMean β (fun x => ε * g x) x - mc g x) - bOf β R * mc g x)]
  -- the bound at one configuration of the fields
  have hpt : ∀ g : Site → ℝ, ∫ σ, spinSum β R φ σ ^ 2 ∂(fieldState β (fun x => ε * g x) : Measure (Site → Bool))
      ≤ D₁ * I + I * (R ^ 3)⁻¹ * ∑ x ∈ J, (2 * (bOf β R ^ 2 * mc g x ^ 2) + 32) := fun g => by
    have h1 := integral_linear_spin_sq_le hβ hplus (fun x => ε * g x) J (fun i => bOf β R * cellMass R φ i)
      (D := D₁ * R ^ 3 / bOf β R ^ 2) fun x => by
        rw [le_div_iff₀ (by positivity)]
        have h2 := (hav1 R hR x).2
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h2
        refine le_trans ?_ h2
        rw [Finset.sum_mul]
        refine (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hJQ fun y _ _ => pairKernel_nonneg hβ _ _ _)
        rw [pairKernel, mul_comm]
    simp only [← spinSum_eq β R φ (J := J) subset_rfl] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · simp only [mul_pow]
      rw [← Finset.mul_sum]
      calc D₁ * R ^ 3 / bOf β R ^ 2 * (bOf β R ^ 2 * ∑ i ∈ J, cellMass R φ i ^ 2) = D₁ * R ^ 3 * ∑ i ∈ J, cellMass R φ i ^ 2 := by
            field_simp
        _ ≤ D₁ * R ^ 3 * (I * (R ^ 3)⁻¹) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ = D₁ * I := by field_simp
    · simp only [mul_pow]
      rw [← Finset.mul_sum]
      calc bOf β R ^ 2 * (∑ i ∈ J, cellMass R φ i ^ 2) * ∑ i ∈ J, siteMean β (fun x => ε * g x) i ^ 2
          = (∑ i ∈ J, cellMass R φ i ^ 2) * ∑ i ∈ J, bOf β R ^ 2 * siteMean β (fun x => ε * g x) i ^ 2 := by
            rw [← Finset.mul_sum]
            ring
        _ ≤ I * (R ^ 3)⁻¹ * ∑ x ∈ J, (2 * (bOf β R ^ 2 * mc g x ^ 2) + 32) :=
            mul_le_mul hS (Finset.sum_le_sum fun x hx => hsite g x hx)
              (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hI0 (by positivity))
  -- the mean over the fields
  have hmi : ∀ x, Integrable (fun g : Site → ℝ => mc g x ^ 2) (fieldLaw ν) := fun x => by
    have h := integrable_siteMean_sq hβ hplus ν 0 (fun x => if x ∈ Q then ε else 0) x
    simpa only [hmc, cutField_eq_mixedField] using h
  have hmv : ∀ x, bOf β R ^ 2 * ∫ g, mc g x ^ 2 ∂fieldLaw ν ≤ T ^ 2 * D₂ := fun x => by
    have h1 := integral_siteMean_sq_le hβ hplus ν hsymm hint hvar (fun x => if x ∈ Q then ε else 0) Q (fun j hj => if_neg hj) x
    simp only [hmc, cutField_eq_mixedField]
    have h2 : ∑ j ∈ Q, (|if j ∈ Q then ε else 0| * stateCorr β 2 ![x, j]) ^ 2 = ε ^ 2 * ∑ j ∈ Q, stateCorr β 2 ![x, j] ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj, mul_pow, sq_abs]
    rw [h2] at h1
    have h3 : ε ^ 2 ≤ T ^ 2 * (bOf β R ^ 2 * (R ^ 3)⁻¹) := by
      have h := pow_le_pow_left₀ (abs_nonneg ε) hε 2
      rwa [sq_abs, mul_pow, strength_sq β hR0.le] at h
    have h4 : 0 ≤ ∑ j ∈ Q, stateCorr β 2 ![x, j] ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h5 := hav2 R hR x
    calc _ ≤ bOf β R ^ 2 * (T ^ 2 * (bOf β R ^ 2 * (R ^ 3)⁻¹) * ∑ j ∈ Q, stateCorr β 2 ![x, j] ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h3 h4)) (sq_nonneg _)
      _ = T ^ 2 * ((∑ c ∈ Q, pairKernel β (bOf β R) x c ^ 2) * (R ^ 3)⁻¹) := by
          simp only [pairKernel, mul_pow]
          rw [← Finset.mul_sum]
          ring
      _ ≤ T ^ 2 * D₂ := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
  have hHi : ∀ x, Integrable (fun g : Site → ℝ => 2 * (bOf β R ^ 2 * mc g x ^ 2) + 32) (fieldLaw ν) := fun x =>
    (((hmi x).const_mul _).const_mul _).add (integrable_const _)
  have hHs : Integrable (fun g : Site → ℝ => ∑ x ∈ J, (2 * (bOf β R ^ 2 * mc g x ^ 2) + 32)) (fieldLaw ν) :=
    integrable_finsetSum _ fun x _ => hHi x
  have hH : Integrable (fun g : Site → ℝ => D₁ * I + I * (R ^ 3)⁻¹ * ∑ x ∈ J, (2 * (bOf β R ^ 2 * mc g x ^ 2) + 32)) (fieldLaw ν) :=
    (integrable_const _).add (hHs.const_mul _)
  have hspin : ∀ g : Site → ℝ, ∫⁻ σ, ENNReal.ofReal (spinSum β R φ σ ^ 2) ∂(fieldState β (fun x => ε * g x) : Measure (Site → Bool))
      ≤ ENNReal.ofReal (D₁ * I + I * (R ^ 3)⁻¹ * ∑ x ∈ J, (2 * (bOf β R ^ 2 * mc g x ^ 2) + 32)) := fun g => by
    have hi : Integrable (fun σ => spinSum β R φ σ ^ 2) (fieldState β (fun x => ε * g x) : Measure (Site → Bool)) :=
      integrable_of_continuous ((continuous_spinSum β R φ).pow 2) _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun σ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hpt g)
  refine (lintegral_mono hspin).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hH (Eventually.of_forall fun g => add_nonneg (by positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by positivity)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (integrable_const _) (hHs.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun x _ => hHi x]
  have h1 : ∀ x ∈ J, ∫ g, (2 * (bOf β R ^ 2 * mc g x ^ 2) + 32) ∂fieldLaw ν ≤ 2 * (T ^ 2 * D₂) + 32 := fun x _ => by
    rw [integral_add (((hmi x).const_mul _).const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    linarith [hmv x]
  have hcard : (J.card : ℝ) ≤ ((2 * L + 1) * R) ^ 3 := (Nat.cast_le.mpr (Finset.card_le_card hJQ)).trans (card_window_le L hR)
  have h2 : ∑ x ∈ J, ∫ g, (2 * (bOf β R ^ 2 * mc g x ^ 2) + 32) ∂fieldLaw ν ≤ ((2 * L + 1) * R) ^ 3 * (2 * (T ^ 2 * D₂) + 32) := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc D₁ * I + I * (R ^ 3)⁻¹ * ∑ x ∈ J, ∫ g, (2 * (bOf β R ^ 2 * mc g x ^ 2) + 32) ∂fieldLaw ν
      ≤ D₁ * I + I * (R ^ 3)⁻¹ * (((2 * L + 1) * R) ^ 3 * (2 * (T ^ 2 * D₂) + 32)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (D₁ + (2 * L + 1) ^ 3 * (2 * (T ^ 2 * D₂) + 32)) * I := by
        field_simp

end RandomFieldIsing
