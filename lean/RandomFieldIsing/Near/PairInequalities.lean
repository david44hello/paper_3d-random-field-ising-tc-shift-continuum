-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.GHS
public import RandomFieldIsing.Lattice.Reveal
public import RandomFieldIsing.Lattice.DingSongSun

/-!
# Inequalities for products of two spins

They bound the derivatives in a coupling of means, of pair functions and of the ratio of two partition functions
(Section 3 of the paper, in place of (16)).  `J` is a symmetric nonnegative coupling with zero diagonal on a finite set.
The first one uses four independent copies of the model and the orthogonal change of four spins of `Lattice/GHS.lean`.
-/

@[expose] public section

namespace RandomFieldIsing

open GHS

section Copies

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two copies in the field `h₁ + h₂` and two copies in the field `h₁ - h₂`. -/
private noncomputable def copyWeight (J : V → V → ℝ) (h₁ h₂ : V → ℝ) (σ : V → Fin 4 → Bool) : ℝ :=
  ∏ i, weight J (fun v => h₁ v + (![1, 1, -1, -1] : Fin 4 → ℝ) i * h₂ v) fun v => σ v i

private theorem copyWeight_positive (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (h₁ h₂ : V → ℝ)
    (h₁0 : ∀ v, 0 ≤ h₁ v) (h₂0 : ∀ v, 0 ≤ h₂ v) : RotPositive (copyWeight J h₁ h₂) := by
  classical
  let c : (((V × V) × Fin 4) ⊕ (V ⊕ V)) → ℝ :=
    Sum.elim (fun p => J p.1.1 p.1.2 / 2) (Sum.elim (fun v => 2 * h₁ v) fun v => 2 * h₂ v)
  let a : (((V × V) × Fin 4) ⊕ (V ⊕ V)) → V → Fin 4 → ℕ :=
    Sum.elim (fun p => Pi.single p.1.1 (Pi.single p.2 1) + Pi.single p.1.2 (Pi.single p.2 1))
      (Sum.elim (fun v => Pi.single v (Pi.single 0 1)) fun v => Pi.single v (Pi.single 1 1))
  have hc : ∀ k, 0 ≤ c k := by
    rintro (p | v | v)
    · exact div_nonneg (hJ p.1.1 p.1.2) (by norm_num)
    · exact mul_nonneg (by norm_num) (h₁0 v)
    · exact mul_nonneg (by norm_num) (h₂0 v)
  have hweight (σ : V → Fin 4 → Bool) : copyWeight J h₁ h₂ σ = Real.exp (∑ k, c k * mono (a k) σ) := by
    have hpair : (∑ i : Fin 4, (1 / 2 : ℝ) * ∑ u, ∑ v, J u v * (spin (σ u i) * spin (σ v i)))
        = ∑ u, ∑ v, ∑ i : Fin 4, J u v / 2 * (rot (σ u) i * rot (σ v) i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      calc (∑ i : Fin 4, (1 / 2 : ℝ) * (J u v * (spin (σ u i) * spin (σ v i))))
          = J u v / 2 * ∑ i : Fin 4, spin (σ u i) * spin (σ v i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = J u v / 2 * ∑ i : Fin 4, rot (σ u) i * rot (σ v) i := by rw [rot_orthogonal]
        _ = _ := Finset.mul_sum _ _ _
    have hfield : (∑ i : Fin 4, ∑ u, (h₁ u + (![1, 1, -1, -1] : Fin 4 → ℝ) i * h₂ u) * spin (σ u i))
        = ∑ u, 2 * h₁ u * rot (σ u) 0 + ∑ u, 2 * h₂ u * rot (σ u) 1 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      norm_num [rot, Fin.sum_univ_four]
      ring
    simp only [copyWeight, weight, ← Real.exp_sum]
    congr 1
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, c, a, Sum.elim_inl, Sum.elim_inr, mono_add,
      mono_single_rot]
    simp only [interaction, Finset.sum_add_distrib]
    rw [hpair, hfield]
  have hp := rotPositive_exp_sum (V := V) Finset.univ c hc a
  intro e
  simpa only [hweight] using hp e

/-- Independent copies factorize. -/
private theorem sum_copyWeight_mul (J : V → V → ℝ) (h₁ h₂ : V → ℝ) (F : Fin 4 → (V → Bool) → ℝ) :
    (∑ σ : V → Fin 4 → Bool, copyWeight J h₁ h₂ σ * ∏ i, F i (fun v => σ v i))
      = ∏ i, ∑ τ : V → Bool, weight J (fun v => h₁ v + (![1, 1, -1, -1] : Fin 4 → ℝ) i * h₂ v) τ * F i τ := by
  classical
  calc _ = ∑ σ : V → Fin 4 → Bool, ∏ i,
        weight J (fun v => h₁ v + (![1, 1, -1, -1] : Fin 4 → ℝ) i * h₂ v) (fun v => σ v i)
          * F i (fun v => σ v i) := by simp only [copyWeight, Finset.prod_mul_distrib]
    _ = ∑ τ : Fin 4 → V → Bool, ∏ i,
        weight J (fun v => h₁ v + (![1, 1, -1, -1] : Fin 4 → ℝ) i * h₂ v) (τ i) * F i (τ i) :=
        Fintype.sum_equiv (Equiv.piComm fun (_ : V) (_ : Fin 4) => Bool) _ _ fun _ => rfl
    _ = _ := by simp only [Fintype.prod_sum]

/-- The covariance of two spins in the field `h₁ + h₂` is at most the one in the field `h₁ - h₂`. -/
theorem gibbsMean_cov_add_le_sub (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (h₁ h₂ : V → ℝ)
    (h₁0 : ∀ v, 0 ≤ h₁ v) (h₂0 : ∀ v, 0 ≤ h₂ v) (x y : V) :
    gibbsMean J (fun v => h₁ v + h₂ v) (fun σ => spin (σ x) * spin (σ y))
        - spinMean J (fun v => h₁ v + h₂ v) x * spinMean J (fun v => h₁ v + h₂ v) y
      ≤ gibbsMean J (fun v => h₁ v - h₂ v) (fun σ => spin (σ x) * spin (σ y))
        - spinMean J (fun v => h₁ v - h₂ v) x * spinMean J (fun v => h₁ v - h₂ v) y := by
  classical
  -- the moment of the third and the fourth rotated spin
  have hpos := copyWeight_positive J hJ h₁ h₂ h₁0 h₂0
    (Pi.single x (Pi.single 3 1) + Pi.single y (Pi.single 2 1))
  simp only [mono_add, mono_single_rot] at hpos
  set k : Fin 4 → V → ℝ := fun i v => h₁ v + (![1, 1, -1, -1] : Fin 4 → ℝ) i * h₂ v with hk
  have hfactor : ∀ i j : Fin 4, (∑ σ : V → Fin 4 → Bool, copyWeight J h₁ h₂ σ * (spin (σ x i) * spin (σ y j)))
      = ∏ l : Fin 4, ∑ τ : V → Bool, weight J (k l) τ
          * ((if i = l then spin (τ x) else 1) * if j = l then spin (τ y) else 1) := by
    intro i j
    rw [← sum_copyWeight_mul J h₁ h₂ fun l τ =>
      (if i = l then spin (τ x) else 1) * if j = l then spin (τ y) else 1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq, if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _)]
  have hexpand : (∑ σ : V → Fin 4 → Bool, copyWeight J h₁ h₂ σ * (rot (σ x) 3 * rot (σ y) 2))
      = ∑ i : Fin 4, ∑ j : Fin 4, ((![-1, 1, 1, -1] : Fin 4 → ℝ) i * (![1, -1, 1, -1] : Fin 4 → ℝ) j / 4)
          * ∑ σ : V → Fin 4 → Bool, copyWeight J h₁ h₂ σ * (spin (σ x i) * spin (σ y j)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    norm_num [rot, Fin.sum_univ_four]
    ring
  rw [hexpand] at hpos
  simp only [hfactor] at hpos
  have hk0 : k 0 = fun v => h₁ v + h₂ v := funext fun v => by simp [hk]
  have hk1 : k 1 = fun v => h₁ v + h₂ v := funext fun v => by simp [hk]
  have hk2 : k 2 = fun v => h₁ v - h₂ v := funext fun v => by simp [hk]; ring
  have hk3 : k 3 = fun v => h₁ v - h₂ v := funext fun v => by simp [hk]; ring
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, hk0, hk1, hk2, hk3] at hpos
  have hZp := partitionFn_pos J fun v => h₁ v + h₂ v
  have hZm := partitionFn_pos J fun v => h₁ v - h₂ v
  simp only [gibbsMean, spinMean]
  have hpdef : ∑ τ : V → Bool, weight J (fun v => h₁ v + h₂ v) τ = partitionFn J fun v => h₁ v + h₂ v := rfl
  have hmdef : ∑ τ : V → Bool, weight J (fun v => h₁ v - h₂ v) τ = partitionFn J fun v => h₁ v - h₂ v := rfl
  norm_num [hpdef, hmdef] at hpos
  generalize partitionFn J (fun v => h₁ v + h₂ v) = Zp at *
  generalize partitionFn J (fun v => h₁ v - h₂ v) = Zm at *
  generalize ∑ τ : V → Bool, weight J (fun v => h₁ v + h₂ v) τ * (spin (τ x) * spin (τ y)) = Pxy at *
  generalize ∑ τ : V → Bool, weight J (fun v => h₁ v - h₂ v) τ * (spin (τ x) * spin (τ y)) = Mxy at *
  generalize ∑ τ : V → Bool, weight J (fun v => h₁ v + h₂ v) τ * spin (τ x) = Px at *
  generalize ∑ τ : V → Bool, weight J (fun v => h₁ v + h₂ v) τ * spin (τ y) = Py at *
  generalize ∑ τ : V → Bool, weight J (fun v => h₁ v - h₂ v) τ * spin (τ x) = Mx at *
  generalize ∑ τ : V → Bool, weight J (fun v => h₁ v - h₂ v) τ * spin (τ y) = My at *
  have hfin : 0 ≤ (Mxy * Zm - Mx * My) * Zp ^ 2 - (Pxy * Zp - Px * Py) * Zm ^ 2 := by nlinarith [hpos]
  have h1 : Pxy / Zp - Px / Zp * (Py / Zp) = (Pxy * Zp - Px * Py) / Zp ^ 2 := by field_simp
  have h2 : Mxy / Zm - Mx / Zm * (My / Zm) = (Mxy * Zm - Mx * My) / Zm ^ 2 := by field_simp
  rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Copies

variable {V : Type} [Fintype V] [DecidableEq V]

theorem spinMean_nonneg_of_nonneg (J : V → V → ℝ) (hJ0 : ∀ u v, 0 ≤ J u v) (h : V → ℝ) (h0 : ∀ v, 0 ≤ h v)
    (x : V) : 0 ≤ spinMean J h x := by
  have h1 := spinMean_mono J hJ0 (g := fun v => -h v) (k := h) (fun v => by linarith [h0 v]) x
  rw [spinMean_neg] at h1
  linarith

/-- Two nonnegative fields `h₁`, `h₂`: turning `h₂` changes the mean of `σ_x σ_y` at most by products of a mean in the
field `h₁` alone and a mean in the field `h₂` alone. -/
theorem gibbsMean_pair_sub_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0)
    (hJ0 : ∀ u v, 0 ≤ J u v) (h₁ h₂ : V → ℝ) (h₁0 : ∀ v, 0 ≤ h₁ v) (h₂0 : ∀ v, 0 ≤ h₂ v) (x y : V) :
    gibbsMean J (fun v => h₁ v + h₂ v) (fun σ => spin (σ x) * spin (σ y))
        - gibbsMean J (fun v => h₁ v - h₂ v) (fun σ => spin (σ x) * spin (σ y))
      ≤ 2 * (spinMean J h₁ x * spinMean J h₂ y + spinMean J h₂ x * spinMean J h₁ y) := by
  have h1 := gibbsMean_cov_add_le_sub J hJ0 h₁ h₂ h₁0 h₂0 x y
  have hdiff : ∀ z : V, 0 ≤ spinMean J (fun v => h₁ v + h₂ v) z - spinMean J (fun v => h₁ v - h₂ v) z ∧
      spinMean J (fun v => h₁ v + h₂ v) z - spinMean J (fun v => h₁ v - h₂ v) z ≤ 2 * spinMean J h₂ z :=
    fun z => by
      refine ⟨sub_nonneg.mpr (spinMean_mono J hJ0 (fun v => by linarith [h₂0 v]) z), ?_⟩
      have h2 := dingSongSunComparison V J hJ hJ' hJ0 h₁ h₂ h₂0 z
      rw [spinMean_neg] at h2
      linarith
  have hsum : ∀ z : V, 0 ≤ spinMean J (fun v => h₁ v + h₂ v) z + spinMean J (fun v => h₁ v - h₂ v) z ∧
      spinMean J (fun v => h₁ v + h₂ v) z + spinMean J (fun v => h₁ v - h₂ v) z ≤ 2 * spinMean J h₁ z :=
    fun z => by
      have hneg : spinMean J (fun v => h₂ v - h₁ v) z = -spinMean J (fun v => h₁ v - h₂ v) z := by
        rw [← spinMean_neg]
        congr 1
        funext v
        ring
      have hcomm : (fun v => h₂ v + h₁ v) = fun v => h₁ v + h₂ v := funext fun v => add_comm _ _
      have h2 := dingSongSunComparison V J hJ hJ' hJ0 h₂ h₁ h₁0 z
      have h3 := spinMean_mono J hJ0 (g := fun v => h₂ v - h₁ v) (k := fun v => h₂ v + h₁ v)
        (fun v => by linarith [h₁0 v]) z
      rw [hcomm, hneg] at h2 h3
      rw [spinMean_neg] at h2
      constructor <;> linarith
  have h4 := mul_le_mul (hdiff x).2 (hsum y).2 (hsum y).1 ((hdiff x).1.trans (hdiff x).2)
  have h5 := mul_le_mul (hsum x).2 (hdiff y).2 (hdiff y).1 ((hsum x).1.trans (hsum x).2)
  nlinarith

/-- The covariance of `σ_x` with `σ_i σ_j` in a nonnegative field. -/
theorem gibbsMean_triple_sub_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0)
    (hJ0 : ∀ u v, 0 ≤ J u v) (h : V → ℝ) (h0 : ∀ v, 0 ≤ h v) (x i j : V) :
    gibbsMean J h (fun σ => spin (σ x) * (spin (σ i) * spin (σ j)))
        - spinMean J h x * gibbsMean J h (fun σ => spin (σ i) * spin (σ j))
      ≤ spinMean J h i * gibbsMean J (fun _ => 0) (fun σ => spin (σ x) * spin (σ j))
        + spinMean J h j * gibbsMean J (fun _ => 0) (fun σ => spin (σ x) * spin (σ i)) := by
  have h1 := third_cumulant_nonpos J hJ0 h h0 x i j
  have h2 := mul_le_mul_of_nonneg_left (spin_cov_le J hJ hJ' hJ0 h x j) (spinMean_nonneg_of_nonneg J hJ0 h h0 i)
  have h3 := mul_le_mul_of_nonneg_left (spin_cov_le J hJ hJ' hJ0 h x i) (spinMean_nonneg_of_nonneg J hJ0 h h0 j)
  simp only [mul_assoc] at h1
  nlinarith

/-- The mean in a field at the single site `y`, when there is no other field. -/
private theorem gibbsMean_single_field (J : V → V → ℝ) (y : V) (r : ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J (fun v => r * if v = y then 1 else 0) F
      = gibbsMean J (fun _ => 0) F + Real.tanh r * gibbsMean J (fun _ => 0) fun σ => F σ * spin (σ y) := by
  have hc := Real.cosh_pos r
  have hw : ∀ σ : V → Bool, weight J (fun v => r * if v = y then 1 else 0) σ
      = Real.cosh r * (weight J (fun _ => 0) σ * (1 + Real.tanh r * spin (σ y))) := fun σ => by
    have h1 : interaction J (fun v => r * if v = y then 1 else 0) σ
        = interaction J (fun _ => 0) σ + r * spin (σ y) := by
      simp only [interaction, zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero, ite_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h2 : Real.exp (r * spin (σ y)) = Real.cosh r * (1 + Real.tanh r * spin (σ y)) := by
      rw [mul_add, mul_one, ← mul_assoc, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ hc.ne']
      cases σ y
      · simp only [spin, Bool.false_eq_true, if_false, mul_neg, mul_one]
        rw [Real.exp_neg, ← Real.exp_neg, ← Real.cosh_sub_sinh]
        ring
      · simp only [spin, if_true, mul_one]
        rw [Real.cosh_add_sinh]
    rw [weight, h1, Real.exp_add, h2, weight]
    ring
  have hzero : ∑ σ : V → Bool, weight J (fun _ => 0) σ * spin (σ y) = 0 := by
    have h1 := spinMean_neg J (fun _ => 0) y
    simp only [neg_zero] at h1
    have h2 : spinMean J (fun _ => 0) y = 0 := by linarith
    rw [spinMean, gibbsMean, div_eq_zero_iff] at h2
    exact h2.resolve_right (partitionFn_pos J _).ne'
  have hZ : partitionFn J (fun v => r * if v = y then 1 else 0) = Real.cosh r * partitionFn J fun _ => 0 := by
    rw [partitionFn, partitionFn, Finset.sum_congr rfl fun σ _ => hw σ, ← Finset.mul_sum]
    congr 1
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    have h1 : ∀ σ : V → Bool, weight J (fun _ => 0) σ * (Real.tanh r * spin (σ y))
        = Real.tanh r * (weight J (fun _ => 0) σ * spin (σ y)) := fun σ => by ring
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, ← Finset.mul_sum, hzero, mul_zero, add_zero]
  have hN : ∑ σ : V → Bool, weight J (fun v => r * if v = y then 1 else 0) σ * F σ
      = Real.cosh r * (∑ σ : V → Bool, weight J (fun _ => 0) σ * F σ
        + Real.tanh r * ∑ σ : V → Bool, weight J (fun _ => 0) σ * (F σ * spin (σ y))) := by
    rw [Finset.mul_sum (s := Finset.univ) (a := Real.tanh r), ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [hw σ]; ring
  rw [gibbsMean, gibbsMean, gibbsMean, hN, hZ, mul_div_mul_left _ _ hc.ne', add_div, mul_div_assoc]

/-- The covariance of `σ_x σ_y` with `σ_i σ_j` without a field (Lebowitz).  It is the inequality before for a field at
the single site `y`. -/
theorem gibbsMean_four_sub_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0)
    (hJ0 : ∀ u v, 0 ≤ J u v) (x y i j : V) :
    gibbsMean J (fun _ => 0) (fun σ => spin (σ x) * spin (σ y) * (spin (σ i) * spin (σ j)))
        - gibbsMean J (fun _ => 0) (fun σ => spin (σ x) * spin (σ y))
          * gibbsMean J (fun _ => 0) (fun σ => spin (σ i) * spin (σ j))
      ≤ gibbsMean J (fun _ => 0) (fun σ => spin (σ x) * spin (σ i))
          * gibbsMean J (fun _ => 0) (fun σ => spin (σ y) * spin (σ j))
        + gibbsMean J (fun _ => 0) (fun σ => spin (σ x) * spin (σ j))
          * gibbsMean J (fun _ => 0) (fun σ => spin (σ y) * spin (σ i)) := by
  -- means of an odd number of spins vanish
  have hodd : ∀ F : (V → Bool) → ℝ, (∀ σ, F (fun v => !σ v) = -F σ) → gibbsMean J (fun _ => 0) F = 0 := by
    intro F hF
    have hflip : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by funext v; simp
    have h1 : ∑ σ : V → Bool, weight J (fun _ => 0) σ * F σ = -∑ σ : V → Bool, weight J (fun _ => 0) σ * F σ := by
      conv_lhs => rw [← Equiv.sum_comp hflip.toPerm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change weight J (fun _ => 0) (fun v => !σ v) * F (fun v => !σ v) = _
      have h2 := weight_flip J (fun _ => 0) σ
      simp only [neg_zero] at h2
      rw [h2, hF, mul_neg]
    rw [gibbsMean, show ∑ σ : V → Bool, weight J (fun _ => 0) σ * F σ = 0 by linarith, zero_div]
  have ht : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
  have h := gibbsMean_triple_sub_le J hJ hJ' hJ0 (fun v => 1 * if v = y then 1 else 0)
    (fun v => by split_ifs <;> norm_num) x i j
  simp only [spinMean, gibbsMean_single_field] at h
  rw [hodd (fun σ => spin (σ x) * (spin (σ i) * spin (σ j))) fun σ => by simp only [spin_not]; ring,
    hodd (fun σ => spin (σ x)) fun σ => spin_not _, hodd (fun σ => spin (σ i)) fun σ => spin_not _,
    hodd (fun σ => spin (σ j)) fun σ => spin_not _,
    hodd (fun σ => spin (σ i) * spin (σ j) * spin (σ y)) fun σ => by simp only [spin_not]; ring] at h
  simp only [zero_add, mul_zero, add_zero] at h
  have hcomm : ∀ F G : (V → Bool) → ℝ, (∀ σ, F σ = G σ) → gibbsMean J (fun _ => 0) F = gibbsMean J (fun _ => 0) G :=
    fun F G hFG => by rw [funext hFG]
  rw [hcomm (fun σ => spin (σ x) * (spin (σ i) * spin (σ j)) * spin (σ y))
      (fun σ => spin (σ x) * spin (σ y) * (spin (σ i) * spin (σ j))) fun σ => by ring,
    hcomm (fun σ => spin (σ i) * spin (σ y)) (fun σ => spin (σ y) * spin (σ i)) fun σ => mul_comm _ _,
    hcomm (fun σ => spin (σ j) * spin (σ y)) (fun σ => spin (σ y) * spin (σ j)) fun σ => mul_comm _ _] at h
  refine le_of_mul_le_mul_left ?_ ht
  linarith

end RandomFieldIsing
