-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Kernel.Moment
public import RandomFieldIsing.Weak.SmallMean
public import RandomFieldIsing.Multilinear.Criterion

/-!
# The exponential moment of the spins of a window

Let `h = λ / s_R` with `λ ≥ 1`.  In the field `h` on the window every spin has a mean of at most a constant times
`λ^(1/3) √A_R`: compare the box with a cube of radius `R λ^(-4/9)`.  By Jensen's inequality the mean of `exp(h ∑ σ_i)` over the
window is then at most `exp(C λ^(4/3))` in the state without field (`exists_exp_moment_le`).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace RandomFieldIsing

/-- The field `h` on the finite set `Q`. -/
noncomputable def windowField (Q : Finset Site) (h : ℝ) (x : Site) : ℝ := if x ∈ Q then h else 0

theorem boxMean_zero_le {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {i : Site} (hi : i ∈ Λ) :
    boxMean β Λ (fun _ => 0) i ≤ 0 := by
  have h := gibbsMean_spinList_le (fun u v : Λ => coupling β u v) (fun u v => coupling_nonneg hβ _ _)
    (fun _ : Fin 1 => (⟨i, hi⟩ : Λ)) Finset.univ (Finset.mem_univ 0)
  have h1 : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [h1, Finset.sum_empty] at h
  refine le_trans (le_of_eq ?_) h
  rw [boxMean, boxExpect]
  refine congrArg _ (funext fun σ => ?_)
  rw [spinList, Finset.univ_unique, Finset.prod_singleton, extend, dif_pos hi]

/-- **Jensen's inequality for the field on `Q`.** -/
theorem boxExpect_exp_le (β h : ℝ) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) :
    boxExpect β Λ (fun _ => 0) (fun σ => Real.exp (h * ∑ i ∈ Q, spin (σ i)))
      ≤ Real.exp (h * ∑ i ∈ Q, boxMean β Λ (windowField Q h) i) := by
  classical
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJ
  set X : (Λ → Bool) → ℝ := fun σ => h * ∑ i ∈ Q, spin (extend Λ σ i) with hX
  -- the weight in the field is a tilt
  have hw : ∀ σ : Λ → Bool, weight J (fun v : Λ => windowField Q h v) σ = weight J (fun _ => 0) σ * Real.exp (X σ) := by
    intro σ
    have h1 := weight_add_smul J (fun _ => 0) (fun v : Λ => h * if (v : Site) ∈ Q then (1 : ℝ) else 0) 1 σ
    rw [linearSpin_indicator Λ Q hQ h σ] at h1
    have h2 : (fun v : Λ => (0 : ℝ) + 1 * (h * if (v : Site) ∈ Q then (1 : ℝ) else 0))
        = fun v : Λ => windowField Q h v := by
      funext v
      rw [windowField]
      split_ifs <;> simp
    rw [h2, one_mul, linearSum, ← Finset.mul_sum] at h1
    exact h1
  set Z₀ := partitionFn J (fun _ => 0) with hZ₀
  set Z₁ := partitionFn J (fun v : Λ => windowField Q h v) with hZ₁
  have hZ₀0 : 0 < Z₀ := partitionFn_pos _ _
  have hZ₁0 : 0 < Z₁ := partitionFn_pos _ _
  set m : ℝ := gibbsMean J (fun v : Λ => windowField Q h v) X with hm
  have hmean : h * ∑ i ∈ Q, boxMean β Λ (windowField Q h) i = m := by
    have h1 : ∑ i ∈ Q, boxMean β Λ (windowField Q h) i
        = boxExpect β Λ (windowField Q h) fun σ => ∑ i ∈ Q, spin (σ i) := (boxExpect_sum β Λ _ Q fun i σ => spin (σ i)).symm
    rw [h1, ← boxExpect_const_mul]
    rfl
  have hleft : boxExpect β Λ (fun _ => 0) (fun σ => Real.exp (h * ∑ i ∈ Q, spin (σ i))) = Z₁ / Z₀ := by
    rw [boxExpect, gibbsMean, hZ₁, partitionFn]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => (hw σ).symm
  rw [hmean, hleft, div_le_iff₀ hZ₀0]
  -- `Z₀ ≥ exp(-m) Z₁`
  have hsum : ∑ σ, weight J (fun v : Λ => windowField Q h v) σ * X σ = m * Z₁ := by
    rw [hm, gibbsMean, div_mul_cancel₀ _ hZ₁0.ne']
  have hlow : Real.exp (-m) * Z₁ ≤ Z₀ := by
    have h1 : ∀ σ : Λ → Bool, Real.exp (-m) * (weight J (fun v : Λ => windowField Q h v) σ * (1 + m)
        - weight J (fun v : Λ => windowField Q h v) σ * X σ) ≤ weight J (fun _ => 0) σ := fun σ => by
      have h2 := Real.add_one_le_exp (m - X σ)
      have h3 : weight J (fun _ => 0) σ = weight J (fun v : Λ => windowField Q h v) σ * (Real.exp (-m) * Real.exp (m - X σ)) := by
        rw [hw, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf
        simp
      have h4 := weight_pos J (fun v : Λ => windowField Q h v) σ
      rw [h3]
      have h5 : 0 < weight J (fun v : Λ => windowField Q h v) σ * Real.exp (-m) := mul_pos h4 (Real.exp_pos _)
      nlinarith [mul_le_mul_of_nonneg_left h2 h5.le]
    have h6 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h1 σ
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum] at h6
    have h7 : (∑ σ : Λ → Bool, weight J (fun v : Λ => windowField Q h v) σ) = Z₁ := rfl
    rw [h7] at h6
    calc Real.exp (-m) * Z₁ = Real.exp (-m) * (Z₁ * (1 + m) - m * Z₁) := by ring
      _ ≤ Z₀ := h6
  calc Z₁ = Real.exp m * (Real.exp (-m) * Z₁) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp m * Z₀ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le

variable {β e K : ℝ}

/-- The mean of a spin in the field `h` on `Q`, compared with a cube of radius `r`. -/
theorem boxMean_window_le (hA : CriticalBounds β e K) {Λ Q : Finset Site} {i : Site} {r : ℕ} (hr : 1 ≤ r)
    (hΛ : openCube i r ⊆ Λ) {h : ℝ} (hh : 0 ≤ h) :
    boxMean β Λ (windowField Q h) i ≤ 2 * (K * √(avg β r)) + h * chi β r := by
  have hβ := hA.nonneg
  have hiB : i ∈ openCube i r := self_mem_openCube i hr
  have h1 := abs_boxPin_spin_sub_boxMean_le (P := ∅) hβ hΛ (Finset.disjoint_empty_left _) (windowField Q h)
    (windowField Q h) (fun _ _ => rfl) fun _ => true
  rw [Finset.coe_empty, boxPin_empty] at h1
  have h2 := abs_boxMean_sub_le_sum hβ (openCube i r) (windowField Q h) (fun _ => 0) i
  have h3 : ∑ j ∈ openCube i r, |windowField Q h j - 0| * stateCorr β 2 ![i, j] ≤ h * chi β r := by
    calc ∑ j ∈ openCube i r, |windowField Q h j - 0| * stateCorr β 2 ![i, j]
        ≤ ∑ j ∈ openCube i r, h * stateCorr β 2 ![0, j - i] := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [pair_eq_sub hβ i j]
          refine mul_le_mul_of_nonneg_right ?_ (stateCorr_nonneg hβ _)
          rw [windowField, sub_zero]
          split_ifs
          · rw [abs_of_nonneg hh]
          · rw [abs_zero]
            exact hh
      _ = h * ∑ j ∈ openCube i r, stateCorr β 2 ![0, j - i] := (Finset.mul_sum _ _ _).symm
      _ ≤ h * chi β r := mul_le_mul_of_nonneg_left
          (sum_openCube_le le_rfl i (f := fun x => stateCorr β 2 ![0, x]) fun x => stateCorr_nonneg hβ _) hh
  have h4 := boxMean_zero_le hβ hiB
  have h5 := hA.plus_le r hr
  have h6 := (abs_le.mp h1).2
  have h7 := (abs_le.mp (h2.trans h3)).2
  change boxMean β Λ (windowField Q h) i - boxMean β (openCube i r) (windowField Q h) i ≤ _ at h6
  linarith

/-- The choice of the radius: the bound is at most a constant times `λ^(1/3) √A_R`. -/
theorem exists_mean_bound (hA : CriticalBounds β e K) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 1 ≤ t → ∀ m : ℝ, m ≤ 1 →
      (∀ r : ℕ, 1 ≤ r → r ≤ ⌊R⌋₊ → m ≤ 2 * (K * √(avg β r)) + t / blockScale (stateCorr β) R * chi β r) →
        m ≤ C * (t ^ (1 / 3 : ℝ) * √(avg β ⌊R⌋₊)) := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  obtain ⟨c, hc, hscale⟩ := hA.toAvgBounds.exists_le_blockScale_sq hβ
  have hc' : 0 < √c := Real.sqrt_pos.mpr hc
  refine ⟨2 * √K * (2 * K + 2 * √K / √c) + √K, by positivity, fun R hR t ht m hm hall => ?_⟩
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  set l := ⌊R⌋₊ with hl
  have hl1 : 1 ≤ l := Nat.le_floor (by simpa using hR)
  have hlR : (l : ℝ) ≤ R := Nat.floor_le hR0.le
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hAl := avg_pos hβ hl1
  have hsAl : 0 < √(avg β l) := Real.sqrt_pos.mpr hAl
  have ht3 : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  -- the scale from below
  have hs : √c * (R ^ 3 * √(avg β l)) ≤ blockScale (stateCorr β) R := by
    have h1 := Real.sqrt_le_sqrt (hscale R hR)
    rw [Real.sqrt_sq (show 0 ≤ blockScale (stateCorr β) R from Real.sqrt_nonneg _), Real.sqrt_mul hc.le, Real.sqrt_mul (by positivity),
      show R ^ 6 = (R ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hs0 : 0 < √c * (R ^ 3 * √(avg β l)) := by positivity
  rcases le_or_gt (t ^ (4 / 9 : ℝ)) R with hcase | hcase
  · -- the radius `R t^(-4/9)`
    have hu0 : 0 < t ^ (4 / 9 : ℝ) := Real.rpow_pos_of_pos ht0 _
    set ρ : ℝ := R / t ^ (4 / 9 : ℝ) with hρ
    have hρ1 : 1 ≤ ρ := (one_le_div hu0).mpr hcase
    have hρ0 : 0 < ρ := by linarith
    set r := ⌊ρ⌋₊ with hr
    have hr1 : 1 ≤ r := Nat.le_floor (by simpa using hρ1)
    have hrρ : (r : ℝ) ≤ ρ := Nat.floor_le hρ0.le
    have hρr : ρ ≤ 2 * r := by
      have h1 := (Nat.lt_floor_add_one ρ).le
      have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      linarith
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hu1 : 1 ≤ t ^ (4 / 9 : ℝ) := Real.one_le_rpow ht (by norm_num)
    have hρR : ρ ≤ R := div_le_self hR0.le hu1
    have hrl : r ≤ l := Nat.floor_le_floor hρR
    -- the average at `r`
    have hratio : (l : ℝ) / r ≤ 2 * t ^ (4 / 9 : ℝ) := by
      rw [div_le_iff₀ hr0]
      have h1 : R = ρ * t ^ (4 / 9 : ℝ) := by rw [hρ, div_mul_cancel₀ _ hu0.ne']
      calc (l : ℝ) ≤ R := hlR
        _ = ρ * t ^ (4 / 9 : ℝ) := h1
        _ ≤ 2 * r * t ^ (4 / 9 : ℝ) := mul_le_mul_of_nonneg_right hρr hu0.le
        _ = _ := by ring
    have hgrow : √(avg β r) ≤ 2 * √K * t ^ (1 / 3 : ℝ) * √(avg β l) := by
      have h1 := hA.growth r l hr1 hrl
      have h2 : ((l : ℝ) / r) ^ (3 / 2 : ℝ) ≤ (2 * t ^ (1 / 3 : ℝ)) ^ 2 := by
        calc ((l : ℝ) / r) ^ (3 / 2 : ℝ) ≤ (2 * t ^ (4 / 9 : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hratio (by norm_num)
          _ = 2 ^ (3 / 2 : ℝ) * (t ^ (1 / 3 : ℝ)) ^ 2 := by
              rw [Real.mul_rpow (by norm_num) hu0.le, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast (t ^ (1 / 3 : ℝ)) 2,
                ← Real.rpow_mul ht0.le]
              norm_num
          _ ≤ 4 * (t ^ (1 / 3 : ℝ)) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by norm_num
          _ = _ := by ring
      have h3 : avg β r ≤ (2 * √K * t ^ (1 / 3 : ℝ) * √(avg β l)) ^ 2 := by
        calc avg β r ≤ K * (2 * t ^ (1 / 3 : ℝ)) ^ 2 * avg β l :=
              h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK.le) hAl.le)
          _ = (√K) ^ 2 * (2 * t ^ (1 / 3 : ℝ)) ^ 2 * (√(avg β l)) ^ 2 := by
              rw [Real.sq_sqrt hK.le, Real.sq_sqrt hAl.le]
          _ = _ := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h3⟩
    -- the field term
    have hfield : t / blockScale (stateCorr β) R * chi β r ≤ 2 * √K / √c * √(avg β r) := by
      have h1 : t / blockScale (stateCorr β) R ≤ t / (√c * (R ^ 3 * √(avg β l))) := div_le_div_of_nonneg_left ht0.le hs0 hs
      have hAr := avg_pos hβ hr1
      have h2 : chi β r ≤ ρ ^ 3 * (√(avg β r) * √(avg β r)) := by
        rw [chi_eq β hr1, Real.mul_self_sqrt hAr.le]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hrρ 3) hAr.le
      have h3 : ρ ^ 3 * t ^ (4 / 3 : ℝ) = R ^ 3 := by
        rw [hρ, div_pow, ← Real.rpow_natCast (t ^ (4 / 9 : ℝ)) 3, ← Real.rpow_mul ht0.le]
        norm_num
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht0 _).ne']
      have h4 : t * t ^ (1 / 3 : ℝ) = t ^ (4 / 3 : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]
        norm_num
      calc t / blockScale (stateCorr β) R * chi β r
          ≤ t / (√c * (R ^ 3 * √(avg β l))) * (ρ ^ 3 * (√(avg β r) * (2 * √K * t ^ (1 / 3 : ℝ) * √(avg β l)))) := by
            refine mul_le_mul h1 (h2.trans ?_) (by rw [chi_eq β hr1]; positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrow (Real.sqrt_nonneg _)) (by positivity)
        _ = 2 * √K / √c * √(avg β r) * ((ρ ^ 3 * (t * t ^ (1 / 3 : ℝ))) / R ^ 3) := by field_simp
        _ = _ := by rw [h4, h3, div_self (by positivity), mul_one]
    have hmain := hall r hr1 hrl
    have hcoef : 0 ≤ 2 * K + 2 * √K / √c := by positivity
    calc m ≤ (2 * K + 2 * √K / √c) * √(avg β r) := by linarith
      _ ≤ (2 * K + 2 * √K / √c) * (2 * √K * t ^ (1 / 3 : ℝ) * √(avg β l)) := mul_le_mul_of_nonneg_left hgrow hcoef
      _ ≤ _ := by
          have : 0 ≤ √K * (t ^ (1 / 3 : ℝ) * √(avg β l)) := by positivity
          nlinarith
  · -- a large field: the mean is at most one
    have hone : 1 ≤ √K * (t ^ (1 / 3 : ℝ) * √(avg β l)) := by
      have h1 := hA.growth 1 l le_rfl hl1
      have h2 : (1 : ℝ) ≤ avg β 1 := by
        have h3 := one_le_chi hβ 1
        rw [chi_eq β le_rfl] at h3
        simpa using h3
      have h3 : ((l : ℝ) / (1 : ℕ)) ^ (3 / 2 : ℝ) ≤ (t ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [Nat.cast_one, div_one]
        calc (l : ℝ) ^ (3 / 2 : ℝ) ≤ (t ^ (4 / 9 : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow hl0.le (hlR.trans hcase.le) (by norm_num)
          _ = (t ^ (1 / 3 : ℝ)) ^ 2 := by
              rw [← Real.rpow_mul ht0.le, ← Real.rpow_natCast (t ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul ht0.le]
              norm_num
      have h4 : (1 : ℝ) ≤ (√K * (t ^ (1 / 3 : ℝ) * √(avg β l))) ^ 2 := by
        calc (1 : ℝ) ≤ K * (t ^ (1 / 3 : ℝ)) ^ 2 * avg β l :=
              h2.trans (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK.le) hAl.le))
          _ = (√K) ^ 2 * (t ^ (1 / 3 : ℝ)) ^ 2 * (√(avg β l)) ^ 2 := by
              rw [Real.sq_sqrt hK.le, Real.sq_sqrt hAl.le]
          _ = _ := by ring
      by_contra hcon
      push Not at hcon
      have h5 : (√K * (t ^ (1 / 3 : ℝ) * √(avg β l))) ^ 2 < 1 := by
        have h6 : 0 ≤ √K * (t ^ (1 / 3 : ℝ) * √(avg β l)) := by positivity
        nlinarith
      linarith
    have h0 : 0 ≤ 2 * √K * (2 * K + 2 * √K / √c) * (t ^ (1 / 3 : ℝ) * √(avg β l)) := by positivity
    rw [add_mul]
    linarith

/-- **The exponential moment of the spins of the window.** -/
theorem exists_exp_moment_le (hA : CriticalBounds β e K) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 1 ≤ t →
      ∫ σ, Real.exp (t / blockScale (stateCorr β) R * ∑ i ∈ window L R, spin (σ i))
        ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) ≤ Real.exp (C * t ^ (4 / 3 : ℝ)) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨C₁, hC₁, hmean⟩ := exists_mean_bound hA
  obtain ⟨c, hc, hscale⟩ := hA.toAvgBounds.exists_le_blockScale_sq hβ
  have hc' : 0 < √c := Real.sqrt_pos.mpr hc
  refine ⟨(2 * L + 1) ^ 3 * C₁ / √c, by positivity, fun R hR t ht => ?_⟩
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  set l := ⌊R⌋₊ with hl
  have hl1 : 1 ≤ l := Nat.le_floor (by simpa using hR)
  have hAl := avg_pos hβ hl1
  have hs : √c * (R ^ 3 * √(avg β l)) ≤ blockScale (stateCorr β) R := by
    have h1 := Real.sqrt_le_sqrt (hscale R hR)
    rw [Real.sqrt_sq (show 0 ≤ blockScale (stateCorr β) R from Real.sqrt_nonneg _), Real.sqrt_mul hc.le, Real.sqrt_mul (by positivity),
      show R ^ 6 = (R ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hs0 : 0 < √c * (R ^ 3 * √(avg β l)) := by positivity
  set h : ℝ := t / blockScale (stateCorr β) R with hh
  have hh0 : 0 ≤ h := div_nonneg ht0.le (hs0.le.trans hs)
  set Q := window L R with hQdef
  have hcont : Continuous fun σ : Site → Bool => Real.exp (h * ∑ i ∈ Q, spin (σ i)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_spin_apply i))
  refine le_of_tendsto (tendsto_boxExpect_cube hβ hplus (fun _ => 0) hcont) ?_
  obtain ⟨N₁, hN₁⟩ := exists_cube_superset Q
  obtain ⟨N₂, hN₂⟩ := exists_cube_superset (Q.biUnion fun i => openCube i l)
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂] with n hn hn₂
  have hQn := hN₁ n hn
  refine (boxExpect_exp_le β h hQn).trans (Real.exp_le_exp.mpr ?_)
  -- every mean
  have hone : ∀ i ∈ Q, boxMean β (cube n) (windowField Q h) i ≤ C₁ * (t ^ (1 / 3 : ℝ) * √(avg β l)) := by
    intro i hi
    refine hmean R hR t ht _ ?_ fun r hr hrl => ?_
    · exact (abs_le.mp (abs_boxExpect_le β (cube n) (windowField Q h) fun σ => (abs_spin (σ i)).le)).2
    · refine boxMean_window_le hA hr (fun y hy => hN₂ n hn₂ (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)) hh0
      rw [openCube, Fintype.mem_piFinset] at hy ⊢
      intro a
      have h1 := Finset.mem_Ioo.mp (hy a)
      rw [Finset.mem_Ioo]
      constructor <;> omega
  have hcard : (Q.card : ℝ) ≤ (2 * L + 1) ^ 3 * R ^ 3 := by
    rw [← mul_pow]
    exact card_window_le L hR
  have ht3 : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have h4 : t * t ^ (1 / 3 : ℝ) = t ^ (4 / 3 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]
    norm_num
  calc h * ∑ i ∈ Q, boxMean β (cube n) (windowField Q h) i
      ≤ h * (Q.card * (C₁ * (t ^ (1 / 3 : ℝ) * √(avg β l)))) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hone).trans (le_of_eq ?_)) hh0
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ t / (√c * (R ^ 3 * √(avg β l))) * ((2 * L + 1) ^ 3 * R ^ 3 * (C₁ * (t ^ (1 / 3 : ℝ) * √(avg β l)))) := by
        refine mul_le_mul (div_le_div_of_nonneg_left ht0.le hs0 hs) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * L + 1) ^ 3 * C₁ / √c * (t * t ^ (1 / 3 : ℝ)) := by field_simp
    _ = _ := by rw [h4]

end RandomFieldIsing
