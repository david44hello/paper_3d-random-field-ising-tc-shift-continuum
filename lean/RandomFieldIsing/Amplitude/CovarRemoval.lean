-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.WindowRemoval
public import RandomFieldIsing.Amplitude.CellSums

/-!
# The limit of the scaled covariance for the field on the whole lattice

The mean of the product of the spins at `0` and at `⌊R y⌋` changes by at most a sum of two products of a scaled spin mean and
a scaled influence, if the field changes outside a window of size `L R` (`abs_pairMean_sub_le`).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

variable {β Δ e K : ℝ}

/-- The mean square of the scaled bound for a spin mean in a cube of radius `d R` with any spins outside. -/
theorem exists_smallCube_bound (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ D R₀ : ℝ, 0 < D ∧ 1 ≤ R₀ ∧ ∀ ν : Measure ℝ, IsNoiseLaw ν → ∀ R : ℝ, R₀ ≤ R → ∀ a : Site → ℝ,
      (∀ x, |a x| ≤ strength β R) → ∀ x : Site, 1 ≤ ⌊d * R⌋₊ ∧
        Integrable (fun g => (bOf β R * (|boxMean β (openCube x ⌊d * R⌋₊) (mixedField 0 a g) x|
          + 2 * plusMean β (⌊d * R⌋₊ - 1))) ^ 2) (fieldLaw ν) ∧
        ∫ g, (bOf β R * (|boxMean β (openCube x ⌊d * R⌋₊) (mixedField 0 a g) x|
          + 2 * plusMean β (⌊d * R⌋₊ - 1))) ^ 2 ∂fieldLaw ν ≤ D := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  obtain ⟨C, hC, hsplit⟩ := exists_siteMean_split hA hpair hratio
  obtain ⟨C₁, hC₁, h1⟩ := exists_bOf_mul_sqrt_avg_le hβ hpair hratio
  set q : ℕ := ⌈2 / d⌉₊ with hq
  set E : ℝ := 2 * K * (K * q) * C₁ with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨2 * C ^ 2 + 2 * E ^ 2, max 1 (4 / d), by positivity, le_max_left _ _, fun ν hν R hR a ha x => ?_⟩
  haveI := hν.prob
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hdR : 4 ≤ d * R := by
    have h2 := (le_max_right _ _).trans hR
    rwa [div_le_iff₀ hd, mul_comm] at h2
  set s := ⌊d * R⌋₊ with hs
  have hs1 : d * R - 1 ≤ s := by linarith [Nat.lt_floor_add_one (d * R)]
  have hs2 : (s : ℝ) ≤ d * R := Nat.floor_le (by linarith)
  have hs3 : 3 ≤ s := by
    have h2 : (3 : ℝ) ≤ s := by linarith
    exact_mod_cast h2
  have hs4 : ((s - 1 : ℕ) : ℝ) = s - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsR : s ≤ ⌊R⌋₊ := Nat.floor_le_floor (by nlinarith)
  have hb := bOf_nonneg β hR0.le
  -- the part with plus spins
  have hplusE : bOf β R * (2 * plusMean β (s - 1)) ≤ E := by
    have h2 : ⌊R⌋₊ ≤ q * (s - 1) := by
      have h3 : R ≤ q * ((s - 1 : ℕ) : ℝ) := by
        rw [hs4]
        have h4 : 2 / d ≤ q := Nat.le_ceil _
        have h5 : d * R / 2 ≤ (s : ℝ) - 1 := by linarith
        calc R = 2 / d * (d * R / 2) := by field_simp
          _ ≤ q * ((s : ℝ) - 1) := mul_le_mul h4 h5 (by positivity) (Nat.cast_nonneg _)
      have h6 := (Nat.floor_le hR0.le).trans h3
      exact_mod_cast h6
    have h3 := hA.sqrt_avg_le (r := s - 1) (L := ⌊R⌋₊) (q := q) (by omega) (by omega) h2
    calc bOf β R * (2 * plusMean β (s - 1)) ≤ bOf β R * (2 * (K * (K * q * √(avg β ⌊R⌋₊)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hA.plus_le _ (by omega)).trans
            (mul_le_mul_of_nonneg_left h3 hK.le)) (by norm_num)) hb
      _ = 2 * K * (K * q) * (bOf β R * √(avg β ⌊R⌋₊)) := by ring
      _ ≤ E := mul_le_mul_of_nonneg_left (h1 R hR1) (by positivity)
  have hplus0 : 0 ≤ plusMean β (s - 1) := by
    have h2 := (abs_nonneg _).trans (abs_boxMean_sub_boxMean_le dingSongSunComparison hβ (s - 1)
      (Finset.Subset.refl (openCube 0 (s - 1))) (Finset.Subset.refl (openCube 0 (s - 1))) (fun _ => 0) (fun _ => 0) fun _ _ => rfl)
    linarith
  have hcont : Continuous fun g : Site → ℝ => boxMean β (openCube x s) (mixedField 0 a g) x :=
    (continuous_boxExpect β _ _).comp (continuous_mixedField 0 a)
  have hYi : Integrable (fun g => (bOf β R * boxMean β (openCube x s) (mixedField 0 a g) x) ^ 2) (fieldLaw ν) := by
    refine integrable_of_continuous_bounded ν ((continuous_const.mul hcont).pow 2) (M := bOf β R ^ 2) fun g => ?_
    rw [abs_of_nonneg (sq_nonneg _), mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_boxMean_le_one β _ _ x)
  have hY : ∫ g, (bOf β R * boxMean β (openCube x s) (mixedField 0 a g) x) ^ 2 ∂fieldLaw ν ≤ C ^ 2 := by
    simp only [mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_sq_boxMean_le hβ ν hν.symm hν.square hν.variance _ a
      (self_mem_openCube x (by omega : 1 ≤ s))) (sq_nonneg _)).trans (le_trans ?_ (hsplit R hR1 a ha x).2)
    have hsub : openCube x s ⊆ openCube x ⌊R⌋₊ := fun z hz => mem_openCube.mpr fun i => by
      have h3 := mem_openCube.mp hz i
      have h4 : (s : ℤ) ≤ ⌊R⌋₊ := by exact_mod_cast hsR
      omega
    calc bOf β R ^ 2 * ∑ j ∈ openCube x s, (|a j| * stateCorr β 2 ![x, j]) ^ 2
        = ∑ j ∈ openCube x s, (bOf β R * (|a j| * stateCorr β 2 ![x, j])) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => sq_nonneg _
  have hpt : ∀ g : Site → ℝ, (bOf β R * (|boxMean β (openCube x s) (mixedField 0 a g) x| + 2 * plusMean β (s - 1))) ^ 2
      ≤ 2 * (bOf β R * boxMean β (openCube x s) (mixedField 0 a g) x) ^ 2 + 2 * E ^ 2 := fun g => by
    set m := boxMean β (openCube x s) (mixedField 0 a g) x
    set P := bOf β R * (2 * plusMean β (s - 1)) with hP
    have hP0 : 0 ≤ P := mul_nonneg hb (by linarith)
    have h2 : bOf β R * (|m| + 2 * plusMean β (s - 1)) = |bOf β R * m| + P := by
      rw [abs_mul, abs_of_nonneg hb, hP]
      ring
    have h3 : P ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hP0 hplusE 2
    rw [h2, ← sq_abs (bOf β R * m)]
    nlinarith [sq_nonneg (|bOf β R * m| - P)]
  have hcont2 : Continuous fun g : Site → ℝ =>
      (bOf β R * (|boxMean β (openCube x s) (mixedField 0 a g) x| + 2 * plusMean β (s - 1))) ^ 2 :=
    (continuous_const.mul (hcont.abs.add continuous_const)).pow 2
  have hR2 : Integrable (fun g => 2 * (bOf β R * boxMean β (openCube x s) (mixedField 0 a g) x) ^ 2 + 2 * E ^ 2)
      (fieldLaw ν) := (hYi.const_mul 2).add (integrable_const _)
  have hi : Integrable (fun g : Site → ℝ =>
      (bOf β R * (|boxMean β (openCube x s) (mixedField 0 a g) x| + 2 * plusMean β (s - 1))) ^ 2) (fieldLaw ν) :=
    hR2.mono' hcont2.aestronglyMeasurable (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt g)
  refine ⟨by omega, hi, (integral_mono hi hR2 hpt).trans ?_⟩
  rw [integral_add (hYi.const_mul 2) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith

/-- The distance of `⌊R y⌋` from the origin. -/
theorem exists_dist_cellSite {y : Fin 3 → ℝ} (hy : y ≠ 0) :
    ∃ d R₀ : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ R : ℝ, 1 ≤ R → R₀ ≤ R → 2 * ((⌊d * R⌋₊ : ℕ) : ℝ) ≤ dist (cellSite R y) 0 := by
  obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := Function.ne_iff.mp hy
  have hk0 : 0 < |y k| := abs_pos.mpr hk
  refine ⟨min 1 (|y k| / 4), 2 / |y k|, lt_min one_pos (by positivity), min_le_left _ _, fun R hR hR2 => ?_⟩
  have hR0 : 0 < R := by linarith
  rw [div_le_iff₀ hk0] at hR2
  have h1 : 2 * ((⌊min 1 (|y k| / 4) * R⌋₊ : ℕ) : ℝ) ≤ R * |y k| / 2 := by
    have h2 := Nat.floor_le (mul_nonneg (le_min zero_le_one (by positivity) : (0 : ℝ) ≤ min 1 (|y k| / 4)) hR0.le)
    have h3 : min 1 (|y k| / 4) * R ≤ |y k| / 4 * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le
    linarith
  have h2 : |((cellSite R y k : ℤ) : ℝ)| ≤ dist (cellSite R y) 0 := by
    rw [dist_zero_right, ← Int.norm_eq_abs]
    exact norm_le_pi_norm (cellSite R y) k
  have h3 : R * |y k| - 1 ≤ |((cellSite R y k : ℤ) : ℝ)| := by
    have h4 := Int.floor_le (R * y k)
    have h5 := Int.lt_floor_add_one (R * y k)
    have h6 : R * |y k| = |R * y k| := by rw [abs_mul, abs_of_pos hR0]
    have h7 : |R * y k - (cellSite R y k : ℝ)| ≤ 1 := by
      rw [cellSite, abs_le]
      constructor <;> linarith
    have h8 := abs_sub_abs_le_abs_sub (R * y k) (cellSite R y k : ℝ)
    linarith
  linarith

/-- **The scaled covariance** in the field `ε g`. -/
theorem exists_covar_limit (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) (hodds : ConditionalOdds β (avg β))
    (hosc : OscillationBound β (avg β)) {y : Fin 3 → ℝ} (hy : y ≠ 0) :
    ∃ ℓ : ℝ, ∀ ν : Measure ℝ, IsNoiseLaw ν →
      Tendsto (fun R : ℝ => ∫ g, bOf β R ^ 2 * covar β (fun x => strength β R * g x) (fun σ => spin (σ 0))
        (fun σ => spin (σ (cellSite R y))) ∂fieldLaw ν) atTop (𝓝 ℓ) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  set z : Fin 2 → Fin 3 → ℝ := ![0, y] with hz
  have hz01 : z 0 ≠ z 1 := fun h => hy h.symm
  have hz0 : ∀ R, markSites z R 0 = 0 := fun R => funext fun k => by simp [markSites, hz]
  have hz1 : ∀ R, markSites z R 1 = cellSite R y := fun R => rfl
  obtain ⟨D, hD, hsq⟩ := exists_siteMean_sq_le hA hpair hratio
  obtain ⟨Y, hY, hYb⟩ := abs_markSites_le z
  obtain ⟨d, R₂, hd, hd1, hdist⟩ := exists_dist_cellSite hy
  obtain ⟨D', R₁, hD', hR₁, hsmall⟩ := exists_smallCube_bound hA hpair hratio hd hd1
  have h := exists_common_limit_of_approx (σ := {ν : Measure ℝ // IsNoiseLaw ν}) (l := (atTop : Filter ℝ))
    (Φ := fun s R => ∫ g, bOf β R ^ 2 * covar β (fun x => strength β R * g x) (fun σ => spin (σ 0))
        (fun σ => spin (σ (cellSite R y))) ∂fieldLaw s.1)
    (Ψ := fun p s R => ∫ g, bOf β R ^ 2 * covar β (noiseField β p R g) (fun σ => spin (σ 0))
        (fun σ => spin (σ (cellSite R y))) ∂fieldLaw s.1)
    (fun p => by
      obtain ⟨ℓ, hℓ⟩ := exists_window_covar_limit hA hpair hratio hmom hz01 p
      simp only [hz0, hz1] at hℓ
      exact ⟨ℓ, fun s => hℓ s.1 s.2⟩)
    (fun s η hη => by
      obtain ⟨ν, hν⟩ := s
      haveI := hν.prob
      obtain ⟨c, C, R₀, hc, hC, hR₀, hdec⟩ := exists_influence_sq_decay hA hpair hratio hodds hosc ν hν.symm hν.square hν.variance
      set θ : ℝ := η / (2 * (18 * D' + 2 * D)) with hθ
      have hθ0 : 0 < θ := by positivity
      filter_upwards [eventually_mul_exp_le hc C (Y + 2) (η := η / 2 * θ) (by positivity),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C + Y + 2)] with p hp1 hp2
      filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop R₁, eventually_ge_atTop R₂] with R hR hRR₁ hRR₂
      have hR1 : 1 ≤ R := hR₀.trans hR
      have hR0 : 0 < R := by linarith
      have hb := bOf_nonneg β hR0.le
      obtain ⟨w1, w2, w3⟩ := window_radius (Y := Y) hR1 hC hp2
      set r := ⌊((p : ℝ) - Y - 1) * R⌋₊ with hr
      have hRr : R ≤ r := le_trans (le_mul_of_one_le_left hR0.le hC) w1
      have hr1 : 1 ≤ r := by
        have h1 : (1 : ℝ) ≤ r := hR1.trans hRr
        exact_mod_cast h1
      set x := cellSite R y with hx
      set s := ⌊d * R⌋₊ with hs
      have hsr : s ≤ r := by
        have h1 : (s : ℝ) ≤ r := (Nat.floor_le (by positivity)).trans ((mul_le_of_le_one_left hR0.le hd1).trans hRr)
        exact_mod_cast h1
      have hsub0 : openCube 0 r ⊆ window p R := by
        have h1 := openCube_subset_window (r := r) (fun l => hYb R hR1 0 l) (by linarith : (Y + 1) * R + r ≤ p * R)
        rwa [hz0] at h1
      have hsub1 : openCube x r ⊆ window p R :=
        openCube_subset_window (fun l => hYb R hR1 1 l) (by linarith)
      have hst := strength_nonneg β hR0.le
      have hfull : ∀ g : Site → ℝ, (fun x => strength β R * g x) = mixedField 0 (fun _ => strength β R) g := fun g =>
        (mixedField_zero_const _ g).symm
      have haε : ∀ x : Site, |(fun _ : Site => strength β R) x| ≤ strength β R := fun x => (abs_of_nonneg hst).le
      have haε' := abs_ite_strength_le β hR0.le (window p R)
      have hi : ∀ (a : Site → ℝ) x, Integrable (fun g => (bOf β R * siteMean β (mixedField 0 a g) x) ^ 2) (fieldLaw ν) :=
        fun a x => by
          simp only [mul_pow]
          exact (integrable_siteMean_sq hβ hplus ν 0 a x).const_mul _
      have hexp : ∀ u : Site, ∫ g, (bOf β R * influence β (fun z => strength β R * g (u + z)) r) ^ 2 ∂fieldLaw ν
          ≤ η / 2 * θ := fun u => by
        refine (hdec R hR r w1 u).2.trans (le_trans ?_ hp1)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by linarith)
        rw [le_div_iff₀ hR0]
        calc c * ((p : ℝ) - (Y + 2)) * R = c * (((p : ℝ) - Y - 2) * R) := by ring
          _ ≤ c * r := mul_le_mul_of_nonneg_left w3 hc.le
      -- the bounds for the means in the two small cubes
      set U : Site → (Site → ℝ) → ℝ := fun u g =>
        bOf β R * (|boxMean β (openCube u s) (fun x => strength β R * g x) u| + 2 * plusMean β (s - 1)) with hU
      have hUi : ∀ u, Integrable (fun g => U u g ^ 2) (fieldLaw ν) := fun u => by
        simp only [hU, hfull]
        exact (hsmall ν hν R hRR₁ _ haε u).2.1
      have hUD : ∀ u, ∫ g, U u g ^ 2 ∂fieldLaw ν ≤ D' := fun u => by
        simp only [hU, hfull]
        exact (hsmall ν hν R hRR₁ _ haε u).2.2
      have hcomb : ∀ (u : Site) (Z : (Site → ℝ) → ℝ), Measurable Z → Integrable (fun g => Z g ^ 2) (fieldLaw ν) →
          ∫ g, Z g ^ 2 ∂fieldLaw ν ≤ D → Integrable (fun g => (3 * U u g + |Z g|) ^ 2) (fieldLaw ν) ∧
            ∫ g, (3 * U u g + |Z g|) ^ 2 ∂fieldLaw ν ≤ 18 * D' + 2 * D := by
        intro u Z hZm hZi hZD
        have hUm : Continuous (U u) := by
          simp only [hU, hfull]
          exact continuous_const.mul ((((continuous_boxExpect β _ _).comp (continuous_mixedField 0 _)).abs).add continuous_const)
        have h1 : Integrable (fun g => 18 * U u g ^ 2 + 2 * Z g ^ 2) (fieldLaw ν) :=
          ((hUi u).const_mul 18).add (hZi.const_mul 2)
        have h2 : ∀ g, (3 * U u g + |Z g|) ^ 2 ≤ 18 * U u g ^ 2 + 2 * Z g ^ 2 := fun g => by
          rw [← sq_abs (Z g)]
          nlinarith [sq_nonneg (3 * U u g - |Z g|)]
        have h3 : Integrable (fun g => (3 * U u g + |Z g|) ^ 2) (fieldLaw ν) :=
          h1.mono' (((hUm.measurable.const_mul 3).add hZm.abs).pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun g => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact h2 g)
        refine ⟨h3, (integral_mono h3 h1 h2).trans ?_⟩
        rw [integral_add ((hUi u).const_mul 18) (hZi.const_mul 2), integral_const_mul, integral_const_mul]
        linarith [hUD u]
      have hZ1 := hcomb x (fun g => bOf β R * siteMean β (noiseField β p R g) x)
        (by simp only [noiseField_eq]; exact measurable_const.mul (measurable_siteMean_mixed hβ hplus 0 _ x))
        (by simp only [noiseField_eq]; exact hi _ x)
        (by simp only [noiseField_eq]; exact (hsq ν hν.symm hν.square hν.variance R hR1 _ haε' x).2)
      have hZ0 := hcomb 0 (fun g => bOf β R * siteMean β (fun x => strength β R * g x) 0)
        (by simp only [hfull]; exact measurable_const.mul (measurable_siteMean_mixed hβ hplus 0 _ 0))
        (by simp only [hfull]; exact hi _ 0)
        (by simp only [hfull]; exact (hsq ν hν.symm hν.square hν.variance R hR1 _ haε 0).2)
      have hmain := abs_integral_sub_le_of_products (P := fieldLaw ν)
        (F := fun g => bOf β R ^ 2 * covar β (fun x => strength β R * g x) (fun σ => spin (σ 0)) (fun σ => spin (σ x)))
        (G := fun g => bOf β R ^ 2 * covar β (noiseField β p R g) (fun σ => spin (σ 0)) (fun σ => spin (σ x)))
        (V := fun g => bOf β R * influence β (fun z => strength β R * g (0 + z)) r)
        (W := fun g => bOf β R * influence β (fun z => strength β R * g (x + z)) r)
        (s := η / 2 * θ) (θ := θ)
        (by simp only [hfull]
            exact (integrable_covar hβ hplus ν 0 _ (isLocal_spin 0) (isLocal_spin x)).const_mul _)
        (by simp only [noiseField_eq]
            exact (integrable_covar hβ hplus ν 0 _ (isLocal_spin 0) (isLocal_spin x)).const_mul _)
        hZ1.1 hZ0.1 (hdec R hR r w1 0).1 (hdec R hR r w1 x).1 (fun g => by
          have h1 := abs_bOf_mul_siteMean_sub_le hA hR0.le hr1 hsub0 g
          have h2 := abs_bOf_mul_siteMean_sub_le hA hR0.le hr1 hsub1 g
          have h3 := abs_pairMean_sub_le hβ hplus (k := fun x => strength β R * g x) (k₁ := fun x => strength β R * g x)
            (k₂ := noiseField β p R g) x (hsmall ν hν R hRR₁ _ haε 0).1 hsr hsr (hdist R hR1 hRR₂) (fun _ _ => rfl)
            fun u hu => noiseField_of_mem β g (hu.elim (fun h => hsub0 h) fun h => hsub1 h)
          have h4 := covar_eq β (fun x => strength β R * g x) (continuous_spin_apply 0) (continuous_spin_apply x)
          have h5 := covar_eq β (noiseField β p R g) (continuous_spin_apply 0) (continuous_spin_apply x)
          simp only [stateExpect] at h4 h5
          rw [h4, h5]
          simp only [zero_add] at h1 ⊢
          set T := ∫ σ, spin (σ 0) * spin (σ x) ∂(fieldState β (fun x => strength β R * g x) : Measure (Site → Bool))
          set T' := ∫ σ, spin (σ 0) * spin (σ x) ∂(fieldState β (noiseField β p R g) : Measure (Site → Bool))
          have e1 : ∫ σ, spin (σ 0) ∂(fieldState β (fun x => strength β R * g x) : Measure (Site → Bool))
              = siteMean β (fun x => strength β R * g x) 0 := rfl
          have e2 : ∫ σ, spin (σ x) ∂(fieldState β (fun x => strength β R * g x) : Measure (Site → Bool))
              = siteMean β (fun x => strength β R * g x) x := rfl
          have e3 : ∫ σ, spin (σ 0) ∂(fieldState β (noiseField β p R g) : Measure (Site → Bool))
              = siteMean β (noiseField β p R g) 0 := rfl
          have e4 : ∫ σ, spin (σ x) ∂(fieldState β (noiseField β p R g) : Measure (Site → Bool))
              = siteMean β (noiseField β p R g) x := rfl
          rw [e1, e2, e3, e4]
          set X₀ := siteMean β (fun x => strength β R * g x) 0
          set X₁ := siteMean β (fun x => strength β R * g x) x
          set X₀' := siteMean β (noiseField β p R g) 0
          set X₁' := siteMean β (noiseField β p R g) x
          set I₀ := influence β (fun z => strength β R * g z) r
          set I₁ := influence β (fun z => strength β R * g (x + z)) r
          set A₁ := |boxMean β (openCube x s) (fun x => strength β R * g x) x| + 2 * plusMean β (s - 1) with hA₁
          set A₀ := |boxMean β (openCube 0 s) (fun x => strength β R * g x) 0| + 2 * plusMean β (s - 1) with hA₀
          set b := bOf β R
          have h6 : b ^ 2 * (T - X₀ * X₁) - b ^ 2 * (T' - X₀' * X₁')
              = b ^ 2 * (T - T') - ((b * X₀) * (b * X₁ - b * X₁') + (b * X₀ - b * X₀') * (b * X₁')) := by ring
          rw [h6]
          refine (abs_sub _ _).trans ?_
          have h7 : |b ^ 2 * (T - T')| ≤ 3 * (b * A₁) * (b * I₀) + 3 * (b * A₀) * (b * I₁) := by
            rw [abs_mul (b ^ 2) (T - T'), abs_of_nonneg (sq_nonneg b)]
            calc b ^ 2 * |T - T'| ≤ b ^ 2 * (3 * (A₁ * I₀ + A₀ * I₁)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
              _ = _ := by ring
          have h8 : |(b * X₀) * (b * X₁ - b * X₁') + (b * X₀ - b * X₀') * (b * X₁')|
              ≤ |b * X₀| * (b * I₁) + |b * X₁'| * (b * I₀) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul (b * X₀) (b * X₁ - b * X₁'), abs_mul (b * X₀ - b * X₀') (b * X₁'), mul_comm |b * X₀ - b * X₀'|]
            exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          have h9 : U x g = b * A₁ := rfl
          have h10 : U 0 g = b * A₀ := rfl
          rw [h9, h10]
          linarith)
        hθ0 hZ1.2 hZ0.2 (hexp 0) (hexp x)
      refine hmain.trans ?_
      have e1 : θ * (18 * D' + 2 * D) = η / 2 := by rw [hθ]; field_simp
      have e2 : η / 2 * θ / θ = η / 2 := mul_div_cancel_right₀ _ hθ0.ne'
      rw [e1, e2]
      linarith)
  obtain ⟨ℓ, hℓ⟩ := h
  exact ⟨ℓ, fun ν hν => hℓ ⟨ν, hν⟩⟩

end RandomFieldIsing
