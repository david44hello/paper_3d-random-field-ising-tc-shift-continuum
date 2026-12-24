-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.Averages

/-!
# The crossover scale

The disorder strength `ε = b_R / R^(3/2)` with `b_R = R³ / s_R`: `ε² χ_R` lies between two positive constants,
a small `ε` has a large `R`, and every small `ε` has a solution `R`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β ε K : ℝ}

private theorem crossover_floor {R : ℝ} (hR : 1 ≤ R) :
    1 ≤ ⌊R⌋₊ ∧ (⌊R⌋₊ : ℝ) ≤ R ∧ R ^ 3 ≤ 8 * (⌊R⌋₊ : ℝ) ^ 3 := by
  have hNR : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hlt : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
  have hN : 1 ≤ ⌊R⌋₊ := by
    by_contra h
    have hz : ⌊R⌋₊ = 0 := by omega
    simp only [hz, Nat.cast_zero, zero_add] at hlt
    linarith
  have hNreal : (1 : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hN
  have hdouble : R ≤ 2 * (⌊R⌋₊ : ℝ) := by linarith
  refine ⟨hN, hNR, ?_⟩
  calc
    R ^ 3 ≤ (2 * (⌊R⌋₊ : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hdouble 3
    _ = 8 * (⌊R⌋₊ : ℝ) ^ 3 := by ring

private theorem crossover_sq (hβ : 0 ≤ β) {R : ℝ} (hR : 1 ≤ R) :
    (bScale (blockScale (stateCorr β)) R / R ^ (3 / 2 : ℝ)) ^ 2 =
      R ^ 3 / blockScale (stateCorr β) R ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hs : 0 < blockScale (stateCorr β) R := blockScale_pos hβ hR
  have hpow : (R ^ (3 / 2 : ℝ)) ^ 2 = R ^ 3 := by
    calc
      (R ^ (3 / 2 : ℝ)) ^ 2 = R ^ ((3 / 2 : ℝ) * (2 : ℝ)) := by
        rw [Real.rpow_mul hRpos.le] <;> norm_num
      _ = R ^ 3 := by norm_num
  change ((R ^ 3 / blockScale (stateCorr β) R) / R ^ (3 / 2 : ℝ)) ^ 2 =
    R ^ 3 / blockScale (stateCorr β) R ^ 2
  rw [div_pow, div_pow, hpow]
  field_simp [hRpos.ne', hs.ne'] <;> ring

/-- `ε² χ_R` is bounded from above and from below at a crossover scale. -/
theorem exists_crossover_bounds (hβ : 0 ≤ β) (hA : AvgBounds β ε K) :
    ∃ θ Θ : ℝ, 0 < θ ∧ 0 < Θ ∧ ∀ R : ℝ, 1 ≤ R →
      θ ≤ (bScale (blockScale (stateCorr β)) R / R ^ (3 / 2 : ℝ)) ^ 2 * ((⌊R⌋₊ : ℝ) ^ 3 * avg β ⌊R⌋₊) ∧
      (bScale (blockScale (stateCorr β)) R / R ^ (3 / 2 : ℝ)) ^ 2 * ((⌊R⌋₊ : ℝ) ^ 3 * avg β ⌊R⌋₊) ≤ Θ := by
  obtain ⟨c, hc, hcR⟩ := hA.exists_le_blockScale_sq hβ
  obtain ⟨C, hC, hCR⟩ := hA.exists_blockScale_sq_le hβ
  refine ⟨1 / (8 * C), 1 / c, by positivity, by positivity, ?_⟩
  intro R hR
  obtain ⟨hN, hNR, hRN⟩ := crossover_floor hR
  have hRpos : 0 < R := by linarith
  have hApos : 0 < avg β ⌊R⌋₊ := avg_pos hβ hN
  have hden : 0 < blockScale (stateCorr β) R ^ 2 :=
    pow_pos (blockScale_pos hβ hR) 2
  have hNcube : (⌊R⌋₊ : ℝ) ^ 3 ≤ R ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hNR 3
  have hlo := hcR R hR
  have hhi := hCR R hR
  have huppernum :
      c * (R ^ 3 * ((⌊R⌋₊ : ℝ) ^ 3 * avg β ⌊R⌋₊)) ≤
        blockScale (stateCorr β) R ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hNcube
      (show 0 ≤ c * R ^ 3 * avg β ⌊R⌋₊ by positivity)
    nlinarith only [hm, hlo]
  have hlowernum :
      blockScale (stateCorr β) R ^ 2 ≤
        (8 * C) * (R ^ 3 * ((⌊R⌋₊ : ℝ) ^ 3 * avg β ⌊R⌋₊)) := by
    have hm := mul_le_mul_of_nonneg_left hRN
      (show 0 ≤ C * R ^ 3 * avg β ⌊R⌋₊ by positivity)
    nlinarith only [hm, hhi]
  have hquot :
      R ^ 3 / blockScale (stateCorr β) R ^ 2 *
          ((⌊R⌋₊ : ℝ) ^ 3 * avg β ⌊R⌋₊) =
        (R ^ 3 * ((⌊R⌋₊ : ℝ) ^ 3 * avg β ⌊R⌋₊)) /
          blockScale (stateCorr β) R ^ 2 := by
    ring
  simp only [crossover_sq hβ hR, hquot]
  constructor
  · apply (div_le_div_iff₀ (by positivity : 0 < 8 * C) hden).2
    nlinarith only [hlowernum]
  · apply (div_le_div_iff₀ hden hc).2
    nlinarith only [huppernum]

/-- A small disorder strength has a large crossover scale. -/
theorem exists_crossover_large (hβ : 0 ≤ β) (hA : AvgBounds β ε K) (N : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ R : ℝ, 1 ≤ R →
      bScale (blockScale (stateCorr β)) R / R ^ (3 / 2 : ℝ) < ε₀ → N ≤ ⌊R⌋₊ := by
  classical
  obtain ⟨θ, Θ, hθ, hΘ, hbounds⟩ := exists_crossover_bounds hβ hA
  have hchi : 0 < chi β N :=
    lt_of_lt_of_le zero_lt_one (one_le_chi hβ N)
  have hratio : 0 < θ / chi β N := div_pos hθ hchi
  have hroot : 0 < √(θ / chi β N) := Real.sqrt_pos.2 hratio
  refine ⟨√(θ / chi β N), hroot, ?_⟩
  intro R hR he
  by_contra hnot
  have hsmall : ⌊R⌋₊ ≤ N := by omega
  have hN : 1 ≤ ⌊R⌋₊ := (crossover_floor hR).1
  have hchimono : chi β ⌊R⌋₊ ≤ chi β N := by
    unfold chi
    exact Finset.sum_le_sum_of_subset_of_nonneg (cube_mono hsmall)
      (fun x _ _ => stateCorr_nonneg hβ ![0, x])
  have hbound := (hbounds R hR).1
  rw [← chi_eq β hN] at hbound
  let q : ℝ := bScale (blockScale (stateCorr β)) R / R ^ (3 / 2 : ℝ)
  change q < √(θ / chi β N) at he
  change θ ≤ q ^ 2 * chi β ⌊R⌋₊ at hbound
  have hqpos : 0 < q :=
    div_pos (bScale_pos hβ hR)
      (Real.rpow_pos_of_pos (by linarith : 0 < R) _)
  have hm : 0 < (√(θ / chi β N) - q) * (√(θ / chi β N) + q) :=
    mul_pos (sub_pos.mpr he) (add_pos hroot hqpos)
  have hsq : q ^ 2 < θ / chi β N := by
    nlinarith only [hm, Real.sq_sqrt hratio.le]
  have hsqmul : q ^ 2 * chi β N < θ := (lt_div_iff₀ hchi).1 hsq
  have hlarge : θ ≤ q ^ 2 * chi β N :=
    hbound.trans (mul_le_mul_of_nonneg_left hchimono (sq_nonneg q))
  exact (not_lt_of_ge hlarge) hsqmul

private theorem crossover_chi_growth (hβ : 0 ≤ β) (hA : AvgBounds β ε K)
    {N : ℕ} (hN : 1 ≤ N) :
    (avg β 1 / K) * (N : ℝ) ≤ chi β N := by
  have hK : 0 < K := hA.K_pos hβ
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hApos : 0 < avg β N := avg_pos hβ hN
  have hgrowth := hA.growth 1 N (by omega) hN
  simp only [Nat.cast_one, div_one] at hgrowth
  have hrpow : (N : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ 2 := by
    calc
      (N : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num)
      _ = (N : ℝ) ^ 2 := by norm_num
  have hgrowth' : avg β 1 ≤ K * (N : ℝ) ^ 2 * avg β N :=
    hgrowth.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow hK.le) hApos.le)
  have hmul := mul_le_mul_of_nonneg_left hgrowth' (Nat.cast_nonneg N)
  calc
    (avg β 1 / K) * (N : ℝ) = ((N : ℝ) * avg β 1) / K := by ring
    _ ≤ chi β N := by
      apply (div_le_iff₀ hK).2
      rw [chi_eq β hN]
      nlinarith only [hmul]

/-- Every small disorder strength has a crossover scale. -/
theorem exists_crossover_scale (hβ : 0 ≤ β) (hA : AvgBounds β ε K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < ε₀ →
      ∃ R : ℝ, 1 ≤ R ∧ e = bScale (blockScale (stateCorr β)) R / R ^ (3 / 2 : ℝ) := by
  let q : ℝ → ℝ :=
    fun R => bScale (blockScale (stateCorr β)) R / R ^ (3 / 2 : ℝ)
  have hqpos : ∀ R : ℝ, 1 ≤ R → 0 < q R := by
    intro R hR
    exact div_pos (bScale_pos hβ hR)
      (Real.rpow_pos_of_pos (by linarith : 0 < R) _)
  have hqcont : ContinuousOn q (Set.Ici 1) := by
    change ContinuousOn
      (fun R : ℝ =>
        (R ^ 3 / blockScale (stateCorr β) R) / R ^ (3 / 2 : ℝ))
      (Set.Ici 1)
    apply ContinuousOn.div
    · exact (continuousOn_id.pow 3).div
        (blockScale_continuousOn hβ)
        (fun R hR => (blockScale_pos hβ hR).ne')
    · exact continuousOn_id.rpow_const
        (fun R hR => Or.inr (by norm_num))
    · intro R hR
      exact (Real.rpow_pos_of_pos
        (lt_of_lt_of_le zero_lt_one hR) _).ne'
  refine ⟨q 1, hqpos 1 le_rfl, ?_⟩
  intro e he he0
  obtain ⟨θ, Θ, hθ, hΘ, hbounds⟩ := exists_crossover_bounds hβ hA
  let D : ℝ := avg β 1 / K
  have hD : 0 < D :=
    div_pos (avg_pos hβ (by omega)) (hA.K_pos hβ)
  obtain ⟨N, hNbig⟩ := exists_nat_gt (max 1 (Θ / (e ^ 2 * D)))
  have hNreal : (1 : ℝ) ≤ (N : ℝ) :=
    le_of_lt ((le_max_left _ _).trans_lt hNbig)
  have hN : 1 ≤ N := by exact_mod_cast hNreal
  have hNlarge : Θ / (e ^ 2 * D) < (N : ℝ) :=
    (le_max_right _ _).trans_lt hNbig
  have hgrowth : D * (N : ℝ) ≤ chi β N :=
    crossover_chi_growth hβ hA hN
  have hlarge : Θ < e ^ 2 * chi β N := by
    calc
      Θ < (N : ℝ) * (e ^ 2 * D) :=
        (div_lt_iff₀ (by positivity : 0 < e ^ 2 * D)).1 hNlarge
      _ = e ^ 2 * (D * (N : ℝ)) := by ring
      _ ≤ e ^ 2 * chi β N :=
        mul_le_mul_of_nonneg_left hgrowth (sq_nonneg e)
  have hbound := (hbounds (N : ℝ) hNreal).2
  simp only [Nat.floor_natCast] at hbound
  rw [← chi_eq β hN] at hbound
  change q (N : ℝ) ^ 2 * chi β N ≤ Θ at hbound
  have hqsmall : q (N : ℝ) < e := by
    by_contra hnot
    have heq : e ≤ q (N : ℝ) := le_of_not_gt hnot
    have hsquare : e ^ 2 ≤ q (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ he.le heq 2
    have hmul := mul_le_mul_of_nonneg_right hsquare
      (zero_le_one.trans (one_le_chi hβ N))
    exact (not_lt_of_ge (hmul.trans hbound)) hlarge
  have hcont : ContinuousOn q (Set.Icc 1 (N : ℝ)) :=
    hqcont.mono (fun R hR => hR.1)
  have hemem : e ∈ Set.Icc (q (N : ℝ)) (q 1) :=
    ⟨hqsmall.le, he0.le⟩
  obtain ⟨R, hR, hReq⟩ :=
    intermediate_value_Icc' hNreal hcont hemem
  exact ⟨R, hR.1, hReq.symm⟩

end RandomFieldIsing
