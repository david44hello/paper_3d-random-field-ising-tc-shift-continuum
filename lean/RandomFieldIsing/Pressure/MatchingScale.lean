-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.Strength
public import RandomFieldIsing.Amplitude.TwoScales
public import RandomFieldIsing.Lattice.Riemann
public import RandomFieldIsing.Weak.BlockRestore

/-!
# The scale that belongs to a smaller strength

For `0 < λ ≤ 1` there are scales `R'` with `strength β R' = λ strength β R` for all large `R`, and `R' → ∞` with `R`
(`exists_matching_scale`).  The quotient `b_(R') / b_R` tends to a power of `λ` (`tendsto_bOf_ratio`), and
`b_R strength β R` tends to zero (`tendsto_bOf_strength_sq`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β e K : ℝ}

theorem exists_matching_scale (hβ : 0 ≤ β) (hA : AvgBounds β e K) {lam : ℝ} (h0 : 0 < lam) :
    ∃ R' : ℝ → ℝ, Tendsto R' atTop atTop ∧ ∀ᶠ R in atTop, 1 ≤ R' R ∧ strength β (R' R) = lam * strength β R := by
  classical
  obtain ⟨ε₀, hε₀, hscale⟩ := exists_crossover_scale hβ hA
  obtain ⟨θ, Θ, hθ, -, hbounds⟩ := exists_strength_bounds hβ hA
  have hlim : Tendsto (fun R => lam * strength β R) atTop (𝓝 0) := by
    simpa using (tendsto_strength hβ hA).const_mul lam
  set R' : ℝ → ℝ := fun R => if h : 0 < lam * strength β R ∧ lam * strength β R < ε₀ then (hscale _ h.1 h.2).choose else 1
    with hR'
  have hgood : ∀ᶠ R in atTop, 1 ≤ R' R ∧ strength β (R' R) = lam * strength β R := by
    filter_upwards [hlim.eventually_lt_const hε₀, eventually_ge_atTop 1] with R hR hR1
    have h : 0 < lam * strength β R ∧ lam * strength β R < ε₀ := ⟨mul_pos h0 (strength_pos hβ hR1), hR⟩
    obtain ⟨h1, h2⟩ := (hscale _ h.1 h.2).choose_spec
    simp only [hR', dif_pos h]
    exact ⟨h1, by rw [strength_eq β (by linarith)]; exact h2.symm⟩
  refine ⟨R', tendsto_atTop.mpr fun X => ?_, hgood⟩
  have hsmall : Tendsto (fun R => (lam * strength β R) ^ 2 * chi β ⌊max X 1⌋₊) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).mul_const (chi β ⌊max X 1⌋₊)
  filter_upwards [hgood, hsmall.eventually_lt_const hθ] with R hR hlt
  by_contra! hX
  have h1 := (hbounds (R' R) hR.1).1
  rw [hR.2] at h1
  have h2 : chi β ⌊R' R⌋₊ ≤ chi β ⌊max X 1⌋₊ := chi_mono hβ (Nat.floor_le_floor (hX.le.trans (le_max_left _ _)))
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (lam * strength β R))]

/-- The strength in the notation of the two-scale lemma. -/
theorem strength_eq_rpow_div (β : ℝ) {R : ℝ} (hR : 0 < R) :
    strength β R = R ^ ((3 : ℝ) / 2) / blockScale (stateCorr β) R := by
  have h1 : R ^ (3 : ℕ) = R ^ ((3 : ℝ) / 2) * R ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add hR, ← Real.rpow_natCast]
    norm_num
  have h2 := (Real.rpow_pos_of_pos hR ((3 : ℝ) / 2)).ne'
  rw [strength_eq β hR.le, bScale, h1]
  field_simp

/-- The quotient of the block numbers at two scales with a fixed quotient of the strengths. -/
theorem tendsto_bOf_ratio (hβ : 0 ≤ β) {Δ : ℝ} (hmom : ZeroFieldMoments (stateCorr β) Δ) {lam : ℝ} (h0 : 0 < lam)
    {R' : ℝ → ℝ} (hR' : Tendsto R' atTop atTop)
    (hgood : ∀ᶠ R in atTop, 1 ≤ R' R ∧ strength β (R' R) = lam * strength β R) :
    Tendsto (fun R => bOf β (R' R) / bOf β R) atTop (𝓝 (lam ^ (-2 * Δ / (3 - 2 * Δ)))) := by
  refine (tendsto_two_scales (s := blockScale (stateCorr β)) (R₁ := fun R => R) (R₂ := R') (Δ := Δ) hmom.upper
    (fun R hR => blockScale_pos hβ hR) (blockScale_strictMono hβ).monotoneOn
    (fun a ha => tendsto_blockScale_ratio hβ hmom ha) tendsto_id hR' lam h0 ?_).2
  filter_upwards [hgood, eventually_gt_atTop 0] with R hR hR0
  rw [← strength_eq_rpow_div β hR0, ← strength_eq_rpow_div β (by linarith [hR.1])]
  exact hR.2

/-- `b_R² ε²` tends to zero for `ε = strength β R`. -/
theorem tendsto_bOf_strength_sq (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    Tendsto (fun R => bOf β R ^ 2 * strength β R ^ 2) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_bOf_sq_mul_avg_le hβ hpair hratio
  obtain ⟨ξ, C, hξ, hξ1, hC, hgrow⟩ := exists_strict_growth hβ hratio
  have hav := avg_pos hβ (le_refl 1)
  have hq : 0 ≤ 3 / 2 - ξ := by linarith
  -- a power bound of `b_R²`
  have hpow : ∀ R : ℝ, 1 ≤ R → bOf β R ^ 2 ≤ C₁ * C / avg β 1 * R ^ (3 / 2 - ξ) := fun R hR => by
    have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR)
    have hn0 : (0 : ℝ) ≤ ⌊R⌋₊ := Nat.cast_nonneg _
    have h1 := hgrow 1 ⌊R⌋₊ le_rfl hn
    rw [Nat.cast_one, div_one] at h1
    have h2 : (⌊R⌋₊ : ℝ) ^ (3 / 2 - ξ) ≤ R ^ (3 / 2 - ξ) :=
      Real.rpow_le_rpow hn0 (Nat.floor_le (by linarith)) hq
    have h3 := avg_pos hβ hn
    have h4 : avg β 1 ≤ C * R ^ (3 / 2 - ξ) * avg β ⌊R⌋₊ :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) h3.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ hav]
    have h5 : 0 ≤ C * R ^ (3 / 2 - ξ) := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    calc bOf β R ^ 2 * avg β 1 ≤ bOf β R ^ 2 * (C * R ^ (3 / 2 - ξ) * avg β ⌊R⌋₊) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = bOf β R ^ 2 * avg β ⌊R⌋₊ * (C * R ^ (3 / 2 - ξ)) := by ring
      _ ≤ C₁ * (C * R ^ (3 / 2 - ξ)) := mul_le_mul_of_nonneg_right (hb R hR) h5
      _ = C₁ * C * R ^ (3 / 2 - ξ) := by ring
  have hlim : Tendsto (fun R : ℝ => (C₁ * C / avg β 1) ^ 2 * R ^ (-(2 * ξ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (y := 2 * ξ) (by positivity)).const_mul ((C₁ * C / avg β 1) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun R => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : 0 < R := by linarith
  have h1 := hpow R hR
  have h2 : R ^ (-(2 * ξ)) = R ^ (3 / 2 - ξ) * R ^ (3 / 2 - ξ) * (R ^ 3)⁻¹ := by
    rw [← Real.rpow_add hR0, ← Real.rpow_natCast, ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0]
    congr 1
    push_cast
    ring
  rw [strength_sq β hR0.le, h2]
  have h3 : bOf β R ^ 2 * bOf β R ^ 2 ≤ (C₁ * C / avg β 1 * R ^ (3 / 2 - ξ)) * (C₁ * C / avg β 1 * R ^ (3 / 2 - ξ)) :=
    mul_le_mul h1 h1 (sq_nonneg _) ((sq_nonneg _).trans h1)
  calc bOf β R ^ 2 * (bOf β R ^ 2 * (R ^ 3)⁻¹) = bOf β R ^ 2 * bOf β R ^ 2 * (R ^ 3)⁻¹ := by ring
    _ ≤ (C₁ * C / avg β 1 * R ^ (3 / 2 - ξ)) * (C₁ * C / avg β 1 * R ^ (3 / 2 - ξ)) * (R ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

end RandomFieldIsing
