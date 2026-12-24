-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Paper.Theorem15

/-!
# The exponent of the crossover scale

The crossover scale `R(ε)` of Section 1 is a solution of `ε = b_R / R^(3/2)`.  A solution exists for every small `ε > 0`, and for
every choice of solutions `R(ε) = ε^(-2 / (3 - 2 Δ) + o(1))`, that is `log R(ε) / log (1 / ε) → 2 / (3 - 2 Δ)` as `ε → 0`, and
`R(λ ε) / R(ε) → λ^(-2 / (3 - 2 Δ))` for every `λ > 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RandomFieldIsing

/-- An increasing function `s` with `s (2 R) / s R → 2^ρ` has the exponent `ρ`. -/
theorem tendsto_log_div_log {s : ℝ → ℝ} {ρ : ℝ} (hmono : MonotoneOn s (Ici 1)) (hpos : ∀ R, 1 ≤ R → 0 < s R)
    (hlim : Tendsto s atTop atTop) (h2 : Tendsto (fun R => s (2 * R) / s R) atTop (𝓝 (2 ^ ρ))) :
    Tendsto (fun R => Real.log (s R) / Real.log R) atTop (𝓝 ρ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ (by norm_num)
  have hpowlim : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  set u : ℕ → ℝ := fun n => Real.log (s (2 ^ n)) with hu
  -- the means of the increments
  have hdiff : Tendsto (fun n : ℕ => u (n + 1) - u n) atTop (𝓝 (ρ * Real.log 2)) := by
    have h3 := ((Real.continuousAt_log (Real.rpow_pos_of_pos two_pos ρ).ne').tendsto.comp h2).comp hpowlim
    rw [Real.log_rpow two_pos] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, hu]
    rw [Real.log_div (hpos _ (by linarith [hpow n])).ne' (hpos _ (hpow n)).ne', pow_succ, mul_comm]
  have hmean : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 (ρ * Real.log 2)) := by
    have h3 := hdiff.cesaro
    simp only [Finset.sum_range_sub] at h3
    have h4 : Tendsto (fun n : ℕ => u 0 * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (u 0)
    have h5 := h3.add h4
    rw [add_zero] at h5
    exact h5.congr fun n => by ring
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => 1 + ((n : ℝ))⁻¹) atTop (𝓝 (1 + 0)) := tendsto_inv_atTop_nhds_zero_nat.const_add 1
    rw [add_zero] at h3
    refine h3.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hup : Tendsto (fun n : ℕ => u (n + 1) / (n * Real.log 2)) atTop (𝓝 ρ) := by
    have h3 := (((hmean.comp (tendsto_add_atTop_nat 1)).mul hratio).div_const (Real.log 2))
    rw [mul_one, mul_div_cancel_right₀ _ hl2.ne'] at h3
    refine h3.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    push_cast
    field_simp
  have hlow : Tendsto (fun n : ℕ => u n / ((n + 1) * Real.log 2)) atTop (𝓝 ρ) := by
    have h3 := ((hmean.div hratio one_ne_zero).div_const (Real.log 2))
    rw [div_one, mul_div_cancel_right₀ _ hl2.ne'] at h3
    refine h3.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp
  -- the exponent of two below `R`
  have hN : Tendsto (fun R : ℝ => ⌊Real.logb 2 R⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_logb_atTop (by norm_num))
  have hu0 : ∀ᶠ n : ℕ in atTop, 0 ≤ u n :=
    ((hlim.comp hpowlim).eventually_ge_atTop 1).mono fun n hn => Real.log_nonneg hn
  have hkey : ∀ᶠ R : ℝ in atTop, u ⌊Real.logb 2 R⌋₊ / ((⌊Real.logb 2 R⌋₊ + 1) * Real.log 2) ≤ Real.log (s R) / Real.log R ∧
      Real.log (s R) / Real.log R ≤ u (⌊Real.logb 2 R⌋₊ + 1) / (⌊Real.logb 2 R⌋₊ * Real.log 2) := by
    filter_upwards [hN.eventually hu0, (hN.eventually ((tendsto_add_atTop_nat 1).eventually hu0)), eventually_ge_atTop 2]
      with R h3 h4 hR
    have hR0 : 0 < R := by linarith
    have hv : 1 ≤ Real.logb 2 R := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hR0, Real.rpow_one]
      exact hR
    set n := ⌊Real.logb 2 R⌋₊ with hn
    have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hv)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h5 : (n : ℝ) ≤ Real.logb 2 R := Nat.floor_le (by linarith)
    have h6 : Real.logb 2 R < n + 1 := Nat.lt_floor_add_one _
    have h7 : (2 : ℝ) ^ n ≤ R := by
      rwa [Real.le_logb_iff_rpow_le (by norm_num) hR0, Real.rpow_natCast] at h5
    have h8 : R ≤ (2 : ℝ) ^ (n + 1) := by
      have h9 := (Real.logb_lt_iff_lt_rpow (by norm_num) hR0).mp h6
      rw [← Nat.cast_add_one, Real.rpow_natCast] at h9
      exact h9.le
    have h9 : u n ≤ Real.log (s R) := Real.log_le_log (hpos _ (hpow n)) (hmono (hpow n) (show (1 : ℝ) ≤ R by linarith) h7)
    have h10 : Real.log (s R) ≤ u (n + 1) :=
      Real.log_le_log (hpos _ (by linarith)) (hmono (show (1 : ℝ) ≤ R by linarith) (hpow (n + 1)) h8)
    have h11 : Real.log R = Real.logb 2 R * Real.log 2 := by
      rw [Real.logb, div_mul_cancel₀ _ hl2.ne']
    have h12 : 0 < Real.logb 2 R := by linarith
    rw [h11]
    constructor
    · exact div_le_div₀ (h3.trans h9) h9 (by positivity) (mul_le_mul_of_nonneg_right h6.le hl2.le)
    · exact div_le_div₀ h4 h10 (by positivity) (mul_le_mul_of_nonneg_right h5 hl2.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.comp hN) (hup.comp hN) (hkey.mono fun R h => h.1) (hkey.mono fun R h => h.2)

/-- **The exponent of the crossover scale.**  For every small `ε > 0` there is `R ≥ 1` with `ε = b_R / R^(3/2)`.  For every choice
`R ε` of such scales `log (R ε) / log (1 / ε) → 2 / (3 - 2 Δ)` as `ε → 0`, and `R (λ ε) / R ε → λ^(-2 / (3 - 2 Δ))` for every fixed
`λ > 0`. -/
theorem crossover_scale_exponent {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ R : ℝ, 1 ≤ R ∧ crossoverStrength R = ε) ∧
      ∀ R : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0, 1 ≤ R ε ∧ crossoverStrength (R ε) = ε) →
        Tendsto (fun ε => Real.log (R ε) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (2 / (3 - 2 * Δ))) ∧
          ∀ lam : ℝ, 0 < lam → Tendsto (fun ε => R (lam * ε) / R ε) (𝓝[>] 0) (𝓝 (lam ^ (-2 / (3 - 2 * Δ)))) := by
  have hβ : 0 ≤ criticalCoupling := (criticalCoupling_pos hratio).le
  obtain ⟨e, K, hA⟩ := exists_avgBounds hβ hpair hratio
  have hstr : ∀ R : ℝ, 0 ≤ R → crossoverStrength R = strength criticalCoupling R := fun R hR => (strength_eq criticalCoupling hR).symm
  obtain ⟨ε₀, hε₀, hscale⟩ := exists_crossover_scale hβ hA
  refine ⟨⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩, fun R hR => ?_⟩
  · obtain ⟨R, hR1, hR⟩ := hscale ε h0 h1
    exact ⟨R, hR1, hR.symm⟩
  -- the exponent of the strength
  have hs := tendsto_log_div_log (s := blockScale (stateCorr criticalCoupling)) (ρ := 3 - Δ) (blockScale_strictMono hβ).monotoneOn
    (fun R hR => blockScale_pos hβ hR) (tendsto_blockScale hβ) (tendsto_blockScale_ratio hβ hmom two_pos)
  have hstrength : Tendsto (fun R => -Real.log (strength criticalCoupling R) / Real.log R) atTop (𝓝 ((3 - 2 * Δ) / 2)) := by
    have h1 := hs.sub_const (3 / 2)
    rw [show 3 - Δ - 3 / 2 = (3 - 2 * Δ) / 2 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with R hR1
    have hR0 : 0 < R := by linarith
    have hlog : 0 < Real.log R := Real.log_pos hR1
    rw [strength_eq_rpow_div criticalCoupling hR0, Real.log_div (Real.rpow_pos_of_pos hR0 _).ne' (blockScale_pos hβ hR1.le).ne',
      Real.log_rpow hR0]
    field_simp
    ring
  -- the scales tend to infinity
  obtain ⟨θ, Θ, hθ, -, hbounds⟩ := exists_strength_bounds hβ hA
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hRlim : Tendsto R (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun X => ?_
    have hsmall : Tendsto (fun ε : ℝ => ε ^ 2 * chi criticalCoupling ⌊max X 1⌋₊) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.pow 2).mul_const (chi criticalCoupling ⌊max X 1⌋₊)
    filter_upwards [hR, hsmall.eventually_lt_const hθ] with ε h1 hlt
    by_contra! hX
    have h2 := (hbounds (R ε) h1.1).1
    rw [← hstr _ (by linarith [h1.1]), h1.2] at h2
    have h3 : chi criticalCoupling ⌊R ε⌋₊ ≤ chi criticalCoupling ⌊max X 1⌋₊ :=
      chi_mono hβ (Nat.floor_le_floor (hX.le.trans (le_max_left _ _)))
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)]
  refine ⟨?_, fun lam hlam => ?_⟩
  swap
  · have hmul : Tendsto (fun ε : ℝ => lam * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hid.const_mul lam, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hlam hε
    refine (tendsto_two_scales (s := blockScale (stateCorr criticalCoupling)) hmom.upper (fun R hR => blockScale_pos hβ hR)
      (blockScale_strictMono hβ).monotoneOn (fun a ha => tendsto_blockScale_ratio hβ hmom ha) hRlim (hRlim.comp hmul) lam hlam ?_).1
    filter_upwards [hR, hmul.eventually hR] with ε h1 h2
    have h3 : ∀ x : ℝ, 1 ≤ x → x ^ ((3 : ℝ) / 2) / blockScale (stateCorr criticalCoupling) x = crossoverStrength x := fun x hx => by
      rw [hstr x (by linarith), strength_eq_rpow_div criticalCoupling (by linarith)]
    simp only [Function.comp_apply]
    rw [h3 _ h2.1, h3 _ h1.1, h2.2, h1.2]
  have hΔ : 0 < (3 - 2 * Δ) / 2 := by linarith [hmom.upper]
  have h1 := (hstrength.comp hRlim).inv₀ hΔ.ne'
  rw [inv_div] at h1
  refine h1.congr' ?_
  filter_upwards [hR] with ε h2
  simp only [Function.comp_apply]
  rw [← hstr _ (by linarith [h2.1]), h2.2, inv_div, one_div, Real.log_inv]

end RandomFieldIsing
