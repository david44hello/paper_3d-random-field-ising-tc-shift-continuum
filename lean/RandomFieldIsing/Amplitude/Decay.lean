-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.Strength
public import RandomFieldIsing.Amplitude.Outside
public import RandomFieldIsing.Weak.Endpoints

/-!
# The mean square of the scaled influence decays exponentially

The influence of the boundary of a cube of radius `r ≥ C R`, scaled by `b_R`, is bounded for all fields, and the mean over
the fields `ε g`, `ε = b_R / R^(3/2)`, of its square is at most `C exp (-c r / R)`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

theorem mixedField_zero_const (ε : ℝ) (g : Site → ℝ) : mixedField 0 (fun _ => ε) g = fun x => ε * g x := funext fun x => by
  simp only [mixedField, Pi.zero_apply, zero_add]

variable {β e K : ℝ}

/-- The scaled influence is bounded for all fields. -/
theorem exists_bOf_mul_influence_le (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ r : ℕ, R ≤ r → ∀ k : Site → ℝ,
      0 ≤ bOf β R * influence β k r ∧ bOf β R * influence β k r ≤ C := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  obtain ⟨C₁, hC₁, h1⟩ := exists_bOf_mul_sqrt_avg_le hβ hpair hratio
  refine ⟨2 * K * √K * C₁, by positivity, fun R hR r hr k => ?_⟩
  have hb := bOf_nonneg β (by linarith : 0 ≤ R)
  have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hnr : ⌊R⌋₊ ≤ r := by
    have h2 := (Nat.floor_le (by linarith : 0 ≤ R)).trans hr
    exact_mod_cast h2
  have hr1 : 1 ≤ r := hn.trans hnr
  refine ⟨mul_nonneg hb ((influence_antitone hβ k).1 r hr1), ?_⟩
  have h3 : √(avg β r) ≤ √K * √(avg β ⌊R⌋₊) := by
    rw [← Real.sqrt_mul hK.le]
    exact Real.sqrt_le_sqrt (hA.avg_le hβ hn hnr)
  calc bOf β R * influence β k r ≤ bOf β R * (2 * (K * (√K * √(avg β ⌊R⌋₊)))) :=
        mul_le_mul_of_nonneg_left ((influence_le_plusMean hβ k hr1).trans (mul_le_mul_of_nonneg_left
          ((hA.plus_le r hr1).trans (mul_le_mul_of_nonneg_left h3 hK.le)) (by norm_num))) hb
    _ = 2 * K * √K * (bOf β R * √(avg β ⌊R⌋₊)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1 R hR) (by positivity)

/-- **The mean square of the scaled influence**, around every site. -/
theorem exists_influence_sq_decay (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ r : ℕ, C * R ≤ r → ∀ x : Site,
      Integrable (fun g => (bOf β R * influence β (fun y => strength β R * g (x + y)) r) ^ 2) (fieldLaw ν) ∧
      ∫ g, (bOf β R * influence β (fun y => strength β R * g (x + y)) r) ^ 2 ∂fieldLaw ν
        ≤ C * Real.exp (-(c * r / R)) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨θ, Θ, hθ, hΘ, hχ⟩ := exists_strength_bounds hβ hA.toAvgBounds
  obtain ⟨c, C₁, N₁, hc, hC₁, hdec⟩ := exists_boundary_decay hA hratio hodds hosc ν hsymm hint hvar hθ hΘ
  obtain ⟨C₂, hC₂, hbound⟩ := exists_bOf_mul_influence_le hA hpair hratio
  obtain ⟨C₃, hC₃, hsqrt⟩ := exists_bOf_mul_sqrt_avg_le hβ hpair hratio
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((tendsto_strength hβ hA.toAvgBounds).eventually_le_const one_pos)
  refine ⟨c, max 1 (max C₁ (C₂ * (C₁ * C₃))), max 1 (max R₁ N₁), hc, le_max_left _ _, le_max_left _ _,
    fun R hR r hr x => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hR2 : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hN : N₁ ≤ ⌊R⌋₊ := Nat.le_floor (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  have hCr : C₁ * R ≤ r :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hR0.le).trans hr
  have hRr : R ≤ r := by
    refine le_trans ?_ hr
    exact le_mul_of_one_le_left hR0.le (le_max_left _ _)
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := hR1.trans hRr
    exact_mod_cast this
  have hb := bOf_nonneg β hR0.le
  obtain ⟨hlow, hup⟩ := hχ R hR1
  have h1 := hdec (strength β R) R (strength_pos hβ hR1) (hR₁ R hR2) hR1 hN hlow hup r hCr
  rw [meanRange] at h1
  simp only [stateRange_sphere_eq hβ hplus _ hr1, mixedField_zero_const] at h1
  have hcont : Continuous fun g : Site → ℝ => influence β (fun y => strength β R * g y) r := continuous_influence β _ r
  have hmp := measurePreserving_shift_field ν x
  have hcont' : Continuous fun g : Site → ℝ => influence β (fun y => strength β R * g (x + y)) r :=
    hcont.comp (continuous_pi fun y => continuous_apply (x + y))
  have hshift : ∫ g, influence β (fun y => strength β R * g (x + y)) r ∂fieldLaw ν
      = ∫ g, influence β (fun y => strength β R * g y) r ∂fieldLaw ν := by
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)).symm
  have hi : Integrable (fun g : Site → ℝ => influence β (fun y => strength β R * g (x + y)) r) (fieldLaw ν) :=
    integrable_of_continuous_bounded ν hcont' (M := 2) fun g => abs_influence_le β _ r
  have hi2 : Integrable (fun g : Site → ℝ => (bOf β R * influence β (fun y => strength β R * g (x + y)) r) ^ 2) (fieldLaw ν) :=
    integrable_of_continuous_bounded ν ((continuous_const.mul hcont').pow 2) (M := C₂ ^ 2) fun g => by
      obtain ⟨h2, h3⟩ := hbound R hR1 r hRr fun y => strength β R * g (x + y)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h2 h3 2
  refine ⟨hi2, ?_⟩
  calc ∫ g, (bOf β R * influence β (fun y => strength β R * g (x + y)) r) ^ 2 ∂fieldLaw ν
      ≤ ∫ g, C₂ * (bOf β R * influence β (fun y => strength β R * g (x + y)) r) ∂fieldLaw ν := by
        refine integral_mono hi2 ((hi.const_mul _).const_mul _) fun g => ?_
        obtain ⟨h2, h3⟩ := hbound R hR1 r hRr fun y => strength β R * g (x + y)
        simp only
        rw [sq]
        exact mul_le_mul_of_nonneg_right h3 h2
    _ = C₂ * (bOf β R * ∫ g, influence β (fun y => strength β R * g y) r ∂fieldLaw ν) := by
        rw [integral_const_mul, integral_const_mul, hshift]
    _ ≤ C₂ * (bOf β R * (C₁ * √(avg β ⌊R⌋₊) * Real.exp (-(c * r / R)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hb) hC₂.le
    _ = C₂ * (C₁ * (bOf β R * √(avg β ⌊R⌋₊))) * Real.exp (-(c * r / R)) := by ring
    _ ≤ C₂ * (C₁ * C₃) * Real.exp (-(c * r / R)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsqrt R hR1) hC₁.le)
          hC₂.le) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le

end RandomFieldIsing
