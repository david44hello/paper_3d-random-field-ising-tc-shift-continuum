-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.BlockVariance
public import RandomFieldIsing.Weak.Endpoints
public import RandomFieldIsing.Weak.Crossover
public import RandomFieldIsing.Weak.GibbsState
public import RandomFieldIsing.Field.Critical

/-!
# Theorem 1.3: the critical crossover

Five printed results of T. C. Huang, Hexagon 2612.02399v1, on the critical model without a field are
hypotheses: `PairAverageBound` is (4.20), `AverageRatioBound` is (7.12), `PlusBoundaryBound` is the
upper bound of Theorem 14.4, `ConditionalOdds` is Corollary 14.7 with (14.19), `OscillationBound` is
(15.9).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

private theorem mixedField_const (ε : ℝ) (g : Site → ℝ) :
    mixedField 0 (fun _ => ε) g = fun x => ε * g x := funext fun x => by
  simp only [mixedField, Pi.zero_apply, zero_add]

/-- The decay in `r / R` for real `r`, from the decay for integers. -/
private theorem exp_floor_le {c r R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) :
    Real.exp (-(c * (⌊r⌋₊ : ℝ) / R)) ≤ Real.exp c * Real.exp (-c * (r / R)) := by
  have hR0 : 0 < R := by linarith
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := (Nat.lt_floor_add_one r).le
  have h2 : r / R ≤ (⌊r⌋₊ : ℝ) / R + 1 := by
    rw [div_le_iff₀ hR0, add_mul, div_mul_cancel₀ _ hR0.ne']
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have h4 : c * (⌊r⌋₊ : ℝ) / R = c * ((⌊r⌋₊ : ℝ) / R) := mul_div_assoc _ _ _
  rw [h4]
  linarith

/-- **Theorem 1.3.**  Let `β = β_c` and let the fields be `ε g x` with independent `g x` of a common
symmetric law `ν` of variance one.  Let `R ≥ 1` be a crossover scale of `ε`, that is, a solution of
`ε = b_R / R^(3/2)`.  Write `A_R = R⁻³ ∑_{|x| ≤ R} G(x)` with `⌊R⌋` for `R`, where `G` is the pair
function of the critical model without a field.

1. For every `ε` and all fields, `disorderedState ε g` is the only infinite-volume Gibbs measure at `β_c`
   in the field `ε g`.
2. There are `c, C > 0` such that `c ≤ ε² χ_R ≤ C` with `χ_R = ∑_{|x| ≤ ⌊R⌋} G(x)`, for every `R ≥ 1`
   and `ε = b_R / R^(3/2)`.
3. Every small `ε > 0` has a crossover scale.
4. There are `c, C, ε₀ > 0` such that for `0 < ε < ε₀` and every crossover scale `R` of `ε`: for real
   `r ≥ C R` the mean over the fields of `D(σ_0, ∂Q_r)` is at most `C √(A_R) exp (-c r / R)`, and for
   every site `x` with `|x| ≥ C R` the mean of the covariance of `σ_0` and `σ_x` is at most
   `C A_R exp (-c |x| / R)`.  Here `Q_r = Q_⌊r⌋`.
5. For every small `a > 0` there are `c, ε₀ > 0` such that for `0 < ε < ε₀` and every crossover scale
   `R` of `ε`, with `d = ⌊a R⌋` and the normalized block spin `Z` of the cube `Q_d`: the mean over the
   fields of the variance of `Z` is at least `c`, and the variance over the fields of the mean of `Z` is
   at least `c`.

The integrands in the fourth part are integrable, so the integrals are the means.  In the fifth part the mean
of `Z` is square integrable over the fields, so its variance is the usual one. -/
theorem theorem_1_3 (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    (∀ (ε : ℝ) (g : Site → ℝ) (μ : ProbabilityMeasure (Site → Bool)),
      IsGibbsMeasure criticalCoupling (fun x => ε * g x) μ ↔ μ = disorderedState ε g) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      c ≤ crossoverStrength R ^ 2 * ∑ x ∈ cube ⌊R⌋₊, criticalCorr 2 ![0, x] ∧
      crossoverStrength R ^ 2 * ∑ x ∈ cube ⌊R⌋₊, criticalCorr 2 ![0, x] ≤ C) ∧
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ R : ℝ, 1 ≤ R ∧ ε = crossoverStrength R) ∧
    (∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε R : ℝ, 0 < ε → ε < ε₀ → 1 ≤ R →
      ε = crossoverStrength R →
      (∀ r : ℝ, C * R ≤ r →
        Integrable (fun g => pinnedRange (disorderedState ε g) (fun σ => spin (σ 0)) (sphere 0 ⌊r⌋₊))
          (fieldLaw ν) ∧
        ∫ g, pinnedRange (disorderedState ε g) (fun σ => spin (σ 0)) (sphere 0 ⌊r⌋₊) ∂fieldLaw ν
          ≤ C * √(cubeAverage criticalCorr ⌊R⌋₊) * Real.exp (-c * (r / R))) ∧
      ∀ x : Site, C * R ≤ dist x 0 →
        Integrable (fun g => covariance (fun σ => spin (σ 0)) (fun σ => spin (σ x))
          (disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν) ∧
        ∫ g, covariance (fun σ => spin (σ 0)) (fun σ => spin (σ x))
            (disorderedState ε g : Measure (Site → Bool)) ∂fieldLaw ν
          ≤ C * cubeAverage criticalCorr ⌊R⌋₊ * Real.exp (-c * (dist x 0 / R))) ∧
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε R : ℝ,
      0 < ε → ε < ε₀ → 1 ≤ R → ε = crossoverStrength R →
      c ≤ ∫ g, variance (blockSpin (cube ⌊a * R⌋₊) (cubeAverage criticalCorr ⌊a * R⌋₊))
          (disorderedState ε g : Measure (Site → Bool)) ∂fieldLaw ν ∧
      MemLp (fun g => ∫ σ, blockSpin (cube ⌊a * R⌋₊) (cubeAverage criticalCorr ⌊a * R⌋₊) σ
          ∂(disorderedState ε g : Measure (Site → Bool))) 2 (fieldLaw ν) ∧
      c ≤ variance (fun g => ∫ σ, blockSpin (cube ⌊a * R⌋₊) (cubeAverage criticalCorr ⌊a * R⌋₊) σ
          ∂(disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν) := by
  have hβ : 0 ≤ criticalCoupling := (criticalCoupling_pos hratio).le
  obtain ⟨e, K, hA⟩ := exists_criticalBounds hβ hpair hratio hplus
  have hlim := hA.tendsto_plusMean
  obtain ⟨θ, Θ, hθ, hΘ, hcross⟩ := exists_crossover_bounds hβ hA.toAvgBounds
  have hχ : ∀ R : ℝ, 1 ≤ R → θ ≤ crossoverStrength R ^ 2 * chi criticalCoupling ⌊R⌋₊ ∧
      crossoverStrength R ^ 2 * chi criticalCoupling ⌊R⌋₊ ≤ Θ := fun R hR => by
    rw [chi_eq criticalCoupling (Nat.le_floor (by exact_mod_cast hR))]
    exact hcross R hR
  refine ⟨fun ε g μ => ⟨fun h => eq_fieldState_of_isGibbsMeasure hβ hlim _ h, fun h => ?_⟩,
    ⟨θ, Θ, hθ, hΘ, hχ⟩, exists_crossover_scale hβ hA.toAvgBounds, ?_, ?_⟩
  · rw [h]; exact isGibbsMeasure_fieldState hβ hlim _
  · -- the two decay estimates
    obtain ⟨c₁, C₁, N₁, hc₁, hC₁, hboundary⟩ :=
      exists_boundary_decay hA hratio hodds hosc ν hsymm hint hvar hθ hΘ
    obtain ⟨c₂, C₂, N₂, hc₂, hC₂, hcovar⟩ :=
      exists_covar_decay hA hratio hodds hosc ν hsymm hint hvar hθ hΘ
    obtain ⟨ε₀, hε₀, hlarge⟩ := exists_crossover_large hβ hA.toAvgBounds (max N₁ N₂)
    set c := min c₁ c₂ with hc
    have hc0 : 0 < c := lt_min hc₁ hc₂
    set C := max (C₁ + 1) (max (C₁ * Real.exp c) C₂) with hC
    have hC1 : C₁ + 1 ≤ C := le_max_left _ _
    have hC2 : C₁ * Real.exp c ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC3 : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨c, C, min ε₀ 1, hc0, by linarith, lt_min hε₀ one_pos, fun ε R hε0 hεlt hR hεR => ?_⟩
    have hR0 : 0 < R := by linarith
    have hN : max N₁ N₂ ≤ ⌊R⌋₊ := hlarge R hR (by
      have := hεlt.trans_le (min_le_left _ _); rw [hεR] at this; exact this)
    have hε1 : ε ≤ 1 := (hεlt.trans_le (min_le_right _ _)).le
    obtain ⟨hlow, hup⟩ := hχ R hR
    rw [← hεR] at hlow hup
    have hAR := avg_pos hβ (Nat.le_floor (by exact_mod_cast hR) : 1 ≤ ⌊R⌋₊)
    constructor
    · intro r hr
      have hfield : ∀ g : Site → ℝ, pinnedRange (disorderedState ε g) (fun σ => spin (σ 0)) (sphere 0 ⌊r⌋₊)
          = stateRange criticalCoupling (mixedField 0 (fun _ => ε) g) (sphere 0 ⌊r⌋₊)
            fun σ => spin (σ 0) := fun g => by rw [mixedField_const]; rfl
      simp only [hfield]
      refine ⟨integrable_stateRange hβ hlim ν 0 _ _ (isLocal_spin 0), ?_⟩
      have hr1 : C₁ * R ≤ ⌊r⌋₊ := by
        have h1 := (Nat.lt_floor_add_one r).le
        have h2 := (mul_le_mul_of_nonneg_right hC1 hR0.le).trans hr
        linarith
      refine (hboundary ε R hε0 hε1 hR ((le_max_left _ _).trans hN) hlow hup ⌊r⌋₊ hr1).trans ?_
      have h3 : Real.exp (-(c₁ * (⌊r⌋₊ : ℝ) / R)) ≤ Real.exp (-(c * (⌊r⌋₊ : ℝ) / R)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        gcongr
        exact min_le_left _ _
      calc C₁ * √(avg criticalCoupling ⌊R⌋₊) * Real.exp (-(c₁ * (⌊r⌋₊ : ℝ) / R))
          ≤ C₁ * √(avg criticalCoupling ⌊R⌋₊) * (Real.exp c * Real.exp (-c * (r / R))) :=
            mul_le_mul_of_nonneg_left (h3.trans (exp_floor_le hc0 hR)) (by positivity)
        _ = C₁ * Real.exp c * √(avg criticalCoupling ⌊R⌋₊) * Real.exp (-c * (r / R)) := by ring
        _ ≤ C * √(avg criticalCoupling ⌊R⌋₊) * Real.exp (-c * (r / R)) := by gcongr
    · intro x hx
      have hfield : ∀ g : Site → ℝ, covariance (fun σ : Site → Bool => spin (σ 0)) (fun σ => spin (σ x))
          (disorderedState ε g : Measure (Site → Bool))
          = covar criticalCoupling (mixedField 0 (fun _ => ε) g) (fun σ => spin (σ 0))
            fun σ => spin (σ x) := fun g => by rw [mixedField_const]; rfl
      simp only [hfield]
      refine ⟨integrable_covar hβ hlim ν 0 _ (isLocal_spin 0) (isLocal_spin x), ?_⟩
      refine (hcovar ε R hε0 hε1 hR ((le_max_right _ _).trans hN) hlow hup x
        ((mul_le_mul_of_nonneg_right hC3 hR0.le).trans hx)).trans ?_
      have h3 : Real.exp (-(c₂ * dist x 0 / R)) ≤ Real.exp (-c * (dist x 0 / R)) := by
        refine Real.exp_le_exp.mpr ?_
        have h4 : c * (dist x 0 / R) ≤ c₂ * (dist x 0 / R) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        rw [mul_div_assoc]
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right hC3 hAR.le) h3 (Real.exp_pos _).le
        (mul_nonneg (by linarith) hAR.le)
  · -- the two variances
    obtain ⟨a₀, ha₀, h⟩ := exists_block_variances hA ν hsymm hint hvar (θ := θ) (Θ := Θ) hθ
    refine ⟨a₀, ha₀, fun a ha haa => ?_⟩
    obtain ⟨c, hc, hblock⟩ := h a ha haa
    obtain ⟨n, hn⟩ := exists_nat_ge (1 / a)
    obtain ⟨ε₀, hε₀, hlarge⟩ := exists_crossover_large hβ hA.toAvgBounds n
    refine ⟨c, min ε₀ 1, hc, lt_min hε₀ one_pos, fun ε R hε0 hεlt hR hεR => ?_⟩
    have hN : n ≤ ⌊R⌋₊ := hlarge R hR (by
      have := hεlt.trans_le (min_le_left _ _); rw [hεR] at this; exact this)
    obtain ⟨hlow, hup⟩ := hχ R hR
    rw [← hεR] at hlow hup
    have haR : 1 ≤ a * R := by
      have h1 : (n : ℝ) ≤ R := (by exact_mod_cast hN : (n : ℝ) ≤ ⌊R⌋₊).trans (Nat.floor_le (by linarith))
      have h2 := hn.trans h1
      rwa [div_le_iff₀ ha, mul_comm] at h2
    exact hblock ε R hε0 (hεlt.trans_le (min_le_right _ _)).le hR haR hlow hup

end RandomFieldIsing
