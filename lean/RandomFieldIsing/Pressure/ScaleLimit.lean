-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Pressure.RescaledLaw
public import RandomFieldIsing.Pressure.MatchingScale
public import RandomFieldIsing.Amplitude.Susceptibility
public import RandomFieldIsing.Proofs.Thinning

/-!
# The limit of the scaled pressure

Let `q` be the limit of `b_R² E[⟨σ_0⟩²]`, the same for all symmetric laws of variance one.  Then `R³` times
`pressureGap β ν (strength β R)` tends to `(3 - 2 Δ) / 6 * q` (`tendsto_pressureGap`).

A field that is kept with probability `s` is a noise law at the strength `√s ε`, and this strength belongs to another scale.
So `b_R²` times the thinned mean square tends to `s^(2 Δ / (3 - 2 Δ)) q`.  The integral over `s` gives the factor.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- If `∫ (X - Y)² → 0` and `∫ X²` converges, then `∫ Y²` has the same limit. -/
theorem tendsto_integral_sq_of_close {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℝ → Ω → ℝ} {ℓ : ℝ}
    (hX : ∀ᶠ R in atTop, Integrable (fun ω => X R ω ^ 2) μ) (hY : ∀ᶠ R in atTop, Integrable (fun ω => Y R ω ^ 2) μ)
    (hXY : ∀ᶠ R in atTop, Integrable (fun ω => (X R ω - Y R ω) ^ 2) μ)
    (hlim : Tendsto (fun R => ∫ ω, X R ω ^ 2 ∂μ) atTop (𝓝 ℓ))
    (hclose : Tendsto (fun R => ∫ ω, (X R ω - Y R ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ ω, Y R ω ^ 2 ∂μ) atTop (𝓝 ℓ) := by
  have hdiff : Tendsto (fun R => (∫ ω, Y R ω ^ 2 ∂μ) - ∫ ω, X R ω ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro κ hκ
    set D : ℝ := |ℓ| + 1 with hD
    have hD0 : 0 < D := by positivity
    set η : ℝ := κ / (2 * D) with hη
    have hη0 : 0 < η := by positivity
    have h1 : ∀ᶠ R in atTop, ∫ ω, X R ω ^ 2 ∂μ < D := hlim.eventually_lt_const (by linarith [le_abs_self ℓ])
    have h2 : Tendsto (fun R => (η⁻¹ + 1) * ∫ ω, (X R ω - Y R ω) ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa using hclose.const_mul (η⁻¹ + 1)
    filter_upwards [hX, hY, hXY, h1, h2.eventually_lt_const (half_pos hκ)] with R h3 h4 h5 h6 h7
    rw [Real.dist_eq, sub_zero, ← integral_sub h4 h3]
    have hpt : ∀ ω, |Y R ω ^ 2 - X R ω ^ 2| ≤ η * X R ω ^ 2 + (η⁻¹ + 1) * (X R ω - Y R ω) ^ 2 := fun ω => by
      generalize X R ω = x
      generalize Y R ω = y
      have h8 : y ^ 2 - x ^ 2 = -(2 * x * (x - y)) + (x - y) ^ 2 := by ring
      have h9 : |2 * x * (x - y)| ≤ η * x ^ 2 + η⁻¹ * (x - y) ^ 2 := by
        have h10 : 0 ≤ η⁻¹ * (η * x - (x - y)) ^ 2 := by positivity
        have h11 : 0 ≤ η⁻¹ * (η * x + (x - y)) ^ 2 := by positivity
        have h12 : η⁻¹ * (η * x - (x - y)) ^ 2 = η * x ^ 2 + η⁻¹ * (x - y) ^ 2 - 2 * x * (x - y) := by field_simp; ring
        have h13 : η⁻¹ * (η * x + (x - y)) ^ 2 = η * x ^ 2 + η⁻¹ * (x - y) ^ 2 + 2 * x * (x - y) := by field_simp; ring
        rw [abs_le]
        constructor <;> linarith
      rw [h8]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sq_nonneg (x - y))]
      linarith
    have h8 : |∫ ω, (Y R ω ^ 2 - X R ω ^ 2) ∂μ| ≤ ∫ ω, (η * X R ω ^ 2 + (η⁻¹ + 1) * (X R ω - Y R ω) ^ 2) ∂μ :=
      (abs_integral_le_integral_abs).trans (integral_mono (h4.sub h3).abs ((h3.const_mul η).add (h5.const_mul _)) hpt)
    rw [integral_add (h3.const_mul η) (h5.const_mul _), integral_const_mul, integral_const_mul] at h8
    have h9 : η * ∫ ω, X R ω ^ 2 ∂μ ≤ κ / 2 := by
      have h10 := mul_le_mul_of_nonneg_left h6.le hη0.le
      have h11 : η * D = κ / 2 := by rw [hη]; field_simp
      linarith
    linarith
  simpa using hdiff.add hlim

variable {β e K Δ : ℝ}

/-- The bounds of `m²` that the averages over the fields need. -/
theorem sq_bounds (β : ℝ) (hβ : 0 ≤ β) :
    (∀ m, |m| ≤ Real.tanh (6 * β) → |m ^ 2| ≤ 1) ∧
      ∀ m m', |m| ≤ Real.tanh (6 * β) → |m'| ≤ Real.tanh (6 * β) → |m ^ 2 - m' ^ 2| ≤ 2 * |m - m'| := by
  have hτ := tanh_coupling_lt_one β
  refine ⟨fun m hm => ?_, fun m m' hm hm' => ?_⟩
  · rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (by linarith)
  · rw [sq_sub_sq, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)

theorem continuous_holeAverage_sq (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (ε : ℝ) : Continuous (holeAverage β ν ε fun m => m ^ 2) :=
  continuous_holeAverage hβ hplus (measurable_id'.pow_const 2) (sq_bounds β hβ).1 (sq_bounds β hβ).2 zero_le_two ν ε

/-- **The thinned overlap.** -/
theorem tendsto_thinned_overlap (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) {q : ℝ}
    (hq : ∀ ν : Measure ℝ, IsNoiseLaw ν → Tendsto (fun R => scaledDisconnected β ν R 0) atTop (𝓝 q)) {ν : Measure ℝ}
    (hν : IsNoiseLaw ν) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun R => bOf β R ^ 2 * holeAverage β ν (strength β R) (fun m => m ^ 2) s) atTop
      (𝓝 (s ^ (2 * Δ / (3 - 2 * Δ)) * q)) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  haveI := hν.prob
  have hN := isNoiseLaw_thinNoise hν hs0 hs1
  haveI := hN.prob
  set ρ := thinNoise ν s with hρ
  have hr0 : 0 < √s := Real.sqrt_pos.mpr hs0
  have hr1 : √s ≤ 1 := Real.sqrt_le_one.mpr hs1
  obtain ⟨R', hR', hgood⟩ := exists_matching_scale hβ hA.toAvgBounds hr0
  -- the overlap with the field at the origin
  set X : ℝ → (Site → ℝ) → ℝ := fun R g => bOf β R * siteMean β (fun z => √s * strength β R * g z) 0 with hX
  set Y : ℝ → (Site → ℝ) → ℝ := fun R g => bOf β R * siteMean β (holeField (√s * strength β R) 0 g) 0 with hY
  have hratio' : Tendsto (fun R => bOf β (R' R) / bOf β R) atTop (𝓝 (s ^ (-Δ / (3 - 2 * Δ)))) := by
    have h := tendsto_bOf_ratio hβ hmom hr0 hR' hgood
    have h1 : √s ^ (-2 * Δ / (3 - 2 * Δ)) = s ^ (-Δ / (3 - 2 * Δ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le]
      congr 1
      ring
    rwa [h1] at h
  have hmain := thinned_overlap_rescale hs0 hratio' ((hq ρ hN).comp hR')
  have hXlim : Tendsto (fun R => ∫ g, X R g ^ 2 ∂fieldLaw ρ) atTop (𝓝 (s ^ (2 * Δ / (3 - 2 * Δ)) * q)) := by
    refine hmain.congr' ?_
    filter_upwards [hgood, eventually_ge_atTop 1] with R hR hR1
    have hb := (bOf_pos hβ hR1).ne'
    have hb' := (bOf_pos hβ hR.1).ne'
    have h1 : scaledDisconnected β ρ (R' R) 0
        = bOf β (R' R) ^ 2 * ∫ g, siteMean β (fun z => √s * strength β R * g z) 0 ^ 2 ∂fieldLaw ρ := by
      rw [scaledDisconnected, ← integral_const_mul, hR.2]
      exact integral_congr_ae (Eventually.of_forall fun g => by simp only; ring)
    have h2 : ∫ g, X R g ^ 2 ∂fieldLaw ρ
        = bOf β R ^ 2 * ∫ g, siteMean β (fun z => √s * strength β R * g z) 0 ^ 2 ∂fieldLaw ρ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun g => by simp only [hX]; ring)
    simp only [Function.comp_apply]
    rw [h1, h2]
    field_simp
  -- the field at the origin does not matter
  have hXm : ∀ R, Measurable (X R) := fun R => measurable_const.mul ((measurable_siteMean hβ hplus 0).comp
    (measurable_pi_iff.mpr fun z => measurable_const.mul (measurable_pi_apply z)))
  have hYm : ∀ R, Measurable (Y R) := fun R => measurable_const.mul ((measurable_siteMean hβ hplus 0).comp
    (measurable_holeField _ 0))
  have hbd : ∀ (R : ℝ) (k : Site → ℝ), |bOf β R * siteMean β k 0| ≤ |bOf β R| := fun R k => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_siteMean_le_one hβ hplus k 0)
  have hint : ∀ (Z : (Site → ℝ) → ℝ), Measurable Z → ∀ M : ℝ, (∀ g, |Z g| ≤ M) → Integrable (fun g => Z g ^ 2) (fieldLaw ρ) :=
    fun Z hZ M hM => Integrable.of_bound (hZ.pow_const 2).aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM g) 2)
  have hg0 : Integrable (fun g : Site → ℝ => g 0 ^ 2) (fieldLaw ρ) ∧ ∫ g : Site → ℝ, g 0 ^ 2 ∂fieldLaw ρ = 1 := by
    have hmp : MeasurePreserving (Function.eval (0 : Site)) (fieldLaw ρ) ρ :=
      measurePreserving_eval_infinitePi (fun _ : Site => ρ) 0
    refine ⟨hmp.integrable_comp_of_integrable hN.square, ?_⟩
    have h := integral_map (μ := fieldLaw ρ) (φ := Function.eval (0 : Site)) (f := fun x : ℝ => x ^ 2)
      hmp.measurable.aemeasurable (measurable_id'.pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq, hN.variance] at h
    exact h.symm
  have hclosept : ∀ R, 0 ≤ R → ∀ g, (X R g - Y R g) ^ 2 ≤ bOf β R ^ 2 * strength β R ^ 2 * g 0 ^ 2 := fun R hR g => by
    have h1 := abs_siteMean_update_sub_le hβ hplus (fun z => √s * strength β R * g z) 0 0 0
    rw [pair_self hβ, mul_one, zero_sub, abs_neg] at h1
    have hb := bOf_nonneg β hR
    have hst := strength_nonneg β hR
    have h2 : |X R g - Y R g| ≤ bOf β R * (strength β R * |g 0|) := by
      simp only [hX, hY]
      rw [← mul_sub, abs_mul, abs_of_nonneg hb, abs_sub_comm]
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hb
      rw [abs_mul, abs_mul, abs_of_pos hr0, abs_of_nonneg hst]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hst hr1) (abs_nonneg _)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, mul_pow, sq_abs] at h3
    linarith
  have hclose : Tendsto (fun R => ∫ g, (X R g - Y R g) ^ 2 ∂fieldLaw ρ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_bOf_strength_sq hβ hpair hratio)
      (Eventually.of_forall fun R => integral_nonneg fun g => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    have h1 := integral_mono (hint _ ((hXm R).sub (hYm R)) (|bOf β R| + |bOf β R|) fun g =>
      (abs_sub _ _).trans (add_le_add (hbd R _) (hbd R _))) (hg0.1.const_mul (bOf β R ^ 2 * strength β R ^ 2)) (hclosept R hR)
    rwa [integral_const_mul, hg0.2, mul_one] at h1
  have hfin := tendsto_integral_sq_of_close (Eventually.of_forall fun R => hint _ (hXm R) _ fun g => hbd R _)
    (Eventually.of_forall fun R => hint _ (hYm R) _ fun g => hbd R _)
    (Eventually.of_forall fun R => hint _ ((hXm R).sub (hYm R)) (|bOf β R| + |bOf β R|) fun g =>
      (abs_sub _ _).trans (add_le_add (hbd R _) (hbd R _))) hXlim hclose
  refine hfin.congr fun R => ?_
  rw [holeAverage_sq_eq hβ hplus hs0, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun g => by simp only [hY]; ring)

/-- The thinned overlap is bounded, uniformly in the scale and in `s`. -/
theorem exists_thinned_overlap_le (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) {ν : Measure ℝ} (hν : IsNoiseLaw ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 1 ≤ R → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      bOf β R ^ 2 * holeAverage β ν (strength β R) (fun m => m ^ 2) s ≤ D := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  haveI := hν.prob
  obtain ⟨D, hD, h⟩ := exists_siteMean_sq_le hA hpair hratio
  have hpos : ∀ R : ℝ, 1 ≤ R → ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      bOf β R ^ 2 * holeAverage β ν (strength β R) (fun m => m ^ 2) s ≤ D := fun R hR s hs => by
    have hN := isNoiseLaw_thinNoise hν hs.1 hs.2
    haveI := hN.prob
    have hst := strength_nonneg β (by linarith : 0 ≤ R)
    have h1 := (h (thinNoise ν s) hN.symm hN.square hN.variance R hR (fun x => if x = 0 then 0 else √s * strength β R)
      (fun x => by
        split_ifs
        · rw [abs_zero]
          exact hst
        · rw [abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left hst (Real.sqrt_le_one.mpr hs.2)) 0).2
    refine le_trans (le_of_eq ?_) h1
    rw [holeAverage_sq_eq hβ hplus hs.1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [holeField_eq_mixedField]
    ring
  refine ⟨D, hD, fun R hR s hs => ?_⟩
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · subst h0
    have hc : Continuous fun s => bOf β R ^ 2 * holeAverage β ν (strength β R) (fun m => m ^ 2) s :=
      continuous_const.mul (continuous_holeAverage_sq hβ hplus ν _)
    refine le_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    exact hpos R hR s hs
  · exact hpos R hR s ⟨h0, hs.2⟩

/-- `pressureGap` between two integrals of the thinned overlap. -/
theorem pressureGap_bounds (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ε : ℝ) :
    1 / 2 * ∫ s in (0 : ℝ)..1, (∫ t, Real.tanh (ε * t) ^ 2 ∂ν) * holeAverage β ν ε (fun m => m ^ 2) s ≤ pressureGap β ν ε ∧
      pressureGap β ν ε ≤ 1 / 2 * ∫ s in (0 : ℝ)..1, ((∫ t, Real.tanh (ε * t) ^ 2 ∂ν)
        + (1 - Real.tanh (6 * β) ^ 2)⁻¹ * ∫ t, Real.tanh (ε * t) ^ 4 ∂ν) * holeAverage β ν ε (fun m => m ^ 2) s := by
  have hτ0 := tanh_coupling_nonneg hβ
  have hτ := tanh_coupling_lt_one β
  have hD0 : 0 ≤ 2 * (1 - Real.tanh (6 * β) ^ 2)⁻¹ := mul_nonneg zero_le_two (inv_nonneg.mpr (by nlinarith))
  have hsmall : ∀ g : Site → ℝ, |siteMean β (holeField ε 0 g) 0| ≤ Real.tanh (6 * β) := fun g =>
    abs_siteMean_le_tanh hβ hplus (holeField_self ε 0 g)
  have hcg : Continuous (holeAverage β ν ε (gain ν ε)) :=
    continuous_holeAverage hβ hplus (measurable_gain ν ε) (fun m hm => abs_gain_le ν ε hτ0 hτ hm)
      (fun m m' hm hm' => abs_gain_sub_le ν ε hτ0 hτ hm hm') hD0 ν ε
  have hcs := continuous_holeAverage_sq hβ hplus ν ε
  have hi1 : ∀ s, Integrable (fun g => siteMean β (holeField ε 0 g) 0 ^ 2) (fieldLaw (thinLaw ν s)) := fun s =>
    Integrable.of_bound (measurable_hole hβ hplus (measurable_id'.pow_const 2) ε 0).aestronglyMeasurable 1
      (Eventually.of_forall fun g => (sq_bounds β hβ).1 _ (hsmall g))
  have hi2 : ∀ s, Integrable (fun g => gain ν ε (siteMean β (holeField ε 0 g) 0)) (fieldLaw (thinLaw ν s)) := fun s =>
    Integrable.of_bound (measurable_hole hβ hplus (measurable_gain ν ε) ε 0).aestronglyMeasurable _
      (Eventually.of_forall fun g => abs_gain_le ν ε hτ0 hτ (hsmall g))
  have hpt : ∀ s, (∫ t, Real.tanh (ε * t) ^ 2 ∂ν) * holeAverage β ν ε (fun m => m ^ 2) s ≤ holeAverage β ν ε (gain ν ε) s ∧
      holeAverage β ν ε (gain ν ε) s ≤ ((∫ t, Real.tanh (ε * t) ^ 2 ∂ν)
        + (1 - Real.tanh (6 * β) ^ 2)⁻¹ * ∫ t, Real.tanh (ε * t) ^ 4 ∂ν) * holeAverage β ν ε (fun m => m ^ 2) s := fun s => by
    rw [holeAverage, holeAverage, ← integral_const_mul, ← integral_const_mul]
    exact ⟨integral_mono ((hi1 s).const_mul _) (hi2 s) fun g => (gain_bounds ν ε hτ0 hτ (hsmall g)).1,
      integral_mono (hi2 s) ((hi1 s).const_mul _) fun g => (gain_bounds ν ε hτ0 hτ (hsmall g)).2⟩
  rw [pressureGap]
  constructor
  · exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul hcs).intervalIntegrable _ _) (hcg.intervalIntegrable _ _) fun s _ => (hpt s).1) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
      (hcg.intervalIntegrable _ _) ((continuous_const.mul hcs).intervalIntegrable _ _) fun s _ => (hpt s).2) (by norm_num)

/-- **The limit of the scaled pressure.** -/
theorem tendsto_pressureGap (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) {q : ℝ}
    (hq : ∀ ν : Measure ℝ, IsNoiseLaw ν → Tendsto (fun R => scaledDisconnected β ν R 0) atTop (𝓝 q)) {ν : Measure ℝ}
    (hν : IsNoiseLaw ν) :
    Tendsto (fun R => R ^ 3 * pressureGap β ν (strength β R)) atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  haveI := hν.prob
  obtain ⟨D, hD, hbound⟩ := exists_thinned_overlap_le hA hpair hratio hν
  obtain ⟨-, hv, hw⟩ := tanh_moments_proof ν hν.square hν.variance
  have hstr : Tendsto (strength β) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_strength hβ hA.toAvgBounds, (eventually_ge_atTop 1).mono fun R hR => strength_pos hβ hR⟩
  have hτ2 : 0 < 1 - Real.tanh (6 * β) ^ 2 := by nlinarith [tanh_coupling_nonneg hβ, tanh_coupling_lt_one β]
  refine thm_5_6_pressure_limit_proof (b := bOf β) (e := strength β) (K := D)
    (v := fun R => ∫ t, Real.tanh (strength β R * t) ^ 2 ∂ν) (w := fun R => ∫ t, Real.tanh (strength β R * t) ^ 4 ∂ν)
    (a := fun R s => holeAverage β ν (strength β R) (fun m => m ^ 2) s) (C := (1 - Real.tanh (6 * β) ^ 2)⁻¹)
    (by linarith [hmom.lower]) (by linarith [hmom.upper]) (inv_nonneg.mpr hτ2.le)
    (fun R => (continuous_holeAverage_sq hβ hplus ν _).measurable) ?_ ?_ ?_ (hv.comp hstr) (hw.comp hstr)
    (fun s hs => tendsto_thinned_overlap hA hpair hratio hmom hq hν hs.1 hs.2) ?_
  · filter_upwards [eventually_ge_atTop 0] with R hR
    have h := mul_le_mul_of_nonneg_left (pressureGap_bounds hβ hplus ν (strength β R)).1 (pow_nonneg hR 3)
    refine le_trans (le_of_eq ?_) h
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
    ring
  · filter_upwards [eventually_ge_atTop 0] with R hR
    have h := mul_le_mul_of_nonneg_left (pressureGap_bounds hβ hplus ν (strength β R)).2 (pow_nonneg hR 3)
    refine h.trans (le_of_eq ?_)
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
    ring
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [strength_sq β hR.le]
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with R hR s hs
    exact ⟨mul_nonneg (sq_nonneg _) (integral_nonneg fun g => sq_nonneg _), hbound R hR s hs⟩

end RandomFieldIsing
