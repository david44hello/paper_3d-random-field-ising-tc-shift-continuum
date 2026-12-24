-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Paper.Theorem13
public import RandomFieldIsing.Amplitude.Positive
public import RandomFieldIsing.Pressure.QuenchedPressure
public import RandomFieldIsing.Pressure.ScaleLimit

/-!
# Theorem 1.5: universal amplitudes at the critical crossover

Six printed results of T. C. Huang, Hexagon 2612.02399v1, on the critical model without a field are hypotheses:
`ZeroFieldMoments` is Theorem 1.1 (the convergence of all moments of the block field and its two-point function, with the
spin dimension `Δ`), `PairAverageBound` is (4.20), `AverageRatioBound` is (7.12), `PlusBoundaryBound` is the upper bound of
Theorem 14.4, `ConditionalOdds` is Corollary 14.7 with (14.19), `OscillationBound` is (15.9).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-- The limits of the sums over the sites, for a kernel with and without the factor `b_R²`. -/
private theorem kernel_sums {β : ℝ} (hβ : 0 ≤ β) {κ κ' : ℝ → Site → ℝ} {ℓ m : ℝ}
    (hκ : ∀ R, 0 ≤ R → ∀ x, κ' R x = bOf β R ^ 2 * κ R x)
    (hsum : ∀ᶠ R : ℝ in atTop, Summable (κ' R) ∧ Summable fun x => (∑ i, (x i : ℝ) ^ 2) * κ' R x)
    (h0 : Tendsto (fun R : ℝ => (R ^ 3)⁻¹ * ∑' x, κ' R x) atTop (𝓝 ℓ))
    (h2 : Tendsto (fun R : ℝ => (R ^ 3)⁻¹ * ((R ^ 2)⁻¹ * ∑' x, (∑ i, (x i : ℝ) ^ 2) * κ' R x)) atTop (𝓝 m)) :
    (∀ᶠ R : ℝ in atTop, Summable (fun x => euclidSq x * κ R x) ∧ Summable (κ R)) ∧
      Tendsto (fun R => strength β R ^ 2 * ∑' x, κ R x) atTop (𝓝 ℓ) ∧
      Tendsto (fun R => strength β R ^ 2 / R ^ 2 * ∑' x, euclidSq x * κ R x) atTop (𝓝 m) := by
  have hfun : ∀ R, 0 ≤ R → κ' R = fun x => bOf β R ^ 2 * κ R x := fun R hR => funext (hκ R hR)
  have hfun2 : ∀ R, 0 ≤ R → (fun x : Site => (∑ i, (x i : ℝ) ^ 2) * κ' R x) = fun x => bOf β R ^ 2 * (euclidSq x * κ R x) :=
    fun R hR => funext fun x => by
      rw [hκ R hR, euclidSq]
      ring
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsum, eventually_ge_atTop 1] with R hR hR1
    have hb : bOf β R ^ 2 ≠ 0 := (pow_pos (bOf_pos hβ hR1) 2).ne'
    rw [hfun R (by linarith)] at hR
    refine ⟨(summable_mul_left_iff hb).mp ?_, (summable_mul_left_iff hb).mp hR.1⟩
    have h := hR.2
    simp only [mul_left_comm _ (bOf β R ^ 2)] at h
    exact h
  · refine h0.congr' ((eventually_ge_atTop 0).mono fun R hR => ?_)
    simp only
    rw [hfun R hR, tsum_mul_left, strength_sq β hR]
    ring
  · refine h2.congr' ((eventually_ge_atTop 0).mono fun R hR => ?_)
    simp only
    rw [hfun2 R hR, tsum_mul_left, strength_sq β hR]
    ring

theorem strength_critical {R : ℝ} (hR : 0 ≤ R) : strength criticalCoupling R = crossoverStrength R :=
  strength_eq criticalCoupling hR

/-- The functions of the fields in the two kernels are integrable. -/
theorem kernels_integrable (hβ : 0 ≤ criticalCoupling) (hlim : Tendsto (plusMean criticalCoupling) atTop (𝓝 0))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (ε : ℝ) (x : Site) :
    Integrable (fun g => covariance (fun σ => spin (σ 0)) (fun σ => spin (σ x))
        (disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν) ∧
      Integrable (fun g => (∫ σ, spin (σ 0) ∂(disorderedState ε g : Measure (Site → Bool)))
        * ∫ σ, spin (σ x) ∂(disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν) := by
  constructor
  · have h := integrable_covar hβ hlim ν 0 (fun _ => ε) (isLocal_spin 0) (isLocal_spin x)
    simp only [mixedField_zero_const] at h
    exact h
  · have h1 : ∀ y : Site, Measurable fun g : Site → ℝ => siteMean criticalCoupling (fun z => ε * g z) y := fun y => by
      have h2 := measurable_siteMean_mixed hβ hlim 0 (fun _ => ε) y
      simp only [mixedField_zero_const] at h2
      exact h2
    have h3 : Integrable (fun g : Site → ℝ => siteMean criticalCoupling (fun z => ε * g z) 0
        * siteMean criticalCoupling (fun z => ε * g z) x) (fieldLaw ν) :=
      Integrable.of_bound ((h1 0).mul (h1 x)).aestronglyMeasurable 1 (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (abs_siteMean_le_one hβ hlim _ 0) (abs_nonneg _) (abs_siteMean_le_one hβ hlim _ x))
    exact h3

theorem scaledConnected_critical (ν : Measure ℝ) {R : ℝ} (hR : 0 ≤ R) (x : Site) :
    scaledConnected criticalCoupling ν R x
      = bOf criticalCoupling R ^ 2 * connectedKernel ν (crossoverStrength R) x := by
  rw [scaledConnected, integral_const_mul, strength_critical hR]
  rfl

theorem scaledDisconnected_critical (ν : Measure ℝ) {R : ℝ} (hR : 0 ≤ R) (x : Site) :
    scaledDisconnected criticalCoupling ν R x
      = bOf criticalCoupling R ^ 2 * disconnectedKernel ν (crossoverStrength R) x := by
  have h : disconnectedKernel ν (crossoverStrength R) x
      = ∫ g, siteMean criticalCoupling (fun z => crossoverStrength R * g z) 0
        * siteMean criticalCoupling (fun z => crossoverStrength R * g z) x ∂fieldLaw ν := rfl
  rw [scaledDisconnected, h, ← integral_const_mul, strength_critical hR]
  exact integral_congr_ae (Eventually.of_forall fun g => by simp only; ring)

private theorem connected_sums (hβ : 0 ≤ criticalCoupling) {k : (Fin 3 → ℝ) → ℝ}
    (hk : HasKernelLimit (scaledConnected criticalCoupling) k) {ν : Measure ℝ} (hν : IsNoiseLaw ν) :
    (∀ᶠ R : ℝ in atTop, Summable (fun x => euclidSq x * connectedKernel ν (crossoverStrength R) x) ∧
        Summable (connectedKernel ν (crossoverStrength R))) ∧
      Tendsto (fun R : ℝ => crossoverStrength R ^ 2 * ∑' x, connectedKernel ν (crossoverStrength R) x) atTop
        (𝓝 (∫ y, k y)) ∧
      Tendsto (fun R : ℝ => crossoverStrength R ^ 2 / R ^ 2 * ∑' x, euclidSq x * connectedKernel ν (crossoverStrength R) x)
        atTop (𝓝 (∫ y, (∑ i, y i ^ 2) * k y)) := by
  have hev : ∀ᶠ R : ℝ in atTop, strength criticalCoupling R = crossoverStrength R :=
    (eventually_ge_atTop 0).mono fun R hR => strength_critical hR
  obtain ⟨h1, h2, h3⟩ := kernel_sums hβ (κ := fun R => connectedKernel ν (crossoverStrength R))
    (fun R hR x => scaledConnected_critical ν hR x) (hk.2.2 ν hν).1 (hk.2.2 ν hν).2.1 (hk.2.2 ν hν).2.2
  exact ⟨h1, h2.congr' (hev.mono fun R hR => by rw [hR]), h3.congr' (hev.mono fun R hR => by rw [hR])⟩

private theorem disconnected_sums (hβ : 0 ≤ criticalCoupling) {k : (Fin 3 → ℝ) → ℝ}
    (hk : HasKernelLimit (scaledDisconnected criticalCoupling) k) {ν : Measure ℝ} (hν : IsNoiseLaw ν) :
    (∀ᶠ R : ℝ in atTop, Summable (fun x => euclidSq x * disconnectedKernel ν (crossoverStrength R) x) ∧
        Summable (disconnectedKernel ν (crossoverStrength R))) ∧
      Tendsto (fun R : ℝ => crossoverStrength R ^ 2 * ∑' x, disconnectedKernel ν (crossoverStrength R) x) atTop
        (𝓝 (∫ y, k y)) ∧
      Tendsto (fun R : ℝ => crossoverStrength R ^ 2 / R ^ 2 * ∑' x, euclidSq x * disconnectedKernel ν (crossoverStrength R) x)
        atTop (𝓝 (∫ y, (∑ i, y i ^ 2) * k y)) := by
  have hev : ∀ᶠ R : ℝ in atTop, strength criticalCoupling R = crossoverStrength R :=
    (eventually_ge_atTop 0).mono fun R hR => strength_critical hR
  obtain ⟨h1, h2, h3⟩ := kernel_sums hβ (κ := fun R => disconnectedKernel ν (crossoverStrength R))
    (fun R hR x => scaledDisconnected_critical ν hR x) (hk.2.2 ν hν).1 (hk.2.2 ν hν).2.1 (hk.2.2 ν hν).2.2
  exact ⟨h1, h2.congr' (hev.mono fun R hR => by rw [hR]), h3.congr' (hev.mono fun R hR => by rw [hR])⟩

private theorem overlap_limit {q : ℝ}
    (hq : ∀ ν : Measure ℝ, IsNoiseLaw ν → Tendsto (fun R => scaledDisconnected criticalCoupling ν R 0) atTop (𝓝 q))
    {ν : Measure ℝ} (hν : IsNoiseLaw ν) :
    Tendsto (fun R : ℝ => bScale criticalScale R ^ 2 * disconnectedKernel ν (crossoverStrength R) 0) atTop (𝓝 q) :=
  (hq ν hν).congr' ((eventually_ge_atTop 0).mono fun R hR => scaledDisconnected_critical ν hR 0)

/-- The two limits of the pressure. -/
private theorem pressure_limits {e K Δ q : ℝ} (hA : CriticalBounds criticalCoupling e K)
    (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr) (hmom : ZeroFieldMoments criticalCorr Δ)
    (hq : ∀ ν : Measure ℝ, IsNoiseLaw ν → Tendsto (fun R => scaledDisconnected criticalCoupling ν R 0) atTop (𝓝 q))
    {ν : Measure ℝ} (hν : IsNoiseLaw ν) (p₀ : ℝ) :
    Tendsto (fun R : ℝ => R ^ 3 * (p₀ + ∫ x, Real.log (Real.cosh (0 * x)) ∂ν - pressureGap criticalCoupling ν 0
        + ∫ x, Real.log (Real.cosh (crossoverStrength R * x)) ∂ν
        - (p₀ + ∫ x, Real.log (Real.cosh (crossoverStrength R * x)) ∂ν
          - pressureGap criticalCoupling ν (crossoverStrength R)))) atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) ∧
      ∀ c₀ : ℝ, 0 < c₀ → Integrable (fun x => Real.exp (c₀ * |x|)) ν →
        Tendsto (fun R : ℝ => R ^ 3 * (p₀ + ∫ x, Real.log (Real.cosh (0 * x)) ∂ν - pressureGap criticalCoupling ν 0
          + Real.log (∫ x, Real.cosh (crossoverStrength R * x) ∂ν)
          - (p₀ + ∫ x, Real.log (Real.cosh (crossoverStrength R * x)) ∂ν
            - pressureGap criticalCoupling ν (crossoverStrength R)))) atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) := by
  haveI := hν.prob
  have hβ := hA.nonneg
  have hev : ∀ᶠ R : ℝ in atTop, strength criticalCoupling R = crossoverStrength R :=
    (eventually_ge_atTop 0).mono fun R hR => strength_critical hR
  have hgap : Tendsto (fun R => R ^ 3 * pressureGap criticalCoupling ν (strength criticalCoupling R)) atTop
      (𝓝 ((3 - 2 * Δ) / 6 * q)) := tendsto_pressureGap hA hpair hratio hmom hq hν
  have hp0 : p₀ + ∫ x, Real.log (Real.cosh (0 * x)) ∂ν - pressureGap criticalCoupling ν 0 = p₀ := by
    simp [pressureGap_zero]
  rw [hp0]
  refine ⟨hgap.congr' (hev.mono fun R hR => ?_), fun c₀ hc₀ hexp => ?_⟩
  · rw [hR]
    ring
  · obtain ⟨C, hC, hbound⟩ := exists_log_cosh_bound hν.square hν.variance hc₀ hexp
    have hsmall := (tendsto_strength hβ hA.toAvgBounds).eventually_le_const (half_pos hc₀)
    have hrest : Tendsto (fun R : ℝ => R ^ 3 * (Real.log (∫ x, Real.cosh (strength criticalCoupling R * x) ∂ν)
        - ∫ x, Real.log (Real.cosh (strength criticalCoupling R * x)) ∂ν)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R => C * (bOf criticalCoupling R ^ 2 * strength criticalCoupling R ^ 2)) atTop (𝓝 0) := by
        simpa using (tendsto_bOf_strength_sq hβ hpair hratio).const_mul C
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hsmall, eventually_gt_atTop 0] with R h1 hR0
      have h2 := hbound _ (strength_nonneg criticalCoupling hR0.le) h1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hR0 3)]
      refine (mul_le_mul_of_nonneg_left h2 (pow_pos hR0 3).le).trans (le_of_eq ?_)
      have h3 : strength criticalCoupling R ^ 4 = strength criticalCoupling R ^ 2 * strength criticalCoupling R ^ 2 := by ring
      rw [h3, strength_sq criticalCoupling hR0.le]
      field_simp
    have h := hgap.add hrest
    rw [add_zero] at h
    refine h.congr' (hev.mono fun R hR => ?_)
    rw [hR]
    ring

/-- **Theorem 1.5.**  There are five positive constants, the same for all symmetric laws `ν` of variance one, with the
following property.  Let the fields be `ε g x` with independent `g x` of the law `ν`, in the critical model, where
`ε = b_R / R^(3/2)` and `R → ∞`.  Then

* the functions of the fields in the two kernels are integrable, for every strength `ε` and every site `x`,
* the sums over `x` of both kernels and of `|x|²` times both kernels converge absolutely for large `R`, and
  `ε² ∑ E Cov(σ_0, σ_x)`, `ε² ∑ E[⟨σ_0⟩ ⟨σ_x⟩]`, `ε² R⁻² ∑ |x|² E Cov(σ_0, σ_x)` and `ε² R⁻² ∑ |x|² E[⟨σ_0⟩ ⟨σ_x⟩]` tend to
  the first four constants, with the Euclidean norm `|x|`,
* `b_R² E[⟨σ_0⟩²]` tends to the fifth constant `q`,
* the quenched pressure `p(ε)`, the limit of `|Q_n|⁻¹ E log Z` on the cubes of radius `n`, exists for all real `ε`, and
  `R³ (p(0) + E log cosh (ε g) - p(ε))` tends to `(3 - 2 Δ) / 6` times `q`.  If `exp (c₀ |g|)` has a finite mean for some
  `c₀ > 0`, the same holds with `log E cosh (ε g)` for `E log cosh (ε g)`. -/
theorem theorem_1_5 {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ χc χd mc md q : ℝ, 0 < χc ∧ 0 < χd ∧ 0 < mc ∧ 0 < md ∧ 0 < q ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν →
        ∫ x, x ^ 2 ∂ν = 1 →
        (∀ (ε : ℝ) (x : Site),
          Integrable (fun g => covariance (fun σ => spin (σ 0)) (fun σ => spin (σ x))
            (disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν) ∧
          Integrable (fun g => (∫ σ, spin (σ 0) ∂(disorderedState ε g : Measure (Site → Bool)))
            * ∫ σ, spin (σ x) ∂(disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν)) ∧
        ((∀ᶠ R : ℝ in atTop, Summable (fun x => euclidSq x * connectedKernel ν (crossoverStrength R) x) ∧
            Summable (connectedKernel ν (crossoverStrength R)) ∧
            Summable (fun x => euclidSq x * disconnectedKernel ν (crossoverStrength R) x) ∧
            Summable (disconnectedKernel ν (crossoverStrength R))) ∧
          Tendsto (fun R : ℝ => crossoverStrength R ^ 2 * ∑' x, connectedKernel ν (crossoverStrength R) x) atTop (𝓝 χc) ∧
          Tendsto (fun R : ℝ => crossoverStrength R ^ 2 * ∑' x, disconnectedKernel ν (crossoverStrength R) x) atTop
            (𝓝 χd) ∧
          Tendsto (fun R : ℝ => crossoverStrength R ^ 2 / R ^ 2
            * ∑' x, euclidSq x * connectedKernel ν (crossoverStrength R) x) atTop (𝓝 mc) ∧
          Tendsto (fun R : ℝ => crossoverStrength R ^ 2 / R ^ 2
            * ∑' x, euclidSq x * disconnectedKernel ν (crossoverStrength R) x) atTop (𝓝 md)) ∧
        Tendsto (fun R : ℝ => bScale criticalScale R ^ 2 * disconnectedKernel ν (crossoverStrength R) 0) atTop (𝓝 q) ∧
        ∃ p : ℝ → ℝ, (∀ ε : ℝ, (∀ n, Integrable (logPartition ε n) (fieldLaw ν)) ∧
            Tendsto (fun n : ℕ => (∫ g, logPartition ε n g ∂fieldLaw ν) / (cube n).card) atTop (𝓝 (p ε))) ∧
          Tendsto (fun R : ℝ => R ^ 3 * (p 0 + ∫ x, Real.log (Real.cosh (crossoverStrength R * x)) ∂ν
            - p (crossoverStrength R))) atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) ∧
          ∀ c₀ : ℝ, 0 < c₀ → Integrable (fun x => Real.exp (c₀ * |x|)) ν →
            Tendsto (fun R : ℝ => R ^ 3 * (p 0 + Real.log (∫ x, Real.cosh (crossoverStrength R * x) ∂ν)
              - p (crossoverStrength R))) atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) := by
  have hβ : 0 ≤ criticalCoupling := (criticalCoupling_pos hratio).le
  obtain ⟨e, K, hA⟩ := exists_criticalBounds hβ hpair hratio hplus
  have hlim := hA.tendsto_plusMean
  obtain ⟨kc, hkc⟩ := exists_connected_kernel hA hpair hratio hmom hodds hosc
  obtain ⟨kd, hkd⟩ := exists_disconnected_kernel hA hpair hratio hmom hodds hosc
  obtain ⟨q, hq⟩ := exists_overlap_limit hA hpair hratio hmom hodds hosc
  obtain ⟨hc, hd, hq0⟩ := limits_pos hA hkc hkd hq
  obtain ⟨p₀, hpress⟩ := exists_quenched_pressure hβ hlim
  refine ⟨∫ y, kc y, ∫ y, kd y, ∫ y, (∑ i, y i ^ 2) * kc y, ∫ y, (∑ i, y i ^ 2) * kd y, q, hc, hd,
    moment_pos hkc.1 hkc.2.1 hc, moment_pos hkd.1 hkd.2.1 hd, hq0, fun ν _ hsymm hint hvar => ?_⟩
  have hν : IsNoiseLaw ν := ⟨inferInstance, hsymm, hint, hvar⟩
  obtain ⟨hc1, hc2, hc3⟩ := connected_sums hβ hkc hν
  obtain ⟨hd1, hd2, hd3⟩ := disconnected_sums hβ hkd hν
  refine ⟨kernels_integrable hβ hlim ν, ⟨?_, hc2, hd2, hc3, hd3⟩, overlap_limit hq hν,
    fun ε => p₀ + ∫ x, Real.log (Real.cosh (ε * x)) ∂ν - pressureGap criticalCoupling ν ε,
    fun ε => hpress ν hsymm hint ε, pressure_limits hA hpair hratio hmom hq hν p₀⟩
  filter_upwards [hc1, hd1] with R h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end RandomFieldIsing
