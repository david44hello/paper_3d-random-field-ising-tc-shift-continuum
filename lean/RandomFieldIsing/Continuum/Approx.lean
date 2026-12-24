-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.BoxClose
public import RandomFieldIsing.Continuum.Close
public import RandomFieldIsing.Continuum.StepFunction
public import RandomFieldIsing.Kernel.Weighted
public import RandomFieldIsing.Pressure.MatchingScale

/-!
# The mean of a character of the spin field as a function of the field `W_R`

For a test function `φ` the mean of `exp (i X_R φ)` in the field `ε_R g`, with `ε_R R^(3/2) / b_R → t`, is close in the mean over
`g` to `F (W_R)`, where `F` is a bounded continuous function on `H⁻²_loc` that does not depend on the law of the fields.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace RandomFieldIsing

/-- The quantities of one scale: the numerator, its polynomial, and the two step polynomials. -/
noncomputable def numer {n : ℕ} (β R : ℝ) (φ : TestFn n) (Q : Finset Site) (ε : ℝ) (g : Site → ℝ) : ℂ :=
  ∫ σ, Complex.exp ((∑ i ∈ Q, bOf β R * cellMass R φ i * spin (σ i) : ℝ) * Complex.I)
    * ((∏ i ∈ Q, (1 + Real.tanh (ε * g i) * spin (σ i)) : ℝ) : ℂ) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool))

theorem measurable_numer {n : ℕ} (β R : ℝ) (φ : TestFn n) (Q : Finset Site) (ε : ℝ) : Measurable (numer β R φ Q ε) := by
  have hs : Measurable spin := measurable_of_finite _
  have ht : Measurable Real.tanh := field_tanh_continuous.measurable
  have h : Measurable (Function.uncurry fun (g : Site → ℝ) (σ : Site → Bool) =>
      Complex.exp ((∑ i ∈ Q, bOf β R * cellMass R φ i * spin (σ i) : ℝ) * Complex.I)
        * ((∏ i ∈ Q, (1 + Real.tanh (ε * g i) * spin (σ i)) : ℝ) : ℂ)) := by
    simp only [Function.uncurry_def]
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

/-- The mean of a character in the field on a window is the quotient of the numerator and `tiltMass`. -/
theorem integral_character_mul_tiltMass {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {n : ℕ} {R : ℝ}
    (φ : TestFn n) {Q : Finset Site} (hQ : cellRange R n ⊆ Q) (ε : ℝ) (g : Site → ℝ) (p : ℂ →L[ℝ] ℝ) :
    (∫ σ, p (Complex.exp (spinSum β R φ σ * Complex.I)) ∂(fieldState β (cutField Q fun x => ε * g x) : Measure (Site → Bool)))
        * tiltMass β Q (fun x => ε * g x) = p (numer β R φ Q ε g) := by
  have hexp : Continuous fun σ : Site → Bool => Complex.exp (spinSum β R φ σ * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_spinSum β R φ)).mul continuous_const)
  have hprod : Continuous fun σ : Site → Bool => ∏ i ∈ Q, (1 + Real.tanh (ε * g i) * spin (σ i)) :=
    continuous_finset_prod _ fun i _ => continuous_const.add (continuous_const.mul (continuous_spin_apply i))
  have hF : Continuous fun σ : Site → Bool => p (Complex.exp (spinSum β R φ σ * Complex.I)) := p.continuous.comp hexp
  rw [integral_mul_tiltMass hβ hplus Q (fun x => ε * g x) hF, numer]
  have hint : Integrable (fun σ : Site → Bool => Complex.exp (spinSum β R φ σ * Complex.I)
      * ((∏ i ∈ Q, (1 + Real.tanh (ε * g i) * spin (σ i)) : ℝ) : ℂ)) (fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hexp.mul (Complex.continuous_ofReal.comp hprod)).continuousOn
    exact Integrable.of_bound (hexp.mul (Complex.continuous_ofReal.comp hprod)).aestronglyMeasurable M
      (Eventually.of_forall fun σ => hM σ trivial)
  simp only [← spinSum_eq β R φ hQ]
  rw [← p.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have h1 : ∀ (z : ℂ) (P : ℝ), p (z * (P : ℂ)) = p z * P := fun z P => by
    rw [mul_comm z, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  simp only [h1]

/-- A real mean `E |X| ≤ b` with the integrability. -/
def MeanLe {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (b : ℝ) : Prop := Integrable X P ∧ ∫ ω, X ω ∂P ≤ b

theorem MeanLe.mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {b b' : ℝ} (h : MeanLe P X b) (hb : b ≤ b') :
    MeanLe P X b' := ⟨h.1, h.2.trans hb⟩

theorem MeanLe.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {b c : ℝ} (hX : MeanLe P X b) (hY : MeanLe P Y c) :
    MeanLe P (fun ω => X ω + Y ω) (b + c) :=
  ⟨hX.1.add hY.1, (integral_add hX.1 hY.1).le.trans (add_le_add hX.2 hY.2)⟩

theorem MeanLe.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {b c : ℝ} (hX : MeanLe P X b) (hc : 0 ≤ c) :
    MeanLe P (fun ω => c * X ω) (c * b) :=
  ⟨hX.1.const_mul c, (integral_const_mul c _).le.trans (mul_le_mul_of_nonneg_left hX.2 hc)⟩

theorem meanLe_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (b : ℝ) : MeanLe P (fun _ => b) b :=
  ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩

/-- **The two step polynomials are close to the numerator and to the denominator.** -/
theorem exists_step_close {β Δ e K : ℝ} (hA : CriticalBounds β e K) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) {n L : ℕ} (φ : TestFn n)
    {T : ℝ} {θ : ℝ} (hθ : 0 < θ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ c : Finset Site → ℝ, ∀ᶠ R : ℝ in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ ε : ℝ, |ε| ≤ T * strength β R →
      MeanLe (fieldLaw ν) (fun g => ‖numer β R φ (window L R) ε g
          - boxPoly (boxes L m) c (fun a => ∑ i ∈ boxSites m R a, Real.tanh (ε * g i) / bOf β R)
            fun a => ∑ i ∈ boxSites m R a, cellMass R φ i‖) θ ∧
      MeanLe (fieldLaw ν) (fun g => ‖(tiltMass β (window L R) (fun x => ε * g x) : ℂ)
          - boxPoly (boxes L m) c (fun a => ∑ i ∈ boxSites m R a, Real.tanh (ε * g i) / bOf β R) fun _ => 0‖) θ := by
  have hβ := hA.nonneg
  have hφ1 : 0 ≤ ∫ x, |φ x| := integral_nonneg fun x => abs_nonneg _
  have hφ2 : 0 ≤ ∫ x, φ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  set D : ℝ := ∫ x, φ x ^ 2 with hD
  set c₀ : ℝ := √(T ^ 2 + 1) with hc₀
  have hc₀1 : 1 ≤ c₀ := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg T])
  have hc₀2 : c₀ ^ 2 - 1 = T ^ 2 := by rw [hc₀, Real.sq_sqrt (by positivity)]; ring
  set y : Fin 2 → Fin 3 → ℝ := ![fun _ => 0, fun _ => 1] with hy
  have hy01 : y 0 ≠ y 1 := fun h => by
    have h1 := congrFun h 0
    simp [hy] at h1
  set δ : ℝ := (θ / 2) ^ 2 * Real.exp (-D) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨m, hm, hstep⟩ := stepApprox_pow_mul hA hpair hratio hmom hy01 L hc₀1 δ hδ0
  obtain ⟨d, hd⟩ := hstep m le_rfl
  refine ⟨m, hm, fun S => d S / c₀ ^ S.card, ?_⟩
  -- the error of the expansion of the exponential
  have herr : Tendsto (fun R : ℝ => Real.exp (2 * (bOf β R ^ 2 * (D * (R ^ 3)⁻¹))
      + T * √(bOf β R ^ 2 * strength β R ^ 2) * ∫ x, |φ x|) - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => bOf β R ^ 2 * (D * (R ^ 3)⁻¹)) atTop (𝓝 0) := by
      have h2 := ((tendsto_strength hβ hA.toAvgBounds).pow 2).const_mul D
      rw [zero_pow two_ne_zero, mul_zero] at h2
      refine h2.congr' ((eventually_ge_atTop 0).mono fun R hR => ?_)
      rw [strength_sq β hR]
      ring
    have h2 := (tendsto_bOf_strength_sq hβ hpair hratio).sqrt
    rw [Real.sqrt_zero] at h2
    have h3 := (h1.const_mul 2).add ((h2.const_mul T).mul_const (∫ x, |φ x|))
    simp only [mul_zero, zero_mul, add_zero] at h3
    have h4 := (Real.continuous_exp.tendsto _).comp h3
    rw [Real.exp_zero] at h4
    simpa using h4.sub_const 1
  filter_upwards [hd, eventually_ge_atTop 1, herr.eventually (ge_mem_nhds (half_pos hθ))] with R hdR hR herrR
  intro ν _ hsymm hint hvar ε hε
  have hR0 : 0 < R := by linarith
  have hb := bOf_pos hβ hR
  have hcen := isCentred_tanh_div ν hsymm ε (bOf β R)
  have hv := integral_tanh_div_sq_le hβ ν hint hvar hR hε
  rw [← hc₀2] at hv
  have hc₀0 : c₀ ≠ 0 := by linarith
  have hsum : ∑ S ∈ (window L R).powerset, (c₀ ^ S.card * markKernel β (bOf β R) (markSites y R) ∅ S
      - c₀ ^ S.card * stepKernel L m (fun S => d S / c₀ ^ S.card) R S) ^ 2 * ((R ^ 3)⁻¹) ^ S.card ≤ δ := by
    simp only [stepKernel_div_pow hc₀0]
    exact hdR
  have hroot : ∀ D' : ℝ, D' ≤ D → √(Real.exp D' * δ) ≤ θ / 2 := fun D' hD' => by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc Real.exp D' * δ ≤ Real.exp D * δ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hD') hδ0.le
      _ = (θ / 2) ^ 2 * (Real.exp D * Real.exp (-D)) := by rw [hδ]; ring
      _ = (θ / 2) ^ 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hr : 0 < (R ^ 3)⁻¹ := by positivity
  constructor
  · -- the numerator
    have hm1 : ∫ x, |Real.tanh (ε * x)| ∂ν ≤ |ε| := by
      have hx : Integrable (fun x : ℝ => |x|) ν :=
        (((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint).integrable (by norm_num)).abs
      have h1 : ∫ x, |x| ∂ν ≤ 1 := by
        have h2 : ∫ x, |x| ∂ν ≤ ∫ x, (1 / 2 + 1 / 2 * x ^ 2) ∂ν :=
          integral_mono hx ((integrable_const _).add (hint.const_mul _)) fun x => by
            simp only
            nlinarith [sq_nonneg (|x| - 1), sq_abs x]
        rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, hvar] at h2
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at h2
        linarith
      calc ∫ x, |Real.tanh (ε * x)| ∂ν ≤ ∫ x, |ε| * |x| ∂ν :=
            integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (hx.const_mul _) (Eventually.of_forall fun x => by
              simp only
              rw [← abs_mul]
              exact field_tanh_abs _)
        _ = |ε| * ∫ x, |x| ∂ν := integral_const_mul _ _
        _ ≤ |ε| := mul_le_of_le_one_right (abs_nonneg _) h1
    have hcen1 : IsCentred ν fun x => Real.tanh (ε * x) := by simpa only [div_one] using isCentred_tanh_div ν hsymm ε 1
    obtain ⟨n1, n2⟩ := integral_norm_numerator_sub_le (β := β) hb.ne' (markSites y R) hcen1 (fun x => (Real.abs_tanh_lt_one _).le)
      hm1 (window L R) (cellMass R φ)
    obtain ⟨s1, s2⟩ := integral_norm_cmultilinear_sub_le hcen (window L R) (markKernel β (bOf β R) (markSites y R) ∅)
      (stepKernel L m (fun S => d S / c₀ ^ S.card) R) (cellMass R φ) hc₀1 hr hv (sum_cellMass_sq_le hR0 φ _) hsum
    have hexpo : ∑ i ∈ window L R, (2 * (bOf β R * cellMass R φ i) ^ 2 + |bOf β R * cellMass R φ i| * |ε|)
        ≤ 2 * (bOf β R ^ 2 * (D * (R ^ 3)⁻¹)) + T * √(bOf β R ^ 2 * strength β R ^ 2) * ∫ x, |φ x| := by
      have h1 : ∑ i ∈ window L R, (2 * (bOf β R * cellMass R φ i) ^ 2 + |bOf β R * cellMass R φ i| * |ε|)
          = 2 * (bOf β R ^ 2 * ∑ i ∈ window L R, cellMass R φ i ^ 2) + bOf β R * |ε| * ∑ i ∈ window L R, |cellMass R φ i| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by ring
        · exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos hb]; ring
      rw [h1]
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_cellMass_sq_le hR0 φ _) (sq_nonneg _)) (by norm_num)
      · have h2 : √(bOf β R ^ 2 * strength β R ^ 2) = bOf β R * strength β R := by
          rw [← mul_pow]
          exact Real.sqrt_sq (mul_nonneg hb.le (strength_nonneg β hR0.le))
        have h3 : bOf β R * |ε| ≤ T * √(bOf β R ^ 2 * strength β R ^ 2) := by
          rw [h2]
          calc bOf β R * |ε| ≤ bOf β R * (T * strength β R) := mul_le_mul_of_nonneg_left hε hb.le
            _ = _ := by ring
        exact mul_le_mul h3 (sum_abs_cellMass_le φ _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
          ((mul_nonneg hb.le (abs_nonneg _)).trans h3)
    have hn3 := n2.trans ((sub_le_sub_right (Real.exp_le_exp.mpr hexpo) 1).trans herrR)
    have hs3 := s2.trans (hroot D le_rfl)
    have hpt : ∀ g : Site → ℝ, ‖numer β R φ (window L R) ε g
          - boxPoly (boxes L m) (fun S => d S / c₀ ^ S.card) (fun a => ∑ i ∈ boxSites m R a, Real.tanh (ε * g i) / bOf β R)
            fun a => ∑ i ∈ boxSites m R a, cellMass R φ i‖
        ≤ ‖numer β R φ (window L R) ε g - cmultilinear (window L R).powerset (markKernel β (bOf β R) (markSites y R) ∅)
              fun i => ((Real.tanh (ε * g i) / bOf β R : ℝ) : ℂ) + (cellMass R φ i : ℂ) * Complex.I‖
          + ‖(cmultilinear (window L R).powerset (markKernel β (bOf β R) (markSites y R) ∅)
              fun i => ((Real.tanh (ε * g i) / bOf β R : ℝ) : ℂ) + (cellMass R φ i : ℂ) * Complex.I)
            - cmultilinear (window L R).powerset (stepKernel L m (fun S => d S / c₀ ^ S.card) R)
              fun i => ((Real.tanh (ε * g i) / bOf β R : ℝ) : ℂ) + (cellMass R φ i : ℂ) * Complex.I‖ := fun g => by
      rw [cmultilinear_eq_boxPoly hm hR0]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hI := n1.add s1
    refine ⟨hI.mono' ?_ (Eventually.of_forall fun g => ?_), ?_⟩
    · have h1 : AEStronglyMeasurable (fun g : Site → ℝ => numer β R φ (window L R) ε g) (fieldLaw ν) :=
        (measurable_numer β R φ (window L R) ε).aestronglyMeasurable
      have h2 := (measurable_cmultilinear hcen.measurable (window L R).powerset (stepKernel L m (fun S => d S / c₀ ^ S.card) R)
        (cellMass R φ)).aestronglyMeasurable (μ := fieldLaw ν)
      simp only [cmultilinear_eq_boxPoly hm hR0] at h2
      exact (h1.sub h2).norm
    · rw [norm_norm]
      exact hpt g
    · refine (integral_mono_of_nonneg (Eventually.of_forall fun g => norm_nonneg _) hI (Eventually.of_forall hpt)).trans ?_
      have h1 := integral_add n1 s1
      refine h1.le.trans ?_
      linarith
  · -- the denominator
    obtain ⟨s1, s2⟩ := integral_norm_cmultilinear_sub_le hcen (window L R) (markKernel β (bOf β R) (markSites y R) ∅)
      (stepKernel L m (fun S => d S / c₀ ^ S.card) R) (fun _ => 0) (D := D) hc₀1 hr hv (by
        simp only [zero_pow two_ne_zero, Finset.sum_const_zero]
        exact mul_nonneg hφ2 hr.le) hsum
    have hs3 := s2.trans (hroot D le_rfl)
    have heq : ∀ g : Site → ℝ, (tiltMass β (window L R) (fun x => ε * g x) : ℂ)
          - boxPoly (boxes L m) (fun S => d S / c₀ ^ S.card) (fun a => ∑ i ∈ boxSites m R a, Real.tanh (ε * g i) / bOf β R) (fun _ => 0)
        = (cmultilinear (window L R).powerset (markKernel β (bOf β R) (markSites y R) ∅)
              fun i => ((Real.tanh (ε * g i) / bOf β R : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)
            - cmultilinear (window L R).powerset (stepKernel L m (fun S => d S / c₀ ^ S.card) R)
              fun i => ((Real.tanh (ε * g i) / bOf β R : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := fun g => by
      have h1 : (cmultilinear (window L R).powerset (stepKernel L m (fun S => d S / c₀ ^ S.card) R)
              fun i => ((Real.tanh (ε * g i) / bOf β R : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)
          = boxPoly (boxes L m) (fun S => d S / c₀ ^ S.card) (fun a => ∑ i ∈ boxSites m R a, Real.tanh (ε * g i) / bOf β R) fun _ => 0 := by
        rw [cmultilinear_eq_boxPoly hm hR0 _ (fun i => Real.tanh (ε * g i) / bOf β R) fun _ => 0]
        simp only [Finset.sum_const_zero]
      have h2 : (cmultilinear (window L R).powerset (markKernel β (bOf β R) (markSites y R) ∅)
              fun i => ((Real.tanh (ε * g i) / bOf β R : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)
          = (tiltMass β (window L R) (fun x => ε * g x) : ℂ) := by
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        rw [cmultilinear_ofReal, multilinear_empty_eq_tiltMass hβ hplus hb.ne' (markSites y R) (window L R) fun x => ε * g x]
      rw [h1, h2]
    simp only [heq]
    exact ⟨s1, by linarith⟩

end RandomFieldIsing
