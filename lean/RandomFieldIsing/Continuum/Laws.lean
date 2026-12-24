-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.Compact
public import RandomFieldIsing.Continuum.Continuous
public import RandomFieldIsing.Continuum.GraphLimit
public import RandomFieldIsing.Continuum.SupBound
public import RandomFieldIsing.Continuum.WhiteNoise

/-!
# Limits and tightness of the laws of the two fields

The laws of the disorder field `W_R` converge to one law on `H⁻²_loc(ℝ³)`, the law of white noise, for all laws of the fields with
mean zero and variance one.  The laws of the spin field `X_R` in a weak random field are tight in the mean over the random field.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal

namespace RandomFieldIsing

theorem continuous_disorderField (R : ℝ) : Continuous (disorderField R) :=
  (continuous_cellField R).comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))

/-- A law on `H⁻²_loc` is determined by its characteristic function. -/
theorem law_eq_of_charFun {q q' : ProbabilityMeasure LocalDual}
    (h : ∀ (n : ℕ) (φ : TestFn n), ∫ w, Complex.exp (w.eval n φ * Complex.I) ∂(q : Measure LocalDual)
      = ∫ w, Complex.exp (w.eval n φ * Complex.I) ∂(q' : Measure LocalDual)) : q = q' := by
  obtain ⟨n, φ, hsep⟩ := exists_separating_sequence
  have hint : ∀ (q : ProbabilityMeasure LocalDual) (a : ℕ),
      Integrable (fun w : LocalDual => Complex.exp (w.eval (n a) (φ a) * Complex.I)) (q : Measure LocalDual) := fun q a =>
    Integrable.of_bound (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (LocalDual.continuous_eval _ _)).mul
      continuous_const)).aestronglyMeasurable 1 (Eventually.of_forall fun w => (Complex.norm_exp_ofReal_mul_I _).le)
  have hre : ∀ (q : ProbabilityMeasure LocalDual) (a : ℕ), ∫ w, Real.cos (w.eval (n a) (φ a)) ∂(q : Measure LocalDual)
      = (∫ w, Complex.exp (w.eval (n a) (φ a) * Complex.I) ∂(q : Measure LocalDual)).re := fun q a => by
    have h1 := Complex.reCLM.integral_comp_comm (hint q a)
    rw [Complex.reCLM_apply] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun w => (Complex.exp_ofReal_mul_I_re _).symm)
  have him : ∀ (q : ProbabilityMeasure LocalDual) (a : ℕ), ∫ w, Real.sin (w.eval (n a) (φ a)) ∂(q : Measure LocalDual)
      = (∫ w, Complex.exp (w.eval (n a) (φ a) * Complex.I) ∂(q : Measure LocalDual)).im := fun q a => by
    have h1 := Complex.imCLM.integral_comp_comm (hint q a)
    rw [Complex.imCLM_apply] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun w => (Complex.exp_ofReal_mul_I_im _).symm)
  exact hsep q q' (fun a => by rw [hre, hre, h]) fun a => by rw [him, him, h]

/-- A compact set that carries most of the mass of the disorder field, for all laws of the fields and all scales. -/
theorem exists_compact_disorder {η : ℝ} (hη : 0 < η) : ∃ K : Set LocalDual, IsCompact K ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∫ x, x ∂ν = 0 → Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 →
      ∀ R : ℝ, 0 < R → fieldLaw ν {g | disorderField R g ∉ K} ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, h⟩ := exists_compact_of_second_moment exists_sup_le (fun _ => 1) hη
  refine ⟨K, hK, fun ν _ h0 h2 h1 R hR => h (fieldLaw ν) (disorderField R) (continuous_disorderField R).measurable fun n φ => ?_⟩
  rw [one_mul]
  exact lintegral_disorder_sq_le h0 h2 h1 φ hR

/-- **The laws of the disorder field converge to white noise.** -/
theorem exists_disorder_limit : ∃ W : ProbabilityMeasure LocalDual,
    (∀ (n : ℕ) (φ : TestFn n), ∫ w, Complex.exp (w.eval n φ * Complex.I) ∂(W : Measure LocalDual)
      = Complex.exp (-(∫ x, φ x ^ 2 : ℝ) / 2)) ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∫ x, x ∂ν = 0 → Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 →
      Tendsto (fun R : ℝ => (fieldLaw ν).toProbabilityMeasure.map (disorderField R)) atTop (𝓝 W) := by
  set S : Set (ProbabilityMeasure LocalDual) := {q | ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (R : ℝ), ∫ x, x ∂ν = 0 ∧
    Integrable (fun x => x ^ 2) ν ∧ ∫ x, x ^ 2 ∂ν = 1 ∧ 0 < R ∧ q = (fieldLaw ν).toProbabilityMeasure.map (disorderField R)} with hS
  have hmap : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (R : ℝ),
      (((fieldLaw ν).toProbabilityMeasure.map (disorderField R) : ProbabilityMeasure LocalDual) : Measure LocalDual)
        = (fieldLaw ν).map (disorderField R) := fun ν _ R => rfl
  have hcomp : IsCompact (closure S) := by
    refine isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_)
    obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | hε'
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hε', (ENNReal.ofReal_toReal hε').le⟩
    obtain ⟨K, hK, h⟩ := exists_compact_disorder hη
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨q, ⟨ν, hν, R, h0, h2, h1, hR, rfl⟩, rfl⟩
    rw [hmap, Measure.map_apply (continuous_disorderField R).measurable hK.isClosed.measurableSet.compl]
    exact (h ν h0 h2 h1 R hR).trans hηε
  -- the characteristic function of a limit point
  have hchar : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∫ x, x ∂ν = 0 → Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 →
      ∀ q : ProbabilityMeasure LocalDual,
        MapClusterPt q atTop (fun R : ℝ => (fieldLaw ν).toProbabilityMeasure.map (disorderField R)) →
        ∀ (n : ℕ) (φ : TestFn n), ∫ w, Complex.exp (w.eval n φ * Complex.I) ∂(q : Measure LocalDual)
          = Complex.exp (-(∫ x, φ x ^ 2 : ℝ) / 2) := fun ν _ h0 h2 h1 q hq n φ => by
    obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hq
    have hcont : Continuous fun w : LocalDual => Complex.exp (w.eval n φ * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (LocalDual.continuous_eval n φ)).mul continuous_const)
    let F : LocalDual →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup _ hcont 1 fun w =>
      (Complex.norm_exp_ofReal_mul_I _).le
    have h3 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim F
    have h4 := (tendsto_charFun_disorder h0 h2 h1 φ).mono_left hU
    refine tendsto_nhds_unique h3 (h4.congr fun R => ?_)
    rw [hmap, integral_map (continuous_disorderField R).measurable.aemeasurable F.continuous.aestronglyMeasurable]
    rfl
  have hevent : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∫ x, x ∂ν = 0 → Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 →
      ∀ᶠ R : ℝ in atTop, (fieldLaw ν).toProbabilityMeasure.map (disorderField R) ∈ closure S := fun ν hν h0 h2 h1 =>
    (eventually_gt_atTop 0).mono fun R hR => subset_closure ⟨ν, hν, R, h0, h2, h1, hR, rfl⟩
  -- one law of the fields gives the limit
  have g0 : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have g2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have g1 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x : ℝ => x) aemeasurable_id g0
    rw [← h]
    simpa using variance_id_gaussianReal (μ := 0) (v := 1)
  obtain ⟨W, -, hW⟩ := hcomp.exists_mapClusterPt (tendsto_principal.mpr (hevent (gaussianReal 0 1) g0 g2 g1))
  have hWchar := hchar (gaussianReal 0 1) g0 g2 g1 W hW
  refine ⟨W, hWchar, fun ν _ h0 h2 h1 => ?_⟩
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt (hevent ν h0 h2 h1) fun q _ hq => law_eq_of_charFun fun n φ => ?_
  rw [hchar ν h0 h2 h1 q hq n φ, hWchar n φ]

/-- The spin field as a function of the configuration. -/
noncomputable def scaledSpinField (β R : ℝ) (σ : Site → Bool) : LocalDual := cellField R fun i => bOf β R * spin (σ i)

theorem continuous_scaledSpinField (β R : ℝ) : Continuous (scaledSpinField β R) :=
  (continuous_cellField R).comp (continuous_pi fun i => continuous_const.mul (continuous_spin_apply i))

/-- **Tightness of the spin field**, in the mean over the random field. -/
theorem exists_compact_spin {β e K : ℝ} (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (T : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : Set LocalDual, IsCompact C ∧
      ∀ R : ℝ, 2 ≤ R → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν →
        ∫ x, x ^ 2 ∂ν = 1 → ∀ ε : ℝ, |ε| ≤ T * strength β R →
          ∫⁻ g : Site → ℝ, (((fieldState β fun x => ε * g x).map (scaledSpinField β R) : ProbabilityMeasure LocalDual) : Measure LocalDual) Cᶜ
            ∂fieldLaw ν ≤ ENNReal.ofReal η := by
  have hplus := hA.tendsto_plusMean
  choose A hAb using exists_spinSum_sq_le hA hplus hpair hratio T
  obtain ⟨C, hC, h⟩ := exists_compact_of_second_moment exists_sup_le A hη
  refine ⟨C, hC, fun R hR ν _ hsymm hint hvar ε hε => ?_⟩
  -- the law of the configuration, averaged over the fields
  have hcont : Continuous fun g : Site → ℝ => fieldState β fun x => ε * g x :=
    (continuous_fieldState hA.nonneg hplus).comp (continuous_pi fun x => continuous_const.mul (continuous_apply x))
  have hmeas : Measurable fun g : Site → ℝ => ((fieldState β fun x => ε * g x : ProbabilityMeasure (Site → Bool)) : Measure (Site → Bool)) := by
    have hpol : PolishSpace (Site → Bool) := ⟨⟩
    refine measurable_subtype_coe.comp (measurable_probabilityMeasure_of_lintegral fun f => ?_)
    have h1 : Continuous fun g : Site → ℝ => ∫⁻ σ, f σ ∂((fieldState β fun x => ε * g x : ProbabilityMeasure (Site → Bool)) : Measure (Site → Bool)) :=
      (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f).comp hcont
    exact h1.measurable
  set μ : Measure (Site → Bool) := (fieldLaw ν).bind fun g => ((fieldState β fun x => ε * g x : ProbabilityMeasure (Site → Bool)) : Measure (Site → Bool))
    with hμ
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [hμ, Measure.bind_apply MeasurableSet.univ hmeas.aemeasurable]
    simp⟩
  have hXm := (continuous_scaledSpinField β R).measurable
  have h2 := h μ (scaledSpinField β R) hXm fun n φ => by
    have hf : Measurable fun σ : Site → Bool => ENNReal.ofReal ((scaledSpinField β R σ).eval n φ ^ 2) :=
      (((LocalDual.continuous_eval n φ).comp (continuous_scaledSpinField β R)).pow 2).measurable.ennreal_ofReal
    rw [hμ, Measure.lintegral_bind hmeas.aemeasurable hf.aemeasurable]
    exact hAb n R hR ν hsymm hint hvar ε hε φ
  have hset : MeasurableSet {σ | scaledSpinField β R σ ∉ C} := hXm hC.isClosed.measurableSet.compl
  rw [hμ, Measure.bind_apply hset hmeas.aemeasurable] at h2
  refine le_trans (le_of_eq (lintegral_congr fun g => ?_)) h2
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hXm hC.isClosed.measurableSet.compl]
  rfl

end RandomFieldIsing
