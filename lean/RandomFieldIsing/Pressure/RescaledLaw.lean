-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Pressure.InfiniteVolume
public import RandomFieldIsing.Amplitude.CutoffLimits

/-!
# A thinned law with variance one

If a field with the law `ν` is kept with probability `s`, its variance is `s`.  Divided by `√s` it is again symmetric with
variance one (`isNoiseLaw_thinNoise`).  So thinning at the strength `ε` is a symmetric law of variance one at the strength
`√s ε` (`holeAverage_sq_eq`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- Multiplying all fields by `c` changes the law of each of them. -/
theorem integral_scale_fields (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (c : ℝ) {H : (Site → ℝ) → ℝ} (hH : Measurable H) :
    ∫ g, H g ∂fieldLaw (ρ.map fun x => c * x) = ∫ g, H (fun z => c * g z) ∂fieldLaw ρ := by
  have hc : Measurable fun x : ℝ => c * x := measurable_const.mul measurable_id'
  haveI : IsProbabilityMeasure (ρ.map fun x => c * x) := inferInstance
  have hmeas : Measurable fun (g : Site → ℝ) (z : Site) => c * g z :=
    measurable_pi_iff.mpr fun z => measurable_const.mul (measurable_pi_apply z)
  have hmap : (fieldLaw ρ).map (fun (g : Site → ℝ) (z : Site) => c * g z) = fieldLaw (ρ.map fun x => c * x) := by
    refine Measure.eq_infinitePi (μ := fun _ : Site => ρ.map fun x => c * x) fun s t ht => ?_
    rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
    have hpre : (fun (g : Site → ℝ) (z : Site) => c * g z) ⁻¹' (Set.pi s t)
        = Set.pi (s : Set Site) fun j => (fun x : ℝ => c * x) ⁻¹' t j := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi]
    rw [hpre, fieldLaw, Measure.infinitePi_pi _ fun j _ => hc (ht j)]
    exact Finset.prod_congr rfl fun j _ => (Measure.map_apply hc (ht j)).symm
  rw [← hmap, integral_map hmeas.aemeasurable hH.aestronglyMeasurable]

/-- The law of a field that is kept with probability `s`, divided by `√s`. -/
noncomputable def thinNoise (ν : Measure ℝ) (s : ℝ) : Measure ℝ := (thinLaw ν s).map fun x => (√s)⁻¹ * x

theorem isNoiseLaw_thinNoise {ν : Measure ℝ} (hν : IsNoiseLaw ν) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsNoiseLaw (thinNoise ν s) := by
  haveI := hν.prob
  have hc : Measurable fun x : ℝ => (√s)⁻¹ * x := measurable_const.mul measurable_id'
  have hsq : ∀ x : ℝ, ((√s)⁻¹ * x) ^ 2 = s⁻¹ * x ^ 2 := fun x => by
    rw [mul_pow, inv_pow, Real.sq_sqrt hs0.le]
  have hint : Integrable (fun x : ℝ => ((√s)⁻¹ * x) ^ 2) ν := by
    simp only [hsq]
    exact hν.square.const_mul _
  refine ⟨inferInstanceAs (IsProbabilityMeasure ((thinLaw ν s).map fun x => (√s)⁻¹ * x)), ?_, ?_, ?_⟩
  · have h1 : (thinLaw ν s).map (fun x => -x) = thinLaw ν s := by
      rw [thinLaw, Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul, Measure.map_dirac' measurable_neg,
        neg_zero, hν.symm] <;> exact measurable_neg.aemeasurable
    rw [thinNoise, Measure.map_map measurable_neg hc]
    conv_rhs => rw [← h1, Measure.map_map hc measurable_neg]
    congr 1
    funext x
    simp
  · exact (integrable_map_measure (measurable_id'.pow_const 2).aestronglyMeasurable hc.aemeasurable).mpr
      (integrable_thinLaw s hint)
  · rw [thinNoise, integral_map hc.aemeasurable (measurable_id'.pow_const 2).aestronglyMeasurable, integral_thinLaw s hint]
    simp only [hsq]
    rw [integral_const_mul, hν.variance, unitPart_of_mem hs0.le hs1]
    field_simp
    ring

/-- The field `ε g` with a zero at `0` has the amplitude zero there. -/
theorem holeField_eq_mixedField (ε : ℝ) (g : Site → ℝ) :
    holeField ε 0 g = mixedField 0 (fun x => if x = 0 then 0 else ε) g := by
  funext x
  by_cases hx : x = 0
  · subst hx
    rw [holeField_self]
    simp [mixedField]
  · rw [holeField_of_ne ε hx]
    simp [mixedField, hx]

/-- **Thinning is a smaller strength** and another symmetric law of variance one. -/
theorem holeAverage_sq_eq {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {s : ℝ} (hs0 : 0 < s) (ε : ℝ) :
    holeAverage β ν ε (fun m => m ^ 2) s = ∫ g, siteMean β (holeField (√s * ε) 0 g) 0 ^ 2 ∂fieldLaw (thinNoise ν s) := by
  have hs : √s ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
  have hm : Measurable fun g : Site → ℝ => siteMean β (holeField (√s * ε) 0 g) 0 ^ 2 :=
    ((measurable_siteMean hβ hplus 0).comp (measurable_holeField _ 0)).pow_const 2
  rw [thinNoise, integral_scale_fields _ _ hm, holeAverage]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have h : holeField (√s * ε) 0 (fun z => (√s)⁻¹ * g z) = holeField ε 0 g := by
    funext x
    by_cases hx : x = 0
    · subst hx
      rw [holeField_self, holeField_self]
    · rw [holeField_of_ne _ hx, holeField_of_ne _ hx]
      field_simp
  simp only [h]

end RandomFieldIsing
