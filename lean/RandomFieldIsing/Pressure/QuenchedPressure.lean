-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Pressure.InfiniteVolume
public import RandomFieldIsing.Pressure.ExpMoment

/-!
# The quenched pressure

For a symmetric law with a second moment the mean over the fields of the logarithm of the partition function of the free
cubes, divided by the number of sites, converges.  The limit is the pressure without field, plus the mean of
`log cosh (ε g)`, minus `pressureGap β ν ε` (`exists_quenched_pressure`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

theorem pressureGap_zero (β : ℝ) (ν : Measure ℝ) : pressureGap β ν 0 = 0 := by
  have h : ∀ m, gain ν 0 m = 0 := fun m => by simp [gain]
  simp only [pressureGap, holeAverage, h, integral_zero, intervalIntegral.integral_zero, mul_zero]

/-- A function of one field is integrable, and its mean is the mean under the law of the field. -/
theorem integral_eval_field (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Site) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable f ν) :
    Integrable (fun g : Site → ℝ => f (g i)) (fieldLaw ν) ∧ ∫ g, f (g i) ∂fieldLaw ν = ∫ x, f x ∂ν := by
  have hmp : MeasurePreserving (Function.eval i) (fieldLaw ν) ν := measurePreserving_eval_infinitePi (fun _ : Site => ν) i
  refine ⟨hmp.integrable_comp_of_integrable hi, ?_⟩
  have h := integral_map (μ := fieldLaw ν) (φ := Function.eval i) (f := f) hmp.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [hmp.map_eq] at h
  exact h.symm

/-- **The quenched pressure** exists. -/
theorem exists_quenched_pressure {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) :
    ∃ p₀ : ℝ, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν → ∀ ε : ℝ,
      (∀ n : ℕ, Integrable (fun g : Site → ℝ =>
        Real.log (partitionFn (fun u v : cube n => coupling β u v) fun u : cube n => ε * g u)) (fieldLaw ν)) ∧
      Tendsto (fun n : ℕ => (∫ g, Real.log (partitionFn (fun u v : cube n => coupling β u v) fun u : cube n => ε * g u)
        ∂fieldLaw ν) / (cube n).card) atTop
        (𝓝 (p₀ + ∫ x, Real.log (Real.cosh (ε * x)) ∂ν - pressureGap β ν ε)) := by
  obtain ⟨P, hP⟩ := exists_pressure hβ hplus
  refine ⟨P 0, fun ν _ hsymm h2 ε => ?_⟩
  have hmul : Measurable fun g : Site → ℝ => fun x => ε * g x :=
    measurable_pi_iff.mpr fun x => measurable_const.mul (measurable_pi_apply x)
  have hone := fun i : Site => integral_eval_field ν i (measurable_log_cosh ε) (integrable_log_cosh h2 ε)
  have hsum : ∀ n : ℕ, Integrable (fun g : Site → ℝ => ∑ i ∈ cube n, Real.log (Real.cosh (ε * g i))) (fieldLaw ν) := fun n =>
    integrable_finset_sum _ fun i _ => (hone i).1
  have hlog : ∀ n : ℕ, Integrable (fun g : Site → ℝ => Real.log (boxMass β (cube n) (cube n) fun x => ε * g x)) (fieldLaw ν) :=
    fun n => by
      obtain ⟨M, hM⟩ := exists_log_boxMass_bound hβ (cube n) (Finset.Subset.refl (cube n))
      exact Integrable.of_bound
        (Real.measurable_log.comp ((continuous_boxMass β (cube n) (cube n)).measurable.comp hmul)).aestronglyMeasurable M
        (Eventually.of_forall fun g => hM _)
  have heq : ∀ (n : ℕ) (g : Site → ℝ),
      Real.log (partitionFn (fun u v : cube n => coupling β u v) fun u : cube n => ε * g u)
        = Real.log (partitionFn (fun u v : cube n => coupling β u v) fun _ => 0)
          + ∑ i ∈ cube n, Real.log (Real.cosh (ε * g i)) + Real.log (boxMass β (cube n) (cube n) fun x => ε * g x) :=
    fun n g => log_partitionFn_eq β (cube n) fun x => ε * g x
  simp only [heq]
  refine ⟨fun n => ((integrable_const _).add (hsum n)).add (hlog n), ?_⟩
  have hlim := ((hP 0).add_const (∫ x, Real.log (Real.cosh (ε * x)) ∂ν)).sub (tendsto_neg_log_boxMass hβ hplus ν hsymm ε)
  refine hlim.congr fun n => ?_
  have hN := card_cube_pos n
  have h1 : ∫ g : Site → ℝ, ∑ i ∈ cube n, Real.log (Real.cosh (ε * g i)) ∂fieldLaw ν
      = (cube n).card * ∫ x, Real.log (Real.cosh (ε * x)) ∂ν := by
    rw [integral_finset_sum _ fun i _ => (hone i).1, Finset.sum_congr rfl fun i _ => (hone i).2, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∫ g : Site → ℝ, (Real.log (partitionFn (fun u v : cube n => coupling β u v) fun _ => 0)
          + ∑ i ∈ cube n, Real.log (Real.cosh (ε * g i)) + Real.log (boxMass β (cube n) (cube n) fun x => ε * g x)) ∂fieldLaw ν
      = Real.log (partitionFn (fun u v : cube n => coupling β u v) fun _ => 0)
        + (cube n).card * (∫ x, Real.log (Real.cosh (ε * x)) ∂ν)
        + ∫ g, Real.log (boxMass β (cube n) (cube n) fun x => ε * g x) ∂fieldLaw ν := by
    have h3 : Integrable (fun g : Site → ℝ => Real.log (partitionFn (fun u v : cube n => coupling β u v) fun _ => 0)
        + ∑ i ∈ cube n, Real.log (Real.cosh (ε * g i))) (fieldLaw ν) := (integrable_const _).add (hsum n)
    rw [integral_add h3 (hlog n), integral_add (integrable_const _) (hsum n), h1,
      integral_const, probReal_univ, one_smul]
  rw [h2, pressureBox]
  field_simp
  ring

end RandomFieldIsing
