-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Decay
public import RandomFieldIsing.Field.Existence
public import RandomFieldIsing.Field.Uniqueness

/-!
# From the mean influence to almost all fields
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The law of independent fields with a common law is invariant under translations. -/
theorem measurePreserving_shift_field (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : Site) :
    MeasurePreserving (fun (g : Site → ℝ) (y : Site) => g (x + y)) (fieldLaw ν) (fieldLaw ν) := by
  classical
  have hmeas : Measurable fun (g : Site → ℝ) (y : Site) => g (x + y) :=
    measurable_pi_iff.mpr fun y => measurable_pi_apply (x + y)
  refine ⟨hmeas, ?_⟩
  refine Measure.eq_infinitePi (μ := fun _ : Site => ν) fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
  have hpre : (fun (g : Site → ℝ) (y : Site) => g (x + y)) ⁻¹' (Set.pi s t)
      = Set.pi (s.image fun y => x + y : Finset Site) fun z => t (z - x) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.forall_mem_image, add_sub_cancel_left]
  rw [hpre, fieldLaw, Measure.infinitePi_pi _ fun j _ => ht _,
    Finset.prod_image fun a _ b _ h => add_left_cancel h]
  simp only [add_sub_cancel_left]

/-- If the mean influence decays exponentially, then for almost all fields the influence of a distant
boundary tends to zero around every site. -/
theorem ae_tendsto_influence {β ρ : ℝ} (hβ : 0 ≤ β) (ν : Measure ℝ) [IsProbabilityMeasure ν] {c C : ℝ}
    (hc : 0 < c) (hdecay : ∀ r : ℕ, 1 ≤ r →
      ∫ g, influence β (fun x => ρ * g x) r ∂fieldLaw ν ≤ C * Real.exp (-c * r)) :
    ∀ᵐ g ∂fieldLaw ν, ∀ x : Site,
      Tendsto (fun r => influence β (fun y => ρ * g (x + y)) r) atTop (𝓝 0) := by
  have hbase : ∀ᵐ g ∂fieldLaw ν, Tendsto (fun r => influence β (fun y => ρ * g y) r) atTop (𝓝 0) := by
    set f : ℕ → (Site → ℝ) → ℝ := fun r g => influence β (fun x => ρ * g x) (r + 1) with hf
    have hf0 : ∀ r g, 0 ≤ f r g := fun r g => (influence_antitone hβ _).1 (r + 1) (Nat.le_add_left 1 r)
    have hfint : ∀ r, Integrable (f r) (fieldLaw ν) := fun r => integrable_influence β ρ ν (r + 1)
    have hfm : ∀ r, Measurable (f r) := fun r => (continuous_influence β ρ (r + 1)).measurable
    have hq : Real.exp (-c) < 1 := by
      have h := Real.exp_lt_exp.mpr (show -c < 0 by linarith)
      rwa [Real.exp_zero] at h
    have hsum : Summable fun r => ∫ g, f r g ∂fieldLaw ν := by
      refine Summable.of_nonneg_of_le (fun r => integral_nonneg (hf0 r)) (fun r => hdecay (r + 1)
        (Nat.le_add_left 1 r)) ?_
      have h1 : (fun r : ℕ => C * Real.exp (-c * ((r + 1 : ℕ) : ℝ)))
          = fun r : ℕ => C * Real.exp (-c) * Real.exp (-c) ^ r := by
        funext r
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
      rw [h1]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _
    have hlin : ∫⁻ g, ∑' r, ENNReal.ofReal (f r g) ∂fieldLaw ν ≠ ⊤ := by
      rw [lintegral_tsum fun r => (hfm r).ennreal_ofReal.aemeasurable]
      have h1 : ∀ r, ∫⁻ g, ENNReal.ofReal (f r g) ∂fieldLaw ν = ENNReal.ofReal (∫ g, f r g ∂fieldLaw ν) :=
        fun r => (ofReal_integral_eq_lintegral_ofReal (hfint r) (Eventually.of_forall (hf0 r))).symm
      simp only [h1]
      exact hsum.tsum_ofReal_ne_top
    have hae := ae_lt_top (Measurable.ennreal_tsum fun r => (hfm r).ennreal_ofReal) hlin
    filter_upwards [hae] with g hg
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hg.ne)
    have h3 : (ENNReal.toReal ∘ fun r => ENNReal.ofReal (f r g)) = fun r => f r g :=
      funext fun r => ENNReal.toReal_ofReal (hf0 r g)
    rw [h3, ENNReal.toReal_zero] at h2
    exact (tendsto_add_atTop_iff_nat 1).mp h2
  exact ae_all_iff.mpr fun x => (measurePreserving_shift_field ν x).quasiMeasurePreserving.ae hbase

/-- If around every site the influence of a distant boundary tends to zero, there is exactly one
infinite-volume Gibbs measure. -/
theorem existsUnique_gibbs {β : ℝ} (hβ : 0 ≤ β) (g : Site → ℝ)
    (h : ∀ x : Site, Tendsto (fun r => influence β (fun y => g (x + y)) r) atTop (𝓝 0)) :
    ∃! μ, IsGibbsMeasure β g μ := by
  obtain ⟨μ, hμ⟩ := exists_gibbs β g
  exact ⟨μ, hμ, fun μ' hμ' => gibbs_unique hβ g h hμ' hμ⟩

end RandomFieldIsing
