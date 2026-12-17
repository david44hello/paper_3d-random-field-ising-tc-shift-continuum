-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pressure from the thinned overlap

The rescaling of the spin normalization, followed by dominated convergence
in the thinning probability, fixes the coefficient in the pressure limit.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace RandomFieldIsing

/-- Change the normalization of the overlap from the thinned scale to the original one. -/
theorem thinned_overlap_rescale {ι : Type*} {l : Filter ι} {s Δ q : ℝ}
    {ratio overlap : ι → ℝ} (hs : 0 < s)
    (hratio : Tendsto ratio l (𝓝 (s ^ (-Δ / (3 - 2 * Δ)))))
    (hoverlap : Tendsto overlap l (𝓝 q)) :
    Tendsto (fun R => (ratio R)⁻¹ ^ 2 * overlap R) l
      (𝓝 (s ^ (2 * Δ / (3 - 2 * Δ)) * q)) := by
  have h := ((hratio.inv₀ (Real.rpow_pos_of_pos hs _).ne').pow 2).mul hoverlap
  have heq : ((s ^ (-Δ / (3 - 2 * Δ)))⁻¹ : ℝ) ^ 2 = s ^ (2 * Δ / (3 - 2 * Δ)) := by
    rw [← Real.rpow_neg hs.le, ← Real.rpow_mul_natCast hs.le]
    congr 1
    push_cast
    ring
  rw [heq] at h
  exact h

/-- The power integral in the site-thinning interpolation. -/
theorem thinning_power_integral {Δ : ℝ} (hlo : 0 < Δ) (hhi : Δ < 3 / 2) (q : ℝ) :
    (1 / 2 : ℝ) * (∫ s in Ioc (0 : ℝ) 1, s ^ (2 * Δ / (3 - 2 * Δ)) * q) =
      (3 - 2 * Δ) / 6 * q := by
  have hden : 0 < 3 - 2 * Δ := by linarith
  have he : 0 < 2 * Δ / (3 - 2 * Δ) := div_pos (by linarith) hden
  have he' : 0 < 2 * Δ / (3 - 2 * Δ) + 1 := by linarith
  rw [integral_mul_const, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow he'.ne', sub_zero]
  field_simp
  ring

/-- For any family of uniformly bounded thinned overlaps with the indicated pointwise
limit on `(0,1]`, the averaged overlap has the exact pressure coefficient. -/
theorem thinning_integral_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Δ q C : ℝ} {F : ι → ℝ → ℝ} (hlo : 0 < Δ) (hhi : Δ < 3 / 2)
    (hmeas : ∀ᶠ R in l, AEStronglyMeasurable (F R) (volume.restrict (Ioc 0 1)))
    (hbound : ∀ᶠ R in l, ∀ s ∈ Ioc (0 : ℝ) 1, |F R s| ≤ C)
    (hlim : ∀ s ∈ Ioc (0 : ℝ) 1, Tendsto (fun R => F R s) l
      (𝓝 (s ^ (2 * Δ / (3 - 2 * Δ)) * q))) :
    Tendsto (fun R => (1 / 2 : ℝ) * ∫ s in Ioc (0 : ℝ) 1, F R s) l
      (𝓝 ((3 - 2 * Δ) / 6 * q)) := by
  rw [← thinning_power_integral hlo hhi q]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun _ => C) hmeas ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_)
  · filter_upwards [hbound] with R hR
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [Real.norm_eq_abs] using hR s hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hlim s hs


theorem thm_5_6_pressure_limit_proof {P b e v w : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {Δ q C K : ℝ}
    (hΔ0 : 0 < Δ) (hΔ : Δ < 3 / 2) (_hC : 0 ≤ C) (hmeas : ∀ R, Measurable (a R))
    (hlow : ∀ᶠ R in atTop, 1 / 2 * ∫ s in (0 : ℝ)..1, R ^ 3 * v R * a R s ≤ P R)
    (hup : ∀ᶠ R in atTop, P R ≤ 1 / 2 * ∫ s in (0 : ℝ)..1, R ^ 3 * (v R + C * w R) * a R s)
    (heps : ∀ᶠ R in atTop, R ^ 3 * e R ^ 2 = b R ^ 2)
    (hv : Tendsto (fun R => v R / e R ^ 2) atTop (𝓝 1))
    (hw : Tendsto (fun R => w R / e R ^ 2) atTop (𝓝 0))
    (hlim : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun R => b R ^ 2 * a R s) atTop (𝓝 (s ^ (2 * Δ / (3 - 2 * Δ)) * q)))
    (hbd : ∀ᶠ R in atTop, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b R ^ 2 * a R s ∧ b R ^ 2 * a R s ≤ K) :
    Tendsto P atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) := by
  have hmain : Tendsto (fun R => (1 / 2 : ℝ) * ∫ s in Ioc (0 : ℝ) 1, b R ^ 2 * a R s)
      atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) := by
    refine thinning_integral_limit (C := K) (F := fun R s => b R ^ 2 * a R s)
      hΔ0 hΔ (.of_forall fun R => (measurable_const.mul (hmeas R)).aestronglyMeasurable)
      ?_ hlim
    filter_upwards [hbd] with R hR s hs
    obtain ⟨hl, hu⟩ := hR s ⟨hs.1.le, hs.2⟩
    rwa [abs_of_nonneg hl]
  have scale (f : ℝ → ℝ) (hf : Tendsto (fun R => f R / e R ^ 2) atTop (𝓝 1)) :
      Tendsto (fun R => (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, R ^ 3 * f R * a R s) atTop
        (𝓝 ((3 - 2 * Δ) / 6 * q)) := by
    have h := hf.mul hmain
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [heps, hf.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with R hR hpos
    have hne : e R ≠ 0 := by
      intro hz
      change 0 < f R / e R ^ 2 at hpos
      simp [hz] at hpos
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_const_mul, integral_const_mul, ← hR]
    field_simp
  have hsum : Tendsto (fun R => (v R + C * w R) / e R ^ 2) atTop (𝓝 1) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using hv.add (hw.const_mul C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (scale v hv)
    (scale (fun R => v R + C * w R) hsum) hlow hup


end RandomFieldIsing
