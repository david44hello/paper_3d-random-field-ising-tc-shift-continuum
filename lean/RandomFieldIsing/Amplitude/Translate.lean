-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.CutoffLimits
public import RandomFieldIsing.Lattice.StateMap
public import RandomFieldIsing.Field.AlmostSure

/-!
# Translations and the association of the fields

The mean of a spin in a shifted field is the mean of the shifted spin.  Increasing functions of independent fields are
positively correlated (the inequality of Harris), so the mean over the fields of the product of two spin means is not
negative.  There is a symmetric law of variance one.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

theorem adjacent_add_left (a u v : Site) : Adjacent (a + u) (a + v) ↔ Adjacent u v := by
  simp only [Adjacent, Pi.add_apply, add_sub_add_left_eq_sub]

include hβ hplus

theorem siteMean_translate (k : Site → ℝ) (a x : Site) : siteMean β (fun z => k (a + z)) x = siteMean β k (a + x) := by
  have h := stateExpect_map hβ hplus (Equiv.addLeft a) (adjacent_add_left a) k (continuous_spin_apply (a + x))
  simp only [stateExpect, Equiv.coe_addLeft, Equiv.addLeft_symm, neg_add_cancel_left] at h
  exact h

theorem covar_translate (k : Site → ℝ) (a x y : Site) :
    covar β (fun z => k (a + z)) (fun σ => spin (σ x)) (fun σ => spin (σ y))
      = covar β k (fun σ => spin (σ (a + x))) fun σ => spin (σ (a + y)) := by
  have h := stateExpect_map hβ hplus (Equiv.addLeft a) (adjacent_add_left a) k
    (F := fun σ => spin (σ (a + x)) * spin (σ (a + y))) ((continuous_spin_apply (a + x)).mul (continuous_spin_apply (a + y)))
  simp only [stateExpect, Equiv.coe_addLeft, Equiv.addLeft_symm, neg_add_cancel_left] at h
  have h1 := siteMean_translate hβ hplus k a x
  have h2 := siteMean_translate hβ hplus k a y
  simp only [siteMean] at h1 h2
  rw [covar_eq β _ (continuous_spin_apply x) (continuous_spin_apply y), covar_eq β _ (continuous_spin_apply (a + x))
    (continuous_spin_apply (a + y))]
  simp only [stateExpect]
  rw [h, h1, h2]

omit hβ hplus in
/-- The mean over the fields does not change under translations. -/
theorem integral_shift_field (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : Site) {H : (Site → ℝ) → ℝ} (hH : Measurable H) :
    ∫ g, H (fun z => g (a + z)) ∂fieldLaw ν = ∫ g, H g ∂fieldLaw ν := by
  have hmp := measurePreserving_shift_field ν a
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hH.aestronglyMeasurable)).symm

/-- In infinite volume the mean of a spin does not decrease when the field is raised. -/
theorem siteMean_mono {k k' : Site → ℝ} (h : ∀ y, k y ≤ k' y) (x : Site) : siteMean β k x ≤ siteMean β k' x :=
  le_of_tendsto_of_tendsto' (tendsto_siteMean hβ hplus k x) (tendsto_siteMean hβ hplus k' x)
    fun n => boxExpect_mono_field hβ (cube n) (fun y _ => h y) (spin_monotone x)

end State

/-! ### The inequality of Harris -/

/-- Two increasing functions of one real variable are positively correlated. -/
theorem integral_mul_ge_of_monotone (ν : Measure ℝ) [IsProbabilityMeasure ν] {f h : ℝ → ℝ} (hf : Measurable f)
    (hh : Measurable h) {A B : ℝ} (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |h x| ≤ B) (hfm : Monotone f) (hhm : Monotone h) :
    (∫ x, f x ∂ν) * ∫ x, h x ∂ν ≤ ∫ x, f x * h x ∂ν := by
  have hfi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable A (Eventually.of_forall hA)
  have hhi : Integrable h ν := Integrable.of_bound hh.aestronglyMeasurable B (Eventually.of_forall hB)
  have hfh : Integrable (fun x => f x * h x) ν :=
    Integrable.of_bound (hf.mul hh).aestronglyMeasurable (A * B) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hA x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hA x)))
  -- the inequality for a fixed second variable
  have h1 : ∀ y, f y * ∫ x, h x ∂ν + h y * ∫ x, f x ∂ν ≤ f y * h y + ∫ x, f x * h x ∂ν := fun y => by
    have h2 : 0 ≤ ∫ x, (f y - f x) * (h y - h x) ∂ν := integral_nonneg fun x => by
      rcases le_total x y with hxy | hxy
      · exact mul_nonneg (sub_nonneg.mpr (hfm hxy)) (sub_nonneg.mpr (hhm hxy))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hfm hxy)) (sub_nonpos.mpr (hhm hxy))
    have h3 : ∀ x, (f y - f x) * (h y - h x) = 1 * (f x * h x) + (-f y) * h x + (-h y) * f x + f y * h y := fun x => by ring
    simp only [h3] at h2
    have i1 : Integrable (fun x => 1 * (f x * h x)) ν := hfh.const_mul 1
    have i2 : Integrable (fun x => (-f y) * h x) ν := hhi.const_mul _
    have i3 : Integrable (fun x => (-h y) * f x) ν := hfi.const_mul _
    have i12 : Integrable (fun x => 1 * (f x * h x) + (-f y) * h x) ν := i1.add i2
    have i123 : Integrable (fun x => 1 * (f x * h x) + (-f y) * h x + (-h y) * f x) ν := i12.add i3
    rw [integral_add i123 (integrable_const _), integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at h2
    linarith
  have i4 : Integrable (fun y => f y * ∫ x, h x ∂ν) ν := hfi.mul_const _
  have i5 : Integrable (fun y => h y * ∫ x, f x ∂ν) ν := hhi.mul_const _
  have i6 : Integrable (fun y => f y * ∫ x, h x ∂ν + h y * ∫ x, f x ∂ν) ν := i4.add i5
  have i7 : Integrable (fun y => f y * h y + ∫ x, f x * h x ∂ν) ν := hfh.add (integrable_const _)
  have h4 := integral_mono i6 i7 h1
  rw [integral_add i4 i5, integral_mul_const, integral_mul_const] at h4
  have h5 : ∫ y, (f y * h y + ∫ x, f x * h x ∂ν) ∂ν = 2 * ∫ x, f x * h x ∂ν := by
    rw [integral_add hfh (integrable_const _), integral_const, probReal_univ, one_smul]
    ring
  rw [h5] at h4
  linarith

theorem update_le_update_field {g g' : Site → ℝ} (h : g ≤ g') {i : Site} {s t : ℝ} (hst : s ≤ t) :
    Function.update g i s ≤ Function.update g' i t := fun x => by
  classical
  by_cases hx : x = i
  · subst hx
    rw [Function.update_self, Function.update_self]
    exact hst
  · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    exact h x

/-- **The inequality of Harris** for increasing functions of finitely many independent fields. -/
theorem harris (ν : Measure ℝ) [IsProbabilityMeasure ν] (Q : Finset Site) {f h : (Site → ℝ) → ℝ} (hf : Measurable f)
    (hh : Measurable h) {A B : ℝ} (hA : ∀ g, |f g| ≤ A) (hB : ∀ g, |h g| ≤ B) (hfm : Monotone f) (hhm : Monotone h)
    (hfQ : DependsOn f (Q : Set Site)) (hhQ : DependsOn h (Q : Set Site)) :
    (∫ g, f g ∂fieldLaw ν) * ∫ g, h g ∂fieldLaw ν ≤ ∫ g, f g * h g ∂fieldLaw ν := by
  classical
  induction Q using Finset.induction_on generalizing f h with
  | empty =>
    have h1 : ∀ g, f g = f 0 := fun g => hfQ fun x hx => absurd hx (by simp)
    have h2 : ∀ g, h g = h 0 := fun g => hhQ fun x hx => absurd hx (by simp)
    simp only [h1, h2, integral_const, probReal_univ, one_smul, le_refl]
  | insert i Q hi ih =>
    -- average over the field at `i`
    have hup : Measurable fun p : (Site → ℝ) × ℝ => Function.update p.1 i p.2 :=
      (measurePreserving_update_field ν i).measurable
    have key : ∀ {φ : (Site → ℝ) → ℝ} {M : ℝ}, Measurable φ → (∀ g, |φ g| ≤ M) → Monotone φ →
        DependsOn φ ((insert i Q : Finset Site) : Set Site) →
        (Measurable fun g => ∫ t, φ (Function.update g i t) ∂ν) ∧ (∀ g, |∫ t, φ (Function.update g i t) ∂ν| ≤ M) ∧
          (Monotone fun g => ∫ t, φ (Function.update g i t) ∂ν) ∧
          DependsOn (fun g => ∫ t, φ (Function.update g i t) ∂ν) (Q : Set Site) := by
      intro φ M hφ hM hmono hdep
      have hmeas : ∀ g : Site → ℝ, Measurable fun t => φ (Function.update g i t) := fun g =>
        hφ.comp (hup.comp (measurable_const.prodMk measurable_id))
      have hint : ∀ g : Site → ℝ, Integrable (fun t => φ (Function.update g i t)) ν := fun g =>
        Integrable.of_bound (hmeas g).aestronglyMeasurable M (Eventually.of_forall fun t => hM _)
      refine ⟨(hφ.comp hup).stronglyMeasurable.integral_prod_right'.measurable, fun g => ?_, fun g g' hg => ?_, fun g g' hg => ?_⟩
      · refine (abs_integral_le_integral_abs).trans ((integral_mono (hint g).abs (integrable_const M) fun t => hM _).trans ?_)
        rw [integral_const, probReal_univ, one_smul]
      · exact integral_mono (hint g) (hint g') fun t => hmono (update_le_update_field hg le_rfl)
      · refine integral_congr_ae (Eventually.of_forall fun t => hdep fun x hx => ?_)
        by_cases hxi : x = i
        · subst hxi
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hxi, Function.update_of_ne hxi]
          exact hg x (Finset.mem_coe.mpr ((Finset.mem_insert.mp (Finset.mem_coe.mp hx)).resolve_left hxi))
    obtain ⟨f1, f2, f3, f4⟩ := key hf hA hfm hfQ
    obtain ⟨h1, h2, h3, h4⟩ := key hh hB hhm hhQ
    have hprodB : ∀ g, |f g * h g| ≤ A * B := fun g => by
      rw [abs_mul]
      exact mul_le_mul (hA g) (hB g) (abs_nonneg _) ((abs_nonneg _).trans (hA g))
    have e1 := (integral_update_field ν i hf hA).2
    have e2 := (integral_update_field ν i hh hB).2
    have e3 := integral_update_field ν i (H := fun g => f g * h g) (hf.mul hh) hprodB
    rw [e1, e2, e3.2]
    refine (ih f1 h1 f2 h2 f3 h3 f4 h4).trans (integral_mono ?_ e3.1 fun g => ?_)
    · exact Integrable.of_bound (f1.mul h1).aestronglyMeasurable (A * B) (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (f2 g) (h2 g) (abs_nonneg _) ((abs_nonneg _).trans (f2 g)))
    · have hm : ∀ {φ : (Site → ℝ) → ℝ}, Measurable φ → Measurable fun t => φ (Function.update g i t) := fun hφ =>
        hφ.comp (hup.comp (measurable_const.prodMk measurable_id))
      exact integral_mul_ge_of_monotone ν (hm hf) (hm hh) (fun t => hA _) (fun t => hB _)
        (fun s t hst => hfm (update_le_update_field le_rfl hst))
        (fun s t hst => hhm (update_le_update_field le_rfl hst))

/-- In a symmetric random field the mean over the fields of the product of two spin means is not negative. -/
theorem integral_siteMean_mul_nonneg {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) {ε : ℝ} (hε : 0 ≤ ε) (x y : Site) :
    0 ≤ ∫ g, siteMean β (fun z => ε * g z) x * siteMean β (fun z => ε * g z) y ∂fieldLaw ν := by
  have hcont : ∀ n x, Continuous fun g : Site → ℝ => boxMean β (cube n) (fun z => ε * g z) x := fun n x =>
    (continuous_boxExpect β _ _).comp (continuous_pi fun z => continuous_const.mul (continuous_apply z))
  obtain ⟨-, -, -, h⟩ := integrable_and_tendsto_of_cubes ν
    (f := fun n g => boxMean β (cube n) (fun z => ε * g z) x * boxMean β (cube n) (fun z => ε * g z) y)
    (f₀ := fun g => siteMean β (fun z => ε * g z) x * siteMean β (fun z => ε * g z) y)
    (fun n => (hcont n x).mul (hcont n y)) (M := 1) (fun n g => by
      rw [abs_mul]
      exact mul_le_one₀ (abs_boxMean_le_one _ _ _ _) (abs_nonneg _) (abs_boxMean_le_one _ _ _ _))
    fun g => (tendsto_siteMean hβ hplus _ x).mul (tendsto_siteMean hβ hplus _ y)
  obtain ⟨N, hN⟩ := exists_cube_superset {x, y}
  refine ge_of_tendsto h ((eventually_ge_atTop N).mono fun n hn => ?_)
  have hmono : ∀ x, Monotone fun g : Site → ℝ => boxMean β (cube n) (fun z => ε * g z) x := fun x g g' hg =>
    boxExpect_mono_field hβ (cube n) (fun z _ => mul_le_mul_of_nonneg_left (hg z) hε) (spin_monotone x)
  have hdep : ∀ x, DependsOn (fun g : Site → ℝ => boxMean β (cube n) (fun z => ε * g z) x) (cube n : Set Site) :=
    fun x g g' hg => boxExpect_congr_field β (fun z hz => by rw [hg z (Finset.mem_coe.mpr hz)]) _
  have hzero : ∀ x ∈ cube n, ∫ g, boxMean β (cube n) (fun z => ε * g z) x ∂fieldLaw ν = 0 := fun x hx => by
    have h1 := integral_boxMean_eq_zero (β := β) ν hsymm (cube n) (fun _ => ε) hx
    have h2 : ∀ g : Site → ℝ, mixedField 0 (fun _ => ε) g = fun z => ε * g z := fun g => funext fun z => by
      simp only [mixedField, Pi.zero_apply, zero_add]
    simpa only [h2] using h1
  have h1 := harris ν (cube n) (hcont n x).measurable (hcont n y).measurable (fun g => abs_boxMean_le_one β _ _ x)
    (fun g => abs_boxMean_le_one β _ _ y) (hmono x) (hmono y) (hdep x) (hdep y)
  rw [hzero x (hN n hn (Finset.mem_insert_self _ _)), zero_mul] at h1
  exact h1

/-! ### A symmetric law of variance one -/

/-- The law of a fair sign. -/
theorem exists_noiseLaw : ∃ ν : Measure ℝ, IsNoiseLaw ν := by
  have hhalf : (2 : ENNReal)⁻¹ ≠ ⊤ := by simp
  refine ⟨(2 : ENNReal)⁻¹ • Measure.dirac 1 + (2 : ENNReal)⁻¹ • Measure.dirac (-1), ⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  · rw [Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul, Measure.map_dirac' measurable_neg,
      Measure.map_dirac' measurable_neg, neg_neg, add_comm] <;> exact measurable_neg.aemeasurable
  · exact ((integrable_dirac (by simp)).smul_measure hhalf).add_measure ((integrable_dirac (by simp)).smul_measure hhalf)
  · rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure hhalf) ((integrable_dirac (by simp)).smul_measure hhalf),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num

end RandomFieldIsing
