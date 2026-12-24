-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.SingleSite

/-!
# Means over the random fields in infinite volume

The range `D(F, B)` and the covariance in the infinite-volume state, averaged over the fields.  The field at
`x` is `m x + a x * g x` with independent `g x` of law `ν`, so `m` and `a` may fix some of the fields.

* `tendsto_integral_boxRange`, `tendsto_integral_boxCov`: the means are limits of means in finite cubes.
* `mean_le_of_conditional`: an inequality between means may be proved with all fields outside a set `S` fixed.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

/-- The mean over the fields of the range `D(F, B)`. -/
noncomputable def meanRange (β : ℝ) (ν : Measure ℝ) (m a : Site → ℝ) (B : Finset Site)
    (F : (Site → Bool) → ℝ) : ℝ :=
  ∫ g, stateRange β (mixedField m a g) B F ∂fieldLaw ν

/-- The mean over the fields of the covariance. -/
noncomputable def meanCovar (β : ℝ) (ν : Measure ℝ) (m a : Site → ℝ) (F G : (Site → Bool) → ℝ) : ℝ :=
  ∫ g, covar β (mixedField m a g) F G ∂fieldLaw ν

/-! ### Limits of finite cubes -/

/-- The mean of a pointwise limit of uniformly bounded continuous functions of the fields. -/
theorem integrable_and_tendsto_of_cubes (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℕ → (Site → ℝ) → ℝ} {f₀ : (Site → ℝ) → ℝ} (hf : ∀ n, Continuous (f n)) {M : ℝ}
    (hM : ∀ n g, |f n g| ≤ M) (hlim : ∀ g, Tendsto (fun n => f n g) atTop (𝓝 (f₀ g))) :
    Measurable f₀ ∧ (∀ g, |f₀ g| ≤ M) ∧ Integrable f₀ (fieldLaw ν) ∧
      Tendsto (fun n => ∫ g, f n g ∂fieldLaw ν) atTop (𝓝 (∫ g, f₀ g ∂fieldLaw ν)) := by
  have hmeas : Measurable f₀ :=
    measurable_of_tendsto_metrizable (fun n => (hf n).measurable) (tendsto_pi_nhds.mpr hlim)
  have hb : ∀ g, |f₀ g| ≤ M := fun g => le_of_tendsto' (hlim g).abs fun n => hM n g
  exact ⟨hmeas, hb, Integrable.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall hb),
    tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => (hf n).aestronglyMeasurable)
      (integrable_const M) (fun n => Eventually.of_forall (hM n)) (Eventually.of_forall hlim)⟩

theorem abs_boxPin_le (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (P : Set Site) (η : Site → Bool)
    {F : (Site → Bool) → ℝ} {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) : |boxPin β Λ g P η F| ≤ M :=
  abs_pinMean_le_of_le (isSpinWeight_box hβ Λ g) _ _ fun σ _ => hM (extend Λ σ)

theorem abs_boxRange_le (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (B : Set Site)
    {F : (Site → Bool) → ℝ} {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) : |boxRange β Λ g B F| ≤ 2 * M := by
  rw [boxRange]
  refine (abs_sub _ _).trans ?_
  linarith [abs_boxPin_le hβ Λ g B (fun _ => true) hM, abs_boxPin_le hβ Λ g B (fun _ => false) hM]

theorem abs_boxExpect_le (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
    {F : (Site → Bool) → ℝ} {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) : |boxExpect β Λ g F| ≤ M :=
  abs_gibbsMean_le _ _ _ M fun σ => hM (extend Λ σ)

theorem abs_boxCov_le (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) {F G : (Site → Bool) → ℝ}
    {M M' : ℝ} (hM : ∀ σ, |F σ| ≤ M) (hM' : ∀ σ, |G σ| ≤ M') : |boxCov β Λ g F G| ≤ 2 * (M * M') := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  have h1 := abs_boxExpect_le β Λ g (F := fun σ => F σ * G σ) (M := M * M') fun σ => by
    rw [abs_mul]; exact mul_le_mul (hM σ) (hM' σ) (abs_nonneg _) hM0
  have h2 : |boxExpect β Λ g F * boxExpect β Λ g G| ≤ M * M' := by
    rw [abs_mul]
    exact mul_le_mul (abs_boxExpect_le β Λ g hM) (abs_boxExpect_le β Λ g hM') (abs_nonneg _) hM0
  rw [boxCov]
  exact (abs_sub _ _).trans (by linarith)

theorem continuous_boxCov (β : ℝ) (Λ : Finset Site) (F G : (Site → Bool) → ℝ) :
    Continuous fun g : Site → ℝ => boxCov β Λ g F G :=
  (continuous_boxExpect β Λ _).sub ((continuous_boxExpect β Λ F).mul (continuous_boxExpect β Λ G))

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (ν : Measure ℝ) [IsProbabilityMeasure ν]

include hβ hplus

/-- The range in infinite volume is a bounded measurable function of the field. -/
theorem measurable_stateRange (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    Measurable (fun k : Site → ℝ => stateRange β k B F) ∧ ∃ M, ∀ k, |stateRange β k B F| ≤ M := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  exact ⟨measurable_of_tendsto_metrizable (fun n => (continuous_boxRange β (cube n) B F).measurable)
      (tendsto_pi_nhds.mpr fun k => tendsto_boxRange_cube hβ hplus k B hF.continuous),
    2 * M, fun k => le_of_tendsto' (tendsto_boxRange_cube hβ hplus k B hF.continuous).abs
      fun n => abs_boxRange_le hβ _ k _ hM⟩

/-- The covariance in infinite volume is a bounded measurable function of the field. -/
theorem measurable_covar {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) :
    Measurable (fun k : Site → ℝ => covar β k F G) ∧ ∃ M, ∀ k, |covar β k F G| ≤ M := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨M', hM'⟩ := hG.exists_bound
  exact ⟨measurable_of_tendsto_metrizable (fun n => (continuous_boxCov β (cube n) F G).measurable)
      (tendsto_pi_nhds.mpr fun k => tendsto_boxCov_cube hβ hplus k hF.continuous hG.continuous),
    2 * (M * M'), fun k => le_of_tendsto'
      (tendsto_boxCov_cube hβ hplus k hF.continuous hG.continuous).abs
      fun n => abs_boxCov_le β _ k hM hM'⟩

theorem integrable_stateRange (m a : Site → ℝ) (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    Integrable (fun g => stateRange β (mixedField m a g) B F) (fieldLaw ν) := by
  obtain ⟨h, M, hM⟩ := measurable_stateRange hβ hplus B hF
  exact Integrable.of_bound (h.comp (continuous_mixedField m a).measurable).aestronglyMeasurable M
    (Eventually.of_forall fun g => hM _)

theorem integrable_covar (m a : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G) :
    Integrable (fun g => covar β (mixedField m a g) F G) (fieldLaw ν) := by
  obtain ⟨h, M, hM⟩ := measurable_covar hβ hplus hF hG
  exact Integrable.of_bound (h.comp (continuous_mixedField m a).measurable).aestronglyMeasurable M
    (Eventually.of_forall fun g => hM _)

/-- The mean range is the limit of mean ranges in cubes. -/
theorem tendsto_integral_boxRange (m a : Site → ℝ) (B : Finset Site) {F : (Site → Bool) → ℝ}
    (hF : IsLocal F) :
    Tendsto (fun n => ∫ g, boxRange β (cube n) (mixedField m a g) B F ∂fieldLaw ν) atTop
      (𝓝 (meanRange β ν m a B F)) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  exact (integrable_and_tendsto_of_cubes ν
    (fun n => (continuous_boxRange β (cube n) B F).comp (continuous_mixedField m a))
    (fun n g => abs_boxRange_le hβ (cube n) (mixedField m a g) B hM)
    fun g => tendsto_boxRange_cube hβ hplus (mixedField m a g) B hF.continuous).2.2.2

/-- The mean covariance is the limit of mean covariances in cubes. -/
theorem tendsto_integral_boxCov (m a : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hG : IsLocal G) :
    Tendsto (fun n => ∫ g, boxCov β (cube n) (mixedField m a g) F G ∂fieldLaw ν) atTop
      (𝓝 (meanCovar β ν m a F G)) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨M', hM'⟩ := hG.exists_bound
  exact (integrable_and_tendsto_of_cubes ν
    (fun n => (continuous_boxCov β (cube n) F G).comp (continuous_mixedField m a))
    (fun n g => abs_boxCov_le β (cube n) (mixedField m a g) hM hM')
    fun g => tendsto_boxCov_cube hβ hplus (mixedField m a g) hF.continuous hG.continuous).2.2.2

theorem meanRange_nonneg (m a : Site → ℝ) (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hmono : Monotone F) : 0 ≤ meanRange β ν m a B F :=
  integral_nonneg fun _ => stateRange_nonneg hβ hplus _ B hF.continuous hmono

theorem meanRange_mono (m a : Site → ℝ) {B B' : Finset Site} (h : B ⊆ B') {F : (Site → Bool) → ℝ}
    (hF : IsLocal F) (hmono : Monotone F) : meanRange β ν m a B F ≤ meanRange β ν m a B' F :=
  integral_mono (integrable_stateRange hβ hplus ν m a B hF) (integrable_stateRange hβ hplus ν m a B' hF)
    fun _ => stateRange_mono hβ hplus _ h hF.continuous hmono

theorem meanCovar_nonneg (m a : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : IsLocal F) (hG : IsLocal G)
    (hFm : Monotone F) (hGm : Monotone G) : 0 ≤ meanCovar β ν m a F G :=
  integral_nonneg fun _ => covar_nonneg hβ hplus _ hF.continuous hG.continuous hFm hGm

/-- A bound for every field is a bound for the mean. -/
theorem meanRange_le_const (m a : Site → ℝ) (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    {Y : ℝ} (hY : ∀ g, stateRange β (mixedField m a g) B F ≤ Y) : meanRange β ν m a B F ≤ Y := by
  have h := integral_mono (integrable_stateRange hβ hplus ν m a B hF) (integrable_const Y) hY
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

end State

/-! ### Fixing the fields outside a set -/

open scoped Classical in
/-- The fields on `S` and the fields outside `S` may be drawn separately. -/
theorem measurePreserving_piecewise_field (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Set Site) :
    MeasurePreserving
      (fun p : (Site → ℝ) × (Site → ℝ) => fun x => if x ∈ S then p.2 x else p.1 x)
      ((fieldLaw ν).prod (fieldLaw ν)) (fieldLaw ν) := by
  have hmeas : Measurable
      (fun p : (Site → ℝ) × (Site → ℝ) => fun x => if x ∈ S then p.2 x else p.1 x) := by
    refine measurable_pi_iff.mpr fun x => ?_
    by_cases hx : x ∈ S
    · simp only [if_pos hx]; exact (measurable_pi_apply x).comp measurable_snd
    · simp only [if_neg hx]; exact (measurable_pi_apply x).comp measurable_fst
  refine ⟨hmeas, ?_⟩
  refine Measure.eq_infinitePi (μ := fun _ : Site => ν) fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
  have hpre : (fun p : (Site → ℝ) × (Site → ℝ) => fun x => if x ∈ S then p.2 x else p.1 x) ⁻¹'
        (Set.pi s t)
      = (Set.pi (s.filter fun x => x ∉ S : Finset Site) t) ×ˢ
        (Set.pi (s.filter fun x => x ∈ S : Finset Site) t) := by
    ext ⟨g, u⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun x hx => by simpa only [if_neg hx.2] using h x hx.1,
        fun x hx => by simpa only [if_pos hx.2] using h x hx.1⟩
    · rintro ⟨h1, h2⟩ x hx
      by_cases hxS : x ∈ S
      · simpa only [if_pos hxS] using h2 x ⟨hx, hxS⟩
      · simpa only [if_neg hxS] using h1 x ⟨hx, hxS⟩
  rw [hpre, Measure.prod_prod, fieldLaw, Measure.infinitePi_pi _ fun j _ => ht j,
    Measure.infinitePi_pi _ fun j _ => ht j, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (fun x => x ∈ S) fun x => ν (t x)

open scoped Classical in
/-- **Conditioning on the fields outside `S`.**  An inequality between the means of two bounded functions of
the field may be proved with fixed values of all fields outside `S`. -/
theorem mean_le_of_conditional (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Set Site) (m a : Site → ℝ)
    {f₁ f₂ : (Site → ℝ) → ℝ} (h₁ : Measurable f₁) (h₂ : Measurable f₂) {M₁ M₂ : ℝ}
    (hM₁ : ∀ k, |f₁ k| ≤ M₁) (hM₂ : ∀ k, |f₂ k| ≤ M₂)
    (h : ∀ m' : Site → ℝ, (∀ x ∈ S, m' x = m x) →
      ∫ g, f₁ (mixedField m' (fun x => if x ∈ S then a x else 0) g) ∂fieldLaw ν
        ≤ ∫ g, f₂ (mixedField m' (fun x => if x ∈ S then a x else 0) g) ∂fieldLaw ν) :
    ∫ g, f₁ (mixedField m a g) ∂fieldLaw ν ≤ ∫ g, f₂ (mixedField m a g) ∂fieldLaw ν := by
  have hmp := measurePreserving_piecewise_field ν S
  have hmix := (continuous_mixedField m a).measurable
  have key : ∀ {f : (Site → ℝ) → ℝ}, Measurable f → ∀ {M : ℝ}, (∀ k, |f k| ≤ M) →
      Integrable (fun g₀ => ∫ g, f (mixedField (fun x => if x ∈ S then m x else m x + a x * g₀ x)
          (fun x => if x ∈ S then a x else 0) g) ∂fieldLaw ν) (fieldLaw ν) ∧
        ∫ g, f (mixedField m a g) ∂fieldLaw ν
          = ∫ g₀, ∫ g, f (mixedField (fun x => if x ∈ S then m x else m x + a x * g₀ x)
              (fun x => if x ∈ S then a x else 0) g) ∂fieldLaw ν ∂fieldLaw ν := by
    intro f hf M hM
    have hfield : ∀ g₀ g : Site → ℝ,
        mixedField (fun x => if x ∈ S then m x else m x + a x * g₀ x)
          (fun x => if x ∈ S then a x else 0) g
        = mixedField m a fun x => if x ∈ S then g x else g₀ x := fun g₀ g => by
      funext x
      by_cases hx : x ∈ S <;> simp [mixedField, hx]
    have hcomp : Measurable fun p : (Site → ℝ) × (Site → ℝ) =>
        f (mixedField m a fun x => if x ∈ S then p.2 x else p.1 x) := (hf.comp hmix).comp hmp.measurable
    have hint : Integrable (fun p : (Site → ℝ) × (Site → ℝ) =>
        f (mixedField m a fun x => if x ∈ S then p.2 x else p.1 x)) ((fieldLaw ν).prod (fieldLaw ν)) :=
      Integrable.of_bound hcomp.aestronglyMeasurable M (Eventually.of_forall fun p => hM _)
    simp only [hfield]
    refine ⟨hint.integral_prod_left, ?_⟩
    rw [← integral_prod _ hint]
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (by
      rw [hmp.map_eq]; exact (hf.comp hmix).aestronglyMeasurable)
  rw [(key h₁ hM₁).2, (key h₂ hM₂).2]
  exact integral_mono (key h₁ hM₁).1 (key h₂ hM₂).1 fun g₀ => h _ fun x hx => by simp only [if_pos hx]

end RandomFieldIsing
