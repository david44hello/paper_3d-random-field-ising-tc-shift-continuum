-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.Approx

/-!
# The random state is close to a continuous function of the disorder field

The main approximation of Theorem 1.4: for a test function `φ` the mean of the real or imaginary part of `exp (i X_R φ)` in the field
`ε_R g` is close, in the mean over `g`, to `F (W_R)` with a bounded continuous function `F` on `H⁻²_loc`.  The function `F` depends on
`t = lim ε_R R^(3/2) / b_R`, but not on the law of the fields, and it is constant for `t = 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace RandomFieldIsing

/-- The function `F`: the clipped quotient of two polynomials at the values `t w(χ_a)` and at fixed numbers `y_a`. -/
noncomputable def limitFn (J : Finset Site) (c : Finset Site → ℝ) (p : ℂ → ℝ) (hp : Continuous p) {δ : ℝ} (hδ : 0 < δ) (t : ℝ)
    (n : Site → ℕ) (χ : (a : Site) → TestFn (n a)) (y : Site → ℝ) : LocalDual →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun w => stepFn J c p δ (Sum.elim (fun a : J => t * w.eval (n a) (χ a)) fun a : J => y a))
    ((continuous_stepFn J c hp hδ).comp (continuous_pi fun a => by
      rcases a with a | a
      · exact continuous_const.mul (LocalDual.continuous_eval _ _)
      · exact continuous_const)) 1 fun w => by
    rw [Real.norm_eq_abs]
    exact abs_stepFn_le _ _ _ _ _

/-- The probability that the denominator is small, as a mean. -/
theorem meanLe_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → ℝ} (hD : Measurable D)
    {δ b : ℝ} (h : P.real {ω | D ω ≤ δ} ≤ b) : MeanLe P (fun ω => if D ω ≤ δ then (2 : ℝ) else 0) (2 * b) := by
  classical
  have hs : MeasurableSet {ω | D ω ≤ δ} := measurableSet_le hD measurable_const
  have heq : (fun ω => if D ω ≤ δ then (2 : ℝ) else 0) = {ω | D ω ≤ δ}.indicator fun _ => 2 := by
    funext ω
    rw [Set.indicator_apply]
    rfl
  rw [heq]
  refine ⟨(integrable_const _).indicator hs, ?_⟩
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- **The random state is close to a continuous function of the disorder field.** -/
theorem exists_state_approx {β Δ e K : ℝ} (hA : CriticalBounds β e K) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hpair : PairAverageBound (stateCorr β)) (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ)
    {n : ℕ} (φ : TestFn n) {p : ℂ →L[ℝ] ℝ} (hp : ∀ z, |p z| ≤ ‖z‖) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ F : LocalDual →ᵇ ℝ, (t = 0 → ∀ w w', F w = F w') ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν →
        ∫ x, x ^ 2 ∂ν = 1 → ∀ ε : ℝ → ℝ, Tendsto (fun R => ε R * R ^ (3 / 2 : ℝ) / bOf β R) atTop (𝓝 t) →
        ∀ᶠ R in atTop, ∃ G : (Site → ℝ) → ℝ, MeanLe (fieldLaw ν) G η ∧ ∀ g : Site → ℝ,
          |(∫ σ, p (Complex.exp (spinSum β R φ σ * Complex.I)) ∂(fieldState β (fun x => ε R * g x) : Measure (Site → Bool)))
            - F (cellField R fun i => R ^ (3 / 2 : ℝ) * g i)| ≤ G g := by
  classical
  have hβ := hA.nonneg
  have hp1 : ∀ z w, |p z - p w| ≤ ‖z - w‖ := fun z w => by rw [← map_sub]; exact hp _
  -- the window
  obtain ⟨L, hL, hcut⟩ := exists_window_cut hA hplus hpair hratio φ p.continuous hp1 (show 0 < η / 5 by positivity)
  -- the denominator
  set T : ℝ := |t| + 1 with hT
  obtain ⟨C, hC, htail⟩ := exists_tiltMass_tail_of_le hβ hplus hpair hratio L T
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ C ≤ η / 10 * -Real.log δ := by
    refine ⟨Real.exp (-(C / (η / 10))), Real.exp_pos _, ?_⟩
    rw [Real.log_exp, neg_neg]
    exact le_of_eq (by field_simp)
  have hlogδ : 0 < -Real.log δ := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ η / 10 by positivity) hcon
    linarith
  -- the step kernels
  obtain ⟨m, hm, c, hstep⟩ := exists_step_close (L := L) hA hplus hpair hratio hmom φ (T := T)
    (show 0 < η / 5 * (δ / 4) by positivity)
  set J := boxes L m with hJ
  -- the continuity of the quotient
  have hI0 : 0 ≤ ∫ x, |φ x| := integral_nonneg fun x => abs_nonneg _
  obtain ⟨θ, hθ, hclose⟩ := exists_mean_dist_le (continuous_stepFn J c p.continuous hδ) (abs_stepFn_le J c p δ)
    ((2 * L + 1) ^ 3 * T ^ 2 + (∫ x, |φ x|) ^ 2) (show 0 < η / 5 by positivity)
  choose nχ χ hχ using fun a => exists_testFn_close hm a (show 0 < θ / (4 * (t ^ 2 + 1)) by positivity)
  set yl : Site → ℝ := fun a => ∫ x in siteOf m ⁻¹' {a}, φ x with hyl
  refine ⟨limitFn J c p p.continuous hδ t nχ χ yl, fun ht w w' => ?_, ?_⟩
  · change stepFn J c p δ _ = stepFn J c p δ _
    simp only [ht, zero_mul]
  intro ν _ hsymm hint hvar ε hε
  have hε' := tendsto_ratio_of_strength hβ hε
  have hεT : ∀ᶠ R in atTop, |ε R| ≤ T * strength β R := by
    filter_upwards [hε'.abs.eventually (gt_mem_nhds (lt_add_one |t|)), eventually_ge_atTop 1] with R h1 hR
    have hs := strength_pos hβ hR
    rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs] at h1
    exact h1.le
  have hboxes : ∀ᶠ R in atTop, ∀ a ∈ J, _ := (Finset.eventually_all J).mpr fun a ha =>
    eventually_box_close (L := L) hβ hA.toAvgBounds ν hsymm hint hvar hm ha (χ a) hθ (hχ a) hε'
  have hcells : ∀ᶠ R in atTop, ∀ a ∈ J, ((∑ i ∈ boxSites m R a, cellMass R φ i) - yl a) ^ 2 ≤ θ :=
    (Finset.eventually_all J).mpr fun a _ => by
      have h1 := ((tendsto_sum_cells hm φ a).sub_const (yl a)).pow 2
      rw [show (∫ x in siteOf m ⁻¹' {a}, φ x) - yl a = 0 from sub_self _, zero_pow two_ne_zero] at h1
      exact h1.eventually (ge_mem_nhds hθ)
  filter_upwards [hstep, hεT, hboxes, hcells, eventually_ge_atTop 2] with R hstepR hεR hboxR hcellR hR2
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨hN, hD⟩ := hstepR ν hsymm hint hvar (ε R) hεR
  set Q := window L R with hQ
  have hQn : cellRange R n ⊆ Q := cellRange_subset_window hL hR2
  set X : (Site → ℝ) → Site → ℝ := fun g a => ∑ i ∈ boxSites m R a, Real.tanh (ε R * g i) / bOf β R with hX
  set Y : Site → ℝ := fun a => ∑ i ∈ boxSites m R a, cellMass R φ i with hY
  set W : (Site → ℝ) → LocalDual := fun g => cellField R fun i => R ^ (3 / 2 : ℝ) * g i with hW
  -- the box sums and the values of the field
  set s : (Site → ℝ) → J ⊕ J → ℝ := fun g => Sum.elim (fun a : J => X g a) fun a : J => Y a with hs
  set s' : (Site → ℝ) → J ⊕ J → ℝ := fun g => Sum.elim (fun a : J => t * (W g).eval (nχ a) (χ a)) fun a : J => yl a with hs'
  have hWm : ∀ a, Measurable fun g : Site → ℝ => (W g).eval (nχ a) (χ a) := fun a =>
    ((LocalDual.continuous_eval _ (χ a)).comp ((continuous_cellField R).comp
      (continuous_pi fun i => continuous_const.mul (continuous_apply i)))).measurable
  have hXm : ∀ a, Measurable fun g : Site → ℝ => X g a := fun a =>
    Finset.measurable_sum _ fun i _ => ((field_tanh_continuous.comp (continuous_const.mul (continuous_apply i))).div_const _).measurable
  have hsm : Measurable s := measurable_pi_iff.mpr fun a => by
    rcases a with a | a
    · exact hXm a
    · exact measurable_const
  have hsm' : Measurable s' := measurable_pi_iff.mpr fun a => by
    rcases a with a | a
    · exact (hWm a).const_mul t
    · exact measurable_const
  have hY2 : ∀ a, Y a ^ 2 ≤ (∫ x, |φ x|) ^ 2 := fun a => by
    rw [← sq_abs (Y a)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_cellMass_le φ _)) 2
  have hdist := hclose (fieldLaw ν) s s' hsm hsm'
    (fun a => by
      rcases a with a | a
      · exact (integral_box_sq_le hβ ν hsymm hint hvar hm a.2 hR1 hεR).1
      · exact integrable_const (μ := fieldLaw ν) (Y a ^ 2))
    (fun a => by
      rcases a with a | a
      · refine (integral_box_sq_le hβ ν hsymm hint hvar hm a.2 hR1 hεR).2.trans ?_
        linarith [sq_nonneg (∫ x, |φ x|)]
      · simp only [hs, Sum.elim_inr, integral_const, probReal_univ, smul_eq_mul, one_mul]
        have h1 := hY2 a
        have h2 : (0 : ℝ) ≤ (2 * L + 1) ^ 3 * T ^ 2 := by positivity
        linarith)
    (fun a => by
      rcases a with a | a
      · exact (hboxR a a.2).1
      · exact integrable_const (μ := fieldLaw ν) ((Y a - yl a) ^ 2))
    (fun a => by
      rcases a with a | a
      · exact (hboxR a a.2).2
      · simp only [hs, hs', Sum.elim_inr, integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact hcellR a a.2)
  have hΨm : Measurable fun g => |stepFn J c p δ (s g) - stepFn J c p δ (s' g)| :=
    ((((continuous_stepFn J c p.continuous hδ).measurable.comp hsm).sub
      ((continuous_stepFn J c p.continuous hδ).measurable.comp hsm')).abs)
  have hΨ : MeanLe (fieldLaw ν) (fun g => |stepFn J c p δ (s g) - stepFn J c p δ (s' g)|) (η / 5) := by
    refine ⟨Integrable.of_bound hΨm.aestronglyMeasurable 2 (Eventually.of_forall fun g => ?_), hdist⟩
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_sub (stepFn J c p δ (s g)) (stepFn J c p δ (s' g))
    linarith [abs_stepFn_le J c p δ (s g), abs_stepFn_le J c p δ (s' g)]
  -- the small denominator
  have hsmall : MeanLe (fieldLaw ν) (fun g => if tiltMass β Q (fun x => ε R * g x) ≤ δ then (2 : ℝ) else 0) (2 * (η / 10)) := by
    refine meanLe_small (measurable_tiltMass hβ hplus Q (ε R)) ?_
    have h1 := (htail ν hsymm hint hvar R hR1 (ε R) hεR δ hδ).trans hδC
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_right h1 hlogδ
  -- the bound
  refine ⟨fun g => η / 5 + ((if tiltMass β Q (fun x => ε R * g x) ≤ δ then (2 : ℝ) else 0)
      + (2 / δ * (‖numer β R φ Q (ε R) g - boxPoly J c (X g) Y‖
        + ‖(tiltMass β Q (fun x => ε R * g x) : ℂ) - boxPoly J c (X g) fun _ => 0‖)
      + |stepFn J c p δ (s g) - stepFn J c p δ (s' g)|)), ?_, fun g => ?_⟩
  · refine ((meanLe_const (η / 5)).add (hsmall.add (((hN.add hD).const_mul (show 0 ≤ 2 / δ by positivity)).add hΨ))).mono ?_
    have h1 : η / 5 + (2 * (η / 10) + (2 / δ * (η / 5 * (δ / 4) + η / 5 * (δ / 4)) + η / 5)) = 4 * η / 5 := by
      field_simp
      ring
    rw [h1]
    linarith
  · have hF : limitFn J c p p.continuous hδ t nχ χ yl (W g) = stepFn J c p δ (s' g) := rfl
    have hS : stepFn J c p δ (s g) = clipQuot 1 δ (p (boxPoly J c (X g) Y)) (boxPoly J c (X g) fun _ => 0).re :=
      stepFn_restrict J c p δ (X g) Y
    set M := ∫ σ, p (Complex.exp (spinSum β R φ σ * Complex.I))
      ∂(fieldState β (cutField Q fun x => ε R * g x) : Measure (Site → Bool)) with hM
    have hM1 : |M| ≤ 1 := by
      have h1 := norm_integral_le_of_norm_le_const (μ := (fieldState β (cutField Q fun x => ε R * g x) : Measure (Site → Bool)))
        (f := fun σ => p (Complex.exp (spinSum β R φ σ * Complex.I))) (C := 1) (Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs]
          refine (hp _).trans (le_of_eq ?_)
          rw [Complex.norm_exp_ofReal_mul_I])
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
    have h1 := hcut R hR2 fun x => ε R * g x
    have h2 := abs_sub_clipQuot_le hp hδ (tiltMass_pos hβ hplus Q fun x => ε R * g x) hM1
      (N := numer β R φ Q (ε R) g) (P := boxPoly J c (X g) Y) (V := boxPoly J c (X g) Y)
      (V₀ := boxPoly J c (X g) fun _ => 0) (integral_character_mul_tiltMass hβ hplus φ hQn (ε R) g p)
    rw [sub_self, norm_zero, add_zero, ← hS] at h2
    rw [hF]
    set A := ∫ σ, p (Complex.exp (spinSum β R φ σ * Complex.I)) ∂(fieldState β (fun x => ε R * g x) : Measure (Site → Bool)) with hAdef
    have h3 : A - stepFn J c p δ (s' g) = (A - M) + ((M - stepFn J c p δ (s g)) + (stepFn J c p δ (s g) - stepFn J c p δ (s' g))) := by
      ring
    rw [h3]
    refine (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans ?_))
    linarith

end RandomFieldIsing
