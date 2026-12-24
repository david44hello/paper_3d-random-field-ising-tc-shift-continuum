-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.Laws
public import RandomFieldIsing.Continuum.StateApprox

/-!
# The joint limit of the disorder field and of the random laws of the spin field

This file joins the approximation of the random state by continuous functions of the disorder field (`exists_state_approx`), the
tightness of both fields and the convergence of the disorder field to white noise with the theorem on limits of a random point
together with random laws (`tendsto_graph`).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal

namespace RandomFieldIsing

/-- The function `cos (w φ)` for even `a` and `sin (w φ)` for odd `a`, with the test function `φ (a / 2)`. -/
noncomputable def trigFn (n : ℕ → ℕ) (φ : (a : ℕ) → TestFn (n a)) (a : ℕ) : LocalDual →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun w => (if a % 2 = 0 then Complex.reCLM else Complex.imCLM) (Complex.exp (w.eval (n (a / 2)) (φ (a / 2)) * Complex.I)))
    (ContinuousLinearMap.continuous _ |>.comp (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (LocalDual.continuous_eval _ _)).mul continuous_const))) 1 fun w => by
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (Complex.norm_exp_ofReal_mul_I (w.eval (n (a / 2)) (φ (a / 2)))).le
    split_ifs
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _

theorem trigFn_apply (n : ℕ → ℕ) (φ : (a : ℕ) → TestFn (n a)) (a : ℕ) (w : LocalDual) :
    trigFn n φ a w = (if a % 2 = 0 then Complex.reCLM else Complex.imCLM)
      (Complex.exp (w.eval (n (a / 2)) (φ (a / 2)) * Complex.I)) := rfl

/-- The functions `trigFn` separate the probability measures if the cosines and sines do. -/
theorem trigFn_separates {n : ℕ → ℕ} {φ : (a : ℕ) → TestFn (n a)}
    (h : ∀ q q' : ProbabilityMeasure LocalDual,
      (∀ a, ∫ T, Real.cos (T.eval (n a) (φ a)) ∂(q : Measure LocalDual) = ∫ T, Real.cos (T.eval (n a) (φ a)) ∂(q' : Measure LocalDual)) →
      (∀ a, ∫ T, Real.sin (T.eval (n a) (φ a)) ∂(q : Measure LocalDual) = ∫ T, Real.sin (T.eval (n a) (φ a)) ∂(q' : Measure LocalDual)) →
      q = q') (q q' : ProbabilityMeasure LocalDual)
    (hq : ∀ a, ∫ x, trigFn n φ a x ∂(q : Measure LocalDual) = ∫ x, trigFn n φ a x ∂(q' : Measure LocalDual)) : q = q' := by
  have hcos : ∀ (a : ℕ) (w : LocalDual), trigFn n φ (2 * a) w = Real.cos (w.eval (n a) (φ a)) := fun a w => by
    have h1 : 2 * a / 2 = a := by omega
    rw [trigFn_apply, if_pos (by omega), h1, Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
  have hsin : ∀ (a : ℕ) (w : LocalDual), trigFn n φ (2 * a + 1) w = Real.sin (w.eval (n a) (φ a)) := fun a w => by
    have h1 : (2 * a + 1) / 2 = a := by omega
    rw [trigFn_apply, if_neg (by omega), h1, Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im]
  refine h q q' (fun a => ?_) fun a => ?_
  · have h1 := hq (2 * a)
    simpa only [hcos] using h1
  · have h1 := hq (2 * a + 1)
    simpa only [hsin] using h1

/-- The random law of the spin field in the field `ε g`. -/
noncomputable def spinLawAt (β R ε : ℝ) (g : Site → ℝ) : ProbabilityMeasure LocalDual :=
  (fieldState β fun x => ε * g x).map (scaledSpinField β R)

theorem continuous_spinLawAt {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (R ε : ℝ) :
    Continuous (spinLawAt β R ε) :=
  (ProbabilityMeasure.continuous_map (continuous_scaledSpinField β R)).comp
    ((continuous_fieldState hβ hplus).comp (continuous_pi fun x => continuous_const.mul (continuous_apply x)))

/-- For each `t` the compact sets and the approximating functions. -/
theorem exists_graphData {β Δ e K : ℝ} (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) (n : ℕ → ℕ) (φ : (a : ℕ) → TestFn (n a))
    {C₀ : ℕ → Set LocalDual} (hC₀ : ∀ k, IsCompact (C₀ k)) (t : ℝ) :
    ∃ D : GraphData LocalDual, (∀ k, C₀ k ⊆ D.C k) ∧ (t = 0 → ∀ a k, ∃ c, ∀ w, D.F a k w = c) ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 →
        ∀ ε : ℝ → ℝ, Tendsto (fun R => ε R * R ^ (3 / 2 : ℝ) / bOf β R) atTop (𝓝 t) →
        (∀ᶠ R in atTop, ∀ k, ∫⁻ g, (spinLawAt β R (ε R) g : Measure LocalDual) (D.C k)ᶜ ∂fieldLaw ν ≤ ENNReal.ofReal ((1 / 4) ^ k)) ∧
        ∀ a k, ∀ᶠ R in atTop, ∫⁻ g, ‖∫ x, trigFn n φ a x ∂(spinLawAt β R (ε R) g : Measure LocalDual)
          - D.F a k (disorderField R g)‖ₑ ∂fieldLaw ν ≤ ENNReal.ofReal ((1 / 4) ^ k) := by
  classical
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  choose C₁ hC₁ hC₁b using fun k : ℕ => exists_compact_spin hA hpair hratio (|t| + 1) (show (0 : ℝ) < (1 / 4) ^ k by positivity)
  have hp : ∀ (a : ℕ) (z : ℂ), |(if a % 2 = 0 then Complex.reCLM else Complex.imCLM) z| ≤ ‖z‖ := fun a z => by
    split_ifs
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  choose F hF0 hF using fun a k : ℕ => exists_state_approx hA hplus hpair hratio hmom (φ (a / 2)) (hp a) t
    (show (0 : ℝ) < (1 / 4) ^ k by positivity)
  have hsub : ∀ k, C₀ k ∪ C₁ k ⊆ Set.accumulate (fun k => C₀ k ∪ C₁ k) k := fun k =>
    Set.subset_accumulate (s := fun k => C₀ k ∪ C₁ k) (x := k)
  refine ⟨⟨Set.accumulate fun k => C₀ k ∪ C₁ k, fun k => isCompact_accumulate (fun k => (hC₀ k).union (hC₁ k)) k,
    Set.monotone_accumulate, F⟩, fun k => Set.subset_union_left.trans (hsub k), fun ht a k => ?_, ?_⟩
  · exact ⟨F a k (cellField 1 0), fun w => hF0 a k ht w _⟩
  intro ν _ hsymm hint hvar ε hε
  constructor
  · have hε' := tendsto_ratio_of_strength hβ hε
    filter_upwards [hε'.abs.eventually (gt_mem_nhds (lt_add_one |t|)), eventually_ge_atTop 2] with R h1 hR k
    have hs := strength_pos hβ (show 1 ≤ R by linarith)
    rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs] at h1
    refine le_trans (lintegral_mono fun g => measure_mono ?_) (hC₁b k R hR ν hsymm hint hvar (ε R) h1.le)
    exact Set.compl_subset_compl.mpr (Set.subset_union_right.trans (hsub k))
  · intro a k
    filter_upwards [hF a k ν hsymm hint hvar ε hε] with R hR
    obtain ⟨G, ⟨hGi, hG⟩, hGb⟩ := hR
    have hG0 : ∀ g, 0 ≤ G g := fun g => (abs_nonneg _).trans (hGb g)
    have hchange : ∀ g : Site → ℝ, ∫ x, trigFn n φ a x ∂(spinLawAt β R (ε R) g : Measure LocalDual)
        = ∫ σ, (if a % 2 = 0 then Complex.reCLM else Complex.imCLM) (Complex.exp (spinSum β R (φ (a / 2)) σ * Complex.I))
          ∂(fieldState β (fun x => ε R * g x) : Measure (Site → Bool)) := fun g => by
      rw [spinLawAt, ProbabilityMeasure.toMeasure_map, integral_map (continuous_scaledSpinField β R).measurable.aemeasurable
        (trigFn n φ a).continuous.aestronglyMeasurable]
      rfl
    calc ∫⁻ g, ‖∫ x, trigFn n φ a x ∂(spinLawAt β R (ε R) g : Measure LocalDual) - F a k (disorderField R g)‖ₑ ∂fieldLaw ν
        ≤ ∫⁻ g, ENNReal.ofReal (G g) ∂fieldLaw ν := lintegral_mono fun g => by
          rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, hchange g]
          exact ENNReal.ofReal_le_ofReal (hGb g)
      _ = ENNReal.ofReal (∫ g, G g ∂fieldLaw ν) := (ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hG0)).symm
      _ ≤ ENNReal.ofReal ((1 / 4) ^ k) := ENNReal.ofReal_le_ofReal hG

/-- **The joint limit**, for finitely many strengths. -/
theorem exists_joint_limit {β Δ e K : ℝ} (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) :
    ∃ (W P : ProbabilityMeasure LocalDual) (Q : ℝ → LocalDual → ProbabilityMeasure LocalDual),
      (∀ (n : ℕ) (φ : TestFn n), ∫ w, Complex.exp (w.eval n φ * Complex.I) ∂(W : Measure LocalDual)
        = Complex.exp (-(∫ x, φ x ^ 2 : ℝ) / 2)) ∧
      (∀ t, Measurable (Q t)) ∧ (∀ w, Q 0 w = P) ∧ Tendsto (fun R => spinLawAt β R 0 0) atTop (𝓝 P) ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν →
        ∫ x, x ^ 2 ∂ν = 1 → ∀ (k : ℕ) (t : Fin k → ℝ) (ε : Fin k → ℝ → ℝ),
        (∀ j, Tendsto (fun R => ε j R * R ^ (3 / 2 : ℝ) / bOf β R) atTop (𝓝 (t j))) →
        ∀ Φ : (LocalDual × (Fin k → ProbabilityMeasure LocalDual)) →ᵇ ℝ,
          AEStronglyMeasurable (fun w => Φ (w, fun j => Q (t j) w)) (W : Measure LocalDual) ∧
          (∀ R, StronglyMeasurable fun g => Φ (disorderField R g, fun j => spinLawAt β R (ε j R) g)) ∧
          Tendsto (fun R => ∫ g, Φ (disorderField R g, fun j => spinLawAt β R (ε j R) g) ∂fieldLaw ν) atTop
            (𝓝 (∫ w, Φ (w, fun j => Q (t j) w) ∂(W : Measure LocalDual))) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨n, φ, hsep⟩ := exists_separating_sequence
  have hp := trigFn_separates hsep
  obtain ⟨W, hWchar, hWlim⟩ := exists_disorder_limit
  choose C₀ hC₀ hC₀b using fun k : ℕ => exists_compact_disorder (show (0 : ℝ) < (1 / 4) ^ k by positivity)
  choose D hDsub hD0 hDlim using exists_graphData hA hpair hratio hmom n φ hC₀
  set Q : ℝ → LocalDual → ProbabilityMeasure LocalDual := fun t => (D t).graphMap (trigFn n φ) with hQ
  have hcont : ∀ (k : ℕ) (ε : Fin k → ℝ) (R : ℝ), Continuous fun g : Site → ℝ =>
      (disorderField R g, fun j => spinLawAt β R (ε j) g) := fun k ε R =>
    (continuous_disorderField R).prodMk (continuous_pi fun j => continuous_spinLawAt hβ hplus R (ε j))
  have hmain : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν →
        ∫ x, x ^ 2 ∂ν = 1 → ∀ (k : ℕ) (t : Fin k → ℝ) (ε : Fin k → ℝ → ℝ),
        (∀ j, Tendsto (fun R => ε j R * R ^ (3 / 2 : ℝ) / bOf β R) atTop (𝓝 (t j))) →
        (∀ Φ : (LocalDual × (Fin k → ProbabilityMeasure LocalDual)) →ᵇ ℝ,
          AEStronglyMeasurable (fun w => Φ (w, fun j => Q (t j) w)) (W : Measure LocalDual)) ∧
        ∀ Φ : (LocalDual × (Fin k → ProbabilityMeasure LocalDual)) →ᵇ ℝ,
          Tendsto (fun R => ∫ g, Φ (disorderField R g, fun j => spinLawAt β R (ε j R) g) ∂fieldLaw ν) atTop
            (𝓝 (∫ w, Φ (w, fun j => Q (t j) w) ∂(W : Measure LocalDual))) := fun ν _ hsymm hint hvar k t ε hε => by
    have hmean : ∫ x, x ∂ν = 0 := (disorder_tanh hβ hA.toAvgBounds ν hsymm hint hvar).mean
    refine tendsto_graph hp (fun j => D (t j)) (X := disorderField) (q := fun R g j => spinLawAt β R (ε j R) g) (fun R => ?_)
      (hWlim ν hmean hint hvar) hC₀ (fun j k => hDsub (t j) k) ?_ (fun j => (hDlim (t j) ν hsymm hint hvar (ε j) (hε j)).1)
      fun j a k => (hDlim (t j) ν hsymm hint hvar (ε j) (hε j)).2 a k
    · have h1 : Continuous fun g : Site → ℝ =>
          (show GraphSpace LocalDual (Fin k) from (disorderField R g, fun j => spinLawAt β R (ε j R) g)) :=
        hcont k (fun j => ε j R) R
      exact h1.measurable
    · exact (eventually_gt_atTop 0).mono fun R hR k => hC₀b k ν hmean hint hvar R hR
  have hconst : ∀ w w', Q 0 w = Q 0 w' := fun w w' => GraphData.graphMap_const hp (hD0 0 rfl) w w'
  refine ⟨W, Q 0 (cellField 1 0), Q, hWchar, fun t => GraphData.measurable_graphMap hp, fun w => hconst w _, ?_, ?_⟩
  · -- the model without a field
    have g2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
    have g1 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x : ℝ => x) aemeasurable_id integral_id_gaussianReal
      rw [← h]
      simpa using variance_id_gaussianReal (μ := 0) (v := 1)
    have gs : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      have h := gaussianReal_map_neg (μ := 0) (v := 1)
      rwa [neg_zero] at h
    have h1 := (hmain (gaussianReal 0 1) gs g2 g1 1 (fun _ => 0) (fun _ _ => 0) fun _ => by simp).2
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hf : Continuous fun q : LocalDual × (Fin 1 → ProbabilityMeasure LocalDual) => ∫ x, f x ∂(q.2 0 : Measure LocalDual) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp ((continuous_apply 0).comp continuous_snd)
    let Φ : (LocalDual × (Fin 1 → ProbabilityMeasure LocalDual)) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup _ hf ‖f‖ fun q => by
        refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => f.norm_coe_le_norm x)).trans ?_
        rw [probReal_univ, mul_one]
    have h2 := h1 Φ
    have h3 : ∀ R : ℝ, ∫ g, Φ (disorderField R g, fun _ => spinLawAt β R 0 g) ∂fieldLaw (gaussianReal 0 1)
        = ∫ x, f x ∂(spinLawAt β R 0 0 : Measure LocalDual) := fun R => by
      have h4 : ∀ g : Site → ℝ, spinLawAt β R 0 g = spinLawAt β R 0 0 := fun g => by
        unfold spinLawAt
        simp only [zero_mul]
      have h5 : ∀ g : Site → ℝ, Φ (disorderField R g, fun _ => spinLawAt β R 0 g) = ∫ x, f x ∂(spinLawAt β R 0 0 : Measure LocalDual) :=
        fun g => by
          rw [h4 g]
          rfl
      simp only [h5, integral_const, probReal_univ, one_smul]
    have h6 : ∫ w, Φ (w, fun _ => Q 0 w) ∂(W : Measure LocalDual) = ∫ x, f x ∂(Q 0 (cellField 1 0) : Measure LocalDual) := by
      have h7 : ∀ w : LocalDual, Φ (w, fun _ => Q 0 w) = ∫ x, f x ∂(Q 0 (cellField 1 0) : Measure LocalDual) := fun w => by
        rw [hconst w (cellField 1 0)]
        rfl
      simp only [h7, integral_const, probReal_univ, one_smul]
    rw [h6] at h2
    exact h2.congr h3
  · intro ν _ hsymm hint hvar k t ε hε Φ
    obtain ⟨h1, h2⟩ := hmain ν hsymm hint hvar k t ε hε
    exact ⟨h1 Φ, fun R => (Φ.continuous.comp (hcont k (fun j => ε j R) R)).stronglyMeasurable, h2 Φ⟩

end RandomFieldIsing
