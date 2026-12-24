-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Paper.Theorem13
public import RandomFieldIsing.Continuum.JointLimit

/-!
# Theorem 1.4: the continuum limit of the critical model in a weak random field

Four printed results of T. C. Huang, Hexagon 2612.02399v1, on the critical model without a field are hypotheses:
`ZeroFieldMoments` is Theorem 1.1, `PairAverageBound` is (4.20), `AverageRatioBound` is (7.12), `PlusBoundaryBound` is the
upper bound of Theorem 14.4.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped BoundedContinuousFunction

namespace RandomFieldIsing

theorem continuous_spinField (R : ℝ) : Continuous (spinField R) := by
  refine (continuous_cellField R).comp (continuous_pi fun i => continuous_const.mul ?_)
  exact (continuous_of_discreteTopology (f := spin)).comp (continuous_apply i)

/-- **Proposition 4.1**, for finitely many strengths with the same disorder.  There are a law `W` on `H⁻²_loc(ℝ³)`, the law of
white noise, a law `P` and for every real `t` a measurable map `Q t` from `H⁻²_loc(ℝ³)` to its probability measures, all of them
the same for all symmetric laws `ν` of variance one, with the following property.  Let `β = β_c`, let the fields `g x` be
independent with the law `ν`, let `k` be a natural number and let `ε j R`, `j < k`, be strengths with `ε j R R^(3/2) / b_R → t j ≥ 0` as `R → ∞`.
Then the field `W_R` of the disorder together with the random laws of `X_R` in the fields `ε j R g` converges in law to
`(w, Q (t 0) w, …, Q (t (k - 1)) w)`, where `w` has the law `W`: the means of every bounded continuous function `Φ` converge.
The map `Q 0` is constant, and its value `P` is the limit of the law of `X_R` in the model without a field.
The first clause says that `disorderedState ε g` is the only Gibbs measure in the field `ε g`.  Under the two integrals the
functions of `w` are measurable up to a set of `W`-measure zero, and for `R ≥ 1` the functions of the fields are measurable. -/
theorem proposition_4_1 {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling)) :
    ∃ (W P : ProbabilityMeasure LocalDual) (Q : ℝ → LocalDual → ProbabilityMeasure LocalDual),
      (∀ (ε : ℝ) (g : Site → ℝ) (μ : ProbabilityMeasure (Site → Bool)),
        IsGibbsMeasure criticalCoupling (fun x => ε * g x) μ ↔ μ = disorderedState ε g) ∧
      (∀ (n : ℕ) (φ : TestFn n), ∫ w, Complex.exp (w.eval n φ * Complex.I) ∂(W : Measure LocalDual)
        = Complex.exp (-(∫ x, φ x ^ 2 : ℝ) / 2)) ∧
      (∀ t, Measurable (Q t)) ∧ (∀ w, Q 0 w = P) ∧ Tendsto (fun R => spinFieldLaw R 0 0) atTop (𝓝 P) ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν →
        ∫ x, x ^ 2 ∂ν = 1 → ∀ (k : ℕ) (t : Fin k → ℝ), (∀ j, 0 ≤ t j) → ∀ ε : Fin k → ℝ → ℝ,
        (∀ j, Tendsto (fun R => ε j R * R ^ (3 / 2 : ℝ) / bScale criticalScale R) atTop (𝓝 (t j))) →
        ∀ Φ : (LocalDual × (Fin k → ProbabilityMeasure LocalDual)) →ᵇ ℝ,
          AEStronglyMeasurable (fun w => Φ (w, fun j => Q (t j) w)) (W : Measure LocalDual) ∧
          (∀ R, 1 ≤ R → StronglyMeasurable fun g => Φ (disorderField R g, fun j => spinFieldLaw R (ε j R) g)) ∧
          Tendsto (fun R => ∫ g, Φ (disorderField R g, fun j => spinFieldLaw R (ε j R) g) ∂fieldLaw ν) atTop
            (𝓝 (∫ w, Φ (w, fun j => Q (t j) w) ∂(W : Measure LocalDual))) := by
  have hβ : 0 ≤ criticalCoupling := (criticalCoupling_pos hratio).le
  obtain ⟨e, K, hA⟩ := exists_criticalBounds hβ hpair hratio hplus
  have hlim := hA.tendsto_plusMean
  obtain ⟨W, P, Q, h1, h2, h3, h4, h5⟩ := exists_joint_limit hA hpair hratio hmom
  refine ⟨W, P, Q, fun ε g μ => ⟨fun h => eq_fieldState_of_isGibbsMeasure hβ hlim _ h, fun h => ?_⟩, h1, h2, h3, h4,
    fun ν _ hsymm hint hvar k t _ ε hε Φ => ?_⟩
  · rw [h]
    exact isGibbsMeasure_fieldState hβ hlim _
  · obtain ⟨h6, h7, h8⟩ := h5 ν hsymm hint hvar k t ε hε Φ
    exact ⟨h6, fun R _ => h7 R, h8⟩

/-- **Theorem 1.4.**  Let `β = β_c`, and let `ε = ε_R` be strengths with `ε_R R^(3/2) / b_R → t ≥ 0`.  Then the field `W_R` of the disorder
together with the random law of `X_R` in the field `ε_R g` converges in law, in `H⁻²_loc(ℝ³) × 𝒫(H⁻²_loc(ℝ³))`, to
`(w, Q t w)`, where `w` is white noise.  The law `W` of white noise and the measurable maps `Q t` are the same for all symmetric
laws `ν` of variance one, and `Q 0` is constant: its value `P` is the limit of the law of `X_R` in the model without a field.
The first clause says that `disorderedState ε g` is the only Gibbs measure in the field `ε g`.  Under the two integrals the
functions of `w` are measurable up to a set of `W`-measure zero, and for `R ≥ 1` the functions of the fields are measurable. -/
theorem theorem_1_4 {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling)) :
    ∃ (W P : ProbabilityMeasure LocalDual) (Q : ℝ → LocalDual → ProbabilityMeasure LocalDual),
      (∀ (ε : ℝ) (g : Site → ℝ) (μ : ProbabilityMeasure (Site → Bool)),
        IsGibbsMeasure criticalCoupling (fun x => ε * g x) μ ↔ μ = disorderedState ε g) ∧
      (∀ (n : ℕ) (φ : TestFn n), ∫ w, Complex.exp (w.eval n φ * Complex.I) ∂(W : Measure LocalDual)
        = Complex.exp (-(∫ x, φ x ^ 2 : ℝ) / 2)) ∧
      (∀ t, Measurable (Q t)) ∧ (∀ w, Q 0 w = P) ∧ Tendsto (fun R => spinFieldLaw R 0 0) atTop (𝓝 P) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
        Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ ε : ℝ → ℝ,
        Tendsto (fun R => ε R * R ^ (3 / 2 : ℝ) / bScale criticalScale R) atTop (𝓝 t) →
        ∀ Φ : (LocalDual × ProbabilityMeasure LocalDual) →ᵇ ℝ,
          AEStronglyMeasurable (fun w => Φ (w, Q t w)) (W : Measure LocalDual) ∧
          (∀ R, 1 ≤ R → StronglyMeasurable fun g => Φ (disorderField R g, spinFieldLaw R (ε R) g)) ∧
          Tendsto (fun R => ∫ g, Φ (disorderField R g, spinFieldLaw R (ε R) g) ∂fieldLaw ν) atTop
            (𝓝 (∫ w, Φ (w, Q t w) ∂(W : Measure LocalDual))) := by
  obtain ⟨W, P, Q, h0, h1, h2, h3, h4, h5⟩ := proposition_4_1 hmom hpair hratio hplus
  refine ⟨W, P, Q, h0, h1, h2, h3, h4, fun t ht ν _ hsymm hint hvar ε hε Φ => ?_⟩
  have hc : Continuous fun q : LocalDual × (Fin 1 → ProbabilityMeasure LocalDual) => (q.1, q.2 0) :=
    continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)
  exact h5 ν hsymm hint hvar 1 (fun _ => t) (fun _ => ht) (fun _ => ε) (fun _ => hε) (Φ.compContinuous ⟨_, hc⟩)

end RandomFieldIsing
