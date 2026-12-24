-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.Clip
public import RandomFieldIsing.Multilinear.Universal

/-!
# Truncation of means, and limits from approximations

Two estimates for the difference between the mean of a random variable and the mean of a bounded substitute that agrees
with it outside a small event, and the lemma that a function has a limit if it is close to functions with limits.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-! ### Limits -/

/-- Functions that are close to functions with a limit have a limit.  If the approximations have limits that do not depend
on `s`, the limit does not depend on `s`. -/
theorem exists_common_limit_of_approx {σ ι : Type*} {l : Filter ι} [l.NeBot] {Φ : σ → ι → ℝ} {Ψ : ℕ → σ → ι → ℝ}
    (h1 : ∀ p, ∃ ℓ : ℝ, ∀ s, Tendsto (Ψ p s) l (𝓝 ℓ))
    (h2 : ∀ s, ∀ η : ℝ, 0 < η → ∀ᶠ p in atTop, ∀ᶠ i in l, |Φ s i - Ψ p s i| ≤ η) :
    ∃ ℓ : ℝ, ∀ s, Tendsto (Φ s) l (𝓝 ℓ) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨s₀⟩⟩
  · exact ⟨0, fun s => (hσ.false s).elim⟩
  choose ℓ hℓ using h1
  have hclose : ∀ s, ∀ η : ℝ, 0 < η → ∀ᶠ p in atTop, ∀ᶠ i in l, |Φ s i - ℓ p| ≤ 2 * η := fun s η hη => by
    filter_upwards [h2 s η hη] with p hp
    filter_upwards [hp, Metric.tendsto_nhds.mp (hℓ p s) η hη] with i h3 h4
    rw [Real.dist_eq] at h4
    calc |Φ s i - ℓ p| = |(Φ s i - Ψ p s i) + (Ψ p s i - ℓ p)| := by congr 1; ring
      _ ≤ |Φ s i - Ψ p s i| + |Ψ p s i - ℓ p| := abs_add_le _ _
      _ ≤ 2 * η := by linarith
  have hcauchy : CauchySeq ℓ := by
    refine Metric.cauchySeq_iff'.mpr fun η hη => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hclose s₀ (η / 5) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨i, h3, h4⟩ := ((hN n hn).and (hN N le_rfl)).exists
    rw [Real.dist_eq]
    calc |ℓ n - ℓ N| = |(Φ s₀ i - ℓ N) - (Φ s₀ i - ℓ n)| := by congr 1; ring
      _ ≤ |Φ s₀ i - ℓ N| + |Φ s₀ i - ℓ n| := abs_sub _ _
      _ < η := by linarith
  obtain ⟨ℓ', hℓ'⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨ℓ', fun s => Metric.tendsto_nhds.mpr fun η hη => ?_⟩
  obtain ⟨p, h3, h4⟩ := ((hclose s (η / 4) (by positivity)).and (Metric.tendsto_nhds.mp hℓ' (η / 4) (by positivity))).exists
  filter_upwards [h3] with i h5
  rw [Real.dist_eq] at h4 ⊢
  calc |Φ s i - ℓ'| = |(Φ s i - ℓ p) + (ℓ p - ℓ')| := by congr 1; ring
    _ ≤ |Φ s i - ℓ p| + |ℓ p - ℓ'| := abs_add_le _ _
    _ < η := by linarith

/-! ### Clipping -/

theorem abs_clip_sub_le (M x y : ℝ) : |clip M x - clip M y| ≤ |x - y| := by
  rw [clip, clip]
  have h1 := abs_max_sub_max_le_max (-M) (min M x) (-M) (min M y)
  have h2 := abs_min_sub_min_le_max M x M y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min M x - min M y))] at h1
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] at h2
  exact h1.trans h2

/-- The part that is cut off. -/
theorem abs_sub_clip_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |x - clip M x| ≤ if M < |x| then |x| else 0 := by
  split_ifs with h
  · rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h ⊢
      have h1 : clip M x = M := by rw [clip, min_eq_left h.le, max_eq_right (by linarith)]
      rw [h1, abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos hx] at h ⊢
      have h1 : clip M x = -M := by rw [clip, min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [h1, abs_of_nonpos (by linarith)]
      linarith
  · rw [clip_of_abs_le (not_lt.mp h), sub_self, abs_zero]

/-- The clipped quotient of `n = m z` for `z ≥ δ`. -/
theorem clipQuot_eq_clip {M δ m n z : ℝ} (hz0 : 0 < z) (hz : δ ≤ z) (h : m * z = n) : clipQuot M δ n z = clip M m := by
  rw [clipQuot, max_eq_left hz, ← h, mul_div_cancel_right₀ _ hz0.ne']

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded random variable and a bounded substitute that agree outside `B`. -/
theorem abs_integral_sub_le_of_bounded {Z Φ : Ω → ℝ} (hZ : Measurable Z) (hΦ : Measurable Φ) {C b : ℝ}
    (hZC : ∀ ω, |Z ω| ≤ C) (hΦC : ∀ ω, |Φ ω| ≤ C) {B : Set Ω} (hB : MeasurableSet B) (hPB : P.real B ≤ b)
    (h : ∀ ω, ω ∉ B → Φ ω = Z ω) : |∫ ω, Z ω ∂P - ∫ ω, Φ ω ∂P| ≤ 2 * C * b := by
  have hZi : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable C (Eventually.of_forall hZC)
  have hΦi : Integrable Φ P := Integrable.of_bound hΦ.aestronglyMeasurable C (Eventually.of_forall hΦC)
  have hBi : Integrable (B.indicator fun _ => 2 * C) P := (integrable_const _).indicator hB
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact absurd (measure_univ (μ := P)) (by rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty]; exact zero_ne_one)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hZC ω₀)
  rw [← integral_sub hZi hΦi]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hZi.sub hΦi).abs hBi fun ω => ?_).trans ?_)
  · simp only [Pi.sub_apply]
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      have := abs_sub (Z ω) (Φ ω)
      linarith [hZC ω, hΦC ω]
    · rw [Set.indicator_of_notMem hω, h ω hω, sub_self, abs_zero]
  · rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hPB (by positivity)

/-- **The mean of a product and its truncation.**  `Φ` is the product of the clipped factors outside the event `B`. -/
theorem abs_integral_mul_sub_clip_le {X₀ X₁ Φ : Ω → ℝ} (h₀ : Measurable X₀) (h₁ : Measurable X₁) (hΦ : Measurable Φ)
    (i₀ : Integrable (fun ω => X₀ ω ^ 2) P) (i₁ : Integrable (fun ω => X₁ ω ^ 2) P) {D τ M θ b : ℝ} (hM : 0 ≤ M)
    (hθ : 0 < θ) (hD₀ : ∫ ω, X₀ ω ^ 2 ∂P ≤ D) (hD₁ : ∫ ω, X₁ ω ^ 2 ∂P ≤ D)
    (hτ₀ : ∫ ω in {ω | M < |X₀ ω|}, X₀ ω ^ 2 ∂P ≤ τ) (hτ₁ : ∫ ω in {ω | M < |X₁ ω|}, X₁ ω ^ 2 ∂P ≤ τ)
    {B : Set Ω} (hB : MeasurableSet B) (hPB : P.real B ≤ b) (hΦM : ∀ ω, |Φ ω| ≤ M ^ 2)
    (h : ∀ ω, ω ∉ B → Φ ω = clip M (X₀ ω) * clip M (X₁ ω)) :
    |∫ ω, X₀ ω * X₁ ω ∂P - ∫ ω, Φ ω ∂P| ≤ θ * D + τ / θ + 2 * M ^ 2 * b := by
  have hS₀ : MeasurableSet {ω | M < |X₀ ω|} := measurableSet_lt measurable_const h₀.abs
  have hS₁ : MeasurableSet {ω | M < |X₁ ω|} := measurableSet_lt measurable_const h₁.abs
  have hprod : Integrable (fun ω => X₀ ω * X₁ ω) P := by
    refine (i₀.add i₁).mono' (h₀.mul h₁).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, ← sq_abs (X₀ ω), ← sq_abs (X₁ ω)]
    nlinarith [sq_nonneg (|X₀ ω| - |X₁ ω|), abs_nonneg (X₀ ω), abs_nonneg (X₁ ω), mul_nonneg (abs_nonneg (X₀ ω)) (abs_nonneg (X₁ ω))]
  have hΦi : Integrable Φ P := Integrable.of_bound hΦ.aestronglyMeasurable (M ^ 2) (Eventually.of_forall hΦM)
  set T₀ : Ω → ℝ := {ω | M < |X₀ ω|}.indicator fun ω => X₀ ω ^ 2 with hT₀
  set T₁ : Ω → ℝ := {ω | M < |X₁ ω|}.indicator fun ω => X₁ ω ^ 2 with hT₁
  set I : Ω → ℝ := B.indicator fun _ => 2 * M ^ 2 with hI
  have iT₀ : Integrable T₀ P := i₀.indicator hS₀
  have iT₁ : Integrable T₁ P := i₁.indicator hS₁
  have iI : Integrable I P := (integrable_const _).indicator hB
  have hcut : ∀ (x : ℝ), (if M < |x| then |x| else 0) ^ 2 = if M < |x| then x ^ 2 else 0 := fun x => by
    split_ifs
    · exact sq_abs x
    · norm_num
  -- one product with a part that is cut off
  have hyoung : ∀ s t : ℝ, |s| * (if M < |t| then |t| else 0)
      ≤ θ / 2 * s ^ 2 + 1 / (2 * θ) * if M < |t| then t ^ 2 else 0 := fun s t => by
    rw [← hcut t, ← sq_abs s]
    set u := if M < |t| then |t| else 0
    have h2 : θ / 2 * |s| ^ 2 + 1 / (2 * θ) * u ^ 2 - |s| * u = 1 / (2 * θ) * (θ * |s| - u) ^ 2 := by
      field_simp
      ring
    have h3 : 0 ≤ 1 / (2 * θ) * (θ * |s| - u) ^ 2 := by positivity
    linarith
  have hpt : ∀ ω, |X₀ ω * X₁ ω - Φ ω| ≤ θ / 2 * X₀ ω ^ 2 + θ / 2 * X₁ ω ^ 2 + (1 / (2 * θ) * T₀ ω + 1 / (2 * θ) * T₁ ω)
      + I ω := by
    intro ω
    have h2 : |X₀ ω * X₁ ω - clip M (X₀ ω) * clip M (X₁ ω)| ≤ θ / 2 * X₀ ω ^ 2 + θ / 2 * X₁ ω ^ 2
        + (1 / (2 * θ) * T₀ ω + 1 / (2 * θ) * T₁ ω) := by
      have h3 : X₀ ω * X₁ ω - clip M (X₀ ω) * clip M (X₁ ω)
          = X₀ ω * (X₁ ω - clip M (X₁ ω)) + (X₀ ω - clip M (X₀ ω)) * clip M (X₁ ω) := by ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h4 := (mul_le_mul_of_nonneg_left (abs_sub_clip_le hM (X₁ ω)) (abs_nonneg (X₀ ω))).trans (hyoung _ _)
      have h5 : |X₀ ω - clip M (X₀ ω)| * |clip M (X₁ ω)| ≤ |X₁ ω| * if M < |X₀ ω| then |X₀ ω| else 0 := by
        rw [mul_comm]
        refine mul_le_mul (abs_clip_le_abs hM _) (abs_sub_clip_le hM _) (abs_nonneg _) (abs_nonneg _)
      have h6 := h5.trans (hyoung _ _)
      have h7 : T₀ ω = if M < |X₀ ω| then X₀ ω ^ 2 else 0 := by simp only [hT₀, Set.indicator_apply, Set.mem_setOf_eq]
      have h8 : T₁ ω = if M < |X₁ ω| then X₁ ω ^ 2 else 0 := by simp only [hT₁, Set.indicator_apply, Set.mem_setOf_eq]
      rw [h7, h8]
      linarith
    by_cases hω : ω ∈ B
    · have h3 : I ω = 2 * M ^ 2 := Set.indicator_of_mem hω _
      have h4 : |clip M (X₀ ω) * clip M (X₁ ω)| ≤ M ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (abs_clip_le hM _) (abs_clip_le hM _) (abs_nonneg _) hM
      have h5 : |X₀ ω * X₁ ω - Φ ω| ≤ |X₀ ω * X₁ ω - clip M (X₀ ω) * clip M (X₁ ω)|
          + (|clip M (X₀ ω) * clip M (X₁ ω)| + |Φ ω|) := by
        have h6 : X₀ ω * X₁ ω - Φ ω = (X₀ ω * X₁ ω - clip M (X₀ ω) * clip M (X₁ ω))
            + (clip M (X₀ ω) * clip M (X₁ ω) - Φ ω) := by ring
        rw [h6]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      linarith [hΦM ω]
    · have h3 : I ω = 0 := Set.indicator_of_notMem hω _
      rw [h ω hω, h3, add_zero]
      exact h2
  have iS : Integrable (fun ω => θ / 2 * X₀ ω ^ 2 + θ / 2 * X₁ ω ^ 2) P := (i₀.const_mul _).add (i₁.const_mul _)
  have iT : Integrable (fun ω => 1 / (2 * θ) * T₀ ω + 1 / (2 * θ) * T₁ ω) P := (iT₀.const_mul _).add (iT₁.const_mul _)
  have iST : Integrable (fun ω => θ / 2 * X₀ ω ^ 2 + θ / 2 * X₁ ω ^ 2 + (1 / (2 * θ) * T₀ ω + 1 / (2 * θ) * T₁ ω)) P :=
    iS.add iT
  rw [← integral_sub hprod hΦi]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hprod.sub hΦi).abs (iST.add iI) hpt).trans ?_)
  have e1 : ∫ ω, T₀ ω ∂P ≤ τ := by rw [hT₀, integral_indicator hS₀]; exact hτ₀
  have e2 : ∫ ω, T₁ ω ∂P ≤ τ := by rw [hT₁, integral_indicator hS₁]; exact hτ₁
  have e3 : ∫ ω, I ω ∂P ≤ 2 * M ^ 2 * b := by
    rw [hI, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hPB (by positivity)
  have hsum : ∫ ω, (θ / 2 * X₀ ω ^ 2 + θ / 2 * X₁ ω ^ 2 + (1 / (2 * θ) * T₀ ω + 1 / (2 * θ) * T₁ ω) + I ω) ∂P
      = θ / 2 * ∫ ω, X₀ ω ^ 2 ∂P + θ / 2 * ∫ ω, X₁ ω ^ 2 ∂P + (1 / (2 * θ) * ∫ ω, T₀ ω ∂P + 1 / (2 * θ) * ∫ ω, T₁ ω ∂P)
        + ∫ ω, I ω ∂P := by
    rw [integral_add iST iI, integral_add iS iT, integral_add (i₀.const_mul _) (i₁.const_mul _),
      integral_add (iT₀.const_mul _) (iT₁.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
  refine (le_of_eq hsum).trans ?_
  have hθ2 : 0 ≤ 1 / (2 * θ) := by positivity
  have f1 := mul_le_mul_of_nonneg_left hD₀ (by positivity : 0 ≤ θ / 2)
  have f2 := mul_le_mul_of_nonneg_left hD₁ (by positivity : 0 ≤ θ / 2)
  have f3 := mul_le_mul_of_nonneg_left e1 hθ2
  have f4 := mul_le_mul_of_nonneg_left e2 hθ2
  have f5 : 1 / (2 * θ) * τ + 1 / (2 * θ) * τ = τ / θ := by field_simp; ring
  linarith

/-- Chebyshev's inequality for the second moment. -/
theorem measureReal_lt_abs_le {X : Ω → ℝ} (i : Integrable (fun ω => X ω ^ 2) P) {D M : ℝ} (hM : 0 < M)
    (hD : ∫ ω, X ω ^ 2 ∂P ≤ D) : P.real {ω | M < |X ω|} ≤ D / M ^ 2 := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (X ω)) i (M ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) (sq_nonneg M)) (h1.trans hD)
  have h2 : M < |X ω| := hω
  change M ^ 2 ≤ X ω ^ 2
  rw [← sq_abs (X ω)]
  exact pow_le_pow_left₀ hM.le h2.le 2

end Prob

end RandomFieldIsing
