-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.Strength
public import RandomFieldIsing.Amplitude.Truncate
public import RandomFieldIsing.Kernel.Approx

/-!
# The limits for a field on a window of size `L R`

The field is `ε g x` for `x` in the window `[-L R, L R)³` and zero outside.  For two different points `y 0`, `y 1` of space
the scaled means of products of spin means at `⌊R y 0⌋` and `⌊R y 1⌋`, and the scaled mean covariance, have limits that do not
depend on the law of the disorder.  Clipped quotients of the multilinear polynomials with the zero-field kernels have such
limits by the universality theorem, and the errors of clipping are small because the denominator is not small and the squares
of the means are uniformly integrable.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-- A symmetric law of variance one. -/
structure IsNoiseLaw (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  symm : ν.map (fun x => -x) = ν
  square : Integrable (fun x => x ^ 2) ν
  variance : ∫ x, x ^ 2 ∂ν = 1

/-- The field `ε g`, `ε = b_R / R^(3/2)`, on the window of size `L R`, and zero outside. -/
noncomputable def noiseField (β : ℝ) (L : ℕ) (R : ℝ) (g : Site → ℝ) : Site → ℝ :=
  cutField (window L R) fun x => strength β R * g x

theorem noiseField_eq (β : ℝ) (L : ℕ) (R : ℝ) (g : Site → ℝ) :
    noiseField β L R g = mixedField 0 (fun x => if x ∈ window L R then strength β R else 0) g :=
  cutField_eq_mixedField _ _ g

theorem abs_ite_strength_le (β : ℝ) {R : ℝ} (hR : 0 ≤ R) (Q : Finset Site) (x : Site) :
    |if x ∈ Q then strength β R else 0| ≤ strength β R := by
  have h := strength_nonneg β hR
  split_ifs
  · exact (abs_of_nonneg h).le
  · rw [abs_zero]; exact h

/-- The multilinear polynomials with the zero-field kernels and the marked sites `⌊R y e⌋`, `e ∈ A`. -/
noncomputable def markPoly (β : ℝ) (y : Fin 2 → Fin 3 → ℝ) (L : ℕ) (R : ℝ) (g : Site → ℝ) (A : Finset (Fin 2)) : ℝ :=
  multilinear (window L R).powerset (markKernel β (bOf β R) (markSites y R) A) fun i => Real.tanh (strength β R * g i) / bOf β R

section Limits

variable {β Δ e K : ℝ}

/-- The clipped product of two quotients, as a function of the four polynomials. -/
noncomputable def clipProduct (M δ : ℝ) (i j : Fin 2) (v : Finset (Fin 2) → ℝ) : ℝ :=
  clipQuot M δ (v {i}) (v ∅) * clipQuot M δ (v {j}) (v ∅)

theorem abs_clipProduct_le {M : ℝ} (hM : 0 ≤ M) (δ : ℝ) (i j : Fin 2) (v : Finset (Fin 2) → ℝ) :
    |clipProduct M δ i j v| ≤ M ^ 2 := by
  rw [clipProduct, abs_mul, sq]
  exact mul_le_mul (abs_clipQuot_le hM _ _ _) (abs_clipQuot_le hM _ _ _) (abs_nonneg _) hM

theorem abs_clipProduct_sub_le {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (i j : Fin 2) (v w : Finset (Fin 2) → ℝ) :
    |clipProduct M δ i j v - clipProduct M δ i j w| ≤ 2 * M * ((1 + M) / δ) * 3 * ∑ A, |v A - w A| := by
  have hle : ∀ A, |v A - w A| ≤ ∑ A, |v A - w A| := fun A =>
    Finset.single_le_sum (f := fun A => |v A - w A|) (fun _ _ => abs_nonneg _) (Finset.mem_univ A)
  refine (abs_clipQuot_mul_sub_le hM hδ _ _ _ _ _ _).trans ?_
  have h : |v {i} - w {i}| + |v {j} - w {j}| + |v ∅ - w ∅| ≤ 3 * ∑ A, |v A - w A| := by
    linarith [hle {i}, hle {j}, hle ∅]
  rw [mul_assoc (2 * M * ((1 + M) / δ))]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The clipped covariance, as a function of the four polynomials. -/
noncomputable def clipCovar (C M₁ M δ : ℝ) (v : Finset (Fin 2) → ℝ) : ℝ :=
  clip C (clipQuot M₁ δ (v Finset.univ) (v ∅) - clipProduct M δ 0 1 v)

theorem abs_clipCovar_sub_le (C : ℝ) {M₁ M δ : ℝ} (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hδ : 0 < δ) (v w : Finset (Fin 2) → ℝ) :
    |clipCovar C M₁ M δ v - clipCovar C M₁ M δ w|
      ≤ ((1 + M₁) / δ * 2 + 2 * M * ((1 + M) / δ) * 3) * ∑ A, |v A - w A| := by
  have hle : ∀ A, |v A - w A| ≤ ∑ A, |v A - w A| := fun A =>
    Finset.single_le_sum (f := fun A => |v A - w A|) (fun _ _ => abs_nonneg _) (Finset.mem_univ A)
  refine (abs_clip_sub_le _ _ _).trans ?_
  have h1 := abs_clipQuot_sub_le hM₁ hδ (v Finset.univ) (w Finset.univ) (v ∅) (w ∅)
  have h2 := abs_clipProduct_sub_le hM hδ 0 1 v w
  have h3 : (1 + M₁) / δ * (|v Finset.univ - w Finset.univ| + |v ∅ - w ∅|) ≤ (1 + M₁) / δ * (2 * ∑ A, |v A - w A|) :=
    mul_le_mul_of_nonneg_left (by linarith [hle Finset.univ, hle ∅]) (by positivity)
  have h4 : clipQuot M₁ δ (v Finset.univ) (v ∅) - clipProduct M δ 0 1 v
      - (clipQuot M₁ δ (w Finset.univ) (w ∅) - clipProduct M δ 0 1 w)
      = (clipQuot M₁ δ (v Finset.univ) (v ∅) - clipQuot M₁ δ (w Finset.univ) (w ∅))
        - (clipProduct M δ 0 1 v - clipProduct M δ 0 1 w) := by ring
  rw [h4]
  refine (abs_sub _ _).trans ?_
  calc _ ≤ (1 + M₁) / δ * (2 * ∑ A, |v A - w A|) + 2 * M * ((1 + M) / δ) * 3 * ∑ A, |v A - w A| :=
        add_le_add (h1.trans h3) h2
    _ = _ := by ring

theorem measurable_clipQuot (M δ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {n z : Ω → ℝ} (hn : Measurable n) (hz : Measurable z) :
    Measurable fun ω => clipQuot M δ (n ω) (z ω) := by
  unfold clipQuot clip
  exact measurable_const.max (measurable_const.min (hn.div (hz.max measurable_const)))

theorem measurable_markPoly (β : ℝ) (y : Fin 2 → Fin 3 → ℝ) (L : ℕ) (R : ℝ) (A : Finset (Fin 2)) :
    Measurable fun g => markPoly β y L R g A :=
  measurable_multilinear (f := fun t => Real.tanh (strength β R * t) / bOf β R)
    ((field_tanh_continuous.comp (continuous_const.mul continuous_id')).div_const _).measurable _ _

/-- **The limits for the polynomials**: a bounded Lipschitz function of the four polynomials. -/
theorem exists_markPoly_limit (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) {y : Fin 2 → Fin 3 → ℝ}
    (hy : y 0 ≠ y 1) (L : ℕ) {φ : (Finset (Fin 2) → ℝ) → ℝ} {M C : ℝ} (hM : ∀ v, |φ v| ≤ M) (hC : 0 ≤ C)
    (hφ : ∀ v w, |φ v - φ w| ≤ C * ∑ A, |v A - w A|) :
    ∃ ℓ : ℝ, ∀ ν : Measure ℝ, IsNoiseLaw ν →
      Tendsto (fun R : ℝ => ∫ g, φ (markPoly β y L R g) ∂fieldLaw ν) atTop (𝓝 ℓ) := by
  obtain ⟨ℓ, hℓ⟩ := exists_universal_limit (q := Finset (Fin 2))
    (κ := fun A R S => markKernel β (bOf β R) (markSites y R) A S)
    (fun A => stepApprox_markKernel hA hpair hratio hmom hy L A) hM hC hφ
  refine ⟨ℓ, fun ν hν => ?_⟩
  haveI := hν.prob
  have h := hℓ ν _ (disorder_tanh hA.nonneg hA.toAvgBounds ν hν.symm hν.square hν.variance)
  refine h.congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
  simp only [noiseScale_mul_tanh hA.nonneg hR]
  rfl

/-- The scaled means in the window field as quotients of the polynomials. -/
theorem mean_mul_markPoly (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (y : Fin 2 → Fin 3 → ℝ) (L : ℕ) {R : ℝ}
    (hR : 1 ≤ R) (g : Site → ℝ) :
    markPoly β y L R g ∅ = tiltMass β (window L R) (fun x => strength β R * g x) ∧ 0 < markPoly β y L R g ∅ ∧
      (∀ i : Fin 2, bOf β R * siteMean β (noiseField β L R g) (markSites y R i) * markPoly β y L R g ∅
        = markPoly β y L R g {i}) ∧
      bOf β R ^ 2 * (∫ σ, spin (σ (markSites y R 0)) * spin (σ (markSites y R 1))
          ∂(fieldState β (noiseField β L R g) : Measure (Site → Bool))) * markPoly β y L R g ∅
        = markPoly β y L R g Finset.univ := by
  have hb := (bOf_pos hβ hR).ne'
  have h := fun A => markMean_mul_multilinear hβ hplus hb (markSites y R) A (window L R) fun x => strength β R * g x
  refine ⟨multilinear_empty_eq_tiltMass hβ hplus hb _ _ fun x => strength β R * g x, (h ∅).1, fun i => ?_, ?_⟩
  · have h1 := (h {i}).2
    simp only [Finset.card_singleton, pow_one, Finset.prod_singleton] at h1
    exact h1
  · have h1 := (h Finset.univ).2
    simp only [Finset.card_univ, Fintype.card_fin, Fin.prod_univ_two] at h1
    exact h1

/-- The levels of clipping. -/
private theorem exists_levels {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, C * ((p : ℝ) + 1) ^ 2 / ((p : ℝ) + 1) ^ 3 ≤ η := by
  obtain ⟨N, hN⟩ := exists_nat_ge (C / η)
  filter_upwards [eventually_ge_atTop N] with p hp
  have hp0 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have h1 : C / η ≤ (p : ℝ) + 1 := by
    have : (N : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [div_le_iff₀ hη] at h1
  rw [div_le_iff₀ (by positivity)]
  calc C * ((p : ℝ) + 1) ^ 2 ≤ ((p : ℝ) + 1) * η * ((p : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = η * ((p : ℝ) + 1) ^ 3 := by ring

/-- **The product of two scaled means** in the window field. -/
theorem exists_window_product_limit (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) {y : Fin 2 → Fin 3 → ℝ}
    (hy : y 0 ≠ y 1) (L : ℕ) (i j : Fin 2) :
    ∃ ℓ : ℝ, ∀ ν : Measure ℝ, IsNoiseLaw ν →
      Tendsto (fun R : ℝ => ∫ g, (bOf β R * siteMean β (noiseField β L R g) (markSites y R i))
        * (bOf β R * siteMean β (noiseField β L R g) (markSites y R j)) ∂fieldLaw ν) atTop (𝓝 ℓ) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨D, hD, hsq⟩ := exists_siteMean_sq_le hA hpair hratio
  obtain ⟨C, hC, htail⟩ := exists_tiltMass_tail hβ hplus hpair hratio L
  have h := exists_common_limit_of_approx (σ := {ν : Measure ℝ // IsNoiseLaw ν}) (l := (atTop : Filter ℝ))
    (Φ := fun s R => ∫ g, (bOf β R * siteMean β (noiseField β L R g) (markSites y R i))
        * (bOf β R * siteMean β (noiseField β L R g) (markSites y R j)) ∂fieldLaw s.1)
    (Ψ := fun p s R => ∫ g, clipProduct ((p : ℝ) + 1) (Real.exp (-((p : ℝ) + 1) ^ 3)) i j (markPoly β y L R g) ∂fieldLaw s.1)
    (fun p => by
      have hM : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
      obtain ⟨ℓ, hℓ⟩ := exists_markPoly_limit hA hpair hratio hmom hy L
        (abs_clipProduct_le hM (Real.exp (-((p : ℝ) + 1) ^ 3)) i j) (by positivity)
        (abs_clipProduct_sub_le hM (Real.exp_pos _) i j)
      exact ⟨ℓ, fun s => hℓ s.1 s.2⟩)
    (fun s η hη => by
      obtain ⟨ν, hν⟩ := s
      haveI := hν.prob
      -- the level of the uniform integrability
      set θ : ℝ := η / (4 * D) with hθ
      have hθ0 : 0 < θ := by positivity
      obtain ⟨M₀, -, hM₀⟩ := exists_siteMean_tail hA hpair hratio ν hν.symm hν.square hν.variance
        (η := η / 4 * θ) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_ge M₀
      filter_upwards [eventually_ge_atTop N, exists_levels (C := 2 * C) (η := η / 4) (by positivity) (by positivity)]
        with p hp hlevel
      have hp0 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      have hMp : M₀ ≤ (p : ℝ) + 1 := by
        have : (N : ℝ) ≤ p := by exact_mod_cast hp
        linarith
      filter_upwards [eventually_ge_atTop 1] with R hR
      have hR0 : 0 ≤ R := by linarith
      set a : Site → ℝ := fun x => if x ∈ window L R then strength β R else 0 with ha
      have haε : ∀ x, |a x| ≤ strength β R := abs_ite_strength_le β hR0 _
      have hwin : ∀ g, noiseField β L R g = mixedField 0 a g := noiseField_eq β L R
      set δ : ℝ := Real.exp (-((p : ℝ) + 1) ^ 3) with hδ
      have hm : ∀ x, Measurable fun g => bOf β R * siteMean β (noiseField β L R g) x := fun x => by
        simp only [hwin]
        exact measurable_const.mul (measurable_siteMean_mixed hβ hplus 0 a x)
      have hi : ∀ x, Integrable (fun g => (bOf β R * siteMean β (noiseField β L R g) x) ^ 2) (fieldLaw ν) := fun x => by
        simp only [hwin, mul_pow]
        exact (integrable_siteMean_sq hβ hplus ν 0 a x).const_mul _
      have hB : MeasurableSet {g : Site → ℝ | tiltMass β (window L R) (fun x => strength β R * g x) ≤ δ} :=
        measurableSet_le (measurable_tiltMass hβ hplus _ _) measurable_const
      have hPB : (fieldLaw ν).real {g : Site → ℝ | tiltMass β (window L R) (fun x => strength β R * g x) ≤ δ}
          ≤ C / ((p : ℝ) + 1) ^ 3 := by
        have h1 := htail ν hν.symm hν.square hν.variance R hR δ (Real.exp_pos _)
        rw [hδ, Real.log_exp, neg_neg] at h1
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact h1
      have hmain := abs_integral_mul_sub_clip_le (P := fieldLaw ν) (D := D) (τ := η / 4 * θ) (M := (p : ℝ) + 1) (θ := θ)
        (Φ := fun g => clipProduct ((p : ℝ) + 1) δ i j (markPoly β y L R g))
        (hm (markSites y R i)) (hm (markSites y R j))
        ((measurable_clipQuot _ _ (measurable_markPoly β y L R {i}) (measurable_markPoly β y L R ∅)).mul
          (measurable_clipQuot _ _ (measurable_markPoly β y L R {j}) (measurable_markPoly β y L R ∅)))
        (hi _) (hi _) hp0.le hθ0
        (by simp only [hwin]; exact (hsq ν hν.symm hν.square hν.variance R hR a haε _).2)
        (by simp only [hwin]; exact (hsq ν hν.symm hν.square hν.variance R hR a haε _).2)
        (by simp only [hwin]; exact hM₀ _ hMp R hR a haε _)
        (by simp only [hwin]; exact hM₀ _ hMp R hR a haε _)
        hB hPB (fun g => abs_clipProduct_le hp0.le _ _ _ _) (fun g hg => by
          obtain ⟨h1, h2, h3, -⟩ := mean_mul_markPoly hβ hplus y L hR g
          have h4 : δ ≤ markPoly β y L R g ∅ := by
            rw [h1]
            exact (not_le.mp hg).le
          simp only [clipProduct]
          rw [clipQuot_eq_clip h2 h4 (h3 i), clipQuot_eq_clip h2 h4 (h3 j)])
      refine hmain.trans ?_
      have e1 : θ * D = η / 4 := by rw [hθ]; field_simp
      have e2 : η / 4 * θ / θ = η / 4 := mul_div_cancel_right₀ _ hθ0.ne'
      have e3 : 2 * ((p : ℝ) + 1) ^ 2 * (C / ((p : ℝ) + 1) ^ 3) = 2 * C * ((p : ℝ) + 1) ^ 2 / ((p : ℝ) + 1) ^ 3 := by ring
      rw [e1, e2, e3]
      linarith)
  obtain ⟨ℓ, hℓ⟩ := h
  exact ⟨ℓ, fun ν hν => hℓ ⟨ν, hν⟩⟩

/-- **The scaled covariance** in the window field. -/
theorem exists_window_covar_limit (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) {y : Fin 2 → Fin 3 → ℝ}
    (hy : y 0 ≠ y 1) (L : ℕ) :
    ∃ ℓ : ℝ, ∀ ν : Measure ℝ, IsNoiseLaw ν →
      Tendsto (fun R : ℝ => ∫ g, bOf β R ^ 2 * covar β (noiseField β L R g) (fun σ => spin (σ (markSites y R 0)))
        (fun σ => spin (σ (markSites y R 1))) ∂fieldLaw ν) atTop (𝓝 ℓ) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨D, hD, hsq⟩ := exists_siteMean_sq_le hA hpair hratio
  obtain ⟨C, hC, htail⟩ := exists_tiltMass_tail hβ hplus hpair hratio L
  obtain ⟨C₁, hC₁⟩ := exists_markPair_le hβ hpair hratio hy
  set C₀ : ℝ := max C₁ 1 with hC₀
  have hC₀0 : 0 < C₀ := lt_max_of_lt_right one_pos
  have h := exists_common_limit_of_approx (σ := {ν : Measure ℝ // IsNoiseLaw ν}) (l := (atTop : Filter ℝ))
    (Φ := fun s R => ∫ g, bOf β R ^ 2 * covar β (noiseField β L R g) (fun σ => spin (σ (markSites y R 0)))
        (fun σ => spin (σ (markSites y R 1))) ∂fieldLaw s.1)
    (Ψ := fun p s R => ∫ g, clipCovar C₀ (C₀ + ((p : ℝ) + 1) ^ 2) ((p : ℝ) + 1) (Real.exp (-((p : ℝ) + 1) ^ 3))
      (markPoly β y L R g) ∂fieldLaw s.1)
    (fun p => by
      have hM : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
      obtain ⟨ℓ, hℓ⟩ := exists_markPoly_limit hA hpair hratio hmom hy L
        (φ := clipCovar C₀ (C₀ + ((p : ℝ) + 1) ^ 2) ((p : ℝ) + 1) (Real.exp (-((p : ℝ) + 1) ^ 3)))
        (fun v => abs_clip_le hC₀0.le _) (by positivity)
        (abs_clipCovar_sub_le C₀ (by positivity) hM (Real.exp_pos _))
      exact ⟨ℓ, fun s => hℓ s.1 s.2⟩)
    (fun s η hη => by
      obtain ⟨ν, hν⟩ := s
      haveI := hν.prob
      filter_upwards [exists_levels (C := 2 * C₀ * C) (η := η / 2) (by positivity) (by positivity),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8 * C₀ * D / η)] with p hlevel hbig
      have hp0 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      have hp1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
      filter_upwards [eventually_ge_atTop 1] with R hR
      have hR0 : 0 ≤ R := by linarith
      have hb := bOf_nonneg β hR0
      set a : Site → ℝ := fun x => if x ∈ window L R then strength β R else 0 with ha
      have haε : ∀ x, |a x| ≤ strength β R := abs_ite_strength_le β hR0 _
      have hwin : ∀ g, noiseField β L R g = mixedField 0 a g := noiseField_eq β L R
      set δ : ℝ := Real.exp (-((p : ℝ) + 1) ^ 3) with hδ
      have hm : ∀ x, Measurable fun g => bOf β R * siteMean β (noiseField β L R g) x := fun x => by
        simp only [hwin]
        exact measurable_const.mul (measurable_siteMean_mixed hβ hplus 0 a x)
      have hi : ∀ x, Integrable (fun g => (bOf β R * siteMean β (noiseField β L R g) x) ^ 2) (fieldLaw ν) := fun x => by
        simp only [hwin, mul_pow]
        exact (integrable_siteMean_sq hβ hplus ν 0 a x).const_mul _
      have hB₀ : MeasurableSet {g : Site → ℝ | tiltMass β (window L R) (fun x => strength β R * g x) ≤ δ} :=
        measurableSet_le (measurable_tiltMass hβ hplus _ _) measurable_const
      have hB₁ : ∀ x, MeasurableSet {g | (p : ℝ) + 1 < |bOf β R * siteMean β (noiseField β L R g) x|} := fun x =>
        measurableSet_lt measurable_const (hm x).abs
      have hPB₀ : (fieldLaw ν).real {g : Site → ℝ | tiltMass β (window L R) (fun x => strength β R * g x) ≤ δ}
          ≤ C / ((p : ℝ) + 1) ^ 3 := by
        have h1 := htail ν hν.symm hν.square hν.variance R hR δ (Real.exp_pos _)
        rw [hδ, Real.log_exp, neg_neg] at h1
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact h1
      have hPB₁ : ∀ x, (fieldLaw ν).real {g | (p : ℝ) + 1 < |bOf β R * siteMean β (noiseField β L R g) x|}
          ≤ D / ((p : ℝ) + 1) ^ 2 := fun x => measureReal_lt_abs_le (hi x) hp0 (by
            simp only [hwin]
            exact (hsq ν hν.symm hν.square hν.variance R hR a haε _).2)
      have hcov : ∀ g, 0 ≤ bOf β R ^ 2 * covar β (noiseField β L R g) (fun σ => spin (σ (markSites y R 0)))
          (fun σ => spin (σ (markSites y R 1))) ∧ bOf β R ^ 2 * covar β (noiseField β L R g)
            (fun σ => spin (σ (markSites y R 0))) (fun σ => spin (σ (markSites y R 1))) ≤ C₀ := fun g => by
        have h1 := covar_nonneg hβ hplus (noiseField β L R g) (continuous_spin_apply (markSites y R 0))
          (continuous_spin_apply (markSites y R 1)) (spin_monotone _) (spin_monotone _)
        have h2 := covar_spin_le hβ hplus (noiseField β L R g) (markSites y R 0) (markSites y R 1)
        exact ⟨mul_nonneg (sq_nonneg _) h1, (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans
          ((hC₁ R hR).trans (le_max_left _ _))⟩
      have hcovm : Measurable fun g => bOf β R ^ 2 * covar β (noiseField β L R g) (fun σ => spin (σ (markSites y R 0)))
          (fun σ => spin (σ (markSites y R 1))) := by
        simp only [hwin]
        exact measurable_const.mul ((measurable_covar hβ hplus (isLocal_spin _) (isLocal_spin _)).1.comp
          (continuous_mixedField 0 a).measurable)
      have hΦm : Measurable fun g => clipCovar C₀ (C₀ + ((p : ℝ) + 1) ^ 2) ((p : ℝ) + 1) δ (markPoly β y L R g) := by
        unfold clipCovar clipProduct clip
        exact measurable_const.max (measurable_const.min
          ((measurable_clipQuot _ _ (measurable_markPoly β y L R Finset.univ) (measurable_markPoly β y L R ∅)).sub
            ((measurable_clipQuot _ _ (measurable_markPoly β y L R {0}) (measurable_markPoly β y L R ∅)).mul
              (measurable_clipQuot _ _ (measurable_markPoly β y L R {1}) (measurable_markPoly β y L R ∅)))))
      have hmain := abs_integral_sub_le_of_bounded (P := fieldLaw ν) hcovm hΦm (C := C₀)
        (b := C / ((p : ℝ) + 1) ^ 3 + D / ((p : ℝ) + 1) ^ 2 + D / ((p : ℝ) + 1) ^ 2)
        (fun g => by rw [abs_of_nonneg (hcov g).1]; exact (hcov g).2) (fun g => abs_clip_le hC₀0.le _)
        ((hB₀.union (hB₁ (markSites y R 0))).union (hB₁ (markSites y R 1)))
        ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
          (add_le_add hPB₀ (hPB₁ _))) (hPB₁ _))) (fun g hg => by
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, not_lt] at hg
          obtain ⟨⟨hg0, hg1⟩, hg2⟩ := hg
          obtain ⟨h1, h2, h3, h4⟩ := mean_mul_markPoly hβ hplus y L hR g
          have h5 : δ ≤ markPoly β y L R g ∅ := by
            rw [h1]
            exact hg0.le
          have h6 := covar_eq β (noiseField β L R g) (continuous_spin_apply (markSites y R 0))
            (continuous_spin_apply (markSites y R 1))
          set X := bOf β R * siteMean β (noiseField β L R g) (markSites y R 0) with hX
          set Y := bOf β R * siteMean β (noiseField β L R g) (markSites y R 1) with hY
          set T := bOf β R ^ 2 * ∫ σ, spin (σ (markSites y R 0)) * spin (σ (markSites y R 1))
            ∂(fieldState β (noiseField β L R g) : Measure (Site → Bool)) with hT
          have h7 : bOf β R ^ 2 * covar β (noiseField β L R g) (fun σ => spin (σ (markSites y R 0)))
              (fun σ => spin (σ (markSites y R 1))) = T - X * Y := by
            rw [h6, hT, hX, hY]
            simp only [stateExpect, siteMean]
            ring
          have h8 := hcov g
          rw [h7] at h8 ⊢
          have h9 : |X * Y| ≤ ((p : ℝ) + 1) ^ 2 := by
            rw [abs_mul, sq]
            exact mul_le_mul hg1 hg2 (abs_nonneg _) hp0.le
          have h10 : |T| ≤ C₀ + ((p : ℝ) + 1) ^ 2 := by
            have h11 : T = (T - X * Y) + X * Y := by ring
            rw [h11]
            refine (abs_add_le _ _).trans (add_le_add ?_ h9)
            rw [abs_of_nonneg h8.1]
            exact h8.2
          rw [clipCovar, clipProduct, clipQuot_eq_clip h2 h5 h4, clipQuot_eq_clip h2 h5 (h3 0), clipQuot_eq_clip h2 h5 (h3 1),
            clip_of_abs_le h10, clip_of_abs_le hg1, clip_of_abs_le hg2, clip_of_abs_le]
          rw [abs_of_nonneg h8.1]
          exact h8.2)
      refine hmain.trans ?_
      have e1 : 2 * C₀ * (C / ((p : ℝ) + 1) ^ 3) ≤ η / 2 := by
        refine le_trans ?_ hlevel
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp1)
      have e2 : 2 * C₀ * (D / ((p : ℝ) + 1) ^ 2) ≤ η / 4 := by
        have h1 : 8 * C₀ * D / η ≤ ((p : ℝ) + 1) ^ 2 := by nlinarith
        rw [div_le_iff₀ hη] at h1
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      calc 2 * C₀ * (C / ((p : ℝ) + 1) ^ 3 + D / ((p : ℝ) + 1) ^ 2 + D / ((p : ℝ) + 1) ^ 2)
          = 2 * C₀ * (C / ((p : ℝ) + 1) ^ 3) + 2 * C₀ * (D / ((p : ℝ) + 1) ^ 2) + 2 * C₀ * (D / ((p : ℝ) + 1) ^ 2) := by ring
        _ ≤ η := by linarith)
  obtain ⟨ℓ, hℓ⟩ := h
  exact ⟨ℓ, fun ν hν => hℓ ⟨ν, hν⟩⟩

end Limits

end RandomFieldIsing
