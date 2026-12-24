-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Band
public import RandomFieldIsing.Weak.BlockTilt

/-!
# The variance over the fields of the mean of a block spin

Second part of Lemma 2.3: the mean over the fields of the variance of `Z = w ∑_{x ∈ Q} σ_x` bounds the variance over
the fields of the mean of `Z` from below, if the fields on `Q` are `ε g x`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The mean square of a sum of centred independent terms. -/
theorem integral_sum_centred_sq_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hψ1 : ∀ x, |ψ x| ≤ 1) (hψ0 : ∫ x, ψ x ∂ν = 0) (P : Finset Site) :
    ∫ g, (∑ i ∈ P, ψ (g i)) ^ 2 ∂fieldLaw ν ≤ P.card := by
  classical
  have hψi : ∀ i : Site, Measurable fun g : Site → ℝ => ψ (g i) := fun i => hψ.comp (measurable_pi_apply i)
  have hint : ∀ i j : Site, Integrable (fun g : Site → ℝ => ψ (g i) * ψ (g j)) (fieldLaw ν) := fun i j =>
    Integrable.of_bound ((hψi i).mul (hψi j)).aestronglyMeasurable 1 (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (hψ1 _) (abs_nonneg _) (hψ1 _))
  have hij : ∀ i ∈ P, ∀ j ∈ P, ∫ g, ψ (g i) * ψ (g j) ∂fieldLaw ν ≤ if i = j then 1 else 0 := by
    intro i _ j _
    split_ifs with h
    · subst h
      have h1 := integral_mono (hint i i) (integrable_const (1 : ℝ)) fun g => by
        have := abs_le.mp (hψ1 (g i))
        change ψ (g i) * ψ (g i) ≤ 1
        nlinarith
      rwa [integral_const, probReal_univ, one_smul] at h1
    · exact le_of_eq (integral_centred_mul ν i hψ hψ1 hψ0 (hψi j) (M := 1) (fun g => hψ1 _) fun g t => by
        rw [Function.update_of_ne (Ne.symm h)])
  have hsq : ∀ g : Site → ℝ, (∑ i ∈ P, ψ (g i)) ^ 2 = ∑ i ∈ P, ∑ j ∈ P, ψ (g i) * ψ (g j) := fun g => by
    rw [pow_two, Finset.sum_mul_sum]
  simp only [hsq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  calc ∑ i ∈ P, ∫ g, ∑ j ∈ P, ψ (g i) * ψ (g j) ∂fieldLaw ν ≤ ∑ _i ∈ P, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [integral_finsetSum _ fun j _ => hint i j]
        refine (Finset.sum_le_sum fun j hj => hij i hi j hj).trans ?_
        rw [Finset.sum_ite_eq P i, if_pos hi]
    _ = P.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The averaged field derivative against the variance over the fields, for the mean of an increasing function. -/
theorem exists_sq_sum_boxRange_le_variance (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ a : ℝ, ν {a} < 1) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (Λ P : Finset Site) (m a : Site → ℝ)
      (F : (Site → Bool) → ℝ), P ⊆ Λ → (∀ x ∈ P, m x = 0 ∧ a x = ε) → Monotone F → (∀ σ, |F σ| ≤ 1) →
      (c * ε * ∑ i ∈ P, ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν) ^ 2
        ≤ P.card * (∫ g, boxExpect β Λ (mixedField m a g) F ^ 2 ∂fieldLaw ν
            - (∫ g, boxExpect β Λ (mixedField m a g) F ∂fieldLaw ν) ^ 2) := by
  classical
  obtain ⟨c, ψ, hc, hψ, hψ1, hψ0, hlow⟩ := exists_test_function ν hν (U := 6 * β) (by positivity) one_pos
  refine ⟨c, hc, fun ε hε0 hε1 Λ P m a F hP hfield hF hF1 => ?_⟩
  set G : (Site → ℝ) → ℝ := fun g => boxExpect β Λ (mixedField m a g) F with hG
  have hGc : Continuous G := (continuous_boxExpect β Λ F).comp (continuous_mixedField m a)
  have hG1 : ∀ g, |G g| ≤ 1 := fun g => abs_boxExpect_le β Λ _ hF1
  have hψi : ∀ i : Site, Measurable fun g : Site → ℝ => ψ (g i) := fun i => hψ.comp (measurable_pi_apply i)
  set Ψ : (Site → ℝ) → ℝ := fun g => ∑ i ∈ P, ψ (g i) with hΨ
  have hΨm : Measurable Ψ := Finset.measurable_sum _ fun i _ => hψi i
  have hΨ1 : ∀ g, |Ψ g| ≤ P.card := fun g => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => hψ1 (g i)).trans_eq ?_)
    rw [nsmul_eq_mul, mul_one]
  have hGint : Integrable G (fieldLaw ν) := integrable_of_continuous_bounded ν hGc hG1
  have hG2int : Integrable (fun g => G g ^ 2) (fieldLaw ν) :=
    integrable_of_continuous_bounded ν (hGc.pow 2) (M := 1) fun g => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hG1 g)
  have hΨint : Integrable Ψ (fieldLaw ν) :=
    Integrable.of_bound hΨm.aestronglyMeasurable P.card (Eventually.of_forall hΨ1)
  have hΨ2int : Integrable (fun g => Ψ g ^ 2) (fieldLaw ν) :=
    Integrable.of_bound (hΨm.pow_const 2).aestronglyMeasurable ((P.card : ℝ) ^ 2)
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hΨ1 g) 2)
  have hΨGint : Integrable (fun g => Ψ g * G g) (fieldLaw ν) :=
    Integrable.of_bound (hΨm.mul hGc.measurable).aestronglyMeasurable (P.card * 1)
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hΨ1 g) (hG1 g) (abs_nonneg _) (Nat.cast_nonneg _))
  have hψGint : ∀ i : Site, Integrable (fun g : Site → ℝ => ψ (g i) * G g) (fieldLaw ν) := fun i =>
    Integrable.of_bound ((hψi i).mul hGc.measurable).aestronglyMeasurable 1
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (hψ1 _) (abs_nonneg _) (hG1 g))
  -- the sum of the one-site estimates
  have h1 : c * ε * ∑ i ∈ P, ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν
      ≤ ∫ g, Ψ g * G g ∂fieldLaw ν := by
    have h2 : ∫ g, Ψ g * G g ∂fieldLaw ν = ∑ i ∈ P, ∫ g, ψ (g i) * G g ∂fieldLaw ν := by
      rw [← integral_finsetSum _ fun i _ => hψGint i]
      exact integral_congr_ae (Eventually.of_forall fun g => Finset.sum_mul _ _ _)
    rw [h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      mul_integral_boxRange_single_le ν hψ hψ1 hβ le_rfl (hlow ε hε0 hε1) (hP hi) (hfield i hi) hF hF1
  have h0 : 0 ≤ c * ε * ∑ i ∈ P, ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => integral_nonneg fun g =>
      boxRange_nonneg hβ Λ _ _ hF)
  -- `Ψ` is centred
  have hΨ0 : ∫ g, Ψ g ∂fieldLaw ν = 0 := by
    have hi : ∀ i : Site, Integrable (fun g : Site → ℝ => ψ (g i)) (fieldLaw ν) := fun i =>
      Integrable.of_bound (hψi i).aestronglyMeasurable 1 (Eventually.of_forall fun g => hψ1 _)
    rw [hΨ, integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h3 := integral_centred_mul ν i hψ hψ1 hψ0 (K := fun _ => 1) measurable_const (M := 1)
      (fun _ => by rw [abs_one]) fun _ _ => rfl
    simpa only [mul_one] using h3
  have hΨ2 := integral_sum_centred_sq_le ν hψ hψ1 hψ0 P
  -- the inequality of Cauchy and Schwarz
  have key : ∀ t : ℝ, 2 * t * ∫ g, Ψ g * G g ∂fieldLaw ν
      ≤ (∫ g, G g ^ 2 ∂fieldLaw ν - (∫ g, G g ∂fieldLaw ν) ^ 2) + t ^ 2 * P.card := by
    intro t
    set μ := ∫ g, G g ∂fieldLaw ν with hμ
    have i1 : Integrable (fun g => G g ^ 2 + t ^ 2 * Ψ g ^ 2) (fieldLaw ν) := hG2int.add (hΨ2int.const_mul _)
    have i2 : Integrable (fun g => -2 * μ * G g + 2 * t * μ * Ψ g) (fieldLaw ν) :=
      (hGint.const_mul _).add (hΨint.const_mul _)
    have i3 : Integrable (fun g => G g ^ 2 + t ^ 2 * Ψ g ^ 2 + (-2 * μ * G g + 2 * t * μ * Ψ g))
        (fieldLaw ν) := i1.add i2
    have h3 := integral_mono (hΨGint.const_mul (2 * t)) (i3.add (integrable_const (μ ^ 2))) fun g => by
      change 2 * t * (Ψ g * G g)
        ≤ G g ^ 2 + t ^ 2 * Ψ g ^ 2 + (-2 * μ * G g + 2 * t * μ * Ψ g) + μ ^ 2
      nlinarith [sq_nonneg (G g - μ - t * Ψ g)]
    have h4 : ∫ g, (G g ^ 2 + t ^ 2 * Ψ g ^ 2 + (-2 * μ * G g + 2 * t * μ * Ψ g) + μ ^ 2) ∂fieldLaw ν
        = ∫ g, G g ^ 2 ∂fieldLaw ν + t ^ 2 * ∫ g, Ψ g ^ 2 ∂fieldLaw ν - μ ^ 2 := by
      rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_add hG2int (hΨ2int.const_mul _),
        integral_add (hGint.const_mul _) (hΨint.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul, hΨ0, ← hμ]
      ring
    have h5 := mul_le_mul_of_nonneg_left hΨ2 (sq_nonneg t)
    rw [integral_const_mul] at h3
    have h6 := h3.trans_eq h4
    linarith
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  have hn : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hne
  set I := ∫ g, Ψ g * G g ∂fieldLaw ν with hI
  have h6 := key (I / P.card)
  refine (pow_le_pow_left₀ h0 h1 2).trans ?_
  have h7 : 2 * (I / P.card) * I - (I / P.card) ^ 2 * P.card = I ^ 2 / P.card := by field_simp; ring
  have h8 : I ^ 2 / P.card
      ≤ ∫ g, G g ^ 2 ∂fieldLaw ν - (∫ g, G g ∂fieldLaw ν) ^ 2 := by linarith
  rwa [div_le_iff₀ hn, mul_comm] at h8

/-- The mean variance of `Z = w ∑_{x ∈ Q} σ_x` bounds the variance over the fields of the mean of `Z` from below. -/
theorem exists_sq_meanCovar_le_variance (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1)
    {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (Q : Finset Site) (w : ℝ) (m a : Site → ℝ), 0 ≤ w →
      (∀ x ∈ Q, m x = 0 ∧ a x = ε) →
      MemLp (fun g => ∫ σ, linearSum Q (fun _ => w) σ
        ∂(fieldState β (mixedField m a g) : Measure (Site → Bool))) 2 (fieldLaw ν) ∧
      (c * ε * meanCovar β ν m a (linearSum Q fun _ => w) (linearSum Q fun _ => w)) ^ 2
        ≤ w ^ 2 * Q.card * ProbabilityTheory.variance (fun g => ∫ σ, linearSum Q (fun _ => w) σ
            ∂(fieldState β (mixedField m a g) : Measure (Site → Bool))) (fieldLaw ν) := by
  obtain ⟨c, hc, h⟩ := exists_sq_sum_boxRange_le_variance ν hν hβ
  refine ⟨c, hc, fun ε hε0 hε1 Q w m a hw hfield => ?_⟩
  set Z : (Site → Bool) → ℝ := linearSum Q fun _ => w with hZ
  have hZloc : IsLocal Z := isLocal_of_dependsOn (dependsOn_linearSum _ _)
  have hZmono : Monotone Z := linearSum_mono _ fun _ _ => hw
  obtain ⟨M, hM⟩ := hZloc.exists_bound
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  have hcont : ∀ n : ℕ, Continuous fun g : Site → ℝ => boxExpect β (cube n) (mixedField m a g) Z := fun n =>
    (continuous_boxExpect β (cube n) Z).comp (continuous_mixedField m a)
  have hlim : ∀ g : Site → ℝ, Tendsto (fun n => boxExpect β (cube n) (mixedField m a g) Z) atTop
      (𝓝 (∫ σ, Z σ ∂(fieldState β (mixedField m a g) : Measure (Site → Bool)))) := fun g =>
    tendsto_boxExpect_cube hβ hplus (mixedField m a g) hZloc.continuous
  obtain ⟨hXm, hXb, -, hX1⟩ := integrable_and_tendsto_of_cubes ν hcont
    (fun n g => abs_boxExpect_le β (cube n) _ hM) hlim
  obtain ⟨-, -, -, hX2⟩ := integrable_and_tendsto_of_cubes ν
    (f := fun n g => boxExpect β (cube n) (mixedField m a g) Z ^ 2) (fun n => (hcont n).pow 2) (M := M ^ 2)
    (fun n g => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_boxExpect_le β (cube n) _ hM) 2)
    fun g => (hlim g).pow 2
  have hXL : MemLp (fun g => ∫ σ, Z σ ∂(fieldState β (mixedField m a g) : Measure (Site → Bool))) 2
      (fieldLaw ν) := MemLp.of_bound hXm.aestronglyMeasurable M (Eventually.of_forall hXb)
  refine ⟨hXL, ?_⟩
  rw [ProbabilityTheory.variance_eq_sub hXL]
  -- the estimate in a box
  have hbox : ∀ Λ : Finset Site, Q ⊆ Λ →
      (c * ε * ∫ g, boxCov β Λ (mixedField m a g) Z Z ∂fieldLaw ν) ^ 2
        ≤ w ^ 2 * Q.card * (∫ g, boxExpect β Λ (mixedField m a g) Z ^ 2 ∂fieldLaw ν
            - (∫ g, boxExpect β Λ (mixedField m a g) Z ∂fieldLaw ν) ^ 2) := by
    intro Λ hQ
    set q := (M + 1)⁻¹ with hq
    have hq0 : 0 < q := by positivity
    have h1 := h ε hε0 hε1 Λ Q m a (fun σ => q * Z σ) hQ hfield
      (fun σ τ hστ => mul_le_mul_of_nonneg_left (hZmono hστ) hq0.le) fun σ => by
        rw [abs_mul, abs_of_pos hq0, hq, inv_mul_le_iff₀ (by positivity), mul_one]
        exact (hM σ).trans (by linarith)
    simp only [boxRange_const_mul, boxExpect_const_mul, integral_const_mul, mul_pow] at h1
    rw [← Finset.mul_sum] at h1
    have h2 : (c * ε * ∑ i ∈ Q, ∫ g, boxRange β Λ (mixedField m a g) {i} Z ∂fieldLaw ν) ^ 2
        ≤ Q.card * (∫ g, boxExpect β Λ (mixedField m a g) Z ^ 2 ∂fieldLaw ν
            - (∫ g, boxExpect β Λ (mixedField m a g) Z ∂fieldLaw ν) ^ 2) := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hq0 2)
      refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_)) <;> ring
    have hranint : ∀ i : Site, Integrable (fun g : Site → ℝ =>
        boxRange β Λ (mixedField m a g) {i} Z) (fieldLaw ν) := fun i => by
      have h3 : Integrable (fun g : Site → ℝ =>
          boxRange β Λ (mixedField m a g) (({i} : Finset Site) : Set Site) Z) (fieldLaw ν) :=
        integrable_of_continuous_bounded ν
          ((continuous_boxRange β Λ {i} Z).comp (continuous_mixedField m a))
          fun g => abs_boxRange_le hβ Λ (mixedField m a g) _ hM
      simpa only [Finset.coe_singleton] using h3
    have hcovint : Integrable (fun g : Site → ℝ => boxCov β Λ (mixedField m a g) Z Z) (fieldLaw ν) :=
      integrable_of_continuous_bounded ν ((continuous_boxCov β Λ Z Z).comp (continuous_mixedField m a))
        fun g => abs_boxCov_le β Λ _ hM hM
    have h4 : ∫ g, boxCov β Λ (mixedField m a g) Z Z ∂fieldLaw ν
        ≤ w * ∑ i ∈ Q, ∫ g, boxRange β Λ (mixedField m a g) {i} Z ∂fieldLaw ν := by
      rw [← integral_finsetSum _ fun i _ => hranint i, ← integral_const_mul]
      refine integral_mono hcovint ((integrable_finsetSum _ fun i _ => hranint i).const_mul w) fun g => ?_
      change boxCov β Λ (mixedField m a g) Z Z ≤ w * ∑ i ∈ Q, boxRange β Λ (mixedField m a g) {i} Z
      calc boxCov β Λ (mixedField m a g) Z Z
          = ∑ i ∈ Q, w * boxCov β Λ (mixedField m a g) (fun σ => spin (σ i)) Z :=
            boxCov_linearSum_left β Λ _ Q (fun _ => w) Z
        _ ≤ ∑ i ∈ Q, w * boxRange β Λ (mixedField m a g) {i} Z := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ hw
            have h5 : boxCov β Λ (mixedField m a g) (fun σ => spin (σ i)) Z
                = boxCov β Λ (mixedField m a g) Z fun σ => spin (σ i) := by
              simp only [boxCov, mul_comm]
            rw [h5]
            exact boxCov_spin_le_range hβ Λ _ i hZmono
        _ = _ := (Finset.mul_sum _ _ _).symm
    have h6 : 0 ≤ ∫ g, boxCov β Λ (mixedField m a g) Z Z ∂fieldLaw ν :=
      integral_nonneg fun g => boxCov_nonneg hβ Λ _ hZmono hZmono
    have h7 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc.le hε0.le) h6)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg hc.le hε0.le)) 2
    refine h7.trans ?_
    have h8 := mul_le_mul_of_nonneg_left h2 (sq_nonneg w)
    refine (le_of_eq ?_).trans (h8.trans (le_of_eq ?_)) <;> ring
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  refine le_of_tendsto_of_tendsto
    (((tendsto_integral_boxCov hβ hplus ν m a hZloc hZloc).const_mul (c * ε)).pow 2)
    ((hX2.sub (hX1.pow 2)).const_mul (w ^ 2 * Q.card)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn using hbox (cube n) (hN n hn)

end RandomFieldIsing
