-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.SiteMean
public import RandomFieldIsing.Field.Average
public import RandomFieldIsing.Kernel.PairBound
public import RandomFieldIsing.Multilinear.Criterion

/-!
# The denominator is not small

`tiltMass β Q f` is the zero-field mean of `∏_{i ∈ Q} (1 + tanh (f i) σ_i)`.  For the fields `ε g` its mean over the fields
is one, and the mean of `-log` of it is at most a constant if `Q` is a window of size `L R` and `ε = b_R / R^(3/2)`.
The proof adds the sites one by one: the factor of a new site is `1 + tanh (ε g_i) m`, where the mean `m` does not depend
on `g_i` and stays away from one, and `-log (1 + x) ≤ -x + x² / (1 - τ)`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The zero-field mean of `∏_{i ∈ Q} (1 + tanh (f i) σ_i)`. -/
noncomputable def tiltMass (β : ℝ) (Q : Finset Site) (f : Site → ℝ) : ℝ :=
  ∫ σ, ∏ i ∈ Q, (1 + Real.tanh (f i) * spin (σ i)) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool))

theorem neg_log_one_add_le {x τ : ℝ} (hτ : τ < 1) (hx : |x| ≤ τ) :
    -Real.log (1 + x) ≤ -x + (1 - τ)⁻¹ * x ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have h3 : 0 < 1 + x := by linarith
  have h4 := Real.log_le_sub_one_of_pos (inv_pos.mpr h3)
  rw [Real.log_inv] at h4
  refine h4.trans ?_
  have h5 : (1 + x)⁻¹ - 1 = -x + (1 + x)⁻¹ * x ^ 2 := by field_simp; ring
  have h6 : (1 + x)⁻¹ ≤ (1 - τ)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  rw [h5]
  linarith [mul_le_mul_of_nonneg_right h6 (sq_nonneg x)]

theorem tiltMass_congr (β : ℝ) {Q : Finset Site} {f f' : Site → ℝ} (h : ∀ i ∈ Q, f i = f' i) :
    tiltMass β Q f = tiltMass β Q f' := by
  rw [tiltMass, tiltMass]
  refine congrArg _ (funext fun σ => Finset.prod_congr rfl fun i hi => by rw [h i hi])

theorem cutField_update {Q : Finset Site} {i : Site} (hi : i ∉ Q) (ε : ℝ) (g : Site → ℝ) (t : ℝ) :
    cutField Q (fun x => ε * Function.update g i t x) = cutField Q fun x => ε * g x := by
  classical
  funext x
  by_cases hx : x ∈ Q
  · have hxi : x ≠ i := fun h => hi (h ▸ hx)
    simp only [cutField, if_pos hx, Function.update_of_ne hxi]
  · simp only [cutField, if_neg hx]

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The denominator of `markMean_mul_multilinear`. -/
theorem multilinear_empty_eq_tiltMass {b : ℝ} (hb : b ≠ 0) (u : Fin 2 → Site) (Q : Finset Site) (f : Site → ℝ) :
    multilinear Q.powerset (markKernel β b u ∅) (fun i => Real.tanh (f i) / b) = tiltMass β Q f := by
  rw [multilinear_markKernel_eq hβ hplus hb u ∅ Q fun i => Real.tanh (f i)]
  simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul]
  rfl

theorem tiltMass_pos (Q : Finset Site) (f : Site → ℝ) : 0 < tiltMass β Q f := by
  rw [← multilinear_empty_eq_tiltMass hβ hplus one_ne_zero (fun _ => 0) Q f]
  exact (markMean_mul_multilinear hβ hplus one_ne_zero (fun _ => 0) ∅ Q f).1

theorem siteMean_mul_tiltMass (Q : Finset Site) (f : Site → ℝ) (i : Site) :
    siteMean β (cutField Q f) i * tiltMass β Q f
      = ∫ σ, spin (σ i) * ∏ j ∈ Q, (1 + Real.tanh (f j) * spin (σ j))
          ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
  have h := (markMean_mul_multilinear hβ hplus one_ne_zero (fun _ => i) {0} Q f).2
  rw [multilinear_empty_eq_tiltMass hβ hplus one_ne_zero (fun _ => i) Q f,
    multilinear_markKernel_eq hβ hplus one_ne_zero (fun _ => i) {0} Q fun j => Real.tanh (f j)] at h
  simp only [one_pow, one_mul, Finset.prod_singleton] at h
  exact h

/-- One more site. -/
theorem tiltMass_insert {Q : Finset Site} {i : Site} (hi : i ∉ Q) (f : Site → ℝ) :
    tiltMass β (insert i Q) f = tiltMass β Q f * (1 + Real.tanh (f i) * siteMean β (cutField Q f) i) := by
  have hc : Continuous fun σ : Site → Bool => ∏ j ∈ Q, (1 + Real.tanh (f j) * spin (σ j)) :=
    continuous_finset_prod _ fun j _ => continuous_const.add (continuous_const.mul (continuous_spin_apply j))
  have h := siteMean_mul_tiltMass hβ hplus Q f i
  have h1 : tiltMass β (insert i Q) f = tiltMass β Q f
      + Real.tanh (f i) * ∫ σ, spin (σ i) * ∏ j ∈ Q, (1 + Real.tanh (f j) * spin (σ j))
          ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
    have hadd := integral_add (μ := (fieldState β (fun _ => 0) : Measure (Site → Bool)))
      (f := fun σ => ∏ j ∈ Q, (1 + Real.tanh (f j) * spin (σ j)))
      (g := fun σ => Real.tanh (f i) * (spin (σ i) * ∏ j ∈ Q, (1 + Real.tanh (f j) * spin (σ j))))
      (integrable_of_continuous hc _) ((integrable_of_continuous ((continuous_spin_apply i).mul hc) _).const_mul _)
    rw [tiltMass, tiltMass, ← integral_const_mul, ← hadd]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [Finset.prod_insert hi]
    ring
  rw [h1, ← h]
  ring

/-- The factor of a new site. -/
theorem abs_tanh_mul_siteMean_le {Q : Finset Site} {i : Site} (hi : i ∉ Q) (f : Site → ℝ) (t : ℝ) :
    |Real.tanh t * siteMean β (cutField Q f) i| ≤ Real.tanh (6 * β) := by
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one t).le).trans ?_
  exact abs_siteMean_le_tanh hβ hplus (by rw [cutField, if_neg hi])

/-- For a fixed finite set the denominator and its logarithm are bounded. -/
theorem exists_tiltMass_bound (Q : Finset Site) :
    ∃ M : ℝ, ∀ f : Site → ℝ, |tiltMass β Q f| ≤ M ∧ |Real.log (tiltMass β Q f)| ≤ M := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨1, fun f => ?_⟩
    have h : tiltMass β ∅ f = 1 := by simp [tiltMass]
    rw [h]
    norm_num
  | insert i Q hi ih =>
    obtain ⟨M, hM⟩ := ih
    have hτ : Real.tanh (6 * β) < 1 := (abs_lt.mp (Real.abs_tanh_lt_one (6 * β))).2
    refine ⟨max (M * 2) (M + (Real.log 2 - Real.log (1 - Real.tanh (6 * β)))), fun f => ?_⟩
    have hZ := tiltMass_pos hβ hplus Q f
    obtain ⟨h1, h2⟩ := hM f
    obtain ⟨h3, h4⟩ := abs_le.mp (abs_tanh_mul_siteMean_le hβ hplus hi f (f i))
    rw [tiltMass_insert hβ hplus hi f]
    set w : ℝ := 1 + Real.tanh (f i) * siteMean β (cutField Q f) i with hw
    have hw0 : 0 < 1 - Real.tanh (6 * β) := by linarith
    have hw1 : 1 - Real.tanh (6 * β) ≤ w := by linarith
    have hw2 : w ≤ 2 := by linarith
    have hwpos : 0 < w := by linarith
    refine ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩
    · rw [abs_mul, abs_of_pos hwpos]
      exact mul_le_mul h1 hw2 hwpos.le ((abs_nonneg _).trans h1)
    · rw [Real.log_mul hZ.ne' hwpos.ne']
      refine (abs_add_le _ _).trans (add_le_add h2 ?_)
      have h5 := Real.log_le_log hw0 hw1
      have h6 := Real.log_le_log hwpos hw2
      have h7 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h8 : Real.log (1 - Real.tanh (6 * β)) ≤ 0 := Real.log_nonpos hw0.le (by
        have h9 : 0 ≤ Real.tanh (6 * β) := (abs_nonneg _).trans (abs_tanh_mul_siteMean_le hβ hplus hi f (f i))
        linarith)
      rw [abs_le]
      constructor <;> linarith

theorem measurable_tiltMass (Q : Finset Site) (ε : ℝ) :
    Measurable fun g : Site → ℝ => tiltMass β Q fun x => ε * g x := by
  have hf : Measurable fun t : ℝ => Real.tanh (ε * t) / 1 :=
    ((field_tanh_continuous.comp (continuous_const.mul continuous_id')).div_const 1).measurable
  have h := measurable_multilinear hf Q.powerset (markKernel β 1 (fun _ => 0) ∅)
  have heq : (fun g : Site → ℝ => tiltMass β Q fun x => ε * g x)
      = fun g => multilinear Q.powerset (markKernel β 1 (fun _ => 0) ∅) fun i => Real.tanh (ε * g i) / 1 :=
    funext fun g => (multilinear_empty_eq_tiltMass hβ hplus one_ne_zero (fun _ => 0) Q fun x => ε * g x).symm
  rw [heq]
  exact h

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
  (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)

omit hβ hplus in
include hsymm in
theorem integral_tanh_eq_zero (ε : ℝ) : ∫ x, Real.tanh (ε * x) ∂ν = 0 := by
  have hc : Continuous fun x : ℝ => Real.tanh (ε * x) := field_tanh_continuous.comp (continuous_const.mul continuous_id')
  have h : ∫ x, Real.tanh (ε * x) ∂ν = ∫ x, Real.tanh (ε * -x) ∂ν := by
    conv_lhs => rw [← hsymm]
    exact integral_map measurable_neg.aemeasurable (by rw [hsymm]; exact hc.aestronglyMeasurable)
  simp only [mul_neg, Real.tanh_neg, integral_neg] at h
  linarith

omit hβ hplus in
include hint hvar in
theorem integral_tanh_sq_le (ε : ℝ) : ∫ x, Real.tanh (ε * x) ^ 2 ∂ν ≤ ε ^ 2 := by
  have hc : Continuous fun x : ℝ => Real.tanh (ε * x) := field_tanh_continuous.comp (continuous_const.mul continuous_id')
  have h1 : Integrable (fun x => Real.tanh (ε * x) ^ 2) ν :=
    Integrable.of_bound (hc.pow 2).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le)
  have h2 := integral_mono h1 (hint.const_mul (ε ^ 2)) fun x => by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (field_tanh_abs (ε * x)) 2
    rw [sq_abs, sq_abs, mul_pow] at h3
    exact h3
  rwa [integral_const_mul, hvar, mul_one] at h2

omit hβ hplus in
/-- A function of the field at `i` and a function of the other fields are independent. -/
theorem integral_mul_of_update (i : Site) {φ : ℝ → ℝ} (hφ : Measurable φ) {A : ℝ} (hA : ∀ x, |φ x| ≤ A)
    {K : (Site → ℝ) → ℝ} (hK : Measurable K) {M : ℝ} (hM : ∀ g, |K g| ≤ M)
    (hKi : ∀ g t, K (Function.update g i t) = K g) :
    ∫ g, φ (g i) * K g ∂fieldLaw ν = (∫ x, φ x ∂ν) * ∫ g, K g ∂fieldLaw ν := by
  have h := (integral_update_field ν i (H := fun g => φ (g i) * K g)
    ((hφ.comp (measurable_pi_apply i)).mul hK) (M := A * M) fun g => by
      rw [abs_mul]
      exact mul_le_mul (hA _) (hM g) (abs_nonneg _) ((abs_nonneg _).trans (hA 0))).2
  rw [h]
  simp only [Function.update_self, hKi, integral_mul_const, integral_const_mul]

include hsymm hint hvar

/-- **The mean of the denominator, and of minus its logarithm.** -/
theorem integral_tiltMass (ε : ℝ) (W : Finset Site) {Q : Finset Site} (hQ : Q ⊆ W) :
    ∫ g, tiltMass β Q (fun x => ε * g x) ∂fieldLaw ν = 1 ∧
      ∫ g, -Real.log (tiltMass β Q fun x => ε * g x) ∂fieldLaw ν
        ≤ ∑ i ∈ Q, (1 - Real.tanh (6 * β))⁻¹ * (ε ^ 2 * ∑ j ∈ W, (|ε| * stateCorr β 2 ![i, j]) ^ 2) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    have h : ∀ f : Site → ℝ, tiltMass β ∅ f = 1 := fun f => by simp [tiltMass]
    simp only [h, Real.log_one, neg_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_zero,
      Finset.sum_empty, le_refl, and_self]
  | insert i Q hi ih =>
    obtain ⟨ih1, ih2⟩ := ih ((Finset.subset_insert i Q).trans hQ)
    obtain ⟨M, hM⟩ := exists_tiltMass_bound hβ hplus Q
    have hτ : Real.tanh (6 * β) < 1 := (abs_lt.mp (Real.abs_tanh_lt_one (6 * β))).2
    set Z : (Site → ℝ) → ℝ := fun g => tiltMass β Q fun x => ε * g x with hZdef
    set m : (Site → ℝ) → ℝ := fun g => siteMean β (cutField Q fun x => ε * g x) i with hmdef
    set ψ : ℝ → ℝ := fun t => Real.tanh (ε * t) with hψdef
    have hψ : Measurable ψ := (field_tanh_continuous.comp (continuous_const.mul continuous_id')).measurable
    have hψ1 : ∀ t, |ψ t| ≤ 1 := fun t => (Real.abs_tanh_lt_one _).le
    have hψ0 : ∫ x, ψ x ∂ν = 0 := integral_tanh_eq_zero ν hsymm ε
    have hZm : Measurable Z := measurable_tiltMass hβ hplus Q ε
    have hmm : Measurable m := by
      have h := measurable_siteMean_mixed hβ hplus 0 (fun x => if x ∈ Q then ε else 0) i
      simpa only [hmdef, cutField_eq_mixedField] using h
    have hm1 : ∀ g, |m g| ≤ 1 := fun g => abs_siteMean_le_one hβ hplus _ i
    have hmi : ∀ g t, m (Function.update g i t) = m g := fun g t => by
      simp only [hmdef, cutField_update hi]
    have hZi : ∀ g t, Z (Function.update g i t) = Z g := fun g t =>
      tiltMass_congr β fun x hx => by rw [Function.update_of_ne fun h : x = i => hi (by rw [← h]; exact hx)]
    have hZpos : ∀ g, 0 < Z g := fun g => tiltMass_pos hβ hplus Q _
    have hstep : ∀ g : Site → ℝ, tiltMass β (insert i Q) (fun x => ε * g x) = Z g * (1 + ψ (g i) * m g) := fun g =>
      tiltMass_insert hβ hplus hi _
    have hsmall : ∀ g : Site → ℝ, |ψ (g i) * m g| ≤ Real.tanh (6 * β) := fun g =>
      abs_tanh_mul_siteMean_le hβ hplus hi _ _
    have hψm : Measurable fun g : Site → ℝ => ψ (g i) := hψ.comp (measurable_pi_apply i)
    have hZint : Integrable Z (fieldLaw ν) :=
      Integrable.of_bound hZm.aestronglyMeasurable M (Eventually.of_forall fun g => (hM _).1)
    have hLint : Integrable (fun g => -Real.log (Z g)) (fieldLaw ν) :=
      (Integrable.of_bound hZm.log.aestronglyMeasurable M (Eventually.of_forall fun g => (hM _).2)).neg
    have hmZ : ∀ g, |m g * Z g| ≤ M := fun g => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hm1 g)).trans (hM _).1
    constructor
    · have h1 : ∀ g : Site → ℝ, tiltMass β (insert i Q) (fun x => ε * g x) = Z g + ψ (g i) * (m g * Z g) := fun g => by
        rw [hstep]
        ring
      simp only [h1]
      rw [integral_add hZint, ih1, integral_centred_mul ν i hψ hψ1 hψ0 (K := fun g => m g * Z g) (hmm.mul hZm) hmZ
        fun g t => by simp only [hmi, hZi], add_zero]
      exact Integrable.of_bound (hψm.mul (hmm.mul hZm)).aestronglyMeasurable M (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hψ1 _)).trans (hmZ g))
    · have hpt : ∀ g : Site → ℝ, -Real.log (tiltMass β (insert i Q) fun x => ε * g x)
          ≤ -Real.log (Z g) + (-(ψ (g i) * m g) + (1 - Real.tanh (6 * β))⁻¹ * (ψ (g i) ^ 2 * m g ^ 2)) := fun g => by
        have h1 := (abs_le.mp (hsmall g)).1
        rw [hstep, Real.log_mul (hZpos g).ne' (by linarith), neg_add]
        have h2 := neg_log_one_add_le hτ (hsmall g)
        rw [mul_pow] at h2
        linarith
      have hint1 : Integrable (fun g : Site → ℝ => ψ (g i) * m g) (fieldLaw ν) :=
        Integrable.of_bound (hψm.mul hmm).aestronglyMeasurable 1 (Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_one₀ (hψ1 _) (abs_nonneg _) (hm1 g))
      have hint2 : Integrable (fun g : Site → ℝ => ψ (g i) ^ 2 * m g ^ 2) (fieldLaw ν) :=
        Integrable.of_bound ((hψm.pow_const 2).mul (hmm.pow_const 2)).aestronglyMeasurable 1 (Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (hψ1 _)) (by positivity) (pow_le_one₀ (abs_nonneg _) (hm1 g)))
      have hint1n : Integrable (fun g : Site → ℝ => -(ψ (g i) * m g)) (fieldLaw ν) := hint1.neg
      have hint2c : Integrable (fun g : Site → ℝ => (1 - Real.tanh (6 * β))⁻¹ * (ψ (g i) ^ 2 * m g ^ 2)) (fieldLaw ν) :=
        hint2.const_mul _
      have hint12 : Integrable (fun g : Site → ℝ => -(ψ (g i) * m g)
          + (1 - Real.tanh (6 * β))⁻¹ * (ψ (g i) ^ 2 * m g ^ 2)) (fieldLaw ν) := hint1n.add hint2c
      obtain ⟨M', hM'⟩ := exists_tiltMass_bound hβ hplus (insert i Q)
      have hint3 : Integrable (fun g : Site → ℝ => -Real.log (tiltMass β (insert i Q) fun x => ε * g x)) (fieldLaw ν) :=
        (Integrable.of_bound (measurable_tiltMass hβ hplus (insert i Q) ε).log.aestronglyMeasurable M'
          (Eventually.of_forall fun g => (hM' _).2)).neg
      have h1 := integral_mono hint3 (hLint.add hint12) hpt
      have h2 : ∫ g, (-Real.log (Z g) + (-(ψ (g i) * m g) + (1 - Real.tanh (6 * β))⁻¹ * (ψ (g i) ^ 2 * m g ^ 2)))
          ∂fieldLaw ν = (∫ g, -Real.log (Z g) ∂fieldLaw ν)
            + (1 - Real.tanh (6 * β))⁻¹ * ((∫ x, ψ x ^ 2 ∂ν) * ∫ g, m g ^ 2 ∂fieldLaw ν) := by
        rw [integral_add hLint hint12, integral_add hint1n hint2c,
          integral_neg (fun g : Site → ℝ => ψ (g i) * m g),
          integral_centred_mul ν i hψ hψ1 hψ0 hmm hm1 hmi, neg_zero, zero_add, integral_const_mul,
          integral_mul_of_update ν i (φ := fun x => ψ x ^ 2) (hψ.pow_const 2) (A := 1) (fun x => by
            rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (hψ1 x)) (hmm.pow_const 2) (M := 1) (fun g => by
            rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (hm1 g)) fun g t => by simp only [hmi]]
      have h3 : ∫ g, m g ^ 2 ∂fieldLaw ν ≤ ∑ j ∈ W, (|ε| * stateCorr β 2 ![i, j]) ^ 2 := by
        have h4 := integral_siteMean_sq_le hβ hplus ν hsymm hint hvar (fun x => if x ∈ Q then ε else 0) Q
          (fun j hj => if_neg hj) i
        simp only [hmdef, cutField_eq_mixedField]
        refine h4.trans (le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
          (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.subset_insert i Q).trans hQ) fun j _ _ => sq_nonneg _))
        rw [if_pos hj]
      have h5 : (∫ x, ψ x ^ 2 ∂ν) * ∫ g, m g ^ 2 ∂fieldLaw ν
          ≤ ε ^ 2 * ∑ j ∈ W, (|ε| * stateCorr β 2 ![i, j]) ^ 2 :=
        mul_le_mul (integral_tanh_sq_le ν hint hvar ε) h3 (integral_nonneg fun g => sq_nonneg _) (sq_nonneg ε)
      rw [Finset.sum_insert hi]
      refine h1.trans ?_
      change ∫ g, (-Real.log (Z g) + (-(ψ (g i) * m g) + (1 - Real.tanh (6 * β))⁻¹ * (ψ (g i) ^ 2 * m g ^ 2)))
        ∂fieldLaw ν ≤ _
      rw [h2]
      have h6 : 0 ≤ (1 - Real.tanh (6 * β))⁻¹ := inv_nonneg.mpr (by linarith)
      linarith [mul_le_mul_of_nonneg_left h5 h6]

/-- The probability that the denominator is small. -/
theorem measureReal_tiltMass_le (ε : ℝ) (Q : Finset Site) {C δ : ℝ}
    (hC : ∫ g, -Real.log (tiltMass β Q fun x => ε * g x) ∂fieldLaw ν ≤ C) (hδ : 0 < δ) :
    -Real.log δ * (fieldLaw ν).real {g : Site → ℝ | tiltMass β Q (fun x => ε * g x) ≤ δ} ≤ C + 1 := by
  obtain ⟨M, hM⟩ := exists_tiltMass_bound hβ hplus Q
  have hZm := measurable_tiltMass hβ hplus Q ε
  have hZpos : ∀ g : Site → ℝ, 0 < tiltMass β Q fun x => ε * g x := fun g => tiltMass_pos hβ hplus Q _
  have hZint : Integrable (fun g : Site → ℝ => tiltMass β Q fun x => ε * g x) (fieldLaw ν) :=
    Integrable.of_bound hZm.aestronglyMeasurable M (Eventually.of_forall fun g => (hM _).1)
  have hLint : Integrable (fun g : Site → ℝ => -Real.log (tiltMass β Q fun x => ε * g x)) (fieldLaw ν) :=
    (Integrable.of_bound hZm.log.aestronglyMeasurable M (Eventually.of_forall fun g => (hM _).2)).neg
  have h0 : ∀ g : Site → ℝ, 0 ≤ -Real.log (tiltMass β Q fun x => ε * g x) + tiltMass β Q fun x => ε * g x := fun g => by
    linarith [Real.log_le_sub_one_of_pos (hZpos g)]
  have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h0) (hLint.add hZint) (-Real.log δ)
  have h2 : ∫ g, (-Real.log (tiltMass β Q fun x => ε * g x) + tiltMass β Q fun x => ε * g x) ∂fieldLaw ν ≤ C + 1 := by
    rw [integral_add hLint hZint, (integral_tiltMass hβ hplus ν hsymm hint hvar ε Q Finset.Subset.rfl).1]
    linarith
  rcases le_or_gt (-Real.log δ) 0 with hneg | hpos
  · have h3 : 0 ≤ C + 1 := le_trans (integral_nonneg h0) h2
    exact (mul_nonpos_of_nonpos_of_nonneg hneg measureReal_nonneg).trans h3
  · refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun g hg => ?_)) hpos.le) (h1.trans h2)
    have h4 := Real.log_le_log (hZpos g) hg
    simp only [Set.mem_setOf_eq, Pi.add_apply]
    linarith [(hZpos g).le]

end State

/-! ### The window of size `L R` -/

/-- The strength `ε = b_R / R^(3/2)` of the field at the scale `R`. -/
noncomputable def strength (β R : ℝ) : ℝ := bOf β R * noiseScale R

theorem strength_nonneg (β : ℝ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ strength β R :=
  mul_nonneg (bOf_nonneg β hR) (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem strength_sq (β : ℝ) {R : ℝ} (hR : 0 ≤ R) : strength β R ^ 2 = bOf β R ^ 2 * (R ^ 3)⁻¹ := by
  rw [strength, mul_pow, noiseScale_sq hR]

/-- The averages over a window of the squares of the scaled pair function are bounded. -/
theorem exists_average_sq_pairKernel_le {β : ℝ} (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (L : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Site,
      (∑ c ∈ window L R, pairKernel β (bOf β R) x c ^ 2) * (R ^ 3)⁻¹ ≤ D := by
  obtain ⟨p, hp, h⟩ := exists_average_pairKernel_le hβ hpair hratio
  obtain ⟨C, hC, h⟩ := h L
  refine ⟨2 * C, by positivity, fun R hR x => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨h1, h2⟩ := h R hR x
  have h3 : ∑ c ∈ window L R, pairKernel β (bOf β R) x c ^ 2
      ≤ ∑ c ∈ window L R, pairKernel β (bOf β R) x c ^ p + ∑ c ∈ window L R, pairKernel β (bOf β R) x c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h0 := pairKernel_nonneg hβ (bOf β R) x c
    rcases le_total (pairKernel β (bOf β R) x c) 1 with h4 | h4
    · have h5 : 0 ≤ pairKernel β (bOf β R) x c ^ p := Real.rpow_nonneg h0 p
      nlinarith
    · have h5 := Real.rpow_le_rpow_of_exponent_le h4 hp.le
      rw [Real.rpow_two] at h5
      linarith
  calc _ ≤ (∑ c ∈ window L R, pairKernel β (bOf β R) x c ^ p + ∑ c ∈ window L R, pairKernel β (bOf β R) x c) * (R ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ 2 * C := by
        rw [add_mul]
        linarith

/-- **The denominator of a window is not small**, uniformly in the scale, in the law and in the strengths `|ε| ≤ T b_R / R^(3/2)`. -/
theorem exists_tiltMass_tail_of_le {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hpair : PairAverageBound (stateCorr β)) (hratio : AverageRatioBound (stateCorr β)) (L : ℕ) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, |ε| ≤ T * strength β R → ∀ δ : ℝ, 0 < δ →
        -Real.log δ * (fieldLaw ν).real {g : Site → ℝ | tiltMass β (window L R) (fun x => ε * g x) ≤ δ} ≤ C := by
  obtain ⟨D, hD, hav⟩ := exists_average_sq_pairKernel_le hβ hpair hratio L
  have hτ : 0 < 1 - Real.tanh (6 * β) := by linarith [(abs_lt.mp (Real.abs_tanh_lt_one (6 * β))).2]
  refine ⟨(2 * L + 1) ^ 3 * ((1 - Real.tanh (6 * β))⁻¹ * (T ^ 4 * D)) + 1, by positivity, ?_⟩
  intro ν _ hsymm hint hvar R hR ε hε δ hδ
  have hR0 : 0 < R := by linarith
  refine measureReal_tiltMass_le hβ hplus ν hsymm hint hvar _ _
    ((integral_tiltMass hβ hplus ν hsymm hint hvar ε (window L R) Finset.Subset.rfl).2.trans ?_) hδ
  have hterm : ∀ i ∈ window L R, (1 - Real.tanh (6 * β))⁻¹
      * (ε ^ 2 * ∑ j ∈ window L R, (|ε| * stateCorr β 2 ![i, j]) ^ 2)
      ≤ (1 - Real.tanh (6 * β))⁻¹ * (T ^ 4 * D) * (R ^ 3)⁻¹ := fun i _ => by
    have h0 : ε ^ 2 ≤ T ^ 2 * strength β R ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg ε) hε 2
      rwa [sq_abs, mul_pow] at h
    have h2 : ε ^ 2 * ∑ j ∈ window L R, (|ε| * stateCorr β 2 ![i, j]) ^ 2
        ≤ T ^ 4 * (strength β R ^ 2 * ∑ j ∈ window L R, (|strength β R| * stateCorr β 2 ![i, j]) ^ 2) := by
      have h3 : ∀ s : ℝ, ∑ j ∈ window L R, (|s| * stateCorr β 2 ![i, j]) ^ 2
          = s ^ 2 * ∑ j ∈ window L R, stateCorr β 2 ![i, j] ^ 2 := fun s => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, sq_abs]
      have h4 : 0 ≤ ∑ j ∈ window L R, stateCorr β 2 ![i, j] ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [h3, h3]
      calc ε ^ 2 * (ε ^ 2 * ∑ j ∈ window L R, stateCorr β 2 ![i, j] ^ 2)
          = (ε ^ 2) ^ 2 * ∑ j ∈ window L R, stateCorr β 2 ![i, j] ^ 2 := by ring
        _ ≤ (T ^ 2 * strength β R ^ 2) ^ 2 * ∑ j ∈ window L R, stateCorr β 2 ![i, j] ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h0 2) h4
        _ = _ := by ring
    have h1 : strength β R ^ 2 * ∑ j ∈ window L R, (|strength β R| * stateCorr β 2 ![i, j]) ^ 2
        = (∑ c ∈ window L R, pairKernel β (bOf β R) i c ^ 2) * (R ^ 3)⁻¹ * (R ^ 3)⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, sq_abs, strength_sq β hR0.le, pairKernel]
      ring
    rw [h1] at h2
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hav R hR i) (by positivity : 0 ≤ (R ^ 3)⁻¹))
      (by positivity : 0 ≤ T ^ 4)
    rw [mul_assoc _ (T ^ 4 * D), mul_assoc (T ^ 4)]
    exact mul_le_mul_of_nonneg_left (h2.trans h5) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_window_le L hR
  calc ((window L R).card : ℝ) * ((1 - Real.tanh (6 * β))⁻¹ * (T ^ 4 * D) * (R ^ 3)⁻¹)
      ≤ ((2 * L + 1) * R) ^ 3 * ((1 - Real.tanh (6 * β))⁻¹ * (T ^ 4 * D) * (R ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

/-- The denominator of a window at the strength `b_R / R^(3/2)`. -/
theorem exists_tiltMass_tail {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hpair : PairAverageBound (stateCorr β)) (hratio : AverageRatioBound (stateCorr β)) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ R : ℝ, 1 ≤ R → ∀ δ : ℝ, 0 < δ →
        -Real.log δ * (fieldLaw ν).real {g : Site → ℝ | tiltMass β (window L R) (fun x => strength β R * g x) ≤ δ} ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_tiltMass_tail_of_le hβ hplus hpair hratio L 1
  exact ⟨C, hC, fun ν _ hsymm hint hvar R hR δ hδ => h ν hsymm hint hvar R hR _
    (by rw [one_mul, abs_of_nonneg (strength_nonneg β (by linarith))]) δ hδ⟩

end RandomFieldIsing
