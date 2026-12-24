-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Geometry
public import RandomFieldIsing.Lattice.DingSongSun
public import RandomFieldIsing.Lattice.StateBounds
public import RandomFieldIsing.Lattice.Interpolate
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The mean of an observable as a function of one field
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A pinned mean does not depend on the fields at the pinned sites. -/
theorem pinMean_congr_field (J : V → V → ℝ) {k k' : V → ℝ} (P : Set V) (η : V → Bool)
    (h : ∀ v, v ∉ P → k v = k' v) (F : (V → Bool) → ℝ) :
    pinMean (weight J k) P η F = pinMean (weight J k') P η F := by
  have hk : k' = fun v => k v + 1 * (k' v - k v) := by funext v; ring
  have hw : ∀ σ, pinWeight (weight J k') P η σ
      = Real.exp (1 * linearSpin (fun v => k' v - k v) η) * pinWeight (weight J k) P η σ := by
    intro σ
    by_cases hσ : ∀ x ∈ P, σ x = η x
    · have hlin : linearSpin (fun v => k' v - k v) σ = linearSpin (fun v => k' v - k v) η := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ P
        · rw [hσ v hv]
        · simp only [h v hv, sub_self, zero_mul]
      conv_lhs => rw [hk, pinWeight_add_smul]
      rw [hlin, mul_comm]
    · rw [pinWeight_of_not _ hσ, pinWeight_of_not _ hσ, mul_zero]
  unfold pinMean
  simp only [hw, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- A mean as a combination of the two means with one spin pinned. -/
theorem gibbsMean_eq_pinned (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (k : V → ℝ) (v : V)
    (F : (V → Bool) → ℝ) :
    gibbsMean J k F = (pinMean (weight J k) {v} (fun _ => true) F
        + pinMean (weight J k) {v} (fun _ => false) F) / 2
      + (pinMean (weight J k) {v} (fun _ => true) F
        - pinMean (weight J k) {v} (fun _ => false) F) / 2 * spinMean J k v := by
  have hw := isSpinWeight_weight J hJ k
  rw [← pinMean_empty J k (fun _ => true) F, ← pinMean_tower hw (Set.empty_subset {v}), spinMean,
    ← pinMean_empty J k (fun _ => true) fun σ => spin (σ v), ← pinMean_const_mul]
  have hc := pinMean_const hw ∅ (fun _ => true) ((pinMean (weight J k) {v} (fun _ => true) F
        + pinMean (weight J k) {v} (fun _ => false) F) / 2)
  conv_rhs => rw [← hc, ← pinMean_add]
  refine pinMean_congr _ (fun _ _ => rfl) fun σ _ => ?_
  cases hσ : σ v
  · rw [pinMean_dependsOn {v} F σ (fun _ => false) fun x hx => by
      rw [Set.mem_singleton_iff.mp hx, hσ]]
    simp only [spin]; norm_num; ring
  · rw [pinMean_dependsOn {v} F σ (fun _ => true) fun x hx => by
      rw [Set.mem_singleton_iff.mp hx, hσ]]
    simp only [spin]; norm_num; ring

/-- The weights with pinned spins depend continuously on the fields. -/
theorem continuous_pinWeight {X : Type*} [TopologicalSpace X] (J : V → V → ℝ) {k : X → V → ℝ}
    (hk : ∀ v, Continuous fun x => k x v) (P : Set V) (η σ : V → Bool) :
    Continuous fun x => pinWeight (weight J (k x)) P η σ := by
  by_cases hσ : ∀ x ∈ P, σ x = η x
  · simp only [pinWeight_of_agree _ hσ, weight, interaction]
    fun_prop
  · simp only [pinWeight_of_not _ hσ]
    exact continuous_const

theorem continuous_pinMean {X : Type*} [TopologicalSpace X] (J : V → V → ℝ) {k : X → V → ℝ}
    (hk : ∀ v, Continuous fun x => k x v) (P : Set V) (η : V → Bool) (F : (V → Bool) → ℝ) :
    Continuous fun x => pinMean (weight J (k x)) P η F := by
  unfold pinMean
  refine Continuous.div (continuous_finsetSum _ fun σ _ =>
    (continuous_pinWeight J hk P η σ).mul continuous_const)
    (continuous_finsetSum _ fun σ _ => continuous_pinWeight J hk P η σ) fun x => ne_of_gt ?_
  refine Finset.sum_pos' (fun σ _ => ?_) ⟨η, Finset.mem_univ _, ?_⟩
  · by_cases hσ : ∀ y ∈ P, σ y = η y
    · rw [pinWeight_of_agree _ hσ]; exact (weight_pos _ _ _).le
    · rw [pinWeight_of_not _ hσ]
  · rw [pinWeight_of_agree _ fun _ _ => rfl]; exact weight_pos _ _ _

end Abstract

/-- A pinned mean in a box does not depend on the fields at the pinned sites. -/
theorem boxPin_congr_field (β : ℝ) {Λ : Finset Site} {B : Set Site} {g k : Site → ℝ}
    (h : ∀ x ∈ Λ, x ∉ B → g x = k x) (η : Site → Bool) (F : (Site → Bool) → ℝ) :
    boxPin β Λ g B η F = boxPin β Λ k B η F :=
  pinMean_congr_field (V := Λ) (fun u v => coupling β u v) _ _ (fun v hv => h v v.2 hv) _

private theorem tanh_mem (x : ℝ) : Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := Real.tanh_bijOn.mapsTo (Set.mem_univ x)

/-- The hyperbolic tangent is increasing. -/
theorem tanh_mono {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  by_contra hlt
  have := Real.artanh_lt_artanh (tanh_mem y).1 (tanh_mem x).2 (not_le.mp hlt)
  rw [Real.artanh_tanh, Real.artanh_tanh] at this
  linarith

private theorem tanh_add_eq (u t : ℝ) :
    Real.tanh (u + t) = (Real.tanh u + Real.tanh t) / (1 + Real.tanh u * Real.tanh t) := by
  have h1 := (Real.cosh_pos u).ne'
  have h2 := (Real.cosh_pos t).ne'
  have h3 := (Real.cosh_pos (u + t)).ne'
  have h4 : 1 + Real.tanh u * Real.tanh t = Real.cosh (u + t) / (Real.cosh u * Real.cosh t) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_add]
    field_simp
  rw [h4, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh u, Real.tanh_eq_sinh_div_cosh t,
    Real.sinh_add]
  field_simp

/-- The mean of a single spin in a field. -/
private theorem boxMean_single (β : ℝ) (k : Site → ℝ) :
    boxMean β (openCube 0 1) k 0 = Real.tanh (k 0) := by
  have h0 : (0 : Site) ∈ openCube 0 1 := self_mem_openCube 0 le_rfl
  have honly : ∀ y : openCube 0 1, y = ⟨0, h0⟩ := fun y => Subtype.ext (funext fun i => by
    have := mem_openCube.mp y.2 i
    simp only [Pi.zero_apply, Nat.cast_one, zero_sub, zero_add] at this ⊢
    omega)
  rw [boxMean_of_mem _ _ h0]
  have hz : spinMean (fun u v : openCube 0 1 => coupling β u v) (fun _ => 0) ⟨0, h0⟩ = 0 := by
    have := spinMean_neg (fun u v : openCube 0 1 => coupling β u v) (fun _ => 0) ⟨0, h0⟩
    simp only [neg_zero] at this
    linarith
  have h := (spinMean_add_field (fun u v : openCube 0 1 => coupling β u v) (fun _ => 0)
    (fun u => k u) ⟨0, h0⟩ (k 0) (fun u hu => (hu (honly u)).elim) (zero_add _).symm).2
  rw [h, hz]
  simp

private theorem boundaryField_single_le {β : ℝ} (hβ : 0 ≤ β) :
    boundaryField β (openCube 0 1) (fun _ => 1) 0 ≤ 6 * β := by
  have hcard : (neighbours (0 : Site) \ openCube 0 1).card ≤ 6 := by decide +kernel
  have h : (((neighbours (0 : Site) \ openCube 0 1).card : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hcard
  rw [boundaryField, Finset.sum_const, nsmul_eq_mul, mul_one]
  nlinarith

/-- The mean of a spin in terms of the field at its site. -/
theorem abs_boxMean_le_tanh_add {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {i : Site} (hi : i ∈ Λ)
    (g : Site → ℝ) : |boxMean β Λ g i| ≤ Real.tanh (6 * β + |g i|) := by
  have hcube : openCube i 1 ⊆ Λ := fun y hy => by
    have : y = i := funext fun j => by
      have := mem_openCube.mp hy j
      simp only [Nat.cast_one] at this
      omega
    rwa [this]
  have h1 := boxMean_le_plus hβ (r := 1) le_rfl hcube g
  have h2 := minus_le_boxMean hβ (r := 1) le_rfl hcube g
  have h3 := boundaryField_single_le hβ
  rw [boxMean_single] at h1 h2
  simp only [add_zero] at h1 h2
  have h4 := tanh_mono (add_le_add (le_abs_self (g i)) h3)
  have h5 := tanh_mono (show -(6 * β + |g i|) ≤ g i - boundaryField β (openCube 0 1) (fun _ => 1) 0 by
    linarith [neg_abs_le (g i)])
  rw [Real.tanh_neg] at h5
  rw [add_comm |g i|] at h4
  exact abs_le.mpr ⟨h5.trans h2, h1.trans h4⟩

/-- At field zero the mean of a spin is `tanh u` with `|u| ≤ 6 β`. -/
theorem abs_boxMean_le_tanh {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {i : Site} (hi : i ∈ Λ)
    {g : Site → ℝ} (hg : g i = 0) : |boxMean β Λ g i| ≤ Real.tanh (6 * β) := by
  simpa only [hg, abs_zero, add_zero] using abs_boxMean_le_tanh_add hβ hi g

/-- As a function of the field `t` at the site `i` the mean of `F` is `A + D/2 tanh (u + t)`, where `D` is
the range of `F` over the spin at `i`, and `|u| ≤ 6 β`. -/
theorem exists_boxExpect_update {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {i : Site} (hi : i ∈ Λ)
    (g : Site → ℝ) (F : (Site → Bool) → ℝ) :
    ∃ u A : ℝ, |u| ≤ 6 * β ∧ ∀ t : ℝ, boxExpect β Λ (Function.update g i t) F
      = A + boxRange β Λ g {i} F / 2 * Real.tanh (u + t) := by
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  set g₀ : Site → ℝ := Function.update g i 0 with hg₀
  set m : ℝ := boxMean β Λ g₀ i with hm
  have hm' : m = spinMean J (fun u => g₀ u) ⟨i, hi⟩ := boxMean_of_mem _ _ hi
  have hmem : m ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [hm']; exact abs_spinMean_lt_one _ _ _
  have hle : |m| ≤ Real.tanh (6 * β) := abs_boxMean_le_tanh hβ hi (Function.update_self i 0 g)
  have htanh : Real.tanh (Real.artanh m) = m := Real.tanh_artanh hmem
  have hpre : (Subtype.val ⁻¹' ({i} : Set Site) : Set Λ) = {⟨i, hi⟩} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
  refine ⟨Real.artanh m, (boxPin β Λ g {i} (fun _ => true) F + boxPin β Λ g {i} (fun _ => false) F) / 2,
    ?_, fun t => ?_⟩
  · have h1 := abs_le.mp hle
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h2 := Real.artanh_le_artanh (tanh_mem (-(6 * β))).1 hmem.2
        (by rw [Real.tanh_neg]; exact h1.1)
      rwa [Real.artanh_tanh] at h2
    · have h2 := Real.artanh_le_artanh hmem.1 (tanh_mem (6 * β)).2 h1.2
      rwa [Real.artanh_tanh] at h2
  · have hpin : ∀ η : Site → Bool, boxPin β Λ g {i} η F
        = pinMean (weight J fun u : Λ => Function.update g i t u) {⟨i, hi⟩} (fun v => η v)
          fun σ => F (extend Λ σ) := fun η => by
      rw [boxPin_congr_field β (B := {i}) (g := g) (k := Function.update g i t)
        (fun x _ hx => (Function.update_of_ne hx t g).symm), boxPin, hpre]
    have hspin : spinMean J (fun u : Λ => Function.update g i t u) ⟨i, hi⟩
        = Real.tanh (Real.artanh m + t) := by
      have h := (spinMean_add_field J (fun u : Λ => g₀ u) (fun u : Λ => Function.update g i t u)
        ⟨i, hi⟩ t (fun u hu => by
          have : (u : Site) ≠ i := fun h => hu (Subtype.ext h)
          simp only [hg₀, Function.update_of_ne this])
        (by simp only [hg₀, Function.update_self, zero_add])).2
      rw [h, ← hm', tanh_add_eq, htanh]
    rw [boxRange, hpin, hpin, ← hspin]
    exact gibbsMean_eq_pinned J (fun u v => coupling_nonneg hβ u v) _ _ _

/-- The range over the spins of `B` does not depend on the fields on `B`. -/
theorem boxRange_congr (β : ℝ) {Λ B : Finset Site} (hB : B ⊆ Λ) {g k : Site → ℝ}
    (h : ∀ x ∈ Λ, x ∉ B → g x = k x) (F : (Site → Bool) → ℝ) :
    boxRange β Λ g B F = boxRange β Λ k B F := by
  have _ := hB
  rw [boxRange, boxRange, boxPin_congr_field β (B := (B : Set Site)) h,
    boxPin_congr_field β (B := (B : Set Site)) h]

/-- The mean with all spins of `B` pinned to minus is below the free mean, and the free mean is above it
by at most the range. -/
theorem boxExpect_sub_bot_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (B : Finset Site)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) :
    0 ≤ boxExpect β Λ g F - boxPin β Λ g B (fun _ => false) F ∧
      boxExpect β Λ g F - boxPin β Λ g B (fun _ => false) F ≤ boxRange β Λ g B F := by
  have hw := isSpinWeight_box hβ Λ g
  have hF' : Monotone fun σ : Λ → Bool => F (extend Λ σ) := fun a b h => hF (extend_mono Λ h)
  have h : ∀ b : Bool, boxPin β Λ g B (fun _ => b) F
      = pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
        (∅ ∪ Subtype.val ⁻¹' (B : Set Site)) (setOn (Subtype.val ⁻¹' (B : Set Site)) b fun _ => true)
        fun σ => F (extend Λ σ) := by
    intro b
    rw [Set.empty_union]
    exact pinMean_congr _ (fun x hx => (setOn_of_mem hx).symm) fun _ _ => rfl
  have h1 := bot_le_pinMean hw (P := ∅) (B := Subtype.val ⁻¹' (B : Set Site)) (η := fun _ => true)
    (σ := fun _ => true) (fun _ _ => rfl) (Q := ∅) subset_rfl (Set.empty_subset _) hF'
  have h2 := pinMean_le_top hw (P := ∅) (B := Subtype.val ⁻¹' (B : Set Site)) (η := fun _ => true)
    (σ := fun _ => true) (fun _ _ => rfl) (Q := ∅) subset_rfl (Set.empty_subset _) hF'
  rw [← h, pinMean_empty] at h1 h2
  change _ ≤ boxExpect β Λ g F at h1
  change boxExpect β Λ g F ≤ _ at h2
  rw [boxRange]
  exact ⟨by linarith, by linarith⟩

/-- The pinned mean of `F` in a finite box is a continuous function of the fields. -/
theorem continuous_boxPin (β : ℝ) (Λ : Finset Site) (P : Finset Site) (η : Site → Bool)
    (F : (Site → Bool) → ℝ) : Continuous fun g : Site → ℝ => boxPin β Λ g P η F :=
  continuous_pinMean _ (k := fun (g : Site → ℝ) (u : Λ) => g u) (fun v => continuous_apply (v : Site)) _ _ _

/-- The mean of `F` in a finite box is a continuous function of the fields. -/
theorem continuous_boxExpect (β : ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) :
    Continuous fun g : Site → ℝ => boxExpect β Λ g F := by
  have h := continuous_boxPin β Λ ∅ (fun _ => true) F
  simpa only [Finset.coe_empty, boxPin_empty] using h

/-- The range of `F` in a finite box is a continuous function of the fields. -/
theorem continuous_boxRange (β : ℝ) (Λ : Finset Site) (B : Finset Site) (F : (Site → Bool) → ℝ) :
    Continuous fun g : Site → ℝ => boxRange β Λ g B F :=
  (continuous_boxPin β Λ B _ F).sub (continuous_boxPin β Λ B _ F)

/-- For `|F| ≤ 1` the range is at most `2`. -/
theorem boxRange_le_two {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (B : Finset Site)
    {F : (Site → Bool) → ℝ} (hF : ∀ σ, |F σ| ≤ 1) : |boxRange β Λ g B F| ≤ 2 := by
  have hw := isSpinWeight_box hβ Λ g
  have h1 := abs_pinMean_le_of_le hw (Subtype.val ⁻¹' (B : Set Site)) (fun _ => true)
    (F := fun σ => F (extend Λ σ)) fun σ _ => hF (extend Λ σ)
  have h2 := abs_pinMean_le_of_le hw (Subtype.val ⁻¹' (B : Set Site)) (fun _ => false)
    (F := fun σ => F (extend Λ σ)) fun σ _ => hF (extend Λ σ)
  rw [boxRange, boxPin, boxPin]
  refine (abs_sub _ _).trans ?_
  linarith

/-! ### Mean ranges over the random fields -/

instance isProbabilityMeasure_fieldLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (fieldLaw ν) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Site => ν))

theorem continuous_mixedField (m a : Site → ℝ) : Continuous fun g : Site → ℝ => mixedField m a g :=
  continuous_pi fun x => continuous_const.add (continuous_const.mul (continuous_apply x))

/-- A bounded continuous function of the fields is integrable. -/
theorem integrable_of_continuous_bounded (ν : Measure ℝ) [IsProbabilityMeasure ν] {f : (Site → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hM : ∀ g, |f g| ≤ M) : Integrable f (fieldLaw ν) :=
  Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)

theorem integrable_boxRange {β : ℝ} (hβ : 0 ≤ β) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Λ : Finset Site) (m a : Site → ℝ) (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : ∀ σ, |F σ| ≤ 1) :
    Integrable (fun g => boxRange β Λ (mixedField m a g) B F) (fieldLaw ν) :=
  integrable_of_continuous_bounded ν ((continuous_boxRange β Λ B F).comp (continuous_mixedField m a))
    fun g => boxRange_le_two hβ Λ (mixedField m a g) B hF

theorem integral_boxRange_nonneg {β : ℝ} (hβ : 0 ≤ β) (ν : Measure ℝ) (Λ : Finset Site)
    (m a : Site → ℝ) (B : Set Site) {F : (Site → Bool) → ℝ} (hF : Monotone F) :
    0 ≤ ∫ g, boxRange β Λ (mixedField m a g) B F ∂fieldLaw ν :=
  integral_nonneg fun g => boxRange_nonneg hβ Λ (mixedField m a g) B hF

theorem integral_boxRange_le_two {β : ℝ} (hβ : 0 ≤ β) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Λ : Finset Site) (m a : Site → ℝ) (B : Finset Site) {F : (Site → Bool) → ℝ} (hF : ∀ σ, |F σ| ≤ 1) :
    ∫ g, boxRange β Λ (mixedField m a g) B F ∂fieldLaw ν ≤ 2 := by
  have h := integral_mono (integrable_boxRange hβ ν Λ m a B hF) (integrable_const (2 : ℝ))
    fun g => (le_abs_self _).trans (boxRange_le_two hβ Λ (mixedField m a g) B hF)
  simpa using h

end RandomFieldIsing
