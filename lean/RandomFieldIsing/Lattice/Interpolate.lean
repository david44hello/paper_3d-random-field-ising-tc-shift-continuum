-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.StateBounds

/-!
# The oscillation bound in a constant field

The printed bound (15.9) of Huang holds for fields of finite support that vanish on the cube `H B`.
Here it is extended to a constant field.  First the support of the field is exhausted.  Then the
field on `H B` is raised from `0` to `h`.  Along this path the range on `H B` does not change, and the
derivatives of the range on `B` and of the covariance with the block spin are at most the range on
`H B` times standard deviations of block spins, which are bounded at zero field.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem weight_add_smul (J : V → V → ℝ) (g φ : V → ℝ) (s : ℝ) (σ : V → Bool) :
    weight J (fun v => g v + s * φ v) σ = weight J g σ * Real.exp (s * linearSpin φ σ) := by
  rw [weight, weight, ← Real.exp_add]
  congr 1
  simp only [interaction, linearSpin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

theorem pinWeight_add_smul (J : V → V → ℝ) (g φ : V → ℝ) (P : Set V) (η : V → Bool) (s : ℝ)
    (σ : V → Bool) :
    pinWeight (weight J fun v => g v + s * φ v) P η σ
      = pinWeight (weight J g) P η σ * Real.exp (s * linearSpin φ σ) := by
  by_cases h : ∀ x ∈ P, σ x = η x
  · rw [pinWeight_of_agree _ h, pinWeight_of_agree _ h, weight_add_smul]
  · rw [pinWeight_of_not _ h, pinWeight_of_not _ h, zero_mul]

/-- The derivative of a conditional mean in the field is a conditional covariance. -/
theorem hasDerivAt_pinMean (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (P : Set V)
    (η : V → Bool) (F : (V → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => pinMean (weight J fun v => g v + s * φ v) P η F)
      (pinCov (weight J fun v => g v + s * φ v) P η F (linearSpin φ)) s := by
  have hexp : ∀ σ : V → Bool, HasDerivAt (fun s : ℝ => Real.exp (s * linearSpin φ σ))
      (Real.exp (s * linearSpin φ σ) * linearSpin φ σ) s := fun σ => by
    simpa using ((hasDerivAt_id s).mul_const (linearSpin φ σ)).exp
  have hsum : ∀ K : (V → Bool) → ℝ,
      HasDerivAt (fun s => ∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * K σ)
        (∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * (K σ * linearSpin φ σ)) s := by
    intro K
    simp only [pinWeight_add_smul]
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have := ((hexp σ).const_mul (pinWeight (weight J g) P η σ)).mul_const (K σ)
    convert this using 1
    ring
  have hZ := sum_pinWeight_pos (isSpinWeight_weight J hJ fun v => g v + s * φ v) P η
  have hone := hsum fun _ => 1
  simp only [mul_one, one_mul] at hone
  have hquot := (hsum F).div hone hZ.ne'
  have hval : ((∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * (F σ * linearSpin φ σ))
        * ∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ
      - (∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * F σ)
        * ∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ * linearSpin φ σ)
        / (∑ σ, pinWeight (weight J fun v => g v + s * φ v) P η σ) ^ 2
      = pinCov (weight J fun v => g v + s * φ v) P η F (linearSpin φ) := by
    have halg : ∀ a b c z : ℝ, z ≠ 0 → (a * z - b * c) / z ^ 2 = a / z - b / z * (c / z) := by
      intro a b c z hz
      field_simp
    exact halg _ _ _ _ hZ.ne'
  rw [← hval]
  exact hquot

variable {w : (V → Bool) → ℝ} (hw : IsSpinWeight w)

include hw

theorem pinMean_nonneg (P : Set V) (η : V → Bool) {F : (V → Bool) → ℝ} (h : ∀ σ, 0 ≤ F σ) :
    0 ≤ pinMean w P η F := by
  have := pinMean_le_pinMean hw P η (F := fun _ => 0) (G := F) fun σ _ => h σ
  rwa [pinMean_const hw] at this

/-- The inequality of Cauchy and Schwarz for conditional means. -/
theorem pinMean_abs_mul_le (P : Set V) (η : V → Bool) (X Y : (V → Bool) → ℝ) :
    pinMean w P η (fun σ => |X σ * Y σ|)
      ≤ √(pinMean w P η fun σ => X σ ^ 2) * √(pinMean w P η fun σ => Y σ ^ 2) := by
  have hZ := sum_pinWeight_pos hw P η
  set Z := ∑ σ, pinWeight w P η σ
  have hp : ∀ σ, 0 ≤ pinWeight w P η σ / Z := fun σ =>
    div_nonneg (pinWeight_nonneg hw P η σ) hZ.le
  have hform : ∀ K : (V → Bool) → ℝ, pinMean w P η K = ∑ σ, pinWeight w P η σ / Z * K σ := by
    intro K
    rw [pinMean, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun σ : V → Bool => √(pinWeight w P η σ / Z) * |X σ|)
    fun σ => √(pinWeight w P η σ / Z) * |Y σ|
  have e1 : ∑ σ, pinWeight w P η σ / Z * |X σ * Y σ|
      = ∑ σ, √(pinWeight w P η σ / Z) * |X σ| * (√(pinWeight w P η σ / Z) * |Y σ|) :=
    Finset.sum_congr rfl fun σ _ => by
      have := Real.mul_self_sqrt (hp σ)
      rw [abs_mul]
      linear_combination -(|X σ| * |Y σ|) * this
  have e2 : ∀ K : (V → Bool) → ℝ, ∑ σ, pinWeight w P η σ / Z * K σ ^ 2
      = ∑ σ, (√(pinWeight w P η σ / Z) * |K σ|) ^ 2 := fun K =>
    Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hp σ), sq_abs]
  rw [hform, hform, hform, e1, e2, e2]
  exact h

theorem pinCov_self_eq (P : Set V) (η : V → Bool) (Z : (V → Bool) → ℝ) :
    pinCov w P η Z Z = pinMean w P η fun σ => (Z σ - pinMean w P η Z) ^ 2 := by
  have hexp : (fun σ => (Z σ - pinMean w P η Z) ^ 2) = fun σ => Z σ * Z σ
      - (2 * pinMean w P η Z * Z σ - pinMean w P η Z * pinMean w P η Z) := by
    funext σ; ring
  rw [hexp, pinMean_sub, pinMean_sub, pinMean_const_mul, pinMean_const hw, pinCov]
  ring

/-- The mean of a centred function of the outside against a function of the pinned region. -/
theorem abs_pinMean_centred_mul_le {P Q : Set V} (η : V → Bool) {F K : (V → Bool) → ℝ}
    (hF : Monotone F) (hK : ∀ σ τ : V → Bool, (∀ x ∈ P ∪ Q, σ x = τ x) → K σ = K τ) :
    |pinMean w P η fun σ => (F σ - pinMean w P η F) * K σ|
      ≤ pinRange w P η Q F * pinMean w P η fun σ => |K σ| := by
  have hsub : P ⊆ P ∪ Q := Set.subset_union_left
  have h1 : pinMean w P η (fun σ => (F σ - pinMean w P η F) * K σ)
      = pinMean w P η fun σ => K σ * (pinMean w (P ∪ Q) σ F - pinMean w P η F) := by
    have h := pinMean_mul_tower hw hsub η hK fun σ => F σ - pinMean w P η F
    have e : ∀ σ, pinMean w (P ∪ Q) σ (fun τ => F τ - pinMean w P η F)
        = pinMean w (P ∪ Q) σ F - pinMean w P η F := fun σ => by
      rw [pinMean_sub, pinMean_const hw]
    simp only [e] at h
    rw [← h]
    exact congrArg _ (funext fun σ => mul_comm _ _)
  rw [h1]
  refine (abs_pinMean_le hw P η _).trans ?_
  rw [← pinMean_const_mul]
  refine pinMean_le_pinMean hw P η fun σ hσ => ?_
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact abs_pinMean_sub_le_range hw hσ (fun _ _ => rfl) hsub subset_rfl subset_rfl hsub hF

/-- The conditional covariance of `F` with a function of the region `Q`. -/
theorem abs_pinCov_le_range (P Q : Set V) (η : V → Bool) {F Z : (V → Bool) → ℝ}
    (hF : Monotone F) (hZ : ∀ σ τ : V → Bool, (∀ x ∈ P ∪ Q, σ x = τ x) → Z σ = Z τ) :
    |pinCov w P η F Z| ≤ pinRange w P η Q F * √(pinCov w P η Z Z) := by
  have h1 : pinCov w P η F Z = pinMean w P η fun σ =>
      (F σ - pinMean w P η F) * (Z σ - pinMean w P η Z) := by
    have hexp : (fun σ => (F σ - pinMean w P η F) * (Z σ - pinMean w P η Z))
        = fun σ => F σ * Z σ - (F σ * pinMean w P η Z
          + (pinMean w P η F * Z σ - pinMean w P η F * pinMean w P η Z)) := by funext σ; ring
    rw [hexp, pinMean_sub, pinMean_add, pinMean_sub, pinMean_mul_const, pinMean_const_mul,
      pinMean_const hw, pinCov]
    ring
  rw [h1]
  refine (abs_pinMean_centred_mul_le hw (Q := Q) η hF fun σ τ h => by rw [hZ σ τ h]).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pinRange_nonneg hw P η Q hF)
  have h2 := pinMean_abs_mul_le hw P η (fun σ => Z σ - pinMean w P η Z) fun _ => 1
  simp only [mul_one, one_pow, pinMean_const hw, Real.sqrt_one] at h2
  rwa [pinCov_self_eq hw]

/-- The third mixed moment of `F` with two functions of the region `Q`. -/
theorem abs_third_le (Q : Set V) (η : V → Bool) {F Z S : (V → Bool) → ℝ} (hF : Monotone F)
    (hZ : ∀ σ τ : V → Bool, (∀ x ∈ Q, σ x = τ x) → Z σ = Z τ)
    (hS : ∀ σ τ : V → Bool, (∀ x ∈ Q, σ x = τ x) → S σ = S τ) :
    |pinCov w ∅ η (fun σ => F σ * Z σ) S - pinCov w ∅ η F S * pinMean w ∅ η Z
        - pinMean w ∅ η F * pinCov w ∅ η Z S|
      ≤ pinRange w ∅ η Q F * (√(pinCov w ∅ η Z Z) * √(pinCov w ∅ η S S)) := by
  set f := pinMean w ∅ η F
  set z := pinMean w ∅ η Z
  set s := pinMean w ∅ η S
  have h1 : pinCov w ∅ η (fun σ => F σ * Z σ) S - pinCov w ∅ η F S * z - f * pinCov w ∅ η Z S
      = pinMean w ∅ η fun σ => (F σ - f) * ((Z σ - z) * (S σ - s)) := by
    have hexp : (fun σ => (F σ - f) * ((Z σ - z) * (S σ - s)))
        = fun σ => F σ * Z σ * S σ - (F σ * Z σ * s + (F σ * S σ * z + (f * (Z σ * S σ)
          - (F σ * (z * s) + (f * s * Z σ + (f * z * S σ - f * z * s)))))) := by
      funext σ; ring
    rw [hexp, pinMean_sub, pinMean_add, pinMean_add, pinMean_sub, pinMean_add, pinMean_add,
      pinMean_sub, pinMean_mul_const, pinMean_mul_const, pinMean_const_mul, pinMean_mul_const,
      pinMean_const_mul, pinMean_const_mul, pinMean_const hw]
    unfold pinCov
    ring
  rw [h1]
  refine (abs_pinMean_centred_mul_le hw (P := ∅) (Q := Q) η hF fun σ τ h => ?_).trans ?_
  · rw [Set.empty_union] at h
    rw [hZ σ τ h, hS σ τ h]
  · refine mul_le_mul_of_nonneg_left ?_ (pinRange_nonneg hw ∅ η Q hF)
    rw [pinCov_self_eq hw, pinCov_self_eq hw]
    exact pinMean_abs_mul_le hw ∅ η _ _

end Abstract

/-! ### Conditional covariances of spins in a box -/

variable {β : ℝ}

/-- With pins, too, the covariance of two spins is at most the zero-field correlation. -/
theorem pinCov_spin_le (hβ : 0 ≤ β) (Λ P : Finset Site) (g : Site → ℝ) (η : Site → Bool)
    (x y : Site) :
    pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
        (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => spin (extend Λ σ x))
        (fun σ => spin (extend Λ σ y)) ≤ stateCorr β 2 ![x, y] := by
  have hw := isSpinWeight_box hβ Λ g
  -- a spin outside the box or on a pinned site is constant
  have hconst : ∀ z : Site, z ∉ Λ \ P → ∃ c : ℝ, ∀ σ : Λ → Bool,
      (∀ v ∈ (Subtype.val ⁻¹' (P : Set Site) : Set Λ), σ v = η v) → spin (extend Λ σ z) = c := by
    intro z hz
    by_cases hzΛ : z ∈ Λ
    · have hzP : z ∈ P := by
        by_contra h
        exact hz (mem_sdiff.mpr ⟨hzΛ, h⟩)
      refine ⟨spin (η z), fun σ hσ => ?_⟩
      have := hσ ⟨z, hzΛ⟩ hzP
      simp only [extend, hzΛ, dite_true, this]
    · exact ⟨spin true, fun σ _ => by simp only [extend, hzΛ, dite_false]⟩
  by_cases hx : x ∈ Λ \ P
  · by_cases hy : y ∈ Λ \ P
    · have h1 : pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
          (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => spin (extend Λ σ x))
          (fun σ => spin (extend Λ σ y))
          = boxCov β (Λ \ P) (pinnedField β Λ P g η) (fun σ => spin (σ x)) fun σ => spin (σ y) := by
        have e1 := boxPin_eq_boxExpect β Λ P g η (F := fun σ => spin (σ x)) fun σ τ h => by
          simp only [h x hx]
        have e2 := boxPin_eq_boxExpect β Λ P g η (F := fun σ => spin (σ y)) fun σ τ h => by
          simp only [h y hy]
        have e3 := boxPin_eq_boxExpect β Λ P g η (F := fun σ => spin (σ x) * spin (σ y))
          fun σ τ h => by simp only [h x hx, h y hy]
        rw [boxCov, ← e1, ← e2, ← e3]
        rfl
      rw [h1]
      exact boxCov_spin_le hβ _ _ x y
    · obtain ⟨c, hc⟩ := hconst y hy
      have : pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
          (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => spin (extend Λ σ x))
          (fun σ => spin (extend Λ σ y)) = 0 := by
        unfold pinCov
        rw [pinMean_congr _ (fun _ _ => rfl) (G := fun σ => spin (extend Λ σ x) * c)
            fun σ hσ => by simp only [hc σ hσ],
          pinMean_congr (F := fun σ => spin (extend Λ σ y)) _ (fun _ _ => rfl) (G := fun _ => c)
            fun σ hσ => hc σ hσ, pinMean_mul_const, pinMean_const hw, sub_self]
      rw [this]
      exact stateCorr_nonneg hβ _
  · obtain ⟨c, hc⟩ := hconst x hx
    have : pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
        (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => spin (extend Λ σ x))
        (fun σ => spin (extend Λ σ y)) = 0 := by
      unfold pinCov
      rw [pinMean_congr _ (fun _ _ => rfl) (G := fun σ => c * spin (extend Λ σ y))
          fun σ hσ => by simp only [hc σ hσ],
        pinMean_congr (F := fun σ => spin (extend Λ σ x)) _ (fun _ _ => rfl) (G := fun _ => c)
          fun σ hσ => hc σ hσ, pinMean_const_mul, pinMean_const hw, sub_self]
    rw [this]
    exact stateCorr_nonneg hβ _

/-- The zero-field quadratic form that bounds the variance of a linear combination of spins. -/
noncomputable def quadForm (β : ℝ) (Q : Finset Site) (d : Site → ℝ) : ℝ :=
  ∑ x ∈ Q, ∑ y ∈ Q, d x * d y * stateCorr β 2 ![x, y]

theorem quadForm_nonneg (hβ : 0 ≤ β) (Q : Finset Site) {d : Site → ℝ} (hd : ∀ x ∈ Q, 0 ≤ d x) :
    0 ≤ quadForm β Q d :=
  Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
    mul_nonneg (mul_nonneg (hd x hx) (hd y hy)) (stateCorr_nonneg hβ _)

/-- The conditional variance of a linear combination of spins with nonnegative coefficients. -/
theorem pinCov_linearSum_le (hβ : 0 ≤ β) (Λ P : Finset Site) (g : Site → ℝ) (η : Site → Bool)
    (Q : Finset Site) {d : Site → ℝ} (hd : ∀ x ∈ Q, 0 ≤ d x) :
    pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
        (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v) (fun σ => linearSum Q d (extend Λ σ))
        (fun σ => linearSum Q d (extend Λ σ)) ≤ quadForm β Q d := by
  set w := weight (fun u v : Λ => coupling β u v) fun u : Λ => g u
  have hexp : pinCov w (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v)
      (fun σ => linearSum Q d (extend Λ σ)) (fun σ => linearSum Q d (extend Λ σ))
      = ∑ x ∈ Q, ∑ y ∈ Q, d x * d y * pinCov w (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v)
          (fun σ => spin (extend Λ σ x)) fun σ => spin (extend Λ σ y) := by
    have h1 : (fun σ : Λ → Bool => linearSum Q d (extend Λ σ) * linearSum Q d (extend Λ σ))
        = fun σ => ∑ x ∈ Q, ∑ y ∈ Q, d x * d y * (spin (extend Λ σ x) * spin (extend Λ σ y)) := by
      funext σ
      unfold linearSum
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have h2 : pinMean w (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v)
        (fun σ => linearSum Q d (extend Λ σ))
        = ∑ x ∈ Q, d x * pinMean w (Subtype.val ⁻¹' (P : Set Site)) (fun v => η v)
          fun σ => spin (extend Λ σ x) := by
      unfold linearSum
      rw [pinMean_sum]
      exact Finset.sum_congr rfl fun x _ => pinMean_const_mul _ _ _ _
    unfold pinCov
    rw [h1, h2, pinMean_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pinMean_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pinMean_const_mul]
    ring
  rw [hexp]
  exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (pinCov_spin_le hβ Λ P g η x y) (mul_nonneg (hd x hx) (hd y hy))

theorem boxCov_linearSum_le (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (Q : Finset Site)
    {d : Site → ℝ} (hd : ∀ x ∈ Q, 0 ≤ d x) :
    boxCov β Λ g (linearSum Q d) (linearSum Q d) ≤ quadForm β Q d := by
  have h := pinCov_linearSum_le hβ Λ ∅ g (fun _ => true) Q hd
  rw [Finset.coe_empty, Set.preimage_empty] at h
  rwa [boxCov_eq_pinCov β Λ g fun _ => true]

/-! ### Changing the field on a finite set -/

open scoped Classical in
/-- The field `g`, raised by `h` on `Q`. -/
noncomputable def raise (g : Site → ℝ) (Q : Finset Site) (h : ℝ) (x : Site) : ℝ :=
  g x + h * if x ∈ Q then 1 else 0

theorem linearSpin_indicator (Λ Q : Finset Site) (hQ : Q ⊆ Λ) (h : ℝ) (σ : Λ → Bool) :
    linearSpin (fun v : Λ => h * if (v : Site) ∈ Q then 1 else 0) σ
      = linearSum Q (fun _ => h) (extend Λ σ) := by
  rw [linearSpin_eq_sum Λ Q hQ (fun x => h * if x ∈ Q then 1 else 0) fun z hz => by simp [hz]]
  exact Finset.sum_congr rfl fun x hx => by rw [if_pos hx, mul_one]

section Raise

variable (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) {Q B : Finset Site} (hQ : Q ⊆ Λ)
  (hB : B ⊆ Q) {F : (Site → Bool) → ℝ} (hF : Monotone F)

include hβ hQ hB hF

/-- The range on `Q` does not depend on the field on `Q`. -/
theorem boxRange_raise_self (h : ℝ) : boxRange β Λ (raise g Q h) Q F = boxRange β Λ g Q F := by
  have key : ∀ e : Bool, boxPin β Λ (raise g Q h) Q (fun _ => e) F
      = boxPin β Λ g Q (fun _ => e) F := by
    intro e
    set c : ℝ := Real.exp (1 * linearSpin (fun v : Λ => h * if (v : Site) ∈ Q then 1 else 0)
      fun _ => e) with hc
    have hweight : ∀ σ, pinWeight (weight (fun u v : Λ => coupling β u v)
        fun u : Λ => raise g Q h u) (Subtype.val ⁻¹' (Q : Set Site)) (fun _ => e) σ
        = c * pinWeight (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u)
          (Subtype.val ⁻¹' (Q : Set Site)) (fun _ => e) σ := by
      intro σ
      have hfield : (fun u : Λ => raise g Q h u) = fun u : Λ => g u
          + 1 * (h * if (u : Site) ∈ Q then 1 else 0) := funext fun u => by
        rw [raise, one_mul]
      rw [hfield, pinWeight_add_smul]
      by_cases hs : ∀ x ∈ (Subtype.val ⁻¹' (Q : Set Site) : Set Λ), σ x = e
      · rw [mul_comm]
        congr 1
        rw [hc]
        congr 2
        unfold linearSpin
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : (v : Site) ∈ Q
        · rw [hs v hv]
        · simp [hv]
      · rw [pinWeight_of_not _ hs, zero_mul, mul_zero]
    have hc0 : c ≠ 0 := (Real.exp_pos _).ne'
    unfold boxPin pinMean
    simp only [hweight, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc0
  rw [boxRange, boxRange, key, key]

/-- Raising the field on `Q` by `h` changes the range on `B ⊆ Q` by a small multiple of the range on
`Q`. -/
theorem abs_boxRange_raise_sub_le {h : ℝ} (hh : 0 ≤ h) :
    |boxRange β Λ (raise g Q h) B F - boxRange β Λ g B F|
      ≤ 2 * √(quadForm β Q fun _ => h) * boxRange β Λ g Q F := by
  set φ : Λ → ℝ := fun v => h * if (v : Site) ∈ Q then 1 else 0 with hφ
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  have hJ : ∀ u v, 0 ≤ J u v := fun u v => coupling_nonneg hβ _ _
  have hF' : Monotone fun σ : Λ → Bool => F (extend Λ σ) := fun _ _ hh => hF (extend_mono Λ hh)
  -- the conditional means along the path
  have key : ∀ e : Bool, |boxPin β Λ (raise g Q h) B (fun _ => e) F - boxPin β Λ g B (fun _ => e) F|
      ≤ √(quadForm β Q fun _ => h) * boxRange β Λ g Q F := by
    intro e
    let m : ℝ → ℝ := fun s => pinMean (weight J fun v => g v + s * φ v)
      (Subtype.val ⁻¹' (B : Set Site)) (fun _ => e) fun σ => F (extend Λ σ)
    have hm1 : m 1 = boxPin β Λ (raise g Q h) B (fun _ => e) F := by
      have : (fun v : Λ => g v + 1 * φ v) = fun v : Λ => raise g Q h v :=
        funext fun v => by rw [one_mul, raise]
      simp only [m, this, boxPin, hJdef]
    have hm0 : m 0 = boxPin β Λ g B (fun _ => e) F := by
      have : (fun v : Λ => g v + 0 * φ v) = fun v : Λ => g v :=
        funext fun v => by rw [zero_mul, add_zero]
      simp only [m, this, boxPin, hJdef]
    rw [← hm1, ← hm0, ← Real.norm_eq_abs]
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun s => pinCov (weight J fun v => g v + s * φ v) (Subtype.val ⁻¹' (B : Set Site))
        (fun _ => e) (fun σ => F (extend Λ σ)) (linearSpin φ))
      (fun s _ => (hasDerivAt_pinMean J hJ (fun v => g v) φ _ _ _ s).hasDerivWithinAt)
      fun s hs => ?_
    -- the field at the parameter `s` is again a raised field
    have hfield : (fun v : Λ => g v + s * φ v) = fun v : Λ => raise g Q (s * h) v :=
      funext fun v => by rw [raise, hφ]; ring
    have hlin : linearSpin φ = fun σ => linearSum Q (fun _ => h) (extend Λ σ) :=
      funext fun σ => linearSpin_indicator Λ Q hQ h σ
    rw [Real.norm_eq_abs, hfield, hlin]
    have hw := isSpinWeight_box hβ Λ (raise g Q (s * h))
    refine (abs_pinCov_le_range hw _ (Subtype.val ⁻¹' (Q : Set Site)) _ hF' fun σ τ hστ => ?_).trans ?_
    · refine dependsOn_linearSum Q _ fun x hx => ?_
      have hxΛ : x ∈ Λ := hQ hx
      simp only [extend, hxΛ, dite_true]
      exact hστ ⟨x, hxΛ⟩ (Or.inr hx)
    · have hrange : pinRange (weight J fun u : Λ => raise g Q (s * h) u)
          (Subtype.val ⁻¹' (B : Set Site)) (fun _ => e) (Subtype.val ⁻¹' (Q : Set Site))
          (fun σ => F (extend Λ σ)) = boxRange β Λ g Q F := by
        rw [← boxRange_raise_self hβ Λ g hQ hB hF (s * h), boxRange, boxPin, boxPin, pinRange]
        have hBQ : (Subtype.val ⁻¹' (B : Set Site) ∪ Subtype.val ⁻¹' (Q : Set Site) : Set Λ)
            = Subtype.val ⁻¹' (Q : Set Site) :=
          Set.union_eq_right.mpr (Set.preimage_mono fun x hx => hB hx)
        rw [hBQ]
        congr 1 <;> exact pinMean_congr _ (fun x hx => setOn_of_mem hx) fun _ _ => rfl
      rw [hrange, mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (boxRange_nonneg hβ Λ g Q hF)
      exact pinCov_linearSum_le hβ Λ B (raise g Q (s * h)) (fun _ => e) Q fun _ _ => hh
  have h1 := abs_le.mp (key true)
  have h2 := abs_le.mp (key false)
  unfold boxRange at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Raising the field on `Q` by `h` changes the covariance with a linear combination of spins of `Q`
by a small multiple of the range on `Q`. -/
theorem abs_boxCov_raise_sub_le {h : ℝ} (hh : 0 ≤ h) {d : Site → ℝ} (hd : ∀ x ∈ Q, 0 ≤ d x) :
    |boxCov β Λ (raise g Q h) F (linearSum Q d) - boxCov β Λ g F (linearSum Q d)|
      ≤ √(quadForm β Q fun _ => h) * √(quadForm β Q d) * boxRange β Λ g Q F := by
  set φ : Λ → ℝ := fun v => h * if (v : Site) ∈ Q then 1 else 0 with hφ
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  have hJ : ∀ u v, 0 ≤ J u v := fun u v => coupling_nonneg hβ _ _
  have hF' : Monotone fun σ : Λ → Bool => F (extend Λ σ) := fun _ _ hh => hF (extend_mono Λ hh)
  let η : Λ → Bool := fun _ => true
  let Z : (Λ → Bool) → ℝ := fun σ => linearSum Q d (extend Λ σ)
  let F' : (Λ → Bool) → ℝ := fun σ => F (extend Λ σ)
  let k : ℝ → ℝ := fun s => pinCov (weight J fun v => g v + s * φ v) ∅ η F' Z
  have hk1 : k 1 = boxCov β Λ (raise g Q h) F (linearSum Q d) := by
    have : (fun v : Λ => g v + 1 * φ v) = fun v : Λ => raise g Q h v :=
      funext fun v => by rw [one_mul, raise]
    simp only [k, this, boxCov_eq_pinCov β Λ _ η, hJdef, F', Z]
  have hk0 : k 0 = boxCov β Λ g F (linearSum Q d) := by
    have : (fun v : Λ => g v + 0 * φ v) = fun v : Λ => g v :=
      funext fun v => by rw [zero_mul, add_zero]
    simp only [k, this, boxCov_eq_pinCov β Λ _ η, hJdef, F', Z]
  rw [← hk1, ← hk0, ← Real.norm_eq_abs]
  refine norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f' := fun s => pinCov (weight J fun v => g v + s * φ v) ∅ η (fun σ => F' σ * Z σ) (linearSpin φ)
      - (pinCov (weight J fun v => g v + s * φ v) ∅ η F' (linearSpin φ)
          * pinMean (weight J fun v => g v + s * φ v) ∅ η Z
        + pinMean (weight J fun v => g v + s * φ v) ∅ η F'
          * pinCov (weight J fun v => g v + s * φ v) ∅ η Z (linearSpin φ)))
    (fun s _ => ((hasDerivAt_pinMean J hJ (fun v => g v) φ ∅ η _ s).sub
      ((hasDerivAt_pinMean J hJ (fun v => g v) φ ∅ η F' s).mul
        (hasDerivAt_pinMean J hJ (fun v => g v) φ ∅ η Z s))).hasDerivWithinAt)
    fun s hs => ?_
  have hfield : (fun v : Λ => g v + s * φ v) = fun v : Λ => raise g Q (s * h) v :=
    funext fun v => by rw [raise, hφ]; ring
  have hlin : linearSpin φ = fun σ => linearSum Q (fun _ => h) (extend Λ σ) :=
    funext fun σ => linearSpin_indicator Λ Q hQ h σ
  rw [Real.norm_eq_abs, hfield, hlin]
  have hw := isSpinWeight_box hβ Λ (raise g Q (s * h))
  have hdep : ∀ c : Site → ℝ, ∀ σ τ : Λ → Bool,
      (∀ x ∈ (Subtype.val ⁻¹' (Q : Set Site) : Set Λ), σ x = τ x) →
      linearSum Q c (extend Λ σ) = linearSum Q c (extend Λ τ) := by
    intro c σ τ hστ
    refine dependsOn_linearSum Q _ fun x hx => ?_
    have hxΛ : x ∈ Λ := hQ hx
    simp only [extend, hxΛ, dite_true]
    exact hστ ⟨x, hxΛ⟩ hx
  have h3 := abs_third_le hw (Subtype.val ⁻¹' (Q : Set Site)) η hF' (hdep d) (hdep fun _ => h)
  rw [sub_sub] at h3
  refine h3.trans ?_
  rw [← boxRange_eq_pinRange, boxRange_raise_self hβ Λ g hQ hB hF, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (boxRange_nonneg hβ Λ g Q hF)
  rw [mul_comm]
  have hv1 := boxCov_linearSum_le hβ Λ (raise g Q (s * h)) Q (d := fun _ => h) fun _ _ => hh
  have hv2 := boxCov_linearSum_le hβ Λ (raise g Q (s * h)) Q hd
  rw [boxCov_eq_pinCov β Λ _ η] at hv1 hv2
  exact mul_le_mul (Real.sqrt_le_sqrt hv1) (Real.sqrt_le_sqrt hv2) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end Raise

/-! ### Infinite volume -/

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (g : Site → ℝ)

include hβ hplus

theorem abs_stateExpect_sub_le {m n : ℕ} {F : (Site → Bool) → ℝ}
    (hdep : DependsOn F (cube m : Set Site)) {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) (hmn : m ≤ n)
    {g₁ g₂ : Site → ℝ} (hg : ∀ y ∈ cube n, g₁ y = g₂ y) :
    |stateExpect β g₁ F - stateExpect β g₂ F| ≤ 6 * ((cube m).card * M) * plusMean β (n - m) := by
  have hF : Continuous F := IsLocal.continuous ⟨m, hdep⟩
  have h := ((tendsto_boxExpect_cube hβ hplus g₁ hF).sub
    (tendsto_boxExpect_cube hβ hplus g₂ hF)).abs
  refine le_of_tendsto h ((eventually_ge_atTop n).mono fun N hN => ?_)
  exact abs_boxExpect_sub_le_of_bounded hβ hdep hM hmn (cube_mono hN) (cube_mono hN) hg

/-- Expectations of local functions are continuous in the field, for fields that agree on larger and
larger cubes. -/
theorem tendsto_stateExpect {ι : Type*} {l : Filter ι} {G : ι → Site → ℝ}
    (hG : ∀ m, ∀ᶠ i in l, ∀ y ∈ cube m, G i y = g y) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    Tendsto (fun i => stateExpect β (G i) F) l (𝓝 (stateExpect β g F)) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨m, hm⟩ := hF
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : Tendsto (fun r => 6 * ((cube m).card * M) * plusMean β r) atTop (𝓝 0) := by
    simpa using hplus.const_mul (6 * ((cube m).card * M))
  obtain ⟨r, hr⟩ := (hsmall.eventually_lt_const hε).exists
  filter_upwards [hG (r + m)] with i hi
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_stateExpect_sub_le hβ hplus hm hM (Nat.le_add_left m r) hi) ?_
  rwa [Nat.add_sub_cancel]

theorem IsLocal.mul {F K : (Site → Bool) → ℝ} (hF : IsLocal F) (hK : IsLocal K) :
    IsLocal fun σ => F σ * K σ := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨n, hn⟩ := hK
  refine ⟨max m n, fun σ τ h => ?_⟩
  simp only
  rw [hm fun x hx => h x (cube_mono (le_max_left m n) hx),
    hn fun x hx => h x (cube_mono (le_max_right m n) hx)]

theorem tendsto_stateRange {ι : Type*} {l : Filter ι} {G : ι → Site → ℝ}
    (hG : ∀ m, ∀ᶠ i in l, ∀ y ∈ cube m, G i y = g y) (B : Finset Site) {F : (Site → Bool) → ℝ}
    (hF : IsLocal F) : Tendsto (fun i => stateRange β (G i) B F) l (𝓝 (stateRange β g B F)) := by
  have hpos : ∀ e : Bool, 0 < stateExpect β g (agreeOn B fun _ => e) := fun e =>
    stateExpect_agreeOn_pos hβ hplus g (l := atTop) (Λ := fun n => cube n) (G := fun _ => g)
      eventually_cube_subset (fun _ => Eventually.of_forall fun _ _ _ => rfl) B e
  have h : ∀ e : Bool, Tendsto (fun i => stateExpect β (G i) (fun σ => agreeOn B (fun _ => e) σ * F σ)
      / stateExpect β (G i) (agreeOn B fun _ => e)) l
      (𝓝 (stateExpect β g (fun σ => agreeOn B (fun _ => e) σ * F σ)
        / stateExpect β g (agreeOn B fun _ => e))) := fun e =>
    (tendsto_stateExpect hβ hplus g hG (IsLocal.mul hβ hplus (isLocal_agreeOn B _) hF)).div
      (tendsto_stateExpect hβ hplus g hG (isLocal_agreeOn B _)) (hpos e).ne'
  have := (h true).sub (h false)
  simp only [stateRange, pinnedRange, setIntegral_agree]
  exact this

theorem tendsto_covar {ι : Type*} {l : Filter ι} {G : ι → Site → ℝ}
    (hG : ∀ m, ∀ᶠ i in l, ∀ y ∈ cube m, G i y = g y) {F K : (Site → Bool) → ℝ}
    (hF : IsLocal F) (hK : IsLocal K) :
    Tendsto (fun i => covar β (G i) F K) l (𝓝 (covar β g F K)) := by
  simp only [covar_eq β _ hF.continuous hK.continuous]
  exact (tendsto_stateExpect hβ hplus g hG (IsLocal.mul hβ hplus hF hK)).sub
    ((tendsto_stateExpect hβ hplus g hG hF).mul (tendsto_stateExpect hβ hplus g hG hK))

theorem stateRange_raise_self (Q : Finset Site) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hmono : Monotone F) (h : ℝ) : stateRange β (raise g Q h) Q F = stateRange β g Q F := by
  refine tendsto_nhds_unique (tendsto_boxRange_cube hβ hplus (raise g Q h) Q hF.continuous)
    ((tendsto_boxRange_cube hβ hplus g Q hF.continuous).congr' ?_)
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (boxRange_raise_self hβ (cube n) g (hN n hn) subset_rfl hmono h).symm

theorem abs_stateRange_raise_sub_le {Q B : Finset Site} (hB : B ⊆ Q) {F : (Site → Bool) → ℝ}
    (hF : IsLocal F) (hmono : Monotone F) {h : ℝ} (hh : 0 ≤ h) :
    |stateRange β (raise g Q h) B F - stateRange β g B F|
      ≤ 2 * √(quadForm β Q fun _ => h) * stateRange β g Q F := by
  refine le_of_tendsto_of_tendsto ((tendsto_boxRange_cube hβ hplus (raise g Q h) B hF.continuous).sub
    (tendsto_boxRange_cube hβ hplus g B hF.continuous)).abs
    ((tendsto_boxRange_cube hβ hplus g Q hF.continuous).const_mul _) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  filter_upwards [eventually_ge_atTop N] with n hn
  exact abs_boxRange_raise_sub_le hβ (cube n) g (hN n hn) hB hmono hh

theorem abs_covar_raise_sub_le (Q : Finset Site) {F : (Site → Bool) → ℝ}
    (hF : IsLocal F) (hmono : Monotone F) {h : ℝ} (hh : 0 ≤ h) {d : Site → ℝ}
    (hd : ∀ x ∈ Q, 0 ≤ d x) :
    |covar β (raise g Q h) F (linearSum Q d) - covar β g F (linearSum Q d)|
      ≤ √(quadForm β Q fun _ => h) * √(quadForm β Q d) * stateRange β g Q F := by
  have hZ : Continuous (linearSum Q d) := (isLocal_of_dependsOn (dependsOn_linearSum Q d)).continuous
  refine le_of_tendsto_of_tendsto ((tendsto_boxCov_cube hβ hplus (raise g Q h) hF.continuous hZ).sub
    (tendsto_boxCov_cube hβ hplus g hF.continuous hZ)).abs
    ((tendsto_boxRange_cube hβ hplus g Q hF.continuous).const_mul _) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  filter_upwards [eventually_ge_atTop N] with n hn
  exact abs_boxCov_raise_sub_le hβ (cube n) g (hN n hn) subset_rfl hmono hh hd

end State

end RandomFieldIsing
