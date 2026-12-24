-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.CleanTest
public import RandomFieldIsing.Weak.BlockTilt

/-!
# The mean under a strong tilt

The mean of an increasing function under the tilt `exp (t Z)`, `Z = w ∑_{x ∈ B} σ_x`, for any fixed `t`.  It differs from
the mean without tilt at most by a multiple of the covariance with `Z` and a small part of the range over `B`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

/-! ### Reversal of all spins -/

/-- The observable `-F` after the reversal of all spins of `Λ`. -/
def flipObs (Λ : Finset Site) (F : (Site → Bool) → ℝ) (σ : Site → Bool) : ℝ :=
  -F fun x => if x ∈ Λ then !σ x else true

theorem flipObs_mono (Λ : Finset Site) {F : (Site → Bool) → ℝ} (hF : Monotone F) : Monotone (flipObs Λ F) := by
  intro σ τ h
  refine neg_le_neg (hF fun x => ?_)
  by_cases hx : x ∈ Λ
  · simp only [hx, if_true]
    have h1 := h x
    revert h1
    cases σ x <;> cases τ x <;> simp
  · simp only [hx, if_false, le_refl]

theorem flipObs_dependsOn (Λ : Finset Site) {F : (Site → Bool) → ℝ} {S : Set Site} (hF : DependsOn F S) :
    DependsOn (flipObs Λ F) S := by
  intro σ τ h
  unfold flipObs
  congr 1
  exact hF fun x hx => by simp only [h x hx]

/-- The pinned mean in the reversed field. -/
theorem boxPin_flip (β : ℝ) (Λ : Finset Site) (k : Site → ℝ) (P : Set Site) (η : Site → Bool)
    (F : (Site → Bool) → ℝ) :
    boxPin β Λ (fun x => -k x) P (fun x => !η x) (flipObs Λ F) = -boxPin β Λ k P η F := by
  classical
  have hflip : Function.Involutive (fun (σ : Λ → Bool) v => !σ v) := fun σ => by funext v; simp
  have hpw : ∀ σ : Λ → Bool, pinWeight (weight (fun u v : Λ => coupling β u v) fun v : Λ => -k v)
        (Subtype.val ⁻¹' P) (fun v => !η v) (fun v => !σ v)
      = pinWeight (weight (fun u v : Λ => coupling β u v) fun v : Λ => k v) (Subtype.val ⁻¹' P) (fun v => η v) σ := by
    intro σ
    by_cases h : ∀ x ∈ (Subtype.val ⁻¹' P : Set Λ), σ x = η x
    · rw [pinWeight_of_agree _ h, pinWeight_of_agree _ fun x hx => by rw [h x hx], weight_flip]
    · rw [pinWeight_of_not _ h, pinWeight_of_not _ fun h1 => h fun x hx => by
        have h2 := h1 x hx
        simpa using h2]
  have hobs : ∀ σ : Λ → Bool, flipObs Λ F (extend Λ fun v => !σ v) = -F (extend Λ σ) := by
    intro σ
    unfold flipObs
    congr 2
    funext x
    by_cases hx : x ∈ Λ <;> simp [extend, hx]
  unfold boxPin pinMean
  rw [← Equiv.sum_comp hflip.toPerm, ← Equiv.sum_comp hflip.toPerm (fun σ => pinWeight (weight
    (fun u v : Λ => coupling β u v) fun v : Λ => -k v) (Subtype.val ⁻¹' P) (fun v => !η v) σ), ← neg_div,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    change pinWeight _ _ _ (fun v => !σ v) * flipObs Λ F (extend Λ fun v => !σ v) = _
    rw [hpw, hobs, mul_neg]
  · exact Finset.sum_congr rfl fun σ _ => hpw σ

theorem boxExpect_flip (β : ℝ) (Λ : Finset Site) (k : Site → ℝ) (F : (Site → Bool) → ℝ) :
    boxExpect β Λ (fun x => -k x) (flipObs Λ F) = -boxExpect β Λ k F := by
  have h := boxPin_flip β Λ k ∅ (fun _ => true) F
  rwa [boxPin_empty, boxPin_empty] at h

theorem boxRange_flip (β : ℝ) (Λ : Finset Site) (k : Site → ℝ) (Q : Set Site) (F : (Site → Bool) → ℝ) :
    boxRange β Λ (fun x => -k x) Q (flipObs Λ F) = boxRange β Λ k Q F := by
  have h1 : boxPin β Λ (fun x => -k x) Q (fun _ => true) (flipObs Λ F) = -boxPin β Λ k Q (fun _ => false) F :=
    boxPin_flip β Λ k Q (fun _ => false) F
  have h2 : boxPin β Λ (fun x => -k x) Q (fun _ => false) (flipObs Λ F) = -boxPin β Λ k Q (fun _ => true) F :=
    boxPin_flip β Λ k Q (fun _ => true) F
  rw [boxRange, boxRange, h1, h2]
  ring

/-- The mean with the field `-a` on `B` against the mean given that `B` is minus. -/
theorem boxPin_minus_sub_le (hβ : 0 ≤ β) {Λ : Finset Site} {z : Site} {d R : ℕ} (hdR : d + 2 ≤ R)
    (hΛ : closedCube z R ⊆ Λ) {k : Site → ℝ} (hk : ∀ x ∈ closedCube z R, k x = 0) {F : (Site → Bool) → ℝ}
    (hF : Monotone F) (hdep : DependsOn F ((closedCube z R : Finset Site) : Set Site)ᶜ) (a : ℝ) {q : ℝ}
    (hq : shellLog β (closedCube z (R - 1) \ closedCube z d) (closedCube z d) (sphere z R)
      - tiltLog β (closedCube z (R - 1)) (closedCube z d) (sphere z R) a ≤ q) :
    boxExpect β Λ (raise k (closedCube z d) (-a)) F - boxPin β Λ k (closedCube z d) (fun _ => false) F
      ≤ (Real.exp q - 1) * boxRange β Λ k (closedCube z R) F := by
  have h := boxPin_plus_sub_le hβ hdR hΛ (k := fun x => -k x) (fun x hx => by rw [hk x hx, neg_zero])
    (flipObs_mono Λ hF) (flipObs_dependsOn Λ hdep) a hq
  have h1 : raise (fun x => -k x) (closedCube z d) a = fun x => -raise k (closedCube z d) (-a) x := funext fun x => by
    simp only [raise]; ring
  have h2 : boxPin β Λ (fun x => -k x) (closedCube z d) (fun _ => true) (flipObs Λ F)
      = -boxPin β Λ k (closedCube z d) (fun _ => false) F := boxPin_flip β Λ k _ (fun _ => false) F
  rw [h1, boxExpect_flip, boxRange_flip, h2] at h
  linarith

/-! ### Large tilts -/

private theorem exp_min_sub_le (x y n : ℝ) : Real.exp (min x n) - Real.exp (min y n) ≤ Real.exp n * |x - y| := by
  rcases le_or_gt (min x n) (min y n) with h | h
  · have h1 := Real.exp_le_exp.mpr h
    have h2 : 0 ≤ Real.exp n * |x - y| := by positivity
    linarith
  · have hy : min y n = y := by
      rcases min_choice y n with h1 | h1
      · exact h1
      · rw [h1] at h
        exact absurd h (not_lt.mpr (min_le_right x n))
    rw [hy] at h ⊢
    have h1 := Real.add_one_le_exp (y - min x n)
    have h2 : Real.exp y = Real.exp (min x n) * Real.exp (y - min x n) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (min x n) ≤ Real.exp n := Real.exp_le_exp.mpr (min_le_right x n)
    have h4 := Real.exp_pos (min x n)
    have h5 : min x n - y ≤ |x - y| := (sub_le_sub_right (min_le_left x n) y).trans (le_abs_self _)
    calc Real.exp (min x n) - Real.exp y = Real.exp (min x n) * (1 - Real.exp (y - min x n)) := by rw [h2]; ring
      _ ≤ Real.exp (min x n) * (min x n - y) := mul_le_mul_of_nonneg_left (by linarith) h4.le
      _ ≤ Real.exp n * |x - y| := mul_le_mul h3 h5 (by linarith) (Real.exp_pos n).le

/-- **The mean under a tilt of any strength.** -/
theorem abs_boxExpect_tilt_sub_mul_le (hβ : 0 ≤ β) {Λ B : Finset Site} (hB : B ⊆ Λ) (k : Site → ℝ)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) {w : ℝ} (hw : 0 ≤ w) (t n : ℝ) :
    |boxExpect β Λ (raise k B (t * w)) F - boxExpect β Λ k F|
        * boxExpect β Λ k (fun σ => Real.exp (t * linearSum B (fun _ => w) σ))
      ≤ Real.exp n * |t| * boxCov β Λ k F (linearSum B fun _ => w)
        + Real.exp (-n) * boxExpect β Λ k (fun σ => Real.exp (2 * t * linearSum B (fun _ => w) σ))
          * boxRange β Λ k B F := by
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  have hJ : ∀ u v, 0 ≤ J u v := fun u v => coupling_nonneg hβ _ _
  let η : Λ → Bool := fun _ => true
  set W := weight J fun v : Λ => k v with hWdef
  have hW : IsSpinWeight W := isSpinWeight_weight J hJ _
  set Z : (Λ → Bool) → ℝ := fun σ => linearSum B (fun _ => w) (extend Λ σ) with hZ
  set f : (Λ → Bool) → ℝ := fun σ => F (extend Λ σ) with hf
  have hfm : Monotone f := hF.comp (extend_mono Λ)
  have hZm : Monotone Z := (linearSum_mono B fun _ _ => hw).comp (extend_mono Λ)
  have hE : ∀ G : (Site → Bool) → ℝ, boxExpect β Λ k G = pinMean W ∅ η fun σ => G (extend Λ σ) := fun G => by
    rw [hWdef, pinMean_empty]; rfl
  -- the tilted mean
  have hlin : ∀ σ : Λ → Bool, weight J (fun v : Λ => raise k B (t * w) v) σ = W σ * Real.exp (t * Z σ) := fun σ => by
    have h1 : (fun v : Λ => raise k B (t * w) v) = fun v : Λ => k v + t * (w * if (v : Site) ∈ B then 1 else 0) :=
      funext fun v => by by_cases hv : (v : Site) ∈ B <;> simp [raise, hv]
    rw [h1, weight_add_smul, linearSpin_indicator Λ B hB]
  have hexp0 : 0 < pinMean W ∅ η fun σ => Real.exp (t * Z σ) := by
    rw [hWdef, pinMean_empty, gibbsMean]
    exact div_pos (Finset.sum_pos (fun σ _ => mul_pos (weight_pos _ _ σ) (Real.exp_pos _)) Finset.univ_nonempty)
      (partitionFn_pos _ _)
  have htilt : boxExpect β Λ (raise k B (t * w)) F * pinMean W ∅ η (fun σ => Real.exp (t * Z σ))
      = pinMean W ∅ η fun σ => f σ * Real.exp (t * Z σ) := by
    have hZ1 := partitionFn_pos J fun v : Λ => k v
    have h2 : partitionFn J (fun v : Λ => raise k B (t * w) v) = ∑ σ, W σ * Real.exp (t * Z σ) :=
      Finset.sum_congr rfl fun σ _ => hlin σ
    have h3 : 0 < ∑ σ, W σ * Real.exp (t * Z σ) := by rw [← h2]; exact partitionFn_pos _ _
    rw [boxExpect, gibbsMean, h2, Finset.sum_congr rfl fun σ _ => by rw [hlin σ], hWdef, pinMean_empty, pinMean_empty,
      gibbsMean, gibbsMean]
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos h3 hZ1).ne' hZ1.ne']
    have h4 : ∑ σ, weight J (fun v : Λ => k v) σ * Real.exp (t * Z σ) * F (extend Λ σ)
        = ∑ σ, weight J (fun v : Λ => k v) σ * (f σ * Real.exp (t * Z σ)) :=
      Finset.sum_congr rfl fun σ _ => by ring
    rw [h4]
    ring
  have hcov : (boxExpect β Λ (raise k B (t * w)) F - boxExpect β Λ k F) * pinMean W ∅ η (fun σ => Real.exp (t * Z σ))
      = pinCov W ∅ η f fun σ => Real.exp (t * Z σ) := by
    rw [sub_mul, htilt, hE F, pinCov]
  -- the bounded part of the exponential
  set φ : (Λ → Bool) → ℝ := fun σ => Real.exp (min (t * Z σ) n) with hφ
  set ψ : (Λ → Bool) → ℝ := fun σ => Real.exp (t * Z σ) - φ σ with hψ
  have hlip : ∀ σ τ : Λ → Bool, σ ≤ τ → |φ σ - φ τ| ≤ Real.exp n * |t| * (Z τ - Z σ) := fun σ τ h => by
    have h1 : |t * Z σ - t * Z τ| = |t| * (Z τ - Z σ) := by
      rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hZm h))]
    rw [abs_le]
    have h2 := exp_min_sub_le (t * Z σ) (t * Z τ) n
    have h3 := exp_min_sub_le (t * Z τ) (t * Z σ) n
    rw [abs_sub_comm, h1] at h3
    rw [h1] at h2
    constructor <;> linarith
  have hplus : Monotone fun σ => Real.exp n * |t| * Z σ + φ σ := fun σ τ h => by
    have := (abs_le.mp (hlip σ τ h)).2
    simp only
    linarith
  have hminus : Monotone fun σ => Real.exp n * |t| * Z σ - φ σ := fun σ τ h => by
    have := (abs_le.mp (hlip σ τ h)).1
    simp only
    linarith
  have hcp := pinCov_nonneg hW ∅ η hfm hplus
  have hcm := pinCov_nonneg hW ∅ η hfm hminus
  have hadd : ∀ (c : ℝ) (X Y : (Λ → Bool) → ℝ), pinCov W ∅ η f (fun σ => c * X σ + Y σ)
      = c * pinCov W ∅ η f X + pinCov W ∅ η f Y := fun c X Y => by
    have h1 : (fun σ => f σ * (c * X σ + Y σ)) = fun σ => c * (f σ * X σ) + f σ * Y σ := funext fun σ => by ring
    rw [pinCov, h1, pinMean_add, pinMean_const_mul, pinMean_add, pinMean_const_mul, pinCov, pinCov]
    ring
  have hsubc : pinCov W ∅ η f (fun σ => Real.exp n * |t| * Z σ - φ σ)
      = Real.exp n * |t| * pinCov W ∅ η f Z - pinCov W ∅ η f φ := by
    have h1 : (fun σ => Real.exp n * |t| * Z σ - φ σ) = fun σ => Real.exp n * |t| * Z σ + (-1 * φ σ + 0) :=
      funext fun σ => by ring
    rw [h1, hadd, hadd (-1) φ fun _ => 0]
    have h2 : pinCov W ∅ η f (fun _ => (0 : ℝ)) = 0 := by
      rw [pinCov]
      simp only [mul_zero, pinMean_const hW]
      ring
    rw [h2]
    ring
  rw [hadd] at hcp
  rw [hsubc] at hcm
  have hφbound : |pinCov W ∅ η f φ| ≤ Real.exp n * |t| * pinCov W ∅ η f Z := by
    rw [abs_le]
    constructor <;> linarith
  -- the rest
  have hψ0 : ∀ σ, 0 ≤ ψ σ := fun σ => sub_nonneg.mpr (Real.exp_le_exp.mpr (min_le_left _ _))
  have hψle : ∀ σ, ψ σ ≤ Real.exp (-n) * Real.exp (2 * t * Z σ) := fun σ => by
    rcases le_total (t * Z σ) n with h | h
    · have h1 : ψ σ = 0 := by simp only [hψ, hφ, min_eq_left h, sub_self]
      rw [h1]
      positivity
    · have h1 : Real.exp (t * Z σ) ≤ Real.exp (-n) * Real.exp (2 * t * Z σ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have h2 : 0 < φ σ := Real.exp_pos _
      simp only [hψ]
      linarith
  have hψdep : ∀ σ τ : Λ → Bool, (∀ x ∈ (∅ : Set Λ) ∪ Subtype.val ⁻¹' (B : Set Site), σ x = τ x) → ψ σ = ψ τ := by
    intro σ τ h
    have h1 : Z σ = Z τ := dependsOn_linearSum B _ fun x hx => by
      have hxΛ : x ∈ Λ := hB hx
      simp only [extend, hxΛ, dite_true]
      exact h ⟨x, hxΛ⟩ (Or.inr hx)
    simp only [hψ, hφ, h1]
  have h1 := abs_pinMean_centred_mul_le hW (P := ∅) (Q := Subtype.val ⁻¹' (B : Set Site)) η hfm hψdep
  have hψcov : pinCov W ∅ η f ψ = pinMean W ∅ η fun σ => (f σ - pinMean W ∅ η f) * ψ σ := by
    have h2 : (fun σ => (f σ - pinMean W ∅ η f) * ψ σ) = fun σ => f σ * ψ σ - pinMean W ∅ η f * ψ σ :=
      funext fun σ => by ring
    rw [h2, pinMean_sub, pinMean_const_mul, pinCov]
  rw [← hψcov, ← boxRange_eq_pinRange β Λ k B η F] at h1
  have hψmean : pinMean W ∅ η (fun σ => |ψ σ|) ≤ Real.exp (-n) * pinMean W ∅ η fun σ => Real.exp (2 * t * Z σ) := by
    rw [← pinMean_const_mul]
    exact pinMean_le_pinMean hW ∅ η fun σ _ => by rw [abs_of_nonneg (hψ0 σ)]; exact hψle σ
  have hR := boxRange_nonneg hβ Λ k (B : Set Site) hF
  have hsum : pinCov W ∅ η f (fun σ => Real.exp (t * Z σ)) = pinCov W ∅ η f φ + pinCov W ∅ η f ψ := by
    have h2 : (fun σ => Real.exp (t * Z σ)) = fun σ => 1 * φ σ + ψ σ := funext fun σ => by simp only [hψ]; ring
    rw [h2, hadd, one_mul]
  have habs : |boxExpect β Λ (raise k B (t * w)) F - boxExpect β Λ k F|
      * boxExpect β Λ k (fun σ => Real.exp (t * linearSum B (fun _ => w) σ))
      = |pinCov W ∅ η f φ + pinCov W ∅ η f ψ| := by
    rw [hE fun σ => Real.exp (t * linearSum B (fun _ => w) σ), ← hsum, ← hcov, abs_mul, abs_of_pos hexp0]
  rw [habs, hE fun σ => Real.exp (2 * t * linearSum B (fun _ => w) σ), boxCov_eq_pinCov β Λ k η]
  refine (abs_add_le _ _).trans (add_le_add hφbound (h1.trans ?_))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hψmean hR

/-- Exponential moments of the block spin from a bound `c` on its mean and a bound `V` on its variance in all fields. -/
theorem exp_moment_bounds (hβ : 0 ≤ β) {Λ B : Finset Site} (hB : B ⊆ Λ) (k : Site → ℝ) {w c V : ℝ}
    (hc : |boxExpect β Λ k (linearSum B fun _ => w)| ≤ c)
    (hV : ∀ g : Site → ℝ, boxCov β Λ g (linearSum B fun _ => w) (linearSum B fun _ => w) ≤ V) (t : ℝ) :
    Real.exp (-(|t| * c)) ≤ boxExpect β Λ k (fun σ => Real.exp (t * linearSum B (fun _ => w) σ)) ∧
      boxExpect β Λ k (fun σ => Real.exp (2 * t * linearSum B (fun _ => w) σ))
        ≤ Real.exp (2 * (|t| * c) + 2 * V * t ^ 2) := by
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  have hJ : ∀ u v, 0 ≤ J u v := fun u v => coupling_nonneg hβ _ _
  let η : Λ → Bool := fun _ => true
  set φ : Λ → ℝ := fun v => w * if (v : Site) ∈ B then 1 else 0 with hφ
  have hW : IsSpinWeight (weight J fun v : Λ => k v) := isSpinWeight_weight J hJ _
  have hlin : linearSpin φ = fun σ => linearSum B (fun _ => w) (extend Λ σ) := funext fun σ =>
    linearSpin_indicator Λ B hB w σ
  have hE : ∀ G : (Site → Bool) → ℝ, boxExpect β Λ k G = pinMean (weight J fun v : Λ => k v) ∅ η
      fun σ => G (extend Λ σ) := fun G => by rw [pinMean_empty]; rfl
  set m := boxExpect β Λ k (linearSum B fun _ => w) with hm
  have hm' : pinMean (weight J fun v : Λ => k v) ∅ η (linearSpin φ) = m := by rw [hm, hE, hlin]
  have htm : ∀ r : ℝ, |r * m| ≤ |r| * c := fun r => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg r)
  constructor
  · -- Jensen's inequality
    have h1 := pinMean_le_pinMean hW (∅ : Set Λ) η
      (F := fun σ => Real.exp (t * m) * (1 + t * (linearSpin φ σ - m)))
      (G := fun σ => Real.exp (t * linearSpin φ σ)) fun σ _ => by
        have h2 := Real.add_one_le_exp (t * (linearSpin φ σ - m))
        have h3 : Real.exp (t * linearSpin φ σ) = Real.exp (t * m) * Real.exp (t * (linearSpin φ σ - m)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have h4 : pinMean (weight J fun v : Λ => k v) ∅ η (fun σ => Real.exp (t * m) * (1 + t * (linearSpin φ σ - m)))
        = Real.exp (t * m) := by
      rw [pinMean_const_mul, pinMean_add, pinMean_const hW, pinMean_const_mul, pinMean_sub, pinMean_const hW, hm']
      ring
    rw [h4] at h1
    rw [hE]
    have h5 : (fun σ => Real.exp (t * linearSum B (fun _ => w) (extend Λ σ)))
        = fun σ => Real.exp (t * linearSpin φ σ) := by rw [hlin]
    rw [h5]
    exact (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (htm t)).1])).trans h1
  · have hvar : ∀ r : ℝ, pinCov (weight J fun v : Λ => k v + r * φ v) ∅ η (linearSpin φ) (linearSpin φ) ≤ V := by
      intro r
      have h1 : (fun v : Λ => k v + r * φ v) = fun v : Λ => raise k B (r * w) v := funext fun v => by
        by_cases hv : (v : Site) ∈ B <;> simp [hφ, raise, hv]
      rw [h1, hlin, ← boxCov_eq_pinCov β Λ (raise k B (r * w)) η]
      exact hV _
    have h1 := cumulant_centered_exp_le J hJ (fun v : Λ => k v) φ η hvar (2 * t)
    rw [hm'] at h1
    have h2 : (fun σ => Real.exp (2 * t * linearSum B (fun _ => w) (extend Λ σ)))
        = fun σ => Real.exp (2 * t * m) * Real.exp (2 * t * (linearSpin φ σ - m)) := by
      funext σ
      rw [← Real.exp_add, hlin]
      congr 1
      ring
    rw [hE, h2, pinMean_const_mul]
    calc _ ≤ Real.exp (2 * t * m) * Real.exp (V * (2 * t) ^ 2 / 2) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (2 * (t * m) + 2 * V * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [(abs_le.mp (htm t)).2])

/-- The mean under a tilt of strength `t`, with explicit constants. -/
theorem abs_boxExpect_tilt_sub_le (hβ : 0 ≤ β) {Λ B : Finset Site} (hB : B ⊆ Λ) (k : Site → ℝ)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) {w c V : ℝ} (hw : 0 ≤ w)
    (hc : |boxExpect β Λ k (linearSum B fun _ => w)| ≤ c)
    (hV : ∀ g : Site → ℝ, boxCov β Λ g (linearSum B fun _ => w) (linearSum B fun _ => w) ≤ V) (t n : ℝ) :
    |boxExpect β Λ (raise k B (t * w)) F - boxExpect β Λ k F|
      ≤ Real.exp (n + |t| * c) * |t| * boxCov β Λ k F (linearSum B fun _ => w)
        + Real.exp (3 * (|t| * c) + 2 * V * t ^ 2 - n) * boxRange β Λ k B F := by
  have h := abs_boxExpect_tilt_sub_mul_le hβ hB k hF hw t n
  obtain ⟨h1, h2⟩ := exp_moment_bounds hβ hB k hc hV t
  have hR := boxRange_nonneg hβ Λ k (B : Set Site) hF
  have hC := boxCov_nonneg hβ Λ k hF (linearSum_mono B (d := fun _ => w) fun _ _ => hw)
  set D := |boxExpect β Λ (raise k B (t * w)) F - boxExpect β Λ k F| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  set u := |t| * c with hu
  have h3 : D * Real.exp (-u) ≤ Real.exp n * |t| * boxCov β Λ k F (linearSum B fun _ => w)
      + Real.exp (-n) * Real.exp (2 * u + 2 * V * t ^ 2) * boxRange β Λ k B F :=
    (mul_le_mul_of_nonneg_left h1 hD0).trans (h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hR)))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos u).le
  have h5 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc D = D * Real.exp (-u) * Real.exp u := by rw [mul_assoc, h5, mul_one]
    _ ≤ _ := h4
    _ = Real.exp n * Real.exp u * |t| * boxCov β Λ k F (linearSum B fun _ => w)
        + Real.exp (-n) * Real.exp (2 * u + 2 * V * t ^ 2) * Real.exp u * boxRange β Λ k B F := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 3
        ring

end RandomFieldIsing
