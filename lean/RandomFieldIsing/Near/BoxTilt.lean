-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.TiltMean
public import RandomFieldIsing.Weak.Tilt

/-!
# The mean of an increasing function under a small tilt, from a bound on the variance

The estimate of `Weak/Tilt.lean` with a bound `V` for the variance of `Z = w ∑_{x ∈ B} σ_x` in all fields, instead of the
pair function in infinite volume.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

/-- The covariance with `Z` changes at most linearly in the tilt. -/
theorem abs_boxCov_tilt_sub_le (hβ : 0 ≤ β) {Λ B : Finset Site} (hB : B ⊆ Λ) (k : Site → ℝ) {F : (Site → Bool) → ℝ}
    (hF : Monotone F) {w V : ℝ}
    (hV : ∀ g : Site → ℝ, boxCov β Λ g (linearSum B fun _ => w) (linearSum B fun _ => w) ≤ V) {u : ℝ} (hu : 0 ≤ u) :
    |boxCov β Λ (raise k B (u * w)) F (linearSum B fun _ => w) - boxCov β Λ k F (linearSum B fun _ => w)|
      ≤ V * u * boxRange β Λ k B F := by
  set φ : Λ → ℝ := fun v => w * if (v : Site) ∈ B then 1 else 0 with hφ
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  have hJ : ∀ u v, 0 ≤ J u v := fun u v => coupling_nonneg hβ _ _
  let η : Λ → Bool := fun _ => true
  let Z : (Λ → Bool) → ℝ := fun σ => linearSum B (fun _ => w) (extend Λ σ)
  let F' : (Λ → Bool) → ℝ := fun σ => F (extend Λ σ)
  have hF' : Monotone F' := fun _ _ hh => hF (extend_mono Λ hh)
  have hfield : ∀ s : ℝ, (fun v : Λ => k v + s * φ v) = fun v : Λ => raise k B (s * w) v := fun s =>
    funext fun v => by by_cases hv : (v : Site) ∈ B <;> simp [hφ, raise, hv]
  have hlin : linearSpin φ = Z := funext fun σ => linearSpin_indicator Λ B hB w σ
  let f : ℝ → ℝ := fun s => pinCov (weight J fun v => k v + s * φ v) ∅ η F' Z
  have hf : ∀ s, f s = boxCov β Λ (raise k B (s * w)) F (linearSum B fun _ => w) := fun s => by
    simp only [f, hfield, boxCov_eq_pinCov β Λ _ η, hJdef, F', Z]
  have hder : ∀ s, HasDerivAt f (pinCov (weight J fun v => k v + s * φ v) ∅ η (fun σ => F' σ * Z σ) (linearSpin φ)
      - (pinCov (weight J fun v => k v + s * φ v) ∅ η F' (linearSpin φ)
          * pinMean (weight J fun v => k v + s * φ v) ∅ η Z
        + pinMean (weight J fun v => k v + s * φ v) ∅ η F'
          * pinCov (weight J fun v => k v + s * φ v) ∅ η Z (linearSpin φ))) s := fun s =>
    (hasDerivAt_pinMean J hJ (fun v => k v) φ ∅ η _ s).sub
      ((hasDerivAt_pinMean J hJ (fun v => k v) φ ∅ η F' s).mul (hasDerivAt_pinMean J hJ (fun v => k v) φ ∅ η Z s))
  have hdep : ∀ σ τ : Λ → Bool, (∀ x ∈ (Subtype.val ⁻¹' (B : Set Site) : Set Λ), σ x = τ x) → Z σ = Z τ := by
    intro σ τ hστ
    refine dependsOn_linearSum B _ fun x hx => ?_
    have hxΛ : x ∈ Λ := hB hx
    simp only [extend, hxΛ, dite_true]
    exact hστ ⟨x, hxΛ⟩ hx
  have hR := boxRange_nonneg hβ Λ k (B : Set Site) hF
  have hbound : ∀ s, ‖pinCov (weight J fun v => k v + s * φ v) ∅ η (fun σ => F' σ * Z σ) (linearSpin φ)
      - (pinCov (weight J fun v => k v + s * φ v) ∅ η F' (linearSpin φ)
          * pinMean (weight J fun v => k v + s * φ v) ∅ η Z
        + pinMean (weight J fun v => k v + s * φ v) ∅ η F'
          * pinCov (weight J fun v => k v + s * φ v) ∅ η Z (linearSpin φ))‖ ≤ V * boxRange β Λ k B F := by
    intro s
    rw [Real.norm_eq_abs, hfield, hlin]
    have hw := isSpinWeight_box hβ Λ (raise k B (s * w))
    have h3 := abs_third_le hw (Subtype.val ⁻¹' (B : Set Site)) η hF' hdep hdep
    rw [sub_sub] at h3
    refine h3.trans ?_
    rw [← boxRange_eq_pinRange, boxRange_raise_self hβ Λ k hB Finset.Subset.rfl hF, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hR
    have hv := hV (raise k B (s * w))
    rw [boxCov_eq_pinCov β Λ _ η] at hv
    have hv0 : 0 ≤ pinCov (weight (fun u v : Λ => coupling β u v) fun v : Λ => raise k B (s * w) v) ∅ η Z Z := by
      rw [pinCov_self_eq hw]
      exact pinMean_nonneg hw ∅ η fun σ => sq_nonneg _
    rw [Real.mul_self_sqrt hv0]
    exact hv
  have h := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hder s).hasDerivWithinAt) (fun s _ => hbound s) (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu)
  have h0 : raise k B (0 * w) = k := funext fun x => by simp [raise]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hf, hf, h0, sub_zero, abs_of_nonneg hu] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The mean of `F` under the tilt `exp (s Z)` to first order in `s`. -/
theorem abs_boxExpect_raise_sub_le_of_var (hβ : 0 ≤ β) {Λ B : Finset Site} (hB : B ⊆ Λ) (k : Site → ℝ)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) {w V : ℝ}
    (hV : ∀ g : Site → ℝ, boxCov β Λ g (linearSum B fun _ => w) (linearSum B fun _ => w) ≤ V) (hV0 : 0 ≤ V) {s : ℝ}
    (hs : 0 ≤ s) :
    |boxExpect β Λ (raise k B (s * w)) F - boxExpect β Λ k F
        - s * boxCov β Λ k F (linearSum B fun _ => w)|
      ≤ V * s ^ 2 * boxRange β Λ k B F := by
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  have hJ : ∀ u v, 0 ≤ J u v := fun u v => coupling_nonneg hβ _ _
  set φ : Λ → ℝ := fun v => w * if (v : Site) ∈ B then 1 else 0 with hφ
  let η : Λ → Bool := fun _ => true
  have hR := boxRange_nonneg hβ Λ k B hF
  have hfield : ∀ u : ℝ, (fun v : Λ => k v + u * φ v) = fun v : Λ => raise k B (u * w) v := fun u =>
    funext fun v => by by_cases hv : (v : Site) ∈ B <;> simp [hφ, raise, hv]
  have hval : ∀ u : ℝ, pinMean (weight J fun v => k v + u * φ v) ∅ η (fun σ => F (extend Λ σ))
      = boxExpect β Λ (raise k B (u * w)) F := fun u => by
    rw [hfield, pinMean_empty]; rfl
  have hlin : linearSpin φ = fun σ => linearSum B (fun _ => w) (extend Λ σ) := funext fun σ =>
    linearSpin_indicator Λ B hB w σ
  have hder : ∀ u : ℝ, HasDerivAt (fun u => boxExpect β Λ (raise k B (u * w)) F
      - u * boxCov β Λ k F (linearSum B fun _ => w))
      (boxCov β Λ (raise k B (u * w)) F (linearSum B fun _ => w)
        - boxCov β Λ k F (linearSum B fun _ => w)) u := by
    intro u
    have h1 := hasDerivAt_pinMean J hJ (fun v : Λ => k v) φ ∅ η (fun σ => F (extend Λ σ)) u
    simp only [hval] at h1
    rw [hlin, hfield, ← boxCov_eq_pinCov β Λ (raise k B (u * w)) η] at h1
    have h2 := (hasDerivAt_id' u).mul_const (boxCov β Λ k F (linearSum B fun _ => w))
    rw [one_mul] at h2
    exact h1.sub h2
  have hbound : ∀ u ∈ Set.Icc 0 s, ‖boxCov β Λ (raise k B (u * w)) F (linearSum B fun _ => w)
      - boxCov β Λ k F (linearSum B fun _ => w)‖ ≤ V * s * boxRange β Λ k B F := by
    intro u hu
    rw [Real.norm_eq_abs]
    exact (abs_boxCov_tilt_sub_le hβ hB k hF hV hu.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hV0) hR)
  have h := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hder u).hasDerivWithinAt) hbound (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs)
  have h0 : raise k B (0 * w) = k := funext fun x => by simp [raise]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, zero_mul, sub_zero, sub_zero, abs_of_nonneg hs] at h
  refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
  · congr 1; ring
  · ring

end RandomFieldIsing
