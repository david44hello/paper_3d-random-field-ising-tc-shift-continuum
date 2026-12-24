-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Mean
public import RandomFieldIsing.Lattice.Averages

/-!
# A forward difference for the covariance with a block spin
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

/-- The mean of `F` under the tilt `exp (s Z)`, `Z = w ∑_{x ∈ B} σ_x`, to first order in `s`. -/
theorem abs_boxExpect_raise_sub_le (hβ : 0 ≤ β) {Λ B : Finset Site} (hB : B ⊆ Λ) (k : Site → ℝ)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) {w V : ℝ} (hw : 0 ≤ w)
    (hV : quadForm β B (fun _ => w) ≤ V) {s : ℝ} (hs : 0 ≤ s) :
    |boxExpect β Λ (raise k B (s * w)) F - boxExpect β Λ k F
        - s * boxCov β Λ k F (linearSum B fun _ => w)|
      ≤ V * s ^ 2 * boxRange β Λ k B F := by
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  have hJ : ∀ u v, 0 ≤ J u v := fun u v => coupling_nonneg hβ _ _
  set φ : Λ → ℝ := fun v => w * if (v : Site) ∈ B then 1 else 0 with hφ
  let η : Λ → Bool := fun _ => true
  have hR := boxRange_nonneg hβ Λ k B hF
  have hq0 : 0 ≤ quadForm β B fun _ => w := quadForm_nonneg hβ B fun _ _ => hw
  have hfield : ∀ u : ℝ, (fun v : Λ => k v + u * φ v) = fun v : Λ => raise k B (u * w) v := fun u =>
    funext fun v => by simp only [hφ, raise]; ring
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
      - boxCov β Λ k F (linearSum B fun _ => w)‖ ≤ s * V * boxRange β Λ k B F := by
    intro u hu
    rw [Real.norm_eq_abs]
    refine (abs_boxCov_raise_sub_le hβ Λ k hB (B := B) Finset.Subset.rfl hF (mul_nonneg hu.1 hw) fun _ _ => hw).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hR
    have h1 : quadForm β B (fun _ => u * w) = u ^ 2 * quadForm β B fun _ => w := by
      rw [quadForm_const_mul, quadForm_const_mul β B w]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.1, mul_assoc, Real.mul_self_sqrt hq0]
    exact mul_le_mul hu.2 hV hq0 hs
  have h := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hder u).hasDerivWithinAt) hbound (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs)
  have h0 : raise k B (0 * w) = k := funext fun x => by simp [raise]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, zero_mul, sub_zero, sub_zero, abs_of_nonneg hs] at h
  refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
  · congr 1; ring
  · ring

end RandomFieldIsing
