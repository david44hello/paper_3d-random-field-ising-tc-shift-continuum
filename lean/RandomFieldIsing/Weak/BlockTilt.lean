-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Cumulant
public import RandomFieldIsing.Weak.Mean
public import RandomFieldIsing.Lattice.Averages

/-!
# The mean of a block spin under its own tilt

Step in the proof of Lemma 2.3: the mean of `Z = w ∑_{x ∈ Q} σ_x` under the tilt `exp (s Z)` to second order in
`s`, uniformly in the box and in the field.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

/-- The covariance is linear in its first argument. -/
theorem boxCov_linearSum_left (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (A : Finset Site) (d : Site → ℝ)
    (G : (Site → Bool) → ℝ) :
    boxCov β Λ g (linearSum A d) G = ∑ x ∈ A, d x * boxCov β Λ g (fun σ => spin (σ x)) G := by
  have h1 : (fun σ => linearSum A d σ * G σ) = fun σ => ∑ x ∈ A, d x * (spin (σ x) * G σ) := by
    funext σ
    rw [linearSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : boxExpect β Λ g (fun σ => ∑ x ∈ A, d x * (spin (σ x) * G σ))
      = ∑ x ∈ A, d x * boxExpect β Λ g fun σ => spin (σ x) * G σ := by
    rw [boxExpect_sum]
    exact Finset.sum_congr rfl fun x _ => boxExpect_const_mul β Λ g _ _
  rw [boxCov, h1, h2, boxExpect_linearSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [boxCov, boxMean]
  ring

/-- The mean of `Z = w ∑_{x ∈ Q} σ_x` under the tilt `exp (s Z)`, to first order in `s`. -/
theorem abs_boxExpect_self_raise_sub_le (hβ : 0 ≤ β) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (k : Site → ℝ)
    {w V : ℝ} (hw : 0 ≤ w) (hV : quadForm β Q (fun _ => w) ≤ V) {s : ℝ} (hs : 0 ≤ s) :
    |boxExpect β Λ (raise k Q (s * w)) (linearSum Q fun _ => w) - boxExpect β Λ k (linearSum Q fun _ => w)
        - s * boxCov β Λ k (linearSum Q fun _ => w) (linearSum Q fun _ => w)|
      ≤ 12 * Real.exp (V / 2) * s ^ 2 := by
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  have hJ : ∀ u v, 0 ≤ J u v := fun u v => coupling_nonneg hβ _ _
  set φ : Λ → ℝ := fun v => w * if (v : Site) ∈ Q then 1 else 0 with hφ
  set Z : (Site → Bool) → ℝ := linearSum Q fun _ => w with hZ
  let η : Λ → Bool := fun _ => true
  have hfield : ∀ u : ℝ, (fun v : Λ => k v + u * φ v) = fun v : Λ => raise k Q (u * w) v := fun u =>
    funext fun v => by simp only [hφ, raise]; ring
  have hlin : linearSpin φ = fun σ => Z (extend Λ σ) := funext fun σ => linearSpin_indicator Λ Q hQ w σ
  have hval : ∀ u : ℝ, pinMean (weight J fun v => k v + u * φ v) ∅ η (linearSpin φ)
      = boxExpect β Λ (raise k Q (u * w)) Z := fun u => by
    rw [hlin, hfield, pinMean_empty]; rfl
  have hcov : ∀ u : ℝ, pinCov (weight J fun v => k v + u * φ v) ∅ η (linearSpin φ) (linearSpin φ)
      = boxCov β Λ (raise k Q (u * w)) Z Z := fun u => by
    rw [hlin, hfield, boxCov_eq_pinCov β Λ (raise k Q (u * w)) η]
  have hC : ∀ u : ℝ, pinCov (weight J fun v => k v + u * φ v) ∅ η (linearSpin φ) (linearSpin φ) ≤ V :=
    fun u => by
      rw [hcov]
      exact (boxCov_linearSum_le hβ Λ _ Q fun _ _ => hw).trans hV
  have h0 : raise k Q (0 * w) = k := funext fun x => by simp [raise]
  have hcov0 : pinCov (weight J fun v : Λ => k v) ∅ η (linearSpin φ) (linearSpin φ) = boxCov β Λ k Z Z := by
    rw [hlin, boxCov_eq_pinCov β Λ k η]
  have hder : ∀ u : ℝ, HasDerivAt (fun u => boxExpect β Λ (raise k Q (u * w)) Z - u * boxCov β Λ k Z Z)
      (boxCov β Λ (raise k Q (u * w)) Z Z - boxCov β Λ k Z Z) u := by
    intro u
    have h1 := hasDerivAt_pinMean J hJ (fun v : Λ => k v) φ ∅ η (linearSpin φ) u
    simp only [hval, hcov] at h1
    have h2 := (hasDerivAt_id' u).mul_const (boxCov β Λ k Z Z)
    rw [one_mul] at h2
    exact h1.sub h2
  have hbound : ∀ u ∈ Set.Icc 0 s, ‖boxCov β Λ (raise k Q (u * w)) Z Z - boxCov β Λ k Z Z‖
      ≤ 12 * Real.exp (V / 2) * s := by
    intro u hu
    have h1 := abs_variance_tilt_sub_le J hJ (fun v : Λ => k v) φ η hC u
    rw [hcov, hcov0] at h1
    rw [Real.norm_eq_abs]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_nonneg hu.1]
    exact hu.2
  have h := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hder u).hasDerivWithinAt) hbound (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, zero_mul, sub_zero, sub_zero, abs_of_nonneg hs] at h
  refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
  · congr 1; ring
  · ring

end RandomFieldIsing
