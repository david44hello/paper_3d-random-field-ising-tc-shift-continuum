-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Patches
public import RandomFieldIsing.Weak.Mean

/-!
# Covariances with the block spins of the patches

`sum_covar_patches_le`: the sum over all shells and patches of the covariances with the block spins
of the patches, against the covariance with the sum of all spins of a cube.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β ε K : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K)

include hβ hplus

theorem covar_linearSum_right (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (Q : Finset Site) (d : Site → ℝ) :
    covar β g F (linearSum Q d) = ∑ y ∈ Q, d y * covar β g F fun σ => spin (σ y) := by
  have hint : ∀ {G : (Site → Bool) → ℝ}, Continuous G →
      Integrable G (fieldState β g : Measure (Site → Bool)) := fun hG =>
    integrable_of_continuous hG _
  have hlin : Continuous (linearSum Q d) :=
    (isLocal_of_dependsOn (dependsOn_linearSum Q d)).continuous
  rw [covar_eq β g hF hlin]
  have h1 : (fun σ => F σ * linearSum Q d σ) = fun σ => ∑ y ∈ Q, d y * (F σ * spin (σ y)) := by
    funext σ
    rw [linearSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : stateExpect β g (fun σ => F σ * linearSum Q d σ)
      = ∑ y ∈ Q, d y * stateExpect β g fun σ => F σ * spin (σ y) := by
    rw [h1, stateExpect, integral_finset_sum]
    · exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
    · exact fun y _ => (hint (hF.mul (continuous_spin_apply y))).const_mul _
  have h3 : stateExpect β g (linearSum Q d) = ∑ y ∈ Q, d y * stateExpect β g fun σ => spin (σ y) := by
    unfold linearSum
    rw [stateExpect, integral_finset_sum _ fun y _ => (hint (continuous_spin_apply y)).const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  rw [h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [covar_eq β g hF (continuous_spin_apply y)]
  ring

include hA

theorem isLocal_linearSum (Q : Finset Site) (d : Site → ℝ) : IsLocal (linearSum Q d) :=
  isLocal_of_dependsOn (dependsOn_linearSum Q d)

/-- The covariance with a block spin is the normalized sum of the covariances with its spins. -/
theorem covar_blockSpin (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (B : Finset Site) (a : ℝ) :
    covar β g F (blockSpin B a) = (B.card * √a)⁻¹ * ∑ y ∈ B, covar β g F fun σ => spin (σ y) := by
  rw [hA.blockSpin_eq hβ β, covar_linearSum_right hβ hplus g hF, Finset.mul_sum]

theorem covar_spin_nonneg (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (hmono : Monotone F) (y : Site) : 0 ≤ covar β g F fun σ => spin (σ y) :=
  covar_nonneg hβ hplus g hF (continuous_spin_apply y) hmono (spin_monotone y)

/-- The covariances with the block spins of all patches of the shells of radius `v ∈ [3 L, 4 L]`. -/
theorem sum_covar_patches_le (g : Site → ℝ) (x : Site) {L d r : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r)
    (hrL : r ≤ L) {F : (Site → Bool) → ℝ} (hF : Continuous F) (hmono : Monotone F) :
    ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
        covar β g F (blockSpin (closedCube (patchCentre x d v k) r) (avg β r))
      ≤ 24 * r / (d ^ 3 * √(avg β r))
        * ∑ y ∈ closedCube x (5 * L), covar β g F fun σ => spin (σ y) := by
  classical
  have hr : 1 ≤ r := hd.trans hdr
  have hAr := avg_pos hβ hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set K' : Site → ℝ := fun y => covar β g F fun σ => spin (σ y) with hK'
  have hK0 : ∀ y, 0 ≤ K' y := covar_spin_nonneg hβ hplus hA g hF hmono
  set w : ℝ := (((2 * r + 1) ^ 3 : ℕ) * √(avg β r))⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  set P := closedCube x (5 * L) with hP
  have hterm : ∀ v ∈ Icc (3 * L) (4 * L), ∀ k ∈ shellKeys x d v,
      covar β g F (blockSpin (closedCube (patchCentre x d v k) r) (avg β r))
        = w * ∑ y ∈ P, if dist y (patchCentre x d v k) ≤ r then K' y else 0 := by
    intro v hv k hk
    have h0 := covar_blockSpin hβ hplus hA g hF (closedCube (patchCentre x d v k) r) (avg β r)
    rw [card_closedCube] at h0
    refine h0.trans ?_
    refine congrArg (fun s : ℝ => w * s) ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    rw [mem_filter, mem_closedCube, hP, mem_closedCube]
    refine ⟨fun hy => ⟨?_, hy⟩, fun hy => hy.2⟩
    have h1 := dist_triangle y (patchCentre x d v k) x
    rw [dist_patchCentre hk] at h1
    have h2 : (v : ℝ) ≤ 4 * L := by exact_mod_cast (mem_Icc.mp hv).2
    have h3 : (r : ℝ) ≤ L := by exact_mod_cast hrL
    push_cast
    linarith
  rw [Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl (hterm v hv)]
  simp only [← Finset.mul_sum]
  have hswap : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, ∑ y ∈ P,
        (if dist y (patchCentre x d v k) ≤ r then K' y else 0)
      = ∑ y ∈ P, ((∑ v ∈ Icc (3 * L) (4 * L),
          ((shellKeys x d v).filter fun k => dist y (patchCentre x d v k) ≤ r).card : ℕ) : ℝ)
            * K' y := by
    rw [Finset.sum_congr rfl fun v _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hbound : ∑ y ∈ P, ((∑ v ∈ Icc (3 * L) (4 * L),
          ((shellKeys x d v).filter fun k => dist y (patchCentre x d v k) ≤ r).card : ℕ) : ℝ)
            * K' y ≤ (2 * r + 1) * (4 * r / d) ^ 3 * ∑ y ∈ P, K' y := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (sum_near_patches_le x y hd hdr _) (hK0 y)
  refine (mul_le_mul_of_nonneg_left hbound hw0).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun y _ => hK0 y)
  have hs : 0 < √(avg β r) := Real.sqrt_pos.mpr hAr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [hw, inv_mul_le_iff₀ (by positivity)]
  have h1 : (((2 * r + 1) ^ 3 : ℕ) * √(avg β r)) * (24 * r / (d ^ 3 * √(avg β r)))
      = (2 * (r : ℝ) + 1) ^ 3 * (24 * r) / d ^ 3 := by
    push_cast
    field_simp
  rw [h1, div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
  have h2 : (2 * (r : ℝ)) ^ 2 ≤ (2 * (r : ℝ) + 1) ^ 2 := by gcongr; linarith
  have h3 : (0 : ℝ) < 2 * r + 1 := by positivity
  have h4 : (4 * (r : ℝ)) ^ 3 ≤ (2 * (r : ℝ) + 1) ^ 2 * (24 * r) :=
    (by nlinarith [pow_pos hr0 3] : (4 * (r : ℝ)) ^ 3 ≤ (2 * (r : ℝ)) ^ 2 * (24 * r)).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  exact (mul_le_mul_of_nonneg_left h4 h3.le).trans (le_of_eq (by ring))

end State

end RandomFieldIsing
