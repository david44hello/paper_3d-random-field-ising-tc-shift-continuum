-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.ShellBound
public import RandomFieldIsing.Weak.ShellCovariance
public import RandomFieldIsing.Weak.ScaleChoice

/-!
# The shell argument for means over the random fields

* `meanRange_le_shell`: paper, (8), averaged over the fields.
* `meanRange_iterate`: Lemma 2.2, iterated over the scales `d, H d, …, H ^ j d`.
* `sum_patch_meanRanges_le`: the sum over all shells and patches of the mean ranges.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β ε K : ℝ}

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hA : AvgBounds β ε K) (ν : Measure ℝ)
  [IsProbabilityMeasure ν]

include hβ hplus

theorem meanCovar_spin_nonneg (m a : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hmono : Monotone F) (y : Site) : 0 ≤ meanCovar β ν m a F fun σ => spin (σ y) :=
  meanCovar_nonneg hβ hplus ν m a hF (isLocal_spin y) hmono (spin_monotone y)

include hA

/-- Paper, (6), for the means. -/
theorem meanRange_le_shell {K₀ C c : ℝ} (hC : 0 < C) (hshell : ShellOdds β K₀ C)
    (hfar : FarOdds β c) (m a : Site → ℝ) {x : Site} {u L d v : ℕ} (hu : 1 ≤ u) (huL : u ≤ L)
    (hd : 1 ≤ d) (hdL : K₀ * d < L) (hdL' : d ≤ L) (h3 : 3 * L ≤ v) (h4 : v ≤ 4 * L) {B : Finset Site}
    (hB : B ⊆ closedCube x u) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) :
    meanRange β ν m a B F
      ≤ 2 * Real.exp c * Real.exp (C * K) * C * (avg β L / √(avg β u * avg β d))
        * ∑ k ∈ shellKeys x d v, meanRange β ν m a (shellPatch x d v k) F := by
  have hi : ∀ k ∈ shellKeys x d v, Integrable (fun g =>
      stateRange β (mixedField m a g) (shellPatch x d v k) F) (fieldLaw ν) := fun k _ =>
    integrable_stateRange hβ hplus ν m a _ hF
  have h := integral_mono (integrable_stateRange hβ hplus ν m a B hF)
    ((integrable_finsetSum _ hi).const_mul
      (2 * Real.exp c * Real.exp (C * K) * C * (avg β L / √(avg β u * avg β d))))
    fun g => stateRange_le_shell hβ hplus hA hC hshell hfar (mixedField m a g) hu huL hd hdL hdL' h3 h4
      hB hF hmono hdep
  rw [integral_const_mul, integral_finsetSum _ hi] at h
  exact h

/-- The mean covariances with the block spins of all patches of the shells of radius `v ∈ [3 L, 4 L]`. -/
theorem sum_meanCovar_patches_le (m a : Site → ℝ) (x : Site) {L d r : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r)
    (hrL : r ≤ L) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F) :
    ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
        meanCovar β ν m a F (blockSpin (closedCube (patchCentre x d v k) r) (avg β r))
      ≤ 24 * r / (d ^ 3 * √(avg β r))
        * ∑ y ∈ closedCube x (5 * L), meanCovar β ν m a F fun σ => spin (σ y) := by
  have hloc : ∀ z : Site, IsLocal (blockSpin (closedCube z r) (avg β r)) := fun z => by
    rw [hA.blockSpin_eq hβ β]; exact isLocal_of_dependsOn (dependsOn_linearSum _ _)
  have hi1 : ∀ v ∈ Icc (3 * L) (4 * L), ∀ k ∈ shellKeys x d v, Integrable (fun g =>
      covar β (mixedField m a g) F (blockSpin (closedCube (patchCentre x d v k) r) (avg β r)))
        (fieldLaw ν) := fun v _ k _ => integrable_covar hβ hplus ν m a hF (hloc _)
  have hi2 : ∀ y ∈ closedCube x (5 * L), Integrable (fun g =>
      covar β (mixedField m a g) F fun σ => spin (σ y)) (fieldLaw ν) := fun y _ =>
    integrable_covar hβ hplus ν m a hF (isLocal_spin y)
  have h := integral_mono
    (integrable_finsetSum _ fun v hv => integrable_finsetSum _ (hi1 v hv))
    ((integrable_finsetSum _ hi2).const_mul (24 * r / (d ^ 3 * √(avg β r))))
    fun g => sum_covar_patches_le hβ hplus hA (mixedField m a g) x hd hdr hrL hF.continuous hmono
  rw [integral_const_mul, integral_finsetSum _ hi2,
    integral_finsetSum _ fun v hv => integrable_finsetSum _ (hi1 v hv)] at h
  rw [Finset.sum_congr rfl fun v hv => integral_finsetSum _ (hi1 v hv)] at h
  exact h

omit hA in
/-- Lemma 2.2, iterated `j` times. -/
theorem meanRange_iterate {H : ℕ} (hH : 2 ≤ H) {δ M κ e : ℝ} (hδ : 0 ≤ δ)
    (hosc : ∀ (z : Site) (d : ℕ), 1 ≤ d → e ^ 2 * chi β (H * d) ≤ κ → ∀ m a : Site → ℝ,
      (∀ x ∈ closedCube z (H * d), m x = 0 ∧ a x = e) → ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
        DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
        meanRange β ν m a (closedCube z d) F
          ≤ δ * meanRange β ν m a (closedCube z (H * d)) F
            + M * meanCovar β ν m a F (blockSpin (closedCube z d) (avg β d)))
    (z : Site) {d : ℕ} (hd : 1 ≤ d) (m a : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hmono : Monotone F) (j : ℕ) (hsmall : ∀ i < j, e ^ 2 * chi β (H ^ (i + 1) * d) ≤ κ)
    (hfield : ∀ x ∈ closedCube z (H ^ j * d), m x = 0 ∧ a x = e)
    (hdep : DependsOn F ((closedCube z (H ^ j * d) : Finset Site) : Set Site)ᶜ) :
    meanRange β ν m a (closedCube z d) F
      ≤ δ ^ j * meanRange β ν m a (closedCube z (H ^ j * d)) F
        + ∑ i ∈ range j, δ ^ i * (M * meanCovar β ν m a F
          (blockSpin (closedCube z (H ^ i * d)) (avg β (H ^ i * d)))) := by
  have _ := hplus
  induction j with
  | zero => simp
  | succ j ih =>
    have hsub : closedCube z (H ^ j * d) ⊆ closedCube z (H ^ (j + 1) * d) :=
      closedCube_mono z (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) j.le_succ))
    have h1 := ih (fun i hi => hsmall i (by omega)) (fun x hx => hfield x (hsub hx))
      (dependsOn_mono_set (Set.compl_subset_compl.mpr (coe_subset.mpr hsub)) hdep)
    have hassoc : H * (H ^ j * d) = H ^ (j + 1) * d := by ring
    have h2 := hosc z (H ^ j * d) (Nat.one_le_iff_ne_zero.mpr (by positivity))
      (by rw [hassoc]; exact hsmall j (by omega)) m a (by rw [hassoc]; exact hfield) F hF hmono
      (by rw [hassoc]; exact hdep)
    rw [hassoc] at h2
    rw [sum_range_succ]
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ j)
    calc _ ≤ _ := h1
      _ ≤ δ ^ j * (δ * meanRange β ν m a (closedCube z (H ^ (j + 1) * d)) F
            + M * meanCovar β ν m a F (blockSpin (closedCube z (H ^ j * d))
              (avg β (H ^ j * d)))) + _ := add_le_add_left h3 _
      _ = _ := by rw [pow_succ]; ring

/-- The sum over all shells and patches of the mean ranges.  `S` is a bound for the sum of the mean covariances
with the spins of the cube of radius `5 L`. -/
theorem sum_patch_meanRanges_le {H : ℕ} (hH : 2 ≤ H) {δ M κ e : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hδH : δ * (H : ℝ) ^ 2 ≤ 1 / 2)
    (hosc : ∀ (z : Site) (d : ℕ), 1 ≤ d → e ^ 2 * chi β (H * d) ≤ κ → ∀ m a : Site → ℝ,
      (∀ x ∈ closedCube z (H * d), m x = 0 ∧ a x = e) → ∀ F : (Site → Bool) → ℝ, IsLocal F → Monotone F →
        DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
        meanRange β ν m a (closedCube z d) F
          ≤ δ * meanRange β ν m a (closedCube z (H * d)) F
            + M * meanCovar β ν m a F (blockSpin (closedCube z d) (avg β d)))
    {L d j : ℕ} (hd : 1 ≤ d) (hjL : H ^ j * d ≤ L)
    (hsmall : ∀ i < j, e ^ 2 * chi β (H ^ (i + 1) * d) ≤ κ) (x : Site) (m a : Site → ℝ)
    (hfield : ∀ y ∈ closedCube x (8 * L), m y = 0 ∧ a y = e) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hmono : Monotone F) (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) {Y : ℝ}
    (hY : ∑ y ∈ closedCube x (5 * L), meanCovar β ν m a F (fun σ => spin (σ y))
      ≤ Y * meanRange β ν m a (closedCube x (8 * L)) F) :
    ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, meanRange β ν m a (shellPatch x d v k) F
      ≤ ((L + 1) * (16 * L / d) ^ 3 * δ ^ j + M * (48 * K / ((d : ℝ) ^ 2 * √(avg β d))) * Y)
        * meanRange β ν m a (closedCube x (8 * L)) F := by
  have hK := hA.K_pos hβ
  have hHj : ∀ i ≤ j, H ^ i * d ≤ L := fun i hi =>
    (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) hi)).trans hjL
  have hdL : d ≤ L := by simpa using hHj 0 (by omega)
  have hL : 1 ≤ L := hd.trans hdL
  set D := meanRange β ν m a (closedCube x (8 * L)) F with hD
  have hD0 : 0 ≤ D := meanRange_nonneg hβ hplus ν m a _ hF hmono
  set S := ∑ y ∈ closedCube x (5 * L), meanCovar β ν m a F fun σ => spin (σ y) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => meanCovar_spin_nonneg hβ hplus ν m a hF hmono y
  let c : ℕ → ℕ → Site → ℝ := fun i v k => meanCovar β ν m a F
    (blockSpin (closedCube (patchCentre x d v k) (H ^ i * d)) (avg β (H ^ i * d)))
  have hpatch : ∀ v ∈ Icc (3 * L) (4 * L), ∀ k ∈ shellKeys x d v,
      meanRange β ν m a (shellPatch x d v k) F
        ≤ δ ^ j * D + ∑ i ∈ range j, δ ^ i * (M * c i v k) := by
    intro v hv k hk
    have hv4 : (v : ℝ) ≤ 4 * L := by exact_mod_cast (mem_Icc.mp hv).2
    have hsub : closedCube (patchCentre x d v k) (H ^ j * d) ⊆ closedCube x (8 * L) := by
      refine closedCube_subset ?_
      rw [dist_patchCentre hk]
      have : ((H ^ j * d : ℕ) : ℝ) ≤ L := by exact_mod_cast hjL
      push_cast at this ⊢
      linarith
    have h1 := meanRange_iterate hβ hplus ν hH hδ hosc (patchCentre x d v k) hd m a hF
      hmono j hsmall (fun y hy => hfield y (hsub hy))
      (dependsOn_mono_set (Set.compl_subset_compl.mpr (coe_subset.mpr hsub)) hdep)
    refine (meanRange_mono hβ hplus ν m a (patch_subset_closedCube hd hk) hF hmono).trans (h1.trans ?_)
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (meanRange_mono hβ hplus ν m a hsub hF hmono) (pow_nonneg hδ j)) _
  refine (Finset.sum_le_sum fun v hv => Finset.sum_le_sum (hpatch v hv)).trans ?_
  simp only [Finset.sum_add_distrib]
  have hfirst : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, δ ^ j * D
      ≤ (L + 1) * (16 * L / d) ^ 3 * δ ^ j * D := by
    have h1 : ∀ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, δ ^ j * D
        ≤ (16 * L / d) ^ 3 * (δ ^ j * D) := fun v hv => by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_shellKeys_le' hβ hA hd hdL (mem_Icc.mp hv).1
        (mem_Icc.mp hv).2) (mul_nonneg (pow_nonneg hδ j) hD0)
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, (by omega : 4 * L + 1 - 3 * L = L + 1)]
    push_cast
    ring
  have hsecond : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
        ∑ i ∈ range j, δ ^ i * (M * c i v k)
      ≤ M * (48 * K / ((d : ℝ) ^ 2 * √(avg β d))) * S := by
    have hswap : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
          ∑ i ∈ range j, δ ^ i * (M * c i v k)
        = ∑ i ∈ range j, δ ^ i * (M * ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, c i v k) := by
      rw [Finset.sum_congr rfl fun v _ => Finset.sum_comm, Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [hswap]
    have h1 : ∀ i ∈ range j, δ ^ i * (M * ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, c i v k)
        ≤ M * S * (δ ^ i * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d))))) := by
      intro i hi
      have h2 := sum_meanCovar_patches_le hβ hplus hA ν m a x hd
        (Nat.le_mul_of_pos_left d (by positivity : 0 < H ^ i)) (hHj i (mem_range.mp hi).le)
        hF hmono
      calc _ ≤ δ ^ i * (M * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d))) * S)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hM) (pow_nonneg hδ i)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ M * S * (48 * K / ((d : ℝ) ^ 2 * √(avg β d))) :=
          mul_le_mul_of_nonneg_left (sum_scale_weights_le hβ hA hH hd hδ hδH j)
            (mul_nonneg hM hS0)
      _ = _ := by ring
  refine (add_le_add hfirst hsecond).trans ?_
  refine le_trans ?_ (le_of_eq (add_mul _ _ _).symm)
  refine add_le_add le_rfl ?_
  rw [mul_assoc (M * _)]
  exact mul_le_mul_of_nonneg_left hY (by positivity)

/-- Paper, (6), averaged over the radii of the shells. -/
theorem meanRange_le_average {K₀ C c : ℝ} (hC : 0 < C) (hshell : ShellOdds β K₀ C)
    (hfar : FarOdds β c) (m a : Site → ℝ) {x : Site} {u L d : ℕ} (hu : 1 ≤ u) (huL : u ≤ L) (hd : 1 ≤ d)
    (hdL : K₀ * d < L) (hdL' : d ≤ L) {B : Finset Site}
    (hB : B ⊆ closedCube x u) {F : (Site → Bool) → ℝ} (hF : IsLocal F) (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) {X : ℝ}
    (hX : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, meanRange β ν m a (shellPatch x d v k) F
      ≤ X * meanRange β ν m a (closedCube x (8 * L)) F) :
    meanRange β ν m a B F
      ≤ 2 * Real.exp c * Real.exp (C * K) * C * (√(avg β L / avg β d) * (X / (L + 1)))
        * √(avg β L / avg β u) * meanRange β ν m a (closedCube x (8 * L)) F := by
  have hL : 1 ≤ L := hu.trans huL
  have hAa := avg_pos hβ hu
  have hAd := avg_pos hβ hd
  have hAL := avg_pos hβ hL
  set E := 2 * Real.exp c * Real.exp (C * K) * C with hE
  have hE0 : 0 < E := by positivity
  set q := avg β L / √(avg β u * avg β d) with hq
  have hq0 : 0 < q := by positivity
  have hsum : ∑ v ∈ Icc (3 * L) (4 * L), meanRange β ν m a B F
      ≤ ∑ v ∈ Icc (3 * L) (4 * L), E * q * ∑ k ∈ shellKeys x d v,
          meanRange β ν m a (shellPatch x d v k) F :=
    Finset.sum_le_sum fun v hv => meanRange_le_shell hβ hplus hA ν hC hshell hfar m a hu huL hd hdL
      hdL' (mem_Icc.mp hv).1 (mem_Icc.mp hv).2 hB hF hmono hdep
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, (by omega : 4 * L + 1 - 3 * L = L + 1),
    ← Finset.mul_sum] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hqs : q = √(avg β L / avg β d) * √(avg β L / avg β u) := by
    rw [← Real.sqrt_mul (by positivity), hq, div_mul_div_comm, Real.sqrt_div (by positivity),
      Real.sqrt_mul_self hAL.le, mul_comm (avg β d)]
  push_cast at hsum'
  rw [mul_comm, ← le_div_iff₀ hL1] at hsum'
  refine hsum'.trans (le_of_eq ?_)
  rw [hqs]
  field_simp

end State

end RandomFieldIsing
