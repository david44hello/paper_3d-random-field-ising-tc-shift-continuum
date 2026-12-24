-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.BoxMean
public import RandomFieldIsing.Weak.Patches
public import RandomFieldIsing.Weak.ScaleChoice
public import RandomFieldIsing.Weak.ShellBound

/-!
# The shell argument for means over the random fields, in a finite box

The estimates of `Weak/MeanShell.lean` for the model in a box at a coupling `β`, with the averages of the critical model at
`β₀`.  The coupling enters through the two bounds on log-odds (`hshell` and `hfar`) and through the oscillation bound
(`hosc`), which are hypotheses here.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β β₀ ε K : ℝ}

/-- `exp b - 1 ≤ b exp b`. -/
theorem exp_sub_one_le_mul_exp (b : ℝ) : Real.exp b - 1 ≤ b * Real.exp b := by
  have h1 := Real.add_one_le_exp (-b)
  have h2 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos b]

/-- The range over the cube of radius `L` against the ranges over the patches of a shell of radius `v`. -/
theorem boxRange_le_shell (hβ : 0 ≤ β) {Λ : Finset Site} {x : Site} {L d v : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (h3 : 3 * L ≤ v) (h4 : v ≤ 4 * L) (hΛ : closedCube x (8 * L) ⊆ Λ) {b c : ℝ} (hb0 : 0 ≤ b)
    (hshell : ∀ (z : Site) (T : Finset Site), dist z x = v → T ⊆ closedCube z d → OddsBound β (closedCube x L) T b)
    (hfar : OddsBound β (closedCube x L) (sphere x v) c) (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) :
    boxRange β Λ g (closedCube x L) F
      ≤ 2 * (Real.exp c * (Real.exp b - 1)) * ∑ k ∈ shellKeys x d v, boxRange β Λ g (shellPatch x d v k) F := by
  classical
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hv3 : 3 * (L : ℝ) ≤ v := by exact_mod_cast h3
  have hv4 : (v : ℝ) ≤ 4 * L := by exact_mod_cast h4
  have h := boxRange_le_reveal hβ (Λ := Λ) (B := closedCube x L) (S := sphere x v)
    (I := {u : Site | dist u x < v}) ((closedCube_mono x (by omega)).trans hΛ)
    (fun y hy => hΛ (mem_closedCube.mpr (by rw [mem_sphere.mp hy]; push_cast; linarith)))
    (fun y hy => by
      have := mem_closedCube.mp (Finset.mem_coe.mp hy)
      change dist y x < v
      linarith)
    (fun y hy => inside_not_mem_shell hy) (fun u hu w huw => ball_boundary hu huw)
    (shellKeys x d v) (shellPatch x d v) (fun k _ => patch_subset_sphere x d v k)
    (fun y hy => exists_mem_patch d hy) (b := fun _ => b) (c := c) (fun _ _ => hb0)
    (fun k hk => hshell (patchCentre x d v k) (shellPatch x d v k) (dist_patchCentre hk)
      (patch_subset_closedCube hd hk))
    hfar g hmono (dependsOn_mono_set (fun y hy => by
      intro hy'
      refine hy (mem_coe.mpr (mem_closedCube.mpr ?_))
      have : dist y x < v := hy'
      push_cast
      linarith) hdep)
  rwa [← Finset.mul_sum] at h

/-- The normalized sums of a nonnegative function over the cubes of radius `r` around the patches of all shells of
radius `v ∈ [3 L, 4 L]`. -/
theorem sum_patch_cubes_le (hβ₀ : 0 ≤ β₀) (x : Site) {L d r : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r) (hrL : r ≤ L) {κ : Site → ℝ}
    (hκ : ∀ y, 0 ≤ κ y) :
    ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
        ((closedCube (patchCentre x d v k) r).card * √(avg β₀ r))⁻¹ * ∑ y ∈ closedCube (patchCentre x d v k) r, κ y
      ≤ 24 * r / (d ^ 3 * √(avg β₀ r)) * ∑ y ∈ closedCube x (5 * L), κ y := by
  classical
  have hr : 1 ≤ r := hd.trans hdr
  have hAr := avg_pos hβ₀ hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set w : ℝ := (((2 * r + 1) ^ 3 : ℕ) * √(avg β₀ r))⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  set P := closedCube x (5 * L) with hP
  have hterm : ∀ v ∈ Icc (3 * L) (4 * L), ∀ k ∈ shellKeys x d v,
      ((closedCube (patchCentre x d v k) r).card * √(avg β₀ r))⁻¹ * ∑ y ∈ closedCube (patchCentre x d v k) r, κ y
        = w * ∑ y ∈ P, if dist y (patchCentre x d v k) ≤ r then κ y else 0 := by
    intro v hv k hk
    rw [card_closedCube]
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
        (if dist y (patchCentre x d v k) ≤ r then κ y else 0)
      = ∑ y ∈ P, ((∑ v ∈ Icc (3 * L) (4 * L),
          ((shellKeys x d v).filter fun k => dist y (patchCentre x d v k) ≤ r).card : ℕ) : ℝ)
            * κ y := by
    rw [Finset.sum_congr rfl fun v _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hbound : ∑ y ∈ P, ((∑ v ∈ Icc (3 * L) (4 * L),
          ((shellKeys x d v).filter fun k => dist y (patchCentre x d v k) ≤ r).card : ℕ) : ℝ)
            * κ y ≤ (2 * r + 1) * (4 * r / d) ^ 3 * ∑ y ∈ P, κ y := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (sum_near_patches_le x y hd hdr _) (hκ y)
  refine (mul_le_mul_of_nonneg_left hbound hw0).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun y _ => hκ y)
  have hs : 0 < √(avg β₀ r) := Real.sqrt_pos.mpr hAr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [hw, inv_mul_le_iff₀ (by positivity)]
  have h1 : (((2 * r + 1) ^ 3 : ℕ) * √(avg β₀ r)) * (24 * r / (d ^ 3 * √(avg β₀ r)))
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

section Mean

variable (hβ : 0 ≤ β) (hβ₀ : 0 ≤ β₀) (hA : AvgBounds β₀ ε K) (Λ : Finset Site) (ν : Measure ℝ)
  [IsProbabilityMeasure ν]

include hβ₀ hA in
/-- The mean covariance with a block spin is the normalized sum of the mean covariances with its spins. -/
theorem boxMeanCovar_blockSpin (β : ℝ) (m a : Site → ℝ) {F : (Site → Bool) → ℝ} (hmono : Monotone F) (B : Finset Site)
    (q : ℝ) : boxMeanCovar β Λ ν m a F (blockSpin B q)
      = (B.card * √q)⁻¹ * ∑ y ∈ B, boxMeanCovar β Λ ν m a F fun σ => spin (σ y) := by
  rw [hA.blockSpin_eq hβ₀ β₀, boxMeanCovar]
  simp only [boxCov_linearSum_right]
  rw [integral_finsetSum _ fun y _ =>
    (integrable_boxCov_of_monotone Λ ν β m a hmono (spin_monotone y)).const_mul _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _

include hβ

/-- The oscillation bound, iterated `j` times. -/
theorem boxMeanRange_iterate {H : ℕ} (hH : 2 ≤ H) {δ M κ w : ℝ} (hδ : 0 ≤ δ) {m a : Site → ℝ} {F : (Site → Bool) → ℝ}
    {Q : Finset Site}
    (hosc : ∀ (z : Site) (d : ℕ), 1 ≤ d → w * chi β₀ (H * d) ≤ κ → closedCube z (H * d) ⊆ Q →
      boxMeanRange β Λ ν m a (closedCube z d) F
        ≤ δ * boxMeanRange β Λ ν m a (closedCube z (H * d)) F
          + M * boxMeanCovar β Λ ν m a F (blockSpin (closedCube z d) (avg β₀ d)))
    (z : Site) {d : ℕ} (hd : 1 ≤ d) (j : ℕ) (hsmall : ∀ i < j, w * chi β₀ (H ^ (i + 1) * d) ≤ κ)
    (hQ : closedCube z (H ^ j * d) ⊆ Q) :
    boxMeanRange β Λ ν m a (closedCube z d) F
      ≤ δ ^ j * boxMeanRange β Λ ν m a (closedCube z (H ^ j * d)) F
        + ∑ i ∈ range j, δ ^ i * (M * boxMeanCovar β Λ ν m a F
          (blockSpin (closedCube z (H ^ i * d)) (avg β₀ (H ^ i * d)))) := by
  have _ := hβ
  induction j with
  | zero => simp
  | succ j ih =>
    have hsub : closedCube z (H ^ j * d) ⊆ closedCube z (H ^ (j + 1) * d) :=
      closedCube_mono z (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) j.le_succ))
    have h1 := ih (fun i hi => hsmall i (by omega)) (hsub.trans hQ)
    have hassoc : H * (H ^ j * d) = H ^ (j + 1) * d := by ring
    have h2 := hosc z (H ^ j * d) (Nat.one_le_iff_ne_zero.mpr (by positivity))
      (by rw [hassoc]; exact hsmall j (by omega)) (by rw [hassoc]; exact hQ)
    rw [hassoc] at h2
    rw [sum_range_succ]
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ j)
    calc _ ≤ _ := h1
      _ ≤ δ ^ j * (δ * boxMeanRange β Λ ν m a (closedCube z (H ^ (j + 1) * d)) F
            + M * boxMeanCovar β Λ ν m a F (blockSpin (closedCube z (H ^ j * d))
              (avg β₀ (H ^ j * d)))) + _ := add_le_add_left h3 _
      _ = _ := by rw [pow_succ]; ring

include hβ₀ hA

/-- The sum over all shells and patches of the mean ranges.  `Y` is a bound for the sum of the mean covariances with the
spins of the cube of radius `5 L`. -/
theorem sum_patch_boxMeanRanges_le {H : ℕ} (hH : 2 ≤ H) {δ M κ w : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hδH : δ * (H : ℝ) ^ 2 ≤ 1 / 2) {m a : Site → ℝ} {F : (Site → Bool) → ℝ} (hmono : Monotone F) (x : Site)
    {L d j : ℕ}
    (hosc : ∀ (z : Site) (d : ℕ), 1 ≤ d → w * chi β₀ (H * d) ≤ κ → closedCube z (H * d) ⊆ closedCube x (8 * L) →
      boxMeanRange β Λ ν m a (closedCube z d) F
        ≤ δ * boxMeanRange β Λ ν m a (closedCube z (H * d)) F
          + M * boxMeanCovar β Λ ν m a F (blockSpin (closedCube z d) (avg β₀ d)))
    (hd : 1 ≤ d) (hjL : H ^ j * d ≤ L) (hsmall : ∀ i < j, w * chi β₀ (H ^ (i + 1) * d) ≤ κ) {Y : ℝ}
    (hY : ∑ y ∈ closedCube x (5 * L), boxMeanCovar β Λ ν m a F (fun σ => spin (σ y))
      ≤ Y * boxMeanRange β Λ ν m a (closedCube x (8 * L)) F) :
    ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, boxMeanRange β Λ ν m a (shellPatch x d v k) F
      ≤ ((L + 1) * (16 * L / d) ^ 3 * δ ^ j + M * (48 * K / ((d : ℝ) ^ 2 * √(avg β₀ d))) * Y)
        * boxMeanRange β Λ ν m a (closedCube x (8 * L)) F := by
  have hK := hA.K_pos hβ₀
  have hHj : ∀ i ≤ j, H ^ i * d ≤ L := fun i hi =>
    (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) hi)).trans hjL
  have hdL : d ≤ L := by simpa using hHj 0 (by omega)
  have hL : 1 ≤ L := hd.trans hdL
  set D := boxMeanRange β Λ ν m a (closedCube x (8 * L)) F with hD
  have hD0 : 0 ≤ D := boxMeanRange_nonneg hβ Λ ν m a _ hmono
  have hspin0 : ∀ y : Site, 0 ≤ boxMeanCovar β Λ ν m a F fun σ => spin (σ y) := fun y =>
    boxMeanCovar_nonneg hβ Λ ν m a hmono (spin_monotone y)
  set S := ∑ y ∈ closedCube x (5 * L), boxMeanCovar β Λ ν m a F fun σ => spin (σ y) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => hspin0 y
  let c : ℕ → ℕ → Site → ℝ := fun i v k => boxMeanCovar β Λ ν m a F
    (blockSpin (closedCube (patchCentre x d v k) (H ^ i * d)) (avg β₀ (H ^ i * d)))
  have hpatch : ∀ v ∈ Icc (3 * L) (4 * L), ∀ k ∈ shellKeys x d v,
      boxMeanRange β Λ ν m a (shellPatch x d v k) F
        ≤ δ ^ j * D + ∑ i ∈ range j, δ ^ i * (M * c i v k) := by
    intro v hv k hk
    have hv4 : (v : ℝ) ≤ 4 * L := by exact_mod_cast (mem_Icc.mp hv).2
    have hsub : closedCube (patchCentre x d v k) (H ^ j * d) ⊆ closedCube x (8 * L) := by
      refine closedCube_subset ?_
      rw [dist_patchCentre hk]
      have : ((H ^ j * d : ℕ) : ℝ) ≤ L := by exact_mod_cast hjL
      push_cast at this ⊢
      linarith
    have h1 := boxMeanRange_iterate hβ Λ ν hH hδ hosc (patchCentre x d v k) hd j hsmall hsub
    refine (boxMeanRange_mono hβ Λ ν m a (patch_subset_closedCube hd hk) hmono).trans (h1.trans ?_)
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (boxMeanRange_mono hβ Λ ν m a hsub hmono) (pow_nonneg hδ j)) _
  refine (Finset.sum_le_sum fun v hv => Finset.sum_le_sum (hpatch v hv)).trans ?_
  simp only [Finset.sum_add_distrib]
  have hfirst : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, δ ^ j * D
      ≤ (L + 1) * (16 * L / d) ^ 3 * δ ^ j * D := by
    have h1 : ∀ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, δ ^ j * D
        ≤ (16 * L / d) ^ 3 * (δ ^ j * D) := fun v hv => by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_shellKeys_le' hβ₀ hA hd hdL (mem_Icc.mp hv).1
        (mem_Icc.mp hv).2) (mul_nonneg (pow_nonneg hδ j) hD0)
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, (by omega : 4 * L + 1 - 3 * L = L + 1)]
    push_cast
    ring
  have hsecond : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
        ∑ i ∈ range j, δ ^ i * (M * c i v k)
      ≤ M * (48 * K / ((d : ℝ) ^ 2 * √(avg β₀ d))) * S := by
    have hswap : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v,
          ∑ i ∈ range j, δ ^ i * (M * c i v k)
        = ∑ i ∈ range j, δ ^ i * (M * ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, c i v k) := by
      rw [Finset.sum_congr rfl fun v _ => Finset.sum_comm, Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [hswap]
    have h1 : ∀ i ∈ range j, δ ^ i * (M * ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, c i v k)
        ≤ M * S * (δ ^ i * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β₀ (H ^ i * d))))) := by
      intro i hi
      have h2 := sum_patch_cubes_le hβ₀ x hd (Nat.le_mul_of_pos_left d (by positivity : 0 < H ^ i))
        (hHj i (mem_range.mp hi).le) hspin0
      have h3 : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, c i v k
          ≤ 24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β₀ (H ^ i * d))) * S := by
        refine le_trans (le_of_eq ?_) h2
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ =>
          boxMeanCovar_blockSpin hβ₀ hA Λ ν β m a hmono _ _
      calc _ ≤ δ ^ i * (M * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β₀ (H ^ i * d))) * S)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hM) (pow_nonneg hδ i)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ M * S * (48 * K / ((d : ℝ) ^ 2 * √(avg β₀ d))) :=
          mul_le_mul_of_nonneg_left (sum_scale_weights_le hβ₀ hA hH hd hδ hδH j)
            (mul_nonneg hM hS0)
      _ = _ := by ring
  refine (add_le_add hfirst hsecond).trans ?_
  refine le_trans ?_ (le_of_eq (add_mul _ _ _).symm)
  refine add_le_add le_rfl ?_
  rw [mul_assoc (M * _)]
  exact mul_le_mul_of_nonneg_left hY (by positivity)

/-- The shell estimate for means, averaged over the radii of the shells. -/
theorem boxMeanRange_le_average {C c : ℝ} (hC : 0 < C) {m a : Site → ℝ} {x : Site} {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hdL : d ≤ L) (hΛ : closedCube x (8 * L) ⊆ Λ)
    (hshell : ∀ (v : ℕ) (z : Site) (T : Finset Site), 3 * L ≤ v → dist z x = v → T ⊆ closedCube z d →
      OddsBound β (closedCube x L) T (C * √(avg β₀ L / avg β₀ d)))
    (hfar : ∀ v : ℕ, 3 * L ≤ v → OddsBound β (closedCube x L) (sphere x v) c)
    {F : (Site → Bool) → ℝ} (hmono : Monotone F)
    (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) {X : ℝ}
    (hX : ∑ v ∈ Icc (3 * L) (4 * L), ∑ k ∈ shellKeys x d v, boxMeanRange β Λ ν m a (shellPatch x d v k) F
      ≤ X * boxMeanRange β Λ ν m a (closedCube x (8 * L)) F) :
    boxMeanRange β Λ ν m a (closedCube x L) F
      ≤ 2 * Real.exp c * Real.exp (C * K) * C * (√(avg β₀ L / avg β₀ d) * (X / (L + 1)))
        * boxMeanRange β Λ ν m a (closedCube x (8 * L)) F := by
  have hK := hA.K_pos hβ₀
  have hAd := avg_pos hβ₀ hd
  have hAL := avg_pos hβ₀ hL
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = √(avg β₀ L / avg β₀ d) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have hqK : q ≤ K := by
    rw [hq]
    refine Real.sqrt_le_iff.mpr ⟨hK.le, ?_⟩
    rw [div_le_iff₀ hAd]
    exact (hA.avg_le hβ₀ hd hdL).trans (mul_le_mul_of_nonneg_right (by nlinarith [hA.one_le]) hAd.le)
  rw [← hq] at hshell ⊢
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * Real.exp c * Real.exp (C * K) * C := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hfactor : 2 * (Real.exp c * (Real.exp (C * q) - 1)) ≤ E * q := by
    have h1 : Real.exp (C * q) - 1 ≤ C * q * Real.exp (C * K) :=
      (exp_sub_one_le_mul_exp _).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqK hC.le)) (by positivity))
    calc 2 * (Real.exp c * (Real.exp (C * q) - 1)) ≤ 2 * (Real.exp c * (C * q * Real.exp (C * K))) := by gcongr
      _ = E * q := by rw [hE]; ring
  have hi : ∀ B : Finset Site, Integrable (fun g => boxRange β Λ (mixedField m a g) B F) (fieldLaw ν) := fun B =>
    integrable_boxRange_of_monotone hβ Λ ν m a B hmono
  have hone : ∀ v ∈ Icc (3 * L) (4 * L), boxMeanRange β Λ ν m a (closedCube x L) F
      ≤ E * q * ∑ k ∈ shellKeys x d v, boxMeanRange β Λ ν m a (shellPatch x d v k) F := by
    intro v hv
    obtain ⟨h3, h4⟩ := mem_Icc.mp hv
    have h := integral_mono (hi (closedCube x L))
      ((integrable_finsetSum (shellKeys x d v) fun k _ => hi (shellPatch x d v k)).const_mul (E * q)) fun g => by
        refine (boxRange_le_shell hβ hL hd h3 h4 hΛ (mul_nonneg hC.le hq0) (fun z T hz hT => hshell v z T h3 hz hT)
          (hfar v h3) (mixedField m a g) hmono hdep).trans ?_
        exact mul_le_mul_of_nonneg_right hfactor
          (Finset.sum_nonneg fun k _ => boxRange_nonneg hβ Λ _ _ hmono)
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hi (shellPatch x d v k)] at h
    exact h
  have hsum := Finset.sum_le_sum hone
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, (by omega : 4 * L + 1 - 3 * L = L + 1),
    ← Finset.mul_sum] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hX (mul_nonneg hE0.le hq0))
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  push_cast at hsum'
  rw [mul_comm, ← le_div_iff₀ hL1] at hsum'
  refine hsum'.trans (le_of_eq ?_)
  rw [← hE]
  field_simp

end Mean

end RandomFieldIsing
