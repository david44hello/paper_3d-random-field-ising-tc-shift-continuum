-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.TiltRatio
public import RandomFieldIsing.Weak.ShellBound

/-!
# The conditional weight of a strong field at the critical coupling

At the critical coupling the result of Huang on uniform saturation says that the two densities
`1(σ_B = +) / P(σ_B = +)` and `exp (t Z) / E (exp (t Z))` have nearly the same conditional means, given the spins of a
distant sphere, if `t` is large.  So `shellLog - tiltLog` is small, uniformly in the scale.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β e K : ℝ}

theorem allPlus_eq_agreeOn (B : Finset Site) : allPlus B = agreeOn (B : Set Site) fun _ => true := by
  funext σ
  by_cases h : ∀ x ∈ B, σ x = true
  · have hm : σ ∈ {σ : Site → Bool | ∀ x ∈ B, σ x = true} := h
    rw [allPlus, Set.indicator_of_mem hm, agreeOn_of_agree fun x hx => h x hx]
  · have hm : σ ∉ {σ : Site → Bool | ∀ x ∈ B, σ x = true} := h
    rw [allPlus, Set.indicator_of_notMem hm, agreeOn_of_not fun h2 => h fun x hx => h2 x hx]

/-- The conditional mean in infinite volume, given that a sphere is constant, is a mean in the box inside. -/
theorem meanGiven_sphere_eq (hA : CriticalBounds β e K) {R : ℕ} (hR : 1 ≤ R) (b : Bool) {G : (Site → Bool) → ℝ}
    (hG : DependsOn G ((closedCube 0 (R - 1) : Finset Site) : Set Site)) :
    meanGiven (fieldState β fun _ => 0) (sphere 0 R) (fun _ => b) G
      = boxExpect β (closedCube 0 (R - 1)) (fun x => spin b * (β * pinCount (sphere 0 R) x)) G := by
  have hloc := isLocal_of_dependsOn hG
  have h1 := tendsto_boxPin hA.nonneg hA.tendsto_plusMean (fun _ => 0) (Λ := cube) (G := fun _ _ => 0)
    eventually_cube_subset (fun _ => Eventually.of_forall fun _ _ _ => rfl) (sphere 0 R) b hloc.continuous
  obtain ⟨N, hN⟩ := exists_cube_superset (closedCube 0 R)
  have h2 : ∀ᶠ n : ℕ in atTop, boxPin β (cube n) (fun _ => 0) (sphere 0 R) (fun _ => b) G
      = boxExpect β (closedCube 0 (R - 1)) (fun x => spin b * (β * pinCount (sphere 0 R) x)) G := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [boxPin_sphere_eq β hA.nonneg hR (hN n hn) (fun _ => 0) b hG]
    simp only [zero_add]
  have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  rw [← h3]
  exact setIntegral_agree _ (sphere 0 R) b G

/-- The event that `B` is plus keeps a fixed part of its probability, whatever the sphere is. -/
private theorem exists_plus_lower (hA : CriticalBounds β e K) (hodds : ConditionalOdds β (avg β)) :
    ∃ m : ℝ, 0 < m ∧ ∀ (d R : ℕ), 1 ≤ d → 2 * d ≤ R → 1 ≤ R → d ≤ R - 1 → ∀ b : Bool,
      m * ∫ σ, allPlus (closedCube 0 d) σ ∂(fieldState β fun _ => 0 : Measure (Site → Bool))
        ≤ boxExpect β (closedCube 0 (R - 1)) (fun x => spin b * (β * pinCount (sphere 0 R) x))
            (allPlus (closedCube 0 d)) := by
  obtain ⟨c, h⟩ := hodds.bounded_ratio 1 2 one_pos two_pos
  refine ⟨Real.exp (-c), Real.exp_pos _, fun d R hd hdR hR hdR1 b => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdR' : 2 * (d : ℝ) ≤ R := by exact_mod_cast hdR
  set B : Finset Site := closedCube 0 d with hB
  set T : Finset Site := sphere 0 R with hT
  have hdB : ∀ y ∈ B, dist y 0 ≤ d := fun y hy => mem_closedCube.mp hy
  have hdT : ∀ y ∈ T, dist y 0 = R := fun y hy => mem_sphere.mp hy
  have hdisj : Disjoint B T := disjoint_of_dist hdB (fun y hy => (hdT y hy).ge) (by linarith)
  have hbound : OddsBound β B T c := by
    intro Λ D' g τ hD' hBΛ hDΛ
    refine h Λ B D' g τ hBΛ hDΛ (hdisj.mono_right hD') d hd (fun y hy y' hy' => ?_) fun y hy y' hy' => ?_
    · linarith [dist_triangle_right y y' 0, hdB y hy, hdB y' hy']
    · have h3 := dist_triangle_left y' 0 y
      rw [hdT y' (hD' hy')] at h3
      linarith [hdB y hy]
  have hdep : DependsOn (agreeOn (B : Set Site) fun _ => true) ((closedCube 0 (R - 1) : Finset Site) : Set Site) :=
    dependsOn_mono_set (fun x hx => closedCube_mono 0 hdR1 hx) (dependsOn_agreeOn _ _)
  rw [allPlus_eq_agreeOn]
  have hlim := (tendsto_boxExpect_cube hA.nonneg hA.tendsto_plusMean (fun _ => 0)
    (isLocal_agreeOn B fun _ => true).continuous).const_mul (Real.exp (-c))
  obtain ⟨N, hN⟩ := exists_cube_superset (closedCube 0 R)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hRn := hN n hn
  have hBn : B ⊆ cube n := (closedCube_mono 0 (by omega : d ≤ R)).trans hRn
  have hTn : T ⊆ cube n := fun x hx => hRn (mem_closedCube.mpr (hdT x hx).le)
  have h1 := abs_log_pinProb_ratio_le hA.nonneg (Λ := cube n) (P := ∅) (by simp) hTn hBn (by simp) hdisj hbound
    (fun _ => 0) (fun _ => b) fun _ => true
  rw [Finset.coe_empty, Set.empty_union, pinProb, pinProb, boxPin_empty,
    boxPin_sphere_eq β hA.nonneg hR hRn (fun _ => 0) b hdep] at h1
  simp only [zero_add] at h1
  have hp := boxExpect_agreeOn_pos β (cube n) (fun _ => 0) (fun x hx => hBn hx) fun _ => true
  have hq := boxExpect_agreeOn_pos β (closedCube 0 (R - 1)) (fun x => spin b * (β * pinCount T x))
    (S := (B : Set Site)) (fun x hx => closedCube_mono 0 hdR1 hx) fun _ => true
  have h2 := Real.exp_le_exp.mpr (abs_le.mp h1).1
  rw [Real.exp_log (div_pos hq hp), le_div_iff₀ hp] at h2
  exact h2

/-- Exponential moments of the block spin are ratios of partition functions. -/
theorem boxExpect_exp_linearSum (β : ℝ) {Λ B : Finset Site} (hB : B ⊆ Λ) (h : Site → ℝ) (a : ℝ) :
    boxExpect β Λ h (fun σ => Real.exp (linearSum B (fun _ => a) σ))
      = partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => raise 0 B a u + h u)
        / partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => h u := by
  rw [boxExpect, gibbsMean]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : (fun u : Λ => raise 0 B a u + h u) = fun u : Λ => h u + 1 * (a * if (u : Site) ∈ B then 1 else 0) :=
    funext fun u => by
      by_cases hu : (u : Site) ∈ B
      · rw [raise_zero_of_mem a hu, if_pos hu]; ring
      · rw [raise_zero_of_notMem a hu, if_neg hu]; ring
  rw [h1, weight_add_smul, one_mul, linearSpin_indicator Λ B hB]

private theorem abs_log_sub_log_le {x y m κ : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : 0 < y) (hκ : |x - y| ≤ κ)
    (hκm : κ ≤ m / 2) : |Real.log x - Real.log y| ≤ 2 * κ / m := by
  have hx0 : 0 < x := hm.trans_le hx
  obtain ⟨h1, h2⟩ := abs_le.mp hκ
  have hy2 : m / 2 ≤ y := by linarith
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans hκ
  have h3 : Real.log x - Real.log y ≤ (x - y) / y := by
    rw [← Real.log_div hx0.ne' hy.ne', sub_div, div_self hy.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx0 hy)
  have h4 : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div hy.ne' hx0.ne', sub_div, div_self hx0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy hx0)
  have h5 : (x - y) / y ≤ 2 * κ / m := by
    rw [div_le_div_iff₀ hy hm]
    nlinarith
  have h6 : (y - x) / x ≤ 2 * κ / m := by
    rw [div_le_div_iff₀ hx0 hm]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- **Saturation at the critical coupling.**  For some `H` and every `η > 0` there is a field strength `t` such that
`shellLog - tiltLog ≤ η` for the cubes of radius `d` and the spheres of radius `H d`, at all scales `d`. -/
theorem exists_saturation (hA : CriticalBounds β e K) (hodds : ConditionalOdds β (avg β))
    (hsat : UniformSaturation β (avg β)) : ∃ H : ℕ, 3 ≤ H ∧ ∀ η : ℝ, 0 < η → ∃ t : ℝ, 1 ≤ t ∧ ∀ d : ℕ, 1 ≤ d →
      shellLog β (closedCube 0 (H * d - 1) \ closedCube 0 d) (closedCube 0 d) (sphere 0 (H * d))
          - tiltLog β (closedCube 0 (H * d - 1)) (closedCube 0 d) (sphere 0 (H * d))
              (t * ((closedCube (0 : Site) d).card * √(avg β d))⁻¹) ≤ η := by
  obtain ⟨H₀, hsat⟩ := hsat
  obtain ⟨m, hm, hlow⟩ := exists_plus_lower hA hodds
  refine ⟨max H₀ 3, le_max_right _ _, fun η hη => ?_⟩
  set H := max H₀ 3 with hH
  have hH3 : 3 ≤ H := le_max_right _ _
  obtain ⟨C, ω, hω, hsat⟩ := hsat H (le_max_left _ _)
  -- the strength of the field
  obtain ⟨t, ht1, ht⟩ : ∃ t : ℝ, 1 ≤ t ∧ C * t ^ (-ω) ≤ min (m / 2) (η * m / 4) := by
    have h1 : Tendsto (fun t : ℝ => C * t ^ (-ω)) atTop (𝓝 (C * 0)) := (tendsto_rpow_neg_atTop hω).const_mul C
    rw [mul_zero] at h1
    have h2 : (0 : ℝ) < min (m / 2) (η * m / 4) := lt_min (by positivity) (by positivity)
    obtain ⟨t, h3, h4⟩ := ((h1.eventually (gt_mem_nhds h2)).and (eventually_ge_atTop 1)).exists
    exact ⟨t, h4, h3.le⟩
  refine ⟨t, ht1, fun d hd => ?_⟩
  have hHd : 3 * d ≤ H * d := Nat.mul_le_mul_right d hH3
  set R := H * d with hR
  set B : Finset Site := closedCube 0 d with hB
  set T : Finset Site := sphere 0 R with hT
  set I : Finset Site := closedCube 0 (R - 1) with hI
  set w : ℝ := ((closedCube (0 : Site) d).card * √(avg β d))⁻¹ with hw
  have hBI : B ⊆ I := closedCube_mono 0 (by omega)
  have hBT : ∀ x ∈ B, pinCount T x = 0 := fun x hx => by
    have h1 : neighbours x ∩ T = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨h2, h3⟩ := Finset.mem_inter.mp hy
      have h4 := dist_le_dist_add_one (z := 0) (mem_neighbours.mp h2)
      have h5 := mem_closedCube.mp hx
      rw [mem_sphere.mp h3] at h4
      have h6 : (R : ℝ) ≤ d + 1 := by linarith
      have h7 : R ≤ d + 1 := by exact_mod_cast h6
      omega
    rw [pinCount, h1, Finset.card_empty, Nat.cast_zero]
  set Z : (Site → Bool) → ℝ := fun σ => Real.exp (t * blockSpin B (avg β d) σ) with hZ
  have hZlin : Z = fun σ => Real.exp (linearSum B (fun _ => t * w) σ) := funext fun σ => by
    simp only [hZ, hA.blockSpin_eq hA.nonneg β B (avg β d), linearSum, Finset.mul_sum, mul_assoc]
    rfl
  have hZdep : DependsOn Z (I : Set Site) := by
    rw [hZlin]
    intro σ τ h
    have h1 := dependsOn_linearSum B (fun _ => t * w) fun x hx => h x (hBI hx)
    simp only [h1]
  have hPdep : DependsOn (allPlus B) (I : Set Site) := by
    rw [allPlus_eq_agreeOn]
    exact dependsOn_mono_set (fun x hx => hBI hx) (dependsOn_agreeOn _ _)
  -- the two conditional means for both signs of the sphere
  let P : Bool → ℝ := fun b => boxExpect β I (fun x => spin b * (β * pinCount T x)) (allPlus B)
  let Y : Bool → ℝ := fun b => boxExpect β I (fun x => spin b * (β * pinCount T x)) Z
  let p : ℝ := ∫ σ, allPlus B σ ∂(fieldState β fun _ => 0 : Measure (Site → Bool))
  let y : ℝ := ∫ σ, Z σ ∂(fieldState β fun _ => 0 : Measure (Site → Bool))
  have hp : 0 < p := by
    have h1 := stateExpect_agreeOn_pos hA.nonneg hA.tendsto_plusMean (fun _ => 0) (Λ := cube) (G := fun _ _ => 0)
      eventually_cube_subset (fun _ => Eventually.of_forall fun _ _ _ => rfl) B true
    rw [stateExpect, ← allPlus_eq_agreeOn] at h1
    exact h1
  have hYb : ∀ b, 0 < Y b := fun b => by
    change 0 < boxExpect β I (fun x => spin b * (β * pinCount T x)) Z
    rw [hZlin, boxExpect_exp_linearSum β hBI]
    exact div_pos (partitionFn_pos _ _) (partitionFn_pos _ _)
  have hZloc : IsLocal Z := isLocal_of_dependsOn hZdep
  have hy : 0 < y := by
    have h1 : Integrable Z (fieldState β fun _ => 0 : Measure (Site → Bool)) := hZloc.integrable _
    exact integral_exp_pos h1
  have hPb : ∀ b, m ≤ P b / p := fun b => by
    rw [le_div_iff₀ hp]
    exact hlow d R hd (by omega) (by omega) (by omega) b
  have hdiff : ∀ b, |P b / p - Y b / y| ≤ C * t ^ (-ω) := fun b => by
    have h1 := hsat d R hd le_rfl (by omega) t ht1 fun _ => b
    rw [meanGiven_sphere_eq hA (by omega) b hPdep, meanGiven_sphere_eq hA (by omega) b hZdep] at h1
    exact h1
  have hlog : ∀ b, |Real.log (P b / p) - Real.log (Y b / y)| ≤ 2 * (C * t ^ (-ω)) / m := fun b =>
    abs_log_sub_log_le hm (hPb b) (div_pos (hYb b) hy) (hdiff b) (ht.trans (min_le_left _ _))
  have hPpos : ∀ b, 0 < P b := fun b => by
    have h1 := hm.trans_le (hPb b)
    exact (div_pos_iff_of_pos_right hp).mp h1
  have h1 := (abs_le.mp (hlog true)).2
  have h2 := (abs_le.mp (hlog false)).1
  rw [Real.log_div (hPpos _).ne' hp.ne', Real.log_div (hYb _).ne' hy.ne'] at h1 h2
  have h3 : 2 * (C * t ^ (-ω)) / m ≤ η / 2 := by
    rw [div_le_iff₀ hm]
    linarith [ht.trans (min_le_right _ _)]
  -- the events
  have hshell : Real.log (P true) - Real.log (P false) = shellLog β (I \ B) B T := by
    have h4 := log_plus_sub_log_plus β hBI hBT 0
    rw [tiltLog_zero, sub_zero] at h4
    rw [← h4]
    change Real.log (boxExpect β I _ (allPlus B)) - Real.log (boxExpect β I _ (allPlus B)) = _
    rw [allPlus_eq_agreeOn]
    have h5 : (fun x => spin true * (β * pinCount T x)) = fun x => raise 0 B 0 x + β * pinCount T x := funext fun x => by
      simp [spin, raise]
    have h6 : (fun x => spin false * (β * pinCount T x)) = fun x => raise 0 B 0 x - β * pinCount T x := funext fun x => by
      simp [spin, raise]
    rw [h5, h6]
  -- the exponential moments
  have htilt : Real.log (Y true) - Real.log (Y false) = tiltLog β I B T (t * w) := by
    change Real.log (boxExpect β I _ Z) - Real.log (boxExpect β I _ Z) = _
    have h5 : (fun u : I => spin true * (β * pinCount T u)) = fun u : I => β * pinCount T u := funext fun x => by
      simp [spin]
    have h6 : (fun u : I => spin false * (β * pinCount T u)) = fun u : I => -(β * pinCount T u) := funext fun x => by
      simp [spin]
    have h7 : (fun u : I => raise 0 B (t * w) u + spin true * (β * pinCount T u))
        = fun u : I => raise 0 B (t * w) u + β * pinCount T u := funext fun x => by simp [spin]
    have h8 : (fun u : I => raise 0 B (t * w) u + spin false * (β * pinCount T u))
        = fun u : I => raise 0 B (t * w) u - β * pinCount T u := funext fun x => by simp [spin, sub_eq_add_neg]
    rw [hZlin, boxExpect_exp_linearSum β hBI, boxExpect_exp_linearSum β hBI, h5, h6, h7, h8, partitionFn_neg,
      Real.log_div (partitionFn_pos _ _).ne' (partitionFn_pos _ _).ne',
      Real.log_div (partitionFn_pos _ _).ne' (partitionFn_pos _ _).ne', tiltLog]
    ring
  rw [← hshell, ← htilt]
  linarith

end RandomFieldIsing
