-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Contraction
public import RandomFieldIsing.Weak.Iteration
public import RandomFieldIsing.Weak.SignedAgree

/-!
# Endpoints: decay of the mean covariance and of the mean boundary influence

Section 2.7 of the paper, for `ε² χ_N` between two positive constants, `N = ⌊R⌋`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β e K : ℝ}

/-- The number of steps of the iteration that fit into the distance `r`. -/
theorem exists_steps (lam K₂ : ℕ) {C θ₀ : ℝ} (hC : 0 < C) (hθ₀ : 0 < θ₀) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ (R r : ℝ) (L : ℕ), 1 ≤ R → 1 ≤ L → (L : ℝ) ≤ lam * R →
      C' * R ≤ r → ∃ k : ℕ, ((K₂ : ℝ) + 24 * (k + 1)) * L ≤ r ∧ C * (1 / 2) ^ k ≤ θ₀ ∧
        C * (1 / 2) ^ k ≤ C' * Real.exp (-(c * r / R)) := by
  set l : ℝ := lam + 1 with hl
  have hl0 : 0 < l := by positivity
  set D : ℝ := (K₂ : ℝ) + 48 with hD
  have hD0 : 0 < D := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `k` is at least `r / (24 L) - D / 24`
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, C * (1 / 2) ^ k₀ ≤ θ₀ := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul C
    rw [mul_zero] at h1
    exact (h1.eventually_le_const hθ₀).exists
  refine ⟨Real.log 2 / (24 * l), max (l * (D + 24 * k₀)) (C * Real.exp (Real.log 2 * D)),
    by positivity, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun R r L hR hL hLR hr => ?_⟩
  have hR0 : 0 < R := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLR' : (L : ℝ) ≤ l * R := hLR.trans (by rw [hl]; nlinarith)
  have hr1 : l * (D + 24 * k₀) * R ≤ r :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  have hrL : D + 24 * k₀ ≤ r / L := by
    rw [le_div_iff₀ hL0]
    calc (D + 24 * k₀) * L ≤ (D + 24 * k₀) * (l * R) := by gcongr
      _ = l * (D + 24 * k₀) * R := by ring
      _ ≤ r := hr1
  set k := ⌊(r / L - K₂ - 24) / 24⌋₊ with hk
  have hnum : 0 ≤ (r / L - K₂ - 24) / 24 := by
    have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
    rw [hD] at hrL
    linarith
  have h1 : (k : ℝ) ≤ (r / L - K₂ - 24) / 24 := Nat.floor_le hnum
  have h2 : (r / L - K₂ - 24) / 24 < k + 1 := Nat.lt_floor_add_one _
  have hkk : k₀ ≤ k := Nat.le_floor (by rw [hD] at hrL; linarith)
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [← le_div_iff₀ hL0]
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hk₀
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkk
  · have h3 : ((1 : ℝ) / 2) ^ k = Real.exp (-(Real.log 2 * k)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
    have h4 : Real.log 2 / (24 * l) * r / R ≤ Real.log 2 * (r / L) / 24 := by
      have : r / (l * R) ≤ r / L := div_le_div_of_nonneg_left hr0.le hL0 hLR'
      calc Real.log 2 / (24 * l) * r / R = Real.log 2 * (r / (l * R)) / 24 := by field_simp
        _ ≤ _ := by gcongr
    have h5 : -(Real.log 2 * k) ≤ Real.log 2 * D + -(Real.log 2 / (24 * l) * r / R) := by
      have h6 : r / L / 24 - D ≤ k := by rw [hD]; nlinarith [Nat.cast_nonneg (α := ℝ) K₂]
      have h7 := mul_le_mul_of_nonneg_left h6 hlog.le
      nlinarith
    rw [h3]
    calc C * Real.exp (-(Real.log 2 * k))
        ≤ C * Real.exp (Real.log 2 * D + -(Real.log 2 / (24 * l) * r / R)) := by gcongr
      _ = C * Real.exp (Real.log 2 * D) * Real.exp (-(Real.log 2 / (24 * l) * r / R)) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ### Bounds for single fields -/

/-- A bound for the odds of a set and every cube of radius `L` at distance at least `(K₂ + 1) L`. -/
theorem exists_far_cube_odds (hA : AvgBounds β e K) (hβ : 0 ≤ β) (hodds : ConditionalOdds β (avg β)) :
    ∃ (K₂ : ℕ) (b : ℝ), 33 ≤ K₂ ∧ 0 ≤ b ∧ ∀ (U : Finset Site) (L : ℕ) (z : Site), 1 ≤ L →
      (∀ u ∈ U, (K₂ : ℝ) * L ≤ dist u z) → OddsBound β U (closedCube z L) b := by
  obtain ⟨K₁, C₁, h⟩ := hodds.exterior
  obtain ⟨n, hn⟩ := exists_nat_ge K₁
  have hK := hA.K_pos hβ
  refine ⟨n + 33, |C₁| * √K, by omega, by positivity, fun U L z hL hU Λ D' g τ hD' hUΛ hD'Λ => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hAL := avg_pos hβ hL
  have hle : L ≤ (n + 33) * L := Nat.le_mul_of_pos_left L (by omega)
  have hsep : ∀ u ∈ U, ∀ y ∈ D', u ≠ y := fun u hu y hy huy => by
    have h1 := hU u hu
    have h2 := mem_closedCube.mp (hD' hy)
    rw [huy] at h1
    push_cast at h1
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hL0.le]
  rw [logOdds_comm]
  refine (h Λ D' U g τ hD'Λ hUΛ (Finset.disjoint_left.mpr fun y hy hyU => hsep y hyU y hy rfl) z L
    ((n + 33) * L) hL ?_ (fun y hy => mem_closedCube.mp (hD' hy)) fun u hu => ?_).trans ?_
  · push_cast
    nlinarith
  · have := hU u hu
    push_cast at this ⊢
    exact this
  · refine (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.sqrt_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
    rw [div_le_iff₀ hAL]
    exact hA.avg_le hβ hL hle

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The covariance with a spin is at most the range over this spin. -/
theorem covar_spin_le_stateRange (k : Site → ℝ) (i : Site) {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hmono : Monotone F) : covar β k F (fun σ => spin (σ i)) ≤ stateRange β k {i} F := by
  refine le_of_tendsto_of_tendsto' (tendsto_boxCov_cube hβ hplus k hF.continuous (continuous_spin_apply i))
    (tendsto_boxRange_cube hβ hplus k {i} hF.continuous) fun n => ?_
  simpa only [Finset.coe_singleton] using boxCov_spin_le_range hβ (cube n) k i hmono

/-- The range of a far spin over the spins of a cube of radius `L`. -/
theorem stateRange_far_spin_le (k : Site → ℝ) {x z : Site} {L : ℕ} (hxz : 2 * (L : ℝ) ≤ dist x z) :
    stateRange β k (closedCube z L) (fun σ => spin (σ x)) ≤ 2 * plusMean β L := by
  refine le_of_tendsto (tendsto_boxRange_cube hβ hplus k (closedCube z L) (continuous_spin_apply x)) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset (openCube x L)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (le_abs_self _).trans (abs_boxPin_spin_sub_le hβ (hN n hn) k (closedCube z L) _ _
    fun y hy hyz => ?_)
  have h1 : dist y x ≤ L := by
    refine (dist_pi_le_iff (Nat.cast_nonneg L)).mpr fun i => ?_
    have h2 := mem_openCube.mp hy i
    rw [Int.dist_eq, abs_le]
    have h3 : ((x i - L : ℤ) : ℝ) ≤ y i := by exact_mod_cast h2.1.le
    have h4 : (y i : ℝ) ≤ ((x i + L : ℤ) : ℝ) := by exact_mod_cast h2.2.le
    push_cast at h3 h4
    constructor <;> linarith
  have h2 : dist y x < L := by
    refine lt_of_le_of_ne h1 fun h => ?_
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun i => dist (y i) (x i)) Finset.univ_nonempty
    have h3 := mem_openCube.mp hy i
    have h4 : dist y x ≤ dist (y i) (x i) :=
      (dist_pi_le_iff dist_nonneg).mpr fun j => hi j (Finset.mem_univ j)
    rw [h, Int.dist_eq] at h4
    have h5 : |((y i : ℤ) : ℝ) - x i| < L := by
      rw [abs_lt]
      have h6 : ((x i - L : ℤ) : ℝ) < y i := by exact_mod_cast h3.1
      have h7 : (y i : ℝ) < ((x i + L : ℤ) : ℝ) := by exact_mod_cast h3.2
      push_cast at h6 h7
      constructor <;> linarith
    linarith
  have h3 := mem_closedCube.mp hyz
  have h4 := dist_triangle x y z
  rw [dist_comm x y] at h4
  linarith

/-- The influence of constant spins on `U` on the central spin, by the ranges of the two indicators. -/
theorem stateRange_spin_le_signedAgree (k : Site → ℝ) (U : Finset Site) :
    stateRange β k U (fun σ => spin (σ 0))
      ≤ stateRange β k {0} (signedAgree U true) / stateExpect β k (agreeOn U fun _ => true)
        + stateRange β k {0} (signedAgree U false) / stateExpect β k (agreeOn U fun _ => false) := by
  have hpos : ∀ b, 0 < stateExpect β k (agreeOn U fun _ => b) := fun b =>
    stateExpect_agreeOn_pos (β := β) hβ hplus k
      (l := atTop) (Λ := fun n : ℕ => cube n) (G := fun _ => k)
      (fun m => eventually_cube_subset m) (fun _ => Eventually.of_forall fun _ _ _ => rfl) U b
  have hloc : ∀ b, IsLocal (signedAgree U b) := fun b => isLocal_of_dependsOn (dependsOn_signedAgree U b)
  have hsc := continuous_spin_apply (0 : Site)
  have hrange : stateRange β k U (fun σ => spin (σ 0))
      = stateExpect β k (fun σ => agreeOn U (fun _ => true) σ * spin (σ 0))
          / stateExpect β k (agreeOn U fun _ => true)
        - stateExpect β k (fun σ => agreeOn U (fun _ => false) σ * spin (σ 0))
          / stateExpect β k (agreeOn U fun _ => false) := by
    rw [stateRange, pinnedRange, setIntegral_agree, setIntegral_agree]; rfl
  have hT := covar_spin_le_stateRange hβ hplus k 0 (hloc true) (signedAgree_mono U true)
  have hF := covar_spin_le_stateRange hβ hplus k 0 (hloc false) (signedAgree_mono U false)
  rw [covar_eq β k (hloc _).continuous hsc] at hT hF
  have e1 : signedAgree U true = agreeOn U fun _ => true := by funext σ; simp [signedAgree]
  have e2 : signedAgree U false = fun σ => -agreeOn U (fun _ => false) σ := by
    funext σ; simp [signedAgree]
  have hF' : -stateExpect β k (fun σ => agreeOn U (fun _ => false) σ * spin (σ 0))
      + stateExpect β k (agreeOn U fun _ => false) * stateExpect β k (fun σ => spin (σ 0))
      ≤ stateRange β k {0} (signedAgree U false) := by
    refine (le_of_eq ?_).trans hF
    rw [e2]
    simp only [stateExpect, neg_mul, integral_neg]
    ring
  rw [e1] at hT
  rw [hrange, e1]
  set pT := stateExpect β k (agreeOn U fun _ => true)
  set pF := stateExpect β k (agreeOn U fun _ => false)
  set s := stateExpect β k fun σ => spin (σ 0)
  have h1 : stateExpect β k (fun σ => agreeOn U (fun _ => true) σ * spin (σ 0)) / pT
      ≤ stateRange β k {0} (agreeOn U fun _ => true) / pT + s := by
    rw [div_add' _ _ _ (hpos true).ne']
    exact div_le_div_of_nonneg_right (by linarith) (hpos true).le
  have h2 : s ≤ stateRange β k {0} (signedAgree U false) / pF
      + stateExpect β k (fun σ => agreeOn U (fun _ => false) σ * spin (σ 0)) / pF := by
    rw [← add_div, le_div_iff₀ (hpos false)]
    linarith
  linarith

/-- The probability of a constant assignment of `U` in two fields that agree outside `Q`. -/
theorem stateExpect_agreeOn_le {k k' : Site → ℝ} {U Q : Finset Site} (hUQ : Disjoint U Q)
    (hkk : ∀ x, x ∉ Q → k x = k' x) {b : ℝ} (hb : OddsBound β U Q b) (s : Bool) :
    stateExpect β k (agreeOn U fun _ => s)
      ≤ (1 + Real.exp b * (Real.exp b - 1)) * stateExpect β k' (agreeOn U fun _ => s) := by
  have hagree : Continuous (agreeOn (U : Set Site) fun _ => s) := (isLocal_agreeOn U _).continuous
  refine le_of_tendsto_of_tendsto (tendsto_boxExpect_cube hβ hplus k hagree)
    ((tendsto_boxExpect_cube hβ hplus k' hagree).const_mul _) ?_
  obtain ⟨N, hN⟩ := exists_cube_superset (U ∪ Q)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hU : U ⊆ cube n := fun y hy => hN n hn (mem_union_left _ hy)
  have hQ : Q ⊆ cube n := fun y hy => hN n hn (mem_union_right _ hy)
  set p := boxExpect β (cube n) k' (agreeOn U fun _ => s) with hp
  have hp0 : 0 < p := boxExpect_agreeOn_pos _ _ _ hU _
  -- given the spins of `Q`, both fields give the same probability, close to `p`
  have hcond : ∀ τ : Site → Bool, boxPin β (cube n) k Q τ (agreeOn U fun _ => s)
      ≤ (1 + Real.exp b * (Real.exp b - 1)) * p := by
    intro τ
    have hsame : boxPin β (cube n) k Q τ (agreeOn U fun _ => s)
        = boxPin β (cube n) k' Q τ (agreeOn U fun _ => s) :=
      boxPin_congr_field β (B := (Q : Set Site)) (fun x _ hx => hkk x hx) _ _
    have h1 := abs_step_le hβ hQ (T := Q) Subset.rfl hU hUQ hb hb k' τ (fun _ => s)
      (P := ∅) (empty_subset Q)
    rw [coe_empty, Set.empty_union] at h1
    have hdiv : ∀ P : Set Site, boxPin β (cube n) k' P τ (fun σ => agreeOn U (fun _ => s) σ / p)
        = boxPin β (cube n) k' P τ (agreeOn U fun _ => s) / p := fun P => by
      simp only [boxPin, pinMean, div_eq_mul_inv]
      rw [mul_right_comm]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have hempty : boxPin β (cube n) k' ∅ τ (agreeOn U fun _ => s) = p := boxPin_empty _ _ _ _ _
    rw [← hp, hdiv, hdiv, hempty, div_self hp0.ne', div_sub_one hp0.ne', abs_div,
      abs_of_pos hp0, div_le_iff₀ hp0] at h1
    rw [hsame]
    linarith [(abs_le.mp h1).2]
  have hw := isSpinWeight_box hβ (cube n) k
  let η : cube n → Bool := fun _ => true
  have htower := pinMean_tower hw (Set.empty_subset (Subtype.val ⁻¹' (Q : Set Site))) η
    fun σ => agreeOn U (fun _ => s) (extend (cube n) σ)
  have hE : boxExpect β (cube n) k (agreeOn U fun _ => s)
      = pinMean (weight (fun u v : cube n => coupling β u v) fun u : cube n => k u) ∅ η
          fun σ => agreeOn U (fun _ => s) (extend (cube n) σ) := by
    rw [pinMean_empty]; rfl
  rw [hE, ← htower, ← pinMean_const hw ∅ η ((1 + Real.exp b * (Real.exp b - 1)) * p)]
  refine pinMean_le_pinMean hw ∅ η fun σ _ => ?_
  have h2 := hcond (extend (cube n) σ)
  have hext : (fun v : cube n => extend (cube n) σ v) = σ := funext fun v => by
    simp only [extend, dif_pos v.2]
  rw [boxPin, hext] at h2
  exact h2

end State

end RandomFieldIsing
