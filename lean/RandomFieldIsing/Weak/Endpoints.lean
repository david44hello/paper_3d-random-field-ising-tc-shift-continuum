-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.EndBounds

/-!
# Decay of the mean covariance and of the mean boundary influence

Proposition 2.1 of the paper, (4) and (5), for `0 < ε ≤ 1`, large `R`, distances of at least `C R`, and `ε² χ_N` between
two positive constants, `N = ⌊R⌋`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β e K : ℝ}

/-- **The iterated contraction with its constants.** -/
theorem exists_weak_decay (hA : CriticalBounds β e K) (hratio : AverageRatioBound (stateCorr β))
    (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {θ Θ : ℝ} (hθ : 0 < θ) (hΘ : 0 < Θ) :
    ∃ (lam K₂ N₁ : ℕ) (b : ℝ), 33 ≤ K₂ ∧ 0 ≤ b ∧ 1 ≤ N₁ ∧
      (∀ (U : Finset Site) (L : ℕ) (z : Site), 1 ≤ L →
        (∀ u ∈ U, (K₂ : ℝ) * L ≤ dist u z) → OddsBound β U (closedCube z L) b) ∧
      ∀ N : ℕ, N₁ ≤ N → ∃ L : ℕ, N ≤ L ∧ L ≤ lam * N ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → θ ≤ ε ^ 2 * chi β N → ε ^ 2 * chi β N ≤ Θ →
        ∀ (m a : Site → ℝ) (F : (Site → Bool) → ℝ) (U : Finset Site) (Y : ℝ) (k : ℕ), Monotone F →
          DependsOn F (U : Set Site) → 0 ≤ Y →
          (∀ z, (∀ u ∈ U, (K₂ : ℝ) * L ≤ dist u z) → meanRange β ν m a (closedCube z L) F ≤ Y) →
          (∀ u ∈ U, ((K₂ : ℝ) + 24 * (k + 1)) * L ≤ dist u 0) →
          (∀ y, dist y 0 ≤ 24 * (k + 1) * L + 8 * L → m y = 0 ∧ a y = ε) →
          meanRange β ν m a {0} F ≤ √(avg β L / avg β 1) * ((1 / 2) ^ (k + 1) * Y) := by
  have hβ := hA.nonneg
  obtain ⟨-, -, c, -, -, hc, -, hfar⟩ := exists_odds_bounds hA.toAvgBounds hβ hodds
  obtain ⟨K₂, b, hK₂, hb, hcube⟩ := exists_far_cube_odds hA.toAvgBounds hβ hodds
  have hexp : 0 ≤ Real.exp c * (Real.exp c - 1) :=
    mul_nonneg (Real.exp_pos c).le (by linarith [Real.add_one_le_exp c])
  set G : ℝ := 96 ^ 3 * (2 * (Real.exp c * (Real.exp c - 1))) with hG
  have hG0 : 0 ≤ G := by positivity
  set η : ℝ := 1 / (2 * (G + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηG : η * G ≤ 1 / 2 := by
    rw [hη, one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨lam, N₁, hN₁, h⟩ := exists_weak_contraction hA hratio hodds hosc ν hsymm hint hvar hθ hΘ hη0
  refine ⟨lam, K₂, N₁, b, hK₂, hb, hN₁, hcube, fun N hN => ?_⟩
  obtain ⟨L, hNL, hLlam, hcontr⟩ := h N hN
  refine ⟨L, hNL, hLlam, fun ε hε0 hε1 hlow hup m a F U Y k hmono hU hY0 hY hk hfield => ?_⟩
  have hL : 1 ≤ L := hN₁.trans (hN.trans hNL)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hK₂' : (33 : ℝ) ≤ K₂ := by exact_mod_cast hK₂
  exact meanRange_decay hβ hA.tendsto_plusMean ν hc hfar hL hη0.le hηG (hcontr ε hε0 hε1 hlow hup) m a
    hmono hU (ρ := K₂ * L) (by nlinarith) hY0 hY k (x := 0)
    (fun u hu => (le_of_eq (by ring)).trans (hk u hu)) hfield le_rfl hL
    (Finset.singleton_subset_iff.mpr (self_mem_closedCube 0 1))

/-- **The decay of the mean covariance** (paper, (5)). -/
theorem exists_covar_decay (hA : CriticalBounds β e K) (hratio : AverageRatioBound (stateCorr β))
    (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {θ Θ : ℝ} (hθ : 0 < θ) (hΘ : 0 < Θ) :
    ∃ (c C : ℝ) (N₁ : ℕ), 0 < c ∧ 0 < C ∧ ∀ ε R : ℝ, 0 < ε → ε ≤ 1 → 1 ≤ R → N₁ ≤ ⌊R⌋₊ →
      θ ≤ ε ^ 2 * chi β ⌊R⌋₊ → ε ^ 2 * chi β ⌊R⌋₊ ≤ Θ → ∀ x : Site, C * R ≤ dist x 0 →
      meanCovar β ν 0 (fun _ => ε) (fun σ => spin (σ 0)) (fun σ => spin (σ x))
        ≤ C * avg β ⌊R⌋₊ * Real.exp (-(c * dist x 0 / R)) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hK := hA.K_pos hβ
  obtain ⟨lam, K₂, N₁, b, hK₂, -, hN₁, -, h⟩ :=
    exists_weak_decay hA hratio hodds hosc ν hsymm hint hvar hθ hΘ
  obtain ⟨c, C', hc, hC', hsteps⟩ := exists_steps lam K₂ (C := 1) (θ₀ := 1) one_pos one_pos
  refine ⟨c, max C' (2 * K * K * C'), N₁, hc, lt_max_of_lt_left hC', ?_⟩
  intro ε R hε0 hε1 hR hN hlow hup x hx
  have hR0 : 0 < R := by linarith
  obtain ⟨L, hNL, hLlam, hdec⟩ := h ⌊R⌋₊ hN
  have hN1 : 1 ≤ ⌊R⌋₊ := hN₁.trans hN
  have hL : 1 ≤ L := hN1.trans hNL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLR : (L : ℝ) ≤ lam * R := by
    calc (L : ℝ) ≤ lam * ⌊R⌋₊ := by exact_mod_cast hLlam
      _ ≤ lam * R := mul_le_mul_of_nonneg_left (Nat.floor_le hR0.le) (Nat.cast_nonneg _)
  obtain ⟨k, hk1, -, hk3⟩ := hsteps R (dist x 0) L hR hL hLR
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le).trans hx)
  rw [one_mul] at hk3
  have hAL := avg_pos hβ hL
  have hAN := avg_pos hβ hN1
  have hA1 : 1 ≤ avg β 1 := by
    have := one_le_chi hβ 1
    rwa [chi_eq β le_rfl, Nat.cast_one, one_pow, one_mul] at this
  have hK₂' : (33 : ℝ) ≤ K₂ := by exact_mod_cast hK₂
  have h1 := hdec ε hε0 hε1 hlow hup 0 (fun _ => ε) (fun σ => spin (σ x)) {x} (2 * (K * √(avg β L))) k
    (spin_monotone x) (by rw [Finset.coe_singleton]; exact dependsOn_spin x) (by positivity)
    (fun z hz => meanRange_le_const hβ hplus ν _ _ _ (isLocal_spin x) fun g => by
      refine (stateRange_far_spin_le hβ hplus _ ?_).trans ?_
      · have := hz x (Finset.mem_singleton_self x)
        nlinarith
      · exact mul_le_mul_of_nonneg_left (hA.plus_le L hL) two_pos.le)
    (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hk1)
    (fun y _ => ⟨rfl, rfl⟩)
  have h2 : meanCovar β ν 0 (fun _ => ε) (fun σ => spin (σ 0)) (fun σ => spin (σ x))
      ≤ meanRange β ν 0 (fun _ => ε) {0} fun σ => spin (σ x) :=
    integral_mono (integrable_covar hβ hplus ν _ _ (isLocal_spin 0) (isLocal_spin x))
      (integrable_stateRange hβ hplus ν _ _ {0} (isLocal_spin x)) fun g => by
        have h3 := covar_spin_le_stateRange hβ hplus (mixedField 0 (fun _ => ε) g) 0 (isLocal_spin x)
          (spin_monotone x)
        rwa [covar, ProbabilityTheory.covariance_comm] at h3
  refine h2.trans (h1.trans ?_)
  have h4 : √(avg β L / avg β 1) ≤ √(avg β L) := Real.sqrt_le_sqrt (div_le_self hAL.le hA1)
  have h5 : ((1 : ℝ) / 2) ^ (k + 1) ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h6 : √(avg β L) * √(avg β L) = avg β L := Real.mul_self_sqrt hAL.le
  have h7 := hA.avg_le hβ hN1 hNL
  calc √(avg β L / avg β 1) * ((1 / 2) ^ (k + 1) * (2 * (K * √(avg β L))))
      ≤ √(avg β L) * ((1 / 2) ^ k * (2 * (K * √(avg β L)))) := by gcongr
    _ = 2 * K * (√(avg β L) * √(avg β L)) * (1 / 2) ^ k := by ring
    _ ≤ 2 * K * (K * avg β ⌊R⌋₊) * (C' * Real.exp (-(c * dist x 0 / R))) := by
        rw [h6]; gcongr
    _ = 2 * K * K * C' * avg β ⌊R⌋₊ * Real.exp (-(c * dist x 0 / R)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hAN.le)
          (Real.exp_pos _).le

/-- The influence in one field against the ranges of the two normalized indicators. -/
private theorem stateRange_spin_le_normalized (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    {k m : Site → ℝ} {U Q : Finset Site} (hUQ : Disjoint U Q) (hkm : ∀ x, x ∉ Q → m x = k x) {b : ℝ}
    (hb : OddsBound β U Q b) (hb0 : 0 ≤ b) :
    stateRange β k U (fun σ => spin (σ 0))
      ≤ (1 + Real.exp b * (Real.exp b - 1)) / stateExpect β m (agreeOn U fun _ => true)
          * stateRange β k {0} (signedAgree U true)
        + (1 + Real.exp b * (Real.exp b - 1)) / stateExpect β m (agreeOn U fun _ => false)
          * stateRange β k {0} (signedAgree U false) := by
  have hpos : ∀ (k : Site → ℝ) (s : Bool), 0 < stateExpect β k (agreeOn U fun _ => s) := fun k s =>
    stateExpect_agreeOn_pos (β := β) hβ hplus k
      (l := atTop) (Λ := fun n : ℕ => cube n) (G := fun _ => k)
      (fun m => eventually_cube_subset m) (fun _ => Eventually.of_forall fun _ _ _ => rfl) U s
  have hone : ∀ s : Bool, stateRange β k {0} (signedAgree U s) / stateExpect β k (agreeOn U fun _ => s)
      ≤ (1 + Real.exp b * (Real.exp b - 1)) / stateExpect β m (agreeOn U fun _ => s)
        * stateRange β k {0} (signedAgree U s) := fun s => by
    have h1 := stateExpect_agreeOn_le hβ hplus hUQ hkm hb s
    have h2 : 0 ≤ stateRange β k {0} (signedAgree U s) := stateRange_nonneg hβ hplus k _
      (isLocal_of_dependsOn (dependsOn_signedAgree U s)).continuous (signedAgree_mono U s)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (hpos k s) (hpos m s)]
    calc _ ≤ stateRange β k {0} (signedAgree U s)
          * ((1 + Real.exp b * (Real.exp b - 1)) * stateExpect β k (agreeOn U fun _ => s)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  have _ := hb0
  exact (stateRange_spin_le_signedAgree hβ hplus k U).trans (add_le_add (hone true) (hone false))

/-- The mean influence for fixed fields outside `Q`, from bounds for the mean ranges of the two indicators. -/
private theorem meanRange_spin_le_of_indicators (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {m a : Site → ℝ} {U Q : Finset Site} (hUQ : Disjoint U Q)
    (hsame : ∀ (g : Site → ℝ) (x : Site), x ∉ Q → mixedField m a g x = m x) {b : ℝ}
    (hb : OddsBound β U Q b) (hb0 : 0 ≤ b) {q T p : ℝ} (hq : q = 1 + Real.exp b * (Real.exp b - 1))
    (hind : ∀ s : Bool, meanRange β ν m a {0} (signedAgree U s)
      ≤ T * (p * (q * stateExpect β m (agreeOn U fun _ => s)))) :
    meanRange β ν m a U (fun σ => spin (σ 0)) ≤ 2 * (q * (p * q)) * T := by
  have hq0 : 0 < q := by
    have h1 := Real.add_one_le_exp b
    have h2 := mul_nonneg (Real.exp_pos b).le (by linarith : 0 ≤ Real.exp b - 1)
    linarith
  have hpos : ∀ s : Bool, 0 < stateExpect β m (agreeOn U fun _ => s) := fun s =>
    stateExpect_agreeOn_pos (β := β) hβ hplus m
      (l := atTop) (Λ := fun n : ℕ => cube n) (G := fun _ => m)
      (fun m => eventually_cube_subset m) (fun _ => Eventually.of_forall fun _ _ _ => rfl) U s
  have hi : ∀ s : Bool, Integrable (fun g => q / stateExpect β m (agreeOn U fun _ => s)
      * stateRange β (mixedField m a g) {0} (signedAgree U s)) (fieldLaw ν) := fun s =>
    (integrable_stateRange hβ hplus ν m a {0}
      (isLocal_of_dependsOn (dependsOn_signedAgree U s))).const_mul _
  have h1 := integral_mono (integrable_stateRange hβ hplus ν m a U (isLocal_spin 0))
    ((hi true).add (hi false)) fun g => by
      have h := stateRange_spin_le_normalized hβ hplus (k := mixedField m a g) (m := m) hUQ
        (fun x hx => (hsame g x hx).symm) hb hb0
      rwa [← hq] at h
  have h2 : ∫ g, (q / stateExpect β m (agreeOn U fun _ => true)
          * stateRange β (mixedField m a g) {0} (signedAgree U true)
        + q / stateExpect β m (agreeOn U fun _ => false)
          * stateRange β (mixedField m a g) {0} (signedAgree U false)) ∂fieldLaw ν
      = q / stateExpect β m (agreeOn U fun _ => true) * meanRange β ν m a {0} (signedAgree U true)
        + q / stateExpect β m (agreeOn U fun _ => false)
          * meanRange β ν m a {0} (signedAgree U false) := by
    rw [integral_add (hi true) (hi false), integral_const_mul, integral_const_mul]; rfl
  have h3 : ∀ s : Bool, q / stateExpect β m (agreeOn U fun _ => s)
      * meanRange β ν m a {0} (signedAgree U s) ≤ q * (p * q) * T := fun s => by
    refine (mul_le_mul_of_nonneg_left (hind s) (div_nonneg hq0.le (hpos s).le)).trans (le_of_eq ?_)
    have := (hpos s).ne'
    field_simp
  refine (h1.trans_eq h2).trans ((add_le_add (h3 true) (h3 false)).trans (le_of_eq (by ring)))

/-- The mean range of one indicator over a far cube of radius `L`. -/
private theorem meanRange_signedAgree_le (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {m a : Site → ℝ} {U Q B : Finset Site} (hUQ : Disjoint U Q)
    (hUB : Disjoint U B)
    (hsame : ∀ (g : Site → ℝ) (x : Site), x ∉ Q → mixedField m a g x = m x) {b b' : ℝ}
    (hb : OddsBound β U Q b) (hb' : OddsBound β U B b') (hb'0 : 0 ≤ b') (s : Bool) :
    meanRange β ν m a B (signedAgree U s)
      ≤ 2 * (Real.exp b' * (Real.exp b' - 1))
        * ((1 + Real.exp b * (Real.exp b - 1)) * stateExpect β m (agreeOn U fun _ => s)) := by
  have hp0 : 0 ≤ 2 * (Real.exp b' * (Real.exp b' - 1)) := by
    have := mul_nonneg (Real.exp_pos b').le
      (by linarith [Real.add_one_le_exp b'] : 0 ≤ Real.exp b' - 1)
    linarith
  exact meanRange_le_const hβ hplus ν m a B (isLocal_of_dependsOn (dependsOn_signedAgree U s)) fun g =>
    (stateRange_signedAgree_le hβ hplus (mixedField m a g) hUB hb' s).trans
      (mul_le_mul_of_nonneg_left (stateExpect_agreeOn_le hβ hplus hUQ (hsame g) hb s) hp0)

/-- The geometry of the sphere of radius `r` and the cube of radius `r / 2`. -/
private theorem sphere_half_cube {r : ℕ} (hr : 1 ≤ r) :
    (∀ y, dist y 0 ≤ (r : ℝ) / 2 → y ∈ closedCube 0 (r / 2)) ∧
      (∀ u ∈ sphere 0 r, ∀ y ∈ closedCube 0 (r / 2), 1 / 2 * (r : ℝ) ≤ dist u y) ∧
      Disjoint (sphere 0 r) (closedCube 0 (r / 2)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : ∀ u ∈ sphere 0 r, ∀ y ∈ closedCube 0 (r / 2), 1 / 2 * (r : ℝ) ≤ dist u y := fun u hu y hy => by
    have h2 := dist_triangle u y 0
    rw [mem_sphere.mp hu] at h2
    have h3 := (mem_closedCube.mp hy).trans (Nat.cast_div_le (α := ℝ) (m := r) (n := 2))
    push_cast at h3
    linarith
  refine ⟨fun y hy => ?_, h1, Finset.disjoint_left.mpr fun y hy hy' => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_dist y 0
    refine mem_closedCube.mpr ?_
    rw [hn] at hy ⊢
    have h3 : n * 2 ≤ r := by
      have : (n : ℝ) * 2 ≤ r := by linarith
      exact_mod_cast this
    exact_mod_cast (Nat.le_div_iff_mul_le two_pos).mpr h3
  · have := h1 y hy y hy'
    rw [dist_self] at this
    linarith

/-- The mean influence at one crossover scale after `k + 1` steps. -/
private theorem meanRange_boundary_le (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {ε b b' : ℝ} {L K₂ k r : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hK₂ : 33 ≤ K₂) (hb0 : 0 ≤ b) (hb'0 : 0 ≤ b')
    (hb : OddsBound β (sphere 0 r) (closedCube 0 (r / 2)) b)
    (hcube : ∀ (U : Finset Site) (L : ℕ) (z : Site), 1 ≤ L →
      (∀ u ∈ U, (K₂ : ℝ) * L ≤ dist u z) → OddsBound β U (closedCube z L) b')
    (hk : ((K₂ : ℝ) + 24 * (k + 1)) * L ≤ r / 2)
    (hdec : ∀ (m a : Site → ℝ) (F : (Site → Bool) → ℝ) (U : Finset Site) (Y : ℝ) (k : ℕ), Monotone F →
      DependsOn F (U : Set Site) → 0 ≤ Y →
      (∀ z, (∀ u ∈ U, (K₂ : ℝ) * L ≤ dist u z) → meanRange β ν m a (closedCube z L) F ≤ Y) →
      (∀ u ∈ U, ((K₂ : ℝ) + 24 * (k + 1)) * L ≤ dist u 0) →
      (∀ y, dist y 0 ≤ 24 * (k + 1) * L + 8 * L → m y = 0 ∧ a y = ε) →
      meanRange β ν m a {0} F ≤ √(avg β L / avg β 1) * ((1 / 2) ^ (k + 1) * Y)) :
    meanRange β ν 0 (fun _ => ε) (sphere 0 r) (fun σ => spin (σ 0))
      ≤ 2 * ((1 + Real.exp b * (Real.exp b - 1))
          * (2 * (Real.exp b' * (Real.exp b' - 1)) * (1 + Real.exp b * (Real.exp b - 1))))
        * (√(avg β L / avg β 1) * (1 / 2) ^ (k + 1)) := by
  classical
  obtain ⟨hin, -, hdisj⟩ := sphere_half_cube hr
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hK₂' : (33 : ℝ) ≤ K₂ := by exact_mod_cast hK₂
  have hp0 : 0 ≤ 2 * (Real.exp b' * (Real.exp b' - 1)) := by
    have := mul_nonneg (Real.exp_pos b').le (by linarith [Real.add_one_le_exp b'] : 0 ≤ Real.exp b' - 1)
    linarith
  have hq0 : 0 ≤ 1 + Real.exp b * (Real.exp b - 1) := by
    have := mul_nonneg (Real.exp_pos b).le (by linarith [Real.add_one_le_exp b] : 0 ≤ Real.exp b - 1)
    linarith
  generalize hVdef : 2 * ((1 + Real.exp b * (Real.exp b - 1))
          * (2 * (Real.exp b' * (Real.exp b' - 1)) * (1 + Real.exp b * (Real.exp b - 1))))
        * (√(avg β L / avg β 1) * (1 / 2) ^ (k + 1)) = V
  obtain ⟨hmeas, M, hM⟩ := measurable_stateRange hβ hplus (sphere 0 r) (isLocal_spin 0)
  have hconst : ∫ _g : Site → ℝ, V ∂fieldLaw ν = V := by rw [integral_const, probReal_univ, one_smul]
  rw [← hconst]
  refine mean_le_of_conditional ν ((closedCube 0 (r / 2) : Finset Site) : Set Site) 0 (fun _ => ε)
    (f₁ := fun k => stateRange β k (sphere 0 r) fun σ => spin (σ 0)) (f₂ := fun _ => V) hmeas
    measurable_const (M₂ := |V|) hM (fun _ => le_rfl) fun m hm => ?_
  rw [hconst, ← hVdef]
  have haout : ∀ y, y ∉ closedCube 0 (r / 2) → @ite ℝ (y ∈ ((closedCube 0 (r / 2) : Finset Site) : Set Site))
      (Classical.propDecidable _) ε 0 = 0 := fun y hy => if_neg fun h => hy (Finset.mem_coe.mp h)
  have hsame : ∀ (g : Site → ℝ) (x : Site), x ∉ closedCube 0 (r / 2) →
      mixedField m (fun x => @ite ℝ (x ∈ ((closedCube 0 (r / 2) : Finset Site) : Set Site))
        (Classical.propDecidable _) ε 0) g x = m x := fun g x hx => by
    simp only [mixedField, haout x hx, zero_mul, add_zero]
  refine meanRange_spin_le_of_indicators hβ hplus ν hdisj hsame hb hb0 rfl fun s => ?_
  have hP0 : 0 ≤ stateExpect β m (agreeOn (sphere 0 r) fun _ => s) :=
    integral_nonneg fun σ => agreeOn_nonneg _ _ σ
  refine (hdec m _ (signedAgree (sphere 0 r) s) (sphere 0 r) _ k (signedAgree_mono _ s)
    (dependsOn_signedAgree _ s) (mul_nonneg hp0 (mul_nonneg hq0 hP0))
    (fun z hz => meanRange_signedAgree_le hβ hplus ν hdisj ?_ hsame hb (hcube _ L z hL hz) hb'0 s)
    (fun u hu => by rw [mem_sphere.mp hu]; linarith)
    fun y hy => ?_).trans (le_of_eq (by ring))
  · refine Finset.disjoint_left.mpr fun y hy hy' => ?_
    have h2 := hz y hy
    have h3 := mem_closedCube.mp hy'
    nlinarith
  · have hy' : y ∈ closedCube 0 (r / 2) := hin y (by nlinarith)
    exact ⟨hm y (Finset.mem_coe.mpr hy'), if_pos (Finset.mem_coe.mpr hy')⟩

/-- **The decay of the mean influence of `∂Q_r` on the central spin** (paper, (4)). -/
theorem exists_boundary_decay (hA : CriticalBounds β e K) (hratio : AverageRatioBound (stateCorr β))
    (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {θ Θ : ℝ} (hθ : 0 < θ) (hΘ : 0 < Θ) :
    ∃ (c C : ℝ) (N₁ : ℕ), 0 < c ∧ 0 < C ∧ ∀ ε R : ℝ, 0 < ε → ε ≤ 1 → 1 ≤ R → N₁ ≤ ⌊R⌋₊ →
      θ ≤ ε ^ 2 * chi β ⌊R⌋₊ → ε ^ 2 * chi β ⌊R⌋₊ ≤ Θ → ∀ r : ℕ, C * R ≤ r →
      meanRange β ν 0 (fun _ => ε) (sphere 0 r) (fun σ => spin (σ 0))
        ≤ C * √(avg β ⌊R⌋₊) * Real.exp (-(c * r / R)) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hK := hA.K_pos hβ
  obtain ⟨lam, K₂, N₁, b, hK₂, hb, hN₁, hcube, h⟩ :=
    exists_weak_decay hA hratio hodds hosc ν hsymm hint hvar hθ hΘ
  obtain ⟨C₂, hC₂⟩ := hodds.bounded_ratio (1 / 2) 2 (by norm_num) two_pos
  obtain ⟨c, C', hc, hC', hsteps⟩ := exists_steps lam K₂ (C := 1) (θ₀ := 1) one_pos one_pos
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℝ, D = 2 * ((1 + Real.exp |C₂| * (Real.exp |C₂| - 1))
      * (2 * (Real.exp b * (Real.exp b - 1)) * (1 + Real.exp |C₂| * (Real.exp |C₂| - 1)))) ∧ 0 ≤ D := by
    refine ⟨_, rfl, ?_⟩
    have h1 : 0 ≤ Real.exp |C₂| - 1 := by linarith [Real.add_one_le_exp |C₂|, abs_nonneg C₂]
    have h2 : 0 ≤ Real.exp b - 1 := by linarith [Real.add_one_le_exp b]
    positivity
  refine ⟨c / 2, max (2 * C') (D * K * C'), N₁, by positivity, lt_max_of_lt_left (by positivity), ?_⟩
  intro ε R hε0 hε1 hR hN hlow hup r hr
  have hR0 : 0 < R := by linarith
  obtain ⟨L, hNL, hLlam, hdec⟩ := h ⌊R⌋₊ hN
  have hN1 : 1 ≤ ⌊R⌋₊ := hN₁.trans hN
  have hL : 1 ≤ L := hN1.trans hNL
  have hLR : (L : ℝ) ≤ lam * R := by
    calc (L : ℝ) ≤ lam * ⌊R⌋₊ := by exact_mod_cast hLlam
      _ ≤ lam * R := mul_le_mul_of_nonneg_left (Nat.floor_le hR0.le) (Nat.cast_nonneg _)
  have hr2 : C' * R ≤ (r : ℝ) / 2 := by
    have := (mul_le_mul_of_nonneg_right (le_max_left (2 * C') (D * K * C')) hR0.le).trans hr
    linarith
  have hr0 : (0 : ℝ) < r := by linarith [mul_pos hC' hR0]
  have hr1 : 1 ≤ r := by exact_mod_cast hr0
  obtain ⟨k, hk1, -, hk3⟩ := hsteps R (r / 2) L hR hL hLR hr2
  rw [one_mul] at hk3
  have hAL := avg_pos hβ hL
  have hAN := avg_pos hβ hN1
  have hA1 : 1 ≤ avg β 1 := by
    have := one_le_chi hβ 1
    rwa [chi_eq β le_rfl, Nat.cast_one, one_pow, one_mul] at this
  obtain ⟨-, hsep, hdisj⟩ := sphere_half_cube hr1
  have hoddsU : OddsBound β (sphere 0 r) (closedCube 0 (r / 2)) |C₂| := fun Λ D' g τ hD' hUΛ hD'Λ => by
    refine (hC₂ Λ _ D' g τ hUΛ hD'Λ (hdisj.mono_right hD') r hr1 (fun x hx y hy => ?_)
      fun x hx y hy => hsep x hx y (hD' hy)).trans (le_abs_self C₂)
    have h1 := dist_triangle_right x y 0
    rw [mem_sphere.mp hx, mem_sphere.mp hy] at h1
    linarith
  have hmain := meanRange_boundary_le hβ hplus ν hL hr1 hK₂ (abs_nonneg C₂) hb hoddsU hcube hk1
    (hdec ε hε0 hε1 hlow hup)
  rw [← hD] at hmain
  refine hmain.trans ?_
  have h5 : √(avg β L / avg β 1) ≤ K * √(avg β ⌊R⌋₊) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hAN.le]
    refine (div_le_self hAL.le hA1).trans ((hA.avg_le hβ hN1 hNL).trans ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith [hA.one_le]) hAN.le
  have h6 : ((1 : ℝ) / 2) ^ (k + 1) ≤ C' * Real.exp (-(c / 2 * r / R)) := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k ≤ k + 1)).trans (hk3.trans ?_)
    refine le_of_eq ?_
    congr 3
    ring
  calc D * (√(avg β L / avg β 1) * (1 / 2) ^ (k + 1))
      ≤ D * (K * √(avg β ⌊R⌋₊) * (C' * Real.exp (-(c / 2 * r / R)))) := by gcongr
    _ = D * K * C' * √(avg β ⌊R⌋₊) * Real.exp (-(c / 2 * r / R)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.sqrt_nonneg _)) (Real.exp_pos _).le

end RandomFieldIsing
