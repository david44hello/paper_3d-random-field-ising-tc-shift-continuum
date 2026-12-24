-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Contraction
public import RandomFieldIsing.Field.Boundary
public import RandomFieldIsing.Field.Influence

/-!
# Exponential decay of the mean influence near the critical coupling
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-! ### The influence as a function of the fields -/

theorem continuous_influence (β ρ : ℝ) (r : ℕ) :
    Continuous fun g : Site → ℝ => influence β (fun x => ρ * g x) r := by
  have h : ∀ s : ℝ, Continuous fun g : Site → ℝ => boxMean β (openCube 0 r)
      (fun x => ρ * g x + boundaryField β (openCube 0 r) (fun _ => s) x) 0 := fun s => by
    have hw : Continuous fun (g : Site → ℝ) (x : Site) =>
        ρ * g x + boundaryField β (openCube 0 r) (fun _ => s) x :=
      continuous_pi fun x => (continuous_const.mul (continuous_apply x)).add continuous_const
    exact (continuous_boxExpect β (openCube 0 r) fun σ => spin (σ 0)).comp hw
  exact (h 1).sub (h (-1))

theorem abs_influence_le (β : ℝ) (g : Site → ℝ) (r : ℕ) : |influence β g r| ≤ 2 := by
  unfold influence
  have h1 := abs_le.mp (abs_boxMean_le_one β (openCube 0 r)
    (fun x => g x + boundaryField β (openCube 0 r) (fun _ => 1) x) 0)
  have h2 := abs_le.mp (abs_boxMean_le_one β (openCube 0 r)
    (fun x => g x + boundaryField β (openCube 0 r) (fun _ => -1) x) 0)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The influence is integrable, as a bounded continuous function of the fields. -/
theorem integrable_influence (β ρ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℕ) :
    Integrable (fun g => influence β (fun x => ρ * g x) r) (fieldLaw ν) :=
  integrable_of_continuous_bounded ν (continuous_influence β ρ r) fun _ => abs_influence_le β _ r

/-! ### Arithmetic -/

/-- A polynomial factor costs only a part of the exponential rate. -/
private theorem cube_mul_exp_le {b : ℝ} (hb : 0 < b) (r : ℕ) :
    (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-(2 * b) * r) ≤ 48 / b ^ 3 * Real.exp b * Real.exp (-b * r) := by
  have h1 := Real.pow_div_factorial_le_exp (b * (r + 1)) (by positivity) 3
  have h2 : (2 * (r : ℝ) + 1) ^ 3 ≤ 8 * (r + 1 : ℝ) ^ 3 := by
    have : (2 * (r : ℝ) + 1) ^ 3 ≤ (2 * (r + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith [this, show (2 * ((r : ℝ) + 1)) ^ 3 = 8 * (r + 1 : ℝ) ^ 3 by ring]
  have h3 : (r + 1 : ℝ) ^ 3 ≤ 6 / b ^ 3 * Real.exp (b * (r + 1)) := by
    have h4 : (b * ((r : ℝ) + 1)) ^ 3 / (Nat.factorial 3 : ℕ) = b ^ 3 * (r + 1) ^ 3 / 6 := by
      rw [mul_pow]; norm_num [Nat.factorial]
    rw [h4] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h5 : Real.exp (b * (r + 1)) * Real.exp (-(2 * b) * r) = Real.exp b * Real.exp (-b * r) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-(2 * b) * r)
      ≤ 8 * (6 / b ^ 3 * Real.exp (b * (r + 1))) * Real.exp (-(2 * b) * r) :=
        mul_le_mul_of_nonneg_right (h2.trans (by linarith)) (Real.exp_pos _).le
    _ = 48 / b ^ 3 * (Real.exp (b * (r + 1)) * Real.exp (-(2 * b) * r)) := by ring
    _ = _ := by rw [h5]; ring

/-- The number of steps of size `T` that fit into the radius `r`. -/
private theorem half_pow_le {L T r n : ℕ} (hT : 1 ≤ T) (hn : r < T * (n + 1) + (L + 2)) :
    (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (Real.log 2 * (L + 2) / T) * Real.exp (-(Real.log 2 / T) * r) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (r : ℝ) ≤ T * (n + 1) + (L + 2) := by exact_mod_cast hn.le
  have h1 : (1 / 2 : ℝ) ^ n = 2 * Real.exp (-(Real.log 2) * (n + 1)) := by
    rw [show -(Real.log 2) * ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * (-Real.log 2) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, pow_succ]
    norm_num
    ring
  rw [h1, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
  have h2 : Real.log 2 * (L + 2) / T + -(Real.log 2 / T) * r
      = -(Real.log 2) * ((r - (L + 2)) / T) := by field_simp; ring
  rw [h2]
  have h3 : ((r : ℝ) - (L + 2)) / T ≤ n + 1 := by
    rw [div_le_iff₀ hT0]; linarith
  nlinarith

/-- **Exponential decay of the mean influence** from one step.  If in every box the mean range over a cube of radius `L`
is at most half the mean range over a cube of the same radius at distance at most `D L`, the mean influence decays
exponentially.  The two constants depend on `D`, `L` and on a bound for the coupling only. -/
theorem decay_of_step (ν : Measure ℝ) [IsProbabilityMeasure ν] {D L : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L) (βmax : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β ρ : ℝ, 0 ≤ β → β ≤ βmax →
      (∀ (Λ : Finset Site) (x : Site) (m a : Site → ℝ) (F : (Site → Bool) → ℝ),
        closedCube x ((D + 1) * L) ⊆ Λ → (∀ y ∈ closedCube x ((D + 1) * L), m y = 0 ∧ a y = ρ) →
        Monotone F → (∀ σ, |F σ| ≤ 1) → DependsOn F ((closedCube x ((D + 1) * L) : Set Site)ᶜ) →
        ∃ z : Site, dist z x ≤ D * L ∧
          ∫ g, boxRange β Λ (mixedField m a g) (closedCube x L) F ∂fieldLaw ν
            ≤ 1 / 2 * ∫ g, boxRange β Λ (mixedField m a g) (closedCube z L) F ∂fieldLaw ν) →
      ∀ r : ℕ, 1 ≤ r → ∫ g, influence β (fun x => ρ * g x) r ∂fieldLaw ν ≤ C * Real.exp (-c * r) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = D * L := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.mul_pos hD hL
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set b : ℝ := Real.log 2 / T / 2 with hb
  have hb0 : 0 < b := by positivity
  set K : ℝ := Real.cosh (6 * |βmax|) ^ 2 with hK
  have hK0 : 0 < K := pow_pos (Real.cosh_pos _) 2
  set E : ℝ := Real.exp (Real.log 2 * (L + 2) / T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set C : ℝ := 4 * K * E * (48 / b ^ 3 * Real.exp b) + 2 * Real.exp (b * (L + 2)) with hC
  refine ⟨b, C, hb0, by positivity, fun β ρ hβ0 hβ1 hstep r hr => ?_⟩
  have hexp : 0 < Real.exp (-b * r) := Real.exp_pos _
  rcases Nat.lt_or_ge r (L + 2) with hsmall | hlarge
  · -- small radii
    have h1 : ∫ g, influence β (fun x => ρ * g x) r ∂fieldLaw ν ≤ 2 := by
      have h := integral_mono (integrable_influence β (ρ) ν r) (integrable_const (2 : ℝ))
        fun g => (le_abs_self _).trans (abs_influence_le β _ r)
      simpa using h
    have h2 : 1 ≤ Real.exp (b * (L + 2)) * Real.exp (-b * r) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h3 : (r : ℝ) ≤ L + 2 := by exact_mod_cast hsmall.le
      nlinarith
    have h3 : 0 ≤ 4 * K * E * (48 / b ^ 3 * Real.exp b) * Real.exp (-b * r) := by positivity
    rw [hC, add_mul]
    linarith
  -- large radii
  set n : ℕ := (r - (L + 2)) / T with hn
  have hn1 : T * n ≤ r - (L + 2) := Nat.mul_div_le _ _
  have hn2 : r - (L + 2) < T * (n + 1) := Nat.lt_mul_div_succ _ hT1
  have hradius : (D * n + 1) * L < r - 1 := by
    have : (D * n + 1) * L = T * n + L := by rw [hT]; ring
    omega
  obtain ⟨m, hm, hinf⟩ := exists_influence_le hβ0 (r := r) (by omega)
  set a : Site → ℝ := fun x => if x ∈ openCube 0 r then ρ else 0 with ha
  have hfieldeq : ∀ y (g : Site → ℝ), mixedField (m y)
      (fun x => if x ∈ openCube 0 r then (1 : ℝ) else 0) (fun x => ρ * g x)
      = mixedField (m y) a g := fun y g => by
    funext x
    simp only [mixedField, ha]
    split_ifs <;> ring
  have hin : ∀ x ∈ closedCube 0 ((D * n + 1) * L), x ∈ openCube 0 (r - 1) := fun x hx => by
    refine mem_openCube.mpr fun i => ?_
    have h1 : dist x 0 ≤ (((D * n + 1) * L : ℕ) : ℝ) := mem_closedCube.mp hx
    have h2 := (dist_le_pi_dist x 0 i).trans h1
    rw [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero] at h2
    have h3 : |x i| ≤ ((D * n + 1) * L : ℕ) := by exact_mod_cast h2
    have h4 := abs_le.mp h3
    rw [Pi.zero_apply]
    constructor <;> omega
  have hin' : ∀ x ∈ openCube (0 : Site) (r - 1), x ∈ openCube 0 r := fun x hx =>
    mem_openCube.mpr fun i => by
      have h1 := mem_openCube.mp hx i
      rw [Pi.zero_apply] at h1 ⊢
      constructor <;> omega
  have hF1 : ∀ y : Site, ∀ σ : Site → Bool, |spin (σ y)| ≤ 1 := fun y σ => (abs_spin _).le
  have hone : ∀ y ∈ sphere 0 r, ∫ g, boxRange β (insert y (openCube 0 r)) (mixedField (m y) a g) {0}
      (fun σ => spin (σ y)) ∂fieldLaw ν ≤ 2 * (1 / 2) ^ n := by
    intro y hy
    have hyout : y ∉ closedCube 0 ((D * n + 1) * L) := fun h => by
      have h1 : dist y 0 ≤ (((D * n + 1) * L : ℕ) : ℝ) := mem_closedCube.mp h
      rw [mem_sphere.mp hy] at h1
      have h2 : r ≤ (D * n + 1) * L := by exact_mod_cast h1
      omega
    have hint0 : Integrable (fun g => boxRange β (insert y (openCube 0 r)) (mixedField (m y) a g) {0}
        fun σ => spin (σ y)) (fieldLaw ν) := by
      simpa only [Finset.coe_singleton] using
        integrable_boxRange hβ0 ν (insert y (openCube 0 r)) (m y) a {0} (hF1 y)
    have h1 : ∫ g, boxRange β (insert y (openCube 0 r)) (mixedField (m y) a g) {0}
        (fun σ => spin (σ y)) ∂fieldLaw ν
        ≤ ∫ g, boxRange β (insert y (openCube 0 r)) (mixedField (m y) a g) (closedCube 0 L)
          (fun σ => spin (σ y)) ∂fieldLaw ν :=
      integral_mono hint0 (integrable_boxRange hβ0 ν _ (m y) a _ (hF1 y)) fun g =>
        boxRange_mono hβ0 _ _ (Set.singleton_subset_iff.mpr
          (Finset.mem_coe.mpr (self_mem_closedCube 0 L))) (spin_monotone y)
    refine h1.trans (integral_boxRange_le_pow hβ0 ν (ρ := ρ) (spin_monotone y) (hF1 y)
      (fun x hx1 hx2 hx3 => hstep _ x (m y) a _ hx1 hx2 (spin_monotone y) (hF1 y) hx3) n 0
      (fun x hx => Finset.mem_insert_of_mem (hin' x (hin x hx)))
      (fun x hx => ⟨hm y x (hin x hx), by simp only [ha, hin' x (hin x hx), if_true]⟩) ?_)
    exact (dependsOn_spin y).mono (Set.singleton_subset_iff.mpr fun h => hyout (Finset.mem_coe.mp h))
  have hcard : ((sphere 0 r).card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 3 := by
    have h1 : (sphere 0 r).card ≤ (closedCube 0 r).card :=
      Finset.card_le_card fun y hy => mem_closedCube.mpr (mem_sphere.mp hy).le
    rw [card_closedCube] at h1
    exact_mod_cast h1
  have hcosh : Real.cosh (6 * β) ^ 2 ≤ K := by
    refine pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_cosh.mpr ?_) 2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
    linarith [le_abs_self βmax]
  have hintsum : Integrable (fun g => ∑ y ∈ sphere 0 r, boxRange β (insert y (openCube 0 r))
      (mixedField (m y) a g) {0} fun σ => spin (σ y)) (fieldLaw ν) :=
    integrable_finsetSum _ fun y _ => by
      simpa only [Finset.coe_singleton] using
        integrable_boxRange hβ0 ν (insert y (openCube 0 r)) (m y) a {0} (hF1 y)
  have hmain : ∫ g, influence β (fun x => ρ * g x) r ∂fieldLaw ν
      ≤ Real.cosh (6 * β) ^ 2 * ((2 * (r : ℝ) + 1) ^ 3 * (2 * (1 / 2) ^ n)) := by
    have h1 := integral_mono (integrable_influence β (ρ) ν r) (hintsum.const_mul
      (Real.cosh (6 * β) ^ 2)) fun g => by
        have h := hinf fun x => ρ * g x
        simp only [hfieldeq] at h
        exact h
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [integral_finsetSum _ fun y _ => by
      simpa only [Finset.coe_singleton] using
        integrable_boxRange hβ0 ν (insert y (openCube 0 r)) (m y) a {0} (hF1 y)]
    refine (Finset.sum_le_card_nsmul _ _ _ hone).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hpow := half_pow_le (L := L) (T := T) (r := r) (n := n) hT1 (by omega)
  have hrate : -(Real.log 2 / T) * (r : ℝ) = -(2 * b) * r := by rw [hb]; ring
  rw [hrate, ← hE] at hpow
  have hcube := cube_mul_exp_le hb0 r
  calc ∫ g, influence β (fun x => ρ * g x) r ∂fieldLaw ν
      ≤ K * ((2 * (r : ℝ) + 1) ^ 3 * (2 * (2 * E * Real.exp (-(2 * b) * r)))) :=
        hmain.trans (mul_le_mul hcosh (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow two_pos.le) (by positivity)) (by positivity) hK0.le)
    _ = 4 * K * E * ((2 * (r : ℝ) + 1) ^ 3 * Real.exp (-(2 * b) * r)) := by ring
    _ ≤ 4 * K * E * (48 / b ^ 3 * Real.exp b * Real.exp (-b * r)) :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
    _ ≤ C * Real.exp (-b * r) := by
        rw [hC, add_mul]
        have : 0 ≤ 2 * Real.exp (b * (L + 2)) * Real.exp (-b * r) := by positivity
        linarith

/-- **Exponential decay of the mean influence** (Section 2.4). -/
theorem exists_decay (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1)
    (lam : ℝ → ℝ) (hlam : ContinuousAt lam criticalCoupling) (hpos : 0 < lam criticalCoupling) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ β : ℝ, |β - criticalCoupling| < δ → 0 ≤ β ∧
      ∀ r : ℕ, 1 ≤ r →
        ∫ g, influence β (fun x => lam β * g x) r ∂fieldLaw ν ≤ C * Real.exp (-c * r) := by
  obtain ⟨L, δ, hL, hδ, hcontr⟩ := exists_contraction hratio hodds ν hν lam hlam hpos
  obtain ⟨c, C, hc, hC, h⟩ := decay_of_step ν (D := 8) (by norm_num) hL (criticalCoupling + 1)
  refine ⟨min δ 1, c, C, lt_min hδ one_pos, hc, hC, fun β hβ => ?_⟩
  obtain ⟨hβ0, hstep⟩ := hcontr β (hβ.trans_le (min_le_left _ _))
  have hβ1 := abs_lt.mp (hβ.trans_le (min_le_right _ _))
  exact ⟨hβ0, h β (lam β) hβ0 (by linarith [hβ1.2]) fun Λ x m a F h1 h2 h3 h4 h5 => by
    exact_mod_cast hstep Λ x m a F h1 h2 h3 h4 h5⟩

end RandomFieldIsing
