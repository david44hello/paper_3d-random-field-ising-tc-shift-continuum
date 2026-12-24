-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.TiltMean

/-!
# The oscillation bound for a cube without field, at `β₀ + s`

For every `δ > 0` the range of an increasing function over a cube of radius `d` is at most `δ` times its range over the
cube of radius `H d` plus a constant times its covariance with the block spin.  This holds in every box, uniformly in the
scale `d` as long as `s χ_{2 H d}` is small (Section 3.2 of the paper).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β₀ e K : ℝ}

/-- The mean of the block spin is bounded, when there is no field in a larger cube. -/
theorem NearBounds.abs_mean_blockSpin_le (hA : CriticalBounds β₀ e K) {β K' : ℝ} {M : ℕ} (hN : NearBounds β₀ β K' M)
    {d R : ℕ} (hd : 1 ≤ d) (hdR : 2 * d ≤ R) (hRM : R ≤ M) {z : Site} {Λ : Finset Site} (hΛ : closedCube z R ⊆ Λ)
    {k : Site → ℝ} (hk : ∀ x ∈ closedCube z R, k x = 0) :
    |boxExpect β Λ k (linearSum (closedCube z d) fun _ => ((closedCube z d).card * √(avg β₀ d))⁻¹)| ≤ K' * K := by
  have hK := hA.K_pos hA.nonneg
  have hK' : 0 < K' := by linarith [hN.one_le]
  have hAd := avg_pos hA.nonneg hd
  have hs : 0 < √(avg β₀ d) := Real.sqrt_pos.mpr hAd
  have hcard : (0 : ℝ) < (closedCube z d).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨z, self_mem_closedCube z d⟩
  set w := ((closedCube z d).card * √(avg β₀ d))⁻¹ with hw
  have hw0 : 0 < w := by rw [hw]; positivity
  have hmean : ∀ x ∈ closedCube z d, |boxMean β Λ k x| ≤ K' * K * √(avg β₀ d) := by
    intro x hx
    have hsub : openCube x (R - d) ⊆ closedCube z R := fun y hy => mem_closedCube.mpr (by
      have h1 := dist_lt_of_mem_openCube hy
      have h2 := mem_closedCube.mp hx
      have h3 := dist_triangle y x z
      rw [Nat.cast_sub (by omega)] at h1
      linarith)
    have hxΛ : x ∈ Λ := hΛ (closedCube_mono z (by omega) hx)
    have h1 := abs_boxMean_sub_le dingSongSunComparison hN.nonneg Λ x (R - d) (hsub.trans hΛ) k (fun y => -k y)
      fun y hy => by rw [hk y (hsub hy), neg_zero]
    have h2 : boxMean β Λ (fun y => -k y) x = -boxMean β Λ k x := by
      rw [boxMean_of_mem β _ hxΛ, boxMean_of_mem β _ hxΛ]
      exact spinMean_neg (fun u v : Λ => coupling β u v) (fun u => k u) ⟨x, hxΛ⟩
    rw [h2, sub_neg_eq_add, ← two_mul, abs_mul, abs_two] at h1
    have h3 := hN.plus_le (R - d) (by omega) (by omega)
    have h4 := hA.sqrt_avg_le_mul hd (by omega : 1 ≤ R - d) le_rfl (by omega : d ≤ 1 * (R - d))
    rw [Nat.cast_one, mul_one] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 hK'.le
    calc |boxMean β Λ k x| ≤ plusMean β (R - d) := by linarith
      _ ≤ K' * (K * √(avg β₀ d)) := h3.trans h5
      _ = _ := by ring
  rw [boxExpect_linearSum]
  calc |∑ x ∈ closedCube z d, w * boxMean β Λ k x| ≤ ∑ x ∈ closedCube z d, |w * boxMean β Λ k x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ closedCube z d, w * (K' * K * √(avg β₀ d)) := Finset.sum_le_sum fun x hx => by
        rw [abs_mul, abs_of_pos hw0]
        exact mul_le_mul_of_nonneg_left (hmean x hx) hw0.le
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, hw]
        field_simp

/-- The variance of a sum of spins in a small set, in every field. -/
theorem NearBounds.boxCov_linearSum_le {β K' : ℝ} {M : ℕ} (hN : NearBounds β₀ β K' M) (Λ Q : Finset Site)
    (g : Site → ℝ) (hQ : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ M) {d : Site → ℝ} (hd : ∀ x ∈ Q, 0 ≤ d x) :
    boxCov β Λ g (linearSum Q d) (linearSum Q d) ≤ K' * quadForm β₀ Q d := by
  have hcomm : ∀ F G : (Site → Bool) → ℝ, boxCov β Λ g F G = boxCov β Λ g G F := fun F G => by
    have h1 : (fun σ => F σ * G σ) = fun σ => G σ * F σ := funext fun σ => mul_comm _ _
    rw [boxCov, boxCov, h1, mul_comm (boxExpect β Λ g F)]
  rw [boxCov_linearSum_left, quadForm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [hcomm, boxCov_linearSum_left, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [hcomm]
  have h1 := mul_le_mul_of_nonneg_left (hN.cov_le Λ g x y (hQ x hx y hy)) (mul_nonneg (hd x hx) (hd y hy))
  calc d x * (d y * boxCov β Λ g (fun σ => spin (σ x)) fun σ => spin (σ y))
      = d x * d y * boxCov β Λ g (fun σ => spin (σ x)) fun σ => spin (σ y) := by ring
    _ ≤ _ := h1
    _ = _ := by ring

/-- **The oscillation bound for a cube without field.** -/
theorem exists_clean_oscillation (hA : CriticalBounds β₀ e K) (hodds : ConditionalOdds β₀ (avg β₀))
    (hsat : UniformSaturation β₀ (avg β₀)) : ∃ H : ℕ, 3 ≤ H ∧ ∀ δ : ℝ, 0 < δ → ∃ Mδ lam : ℝ, 0 ≤ Mδ ∧ 0 < lam ∧
      ∀ (s : ℝ) (z : Site) (d : ℕ), 0 ≤ s → 1 ≤ d → s * chi β₀ (2 * (H * d)) ≤ lam →
        ∀ Λ : Finset Site, closedCube z (H * d) ⊆ Λ → ∀ k : Site → ℝ, (∀ x ∈ closedCube z (H * d), k x = 0) →
          ∀ F : (Site → Bool) → ℝ, Monotone F → DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
            boxRange (β₀ + s) Λ k (closedCube z d) F
              ≤ δ * boxRange (β₀ + s) Λ k (closedCube z (H * d)) F
                + Mδ * boxCov (β₀ + s) Λ k F (blockSpin (closedCube z d) (avg β₀ d)) := by
  classical
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  obtain ⟨H, hH, hsatH⟩ := exists_saturation hA hodds hsat
  obtain ⟨K', lam₁, hK', hlam₁, hnear⟩ := exists_nearBounds hA
  obtain ⟨C, lam₂, hC, hlam₂, hshell⟩ := exists_shellLog_near hA 2 one_le_two
  refine ⟨H, hH, fun δ hδ => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.log (1 + δ / 4) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact div_pos (Real.log_pos (by linarith)) two_pos
  have hexpη : Real.exp (2 * η) - 1 = δ / 4 := by
    rw [hη, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]
    ring
  obtain ⟨t, ht1, ht⟩ := hsatH η hη0
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = K' * K := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = K' * (4 * K) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 3 * (t * c) + 2 * V * t ^ 2 - Real.log (δ / 4) := ⟨_, rfl⟩
  have hexpn : Real.exp (3 * (t * c) + 2 * V * t ^ 2 - n) = δ / 4 := by
    rw [hn, sub_sub_cancel, Real.exp_log (by positivity)]
  refine ⟨2 * (Real.exp (n + t * c) * t), min lam₁ (min lam₂ (η / C)), by positivity,
    lt_min hlam₁ (lt_min hlam₂ (by positivity)), fun s z d hs hd hsmall Λ hΛ k hk F hF hdep => ?_⟩
  set R := H * d with hR
  have hR3 : 3 * d ≤ R := Nat.mul_le_mul_right d hH
  have hR1 : 1 ≤ R := by omega
  have hβs : 0 ≤ β₀ + s := by linarith
  have hsR : s * chi β₀ R ≤ s * chi β₀ (2 * R) := mul_le_mul_of_nonneg_left (chi_mono hβ (by omega)) hs
  have hN := hnear R s hR1 hs (hsmall.trans (min_le_left _ _))
  have hsm2 : s * chi β₀ R ≤ lam₂ := hsR.trans (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsm3 : C * (s * chi β₀ R) ≤ η := by
    have h1 := mul_le_mul_of_nonneg_left (hsR.trans (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))) hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at h1
  set B := closedCube z d with hB
  have hcardB : B.card = (closedCube (0 : Site) d).card := by rw [hB, card_closedCube, card_closedCube]
  set w := (B.card * √(avg β₀ d))⁻¹ with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hBΛ : B ⊆ Λ := (closedCube_mono z (by omega)).trans hΛ
  have hBR : (B : Set Site) ⊆ (closedCube z R : Finset Site) := fun x hx => closedCube_mono z (by omega : d ≤ R) hx
  -- the ratio at the new coupling, moved to the origin
  have hshiftC : ∀ r : ℕ, ∀ y, y ∈ closedCube z r ↔ y - z ∈ closedCube 0 r := fun r y => by
    rw [mem_closedCube, mem_closedCube, dist_eq_norm, dist_zero_right]
  have hshiftS : ∀ y, y ∈ sphere z R ↔ y - z ∈ sphere 0 R := fun y => by
    rw [mem_sphere, mem_sphere, dist_eq_norm, dist_zero_right]
  have hq : shellLog (β₀ + s) (closedCube z (R - 1) \ B) B (sphere z R)
      - tiltLog (β₀ + s) (closedCube z (R - 1)) B (sphere z R) (t * w) ≤ 2 * η := by
    rw [shellLog_shift (β₀ + s) (Λ' := closedCube 0 (R - 1) \ closedCube 0 d) (S' := closedCube 0 d) (T' := sphere 0 R) z
        (fun y => by rw [Finset.mem_sdiff, Finset.mem_sdiff, hshiftC, hshiftC]) (hshiftC d) hshiftS,
      tiltLog_shift (β₀ + s) z (hshiftC (R - 1)) (hshiftC d) hshiftS]
    have h1 := hshell R s hR1 hs hsm2 0 d R (by omega) le_rfl (by omega) (closedCube 0 (R - 1) \ closedCube 0 d)
      (closedCube 0 d) (sphere 0 R) (fun x hx => by
        obtain ⟨h2, h3⟩ := Finset.mem_sdiff.mp hx
        rw [mem_closedCube] at h2 h3
        rw [Nat.cast_sub hR1] at h2
        exact ⟨not_le.mp h3, by push_cast at h2; linarith⟩) (fun x hx => mem_closedCube.mp hx)
      fun x hx => (mem_sphere.mp hx).ge
    have h2 := tiltLog_mono hβ hs (closedCube 0 (R - 1)) (closedCube 0 d) (sphere 0 R) (mul_nonneg ht0 hw0)
    have h3 := ht d hd
    rw [← hcardB, ← hw] at h3
    linarith
  -- the four steps
  have hplus := boxPin_plus_sub_le hβs (by omega : d + 2 ≤ R) hΛ hk hF hdep (t * w) hq
  have hminus := boxPin_minus_sub_le hβs (by omega : d + 2 ≤ R) hΛ hk hF hdep (t * w) hq
  have hmean := hN.abs_mean_blockSpin_le hA hd (by omega) le_rfl hΛ hk
  have hvar : ∀ g : Site → ℝ, boxCov (β₀ + s) Λ g (linearSum B fun _ => w) (linearSum B fun _ => w) ≤ V := fun g => by
    have h1 := hN.boxCov_linearSum_le Λ B g (fun x hx y hy => by
      have h2 := dist_triangle_right x y z
      have h3 := mem_closedCube.mp hx
      have h4 := mem_closedCube.mp hy
      have h5 : 3 * (d : ℝ) ≤ R := by exact_mod_cast hR3
      have h6 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith) (d := fun _ => w) fun _ _ => hw0
    have h2 := mul_le_mul_of_nonneg_left (hA.quadForm_blockSpin_le hβ z hd) (by linarith : 0 ≤ K')
    rw [hV]
    exact h1.trans h2
  rw [← hc] at hmean
  have htp := abs_boxExpect_tilt_sub_le hβs hBΛ k hF hw0 hmean hvar t n
  have htm := abs_boxExpect_tilt_sub_le hβs hBΛ k hF hw0 hmean hvar (-t) n
  rw [abs_of_nonneg ht0, hexpn] at htp
  rw [abs_neg, abs_of_nonneg ht0, neg_sq, hexpn, neg_mul] at htm
  have hmono := boxRange_mono hβs Λ k hBR hF
  have hD0 := boxRange_nonneg hβs Λ k (B : Set Site) hF
  rw [hexpη] at hplus hminus
  have h1 := (abs_le.mp htp).2
  have h2 := (abs_le.mp htm).1
  have hmono4 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ δ / 4)
  rw [hA.blockSpin_eq hβ β₀ B (avg β₀ d), ← hw]
  have hrange : boxRange (β₀ + s) Λ k (B : Set Site) F
      = boxPin (β₀ + s) Λ k B (fun _ => true) F - boxPin (β₀ + s) Λ k B (fun _ => false) F := rfl
  rw [hrange] at hmono4 h1 h2 ⊢
  linarith

end RandomFieldIsing
