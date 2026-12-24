-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Average
public import RandomFieldIsing.Field.Shell
public import RandomFieldIsing.Field.Scale

/-!
# The contraction and its iteration
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- There are at most `17³` centres. -/
theorem card_centres_le (x : Site) (L : ℕ) : (centres x L).card ≤ 4913 := by
  unfold centres
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Fintype.card_piFinset]
  simp

/-- There is a centre. -/
theorem centres_nonempty (x : Site) {L : ℕ} (hL : 1 ≤ L) : (centres x L).Nonempty := by
  have hy : dist (fun i => x i + 8 * (L : ℤ)) x = 8 * L := by
    refine le_antisymm ((dist_pi_le_iff (by positivity)).mpr fun i => ?_) ?_
    · rw [Int.dist_eq]; push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    · refine le_of_eq_of_le ?_ (dist_le_pi_dist (fun i => x i + 8 * (L : ℤ)) x 0)
      rw [Int.dist_eq]; push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  obtain ⟨z, hz, _⟩ := exists_centre hL hy
  exact ⟨z, hz⟩

/-- The centres have distance `8 L` from `x`. -/
theorem dist_of_mem_centres {x z : Site} {L : ℕ} (hz : z ∈ centres x L) : dist z x = 8 * L := by
  unfold centres at hz
  exact (Finset.mem_filter.mp hz).2

private theorem sqrt_card_le (x : Site) {L : ℕ} (hL : 1 ≤ L) :
    √((closedCube x (4 * L) \ closedCube x (3 * L)).card : ℝ) ≤ 27 * L * √L := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : ((closedCube x (4 * L) \ closedCube x (3 * L)).card : ℝ) ≤ (2 * (4 * L) + 1) ^ 3 := by
    have := (Finset.card_le_card (Finset.sdiff_subset (s := closedCube x (4 * L))
      (t := closedCube x (3 * L)))).trans_eq (card_closedCube x (4 * L))
    exact_mod_cast this
  have h2 : (2 * (4 * (L : ℝ)) + 1) ^ 3 ≤ (9 * L) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (h1.trans h2).trans_eq ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- The arithmetic of one step. -/
private theorem step_arith {L E C₀ κ q s sL Dx DQ S Dz : ℝ} (hL : 1 ≤ L) (hE : 1 ≤ E) (hC₀ : 0 < C₀)
    (hq : 0 ≤ q) (hs : s ≤ 27 * L * sL) (hκ : q * sL ≤ κ) (hDQ : 0 ≤ DQ) (hDz : 0 ≤ Dz)
    (h1 : L * Dx ≤ 2 * (E * q) * S) (h2 : S ≤ C₀ * s * DQ) (h3 : DQ ≤ 2 * (E * E) * (4913 * Dz))
    (hM : 54 * E * C₀ * κ * (2 * (E * E) * 4913) = 1 / 2) (hκ0 : 0 ≤ κ) : Dx ≤ 1 / 2 * Dz := by
  have hE0 : 0 < E := by linarith
  have h4 : S ≤ C₀ * (27 * L * sL) * DQ :=
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC₀.le) hDQ)
  have h5 : L * Dx ≤ L * (54 * E * C₀ * κ * DQ) := by
    calc L * Dx ≤ 2 * (E * q) * (C₀ * (27 * L * sL) * DQ) :=
          h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      _ = 54 * E * C₀ * L * DQ * (q * sL) := by ring
      _ ≤ 54 * E * C₀ * L * DQ * κ := mul_le_mul_of_nonneg_left hκ (by positivity)
      _ = L * (54 * E * C₀ * κ * DQ) := by ring
  have h6 : Dx ≤ 54 * E * C₀ * κ * DQ := le_of_mul_le_mul_left h5 (by linarith)
  calc Dx ≤ 54 * E * C₀ * κ * (2 * (E * E) * (4913 * Dz)) :=
        h6.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = 54 * E * C₀ * κ * (2 * (E * E) * 4913) * Dz := by ring
    _ = 1 / 2 * Dz := by rw [hM]

/-- **One step** (Section 2.4): the mean range over a cube is at most half the mean range over one of the
cubes at distance `8 L`. -/
theorem exists_contraction (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1)
    (lam : ℝ → ℝ) (hlam : ContinuousAt lam criticalCoupling) (hpos : 0 < lam criticalCoupling) :
    ∃ (L : ℕ) (δ : ℝ), 1 ≤ L ∧ 0 < δ ∧ ∀ β : ℝ, |β - criticalCoupling| < δ → 0 ≤ β ∧
      ∀ (Λ : Finset Site) (x : Site) (m a : Site → ℝ) (F : (Site → Bool) → ℝ),
        closedCube x (9 * L) ⊆ Λ → (∀ y ∈ closedCube x (9 * L), m y = 0 ∧ a y = lam β) →
        Monotone F → (∀ σ, |F σ| ≤ 1) → DependsOn F ((closedCube x (9 * L) : Set Site)ᶜ) →
        ∃ z : Site, dist z x ≤ 8 * L ∧
          ∫ g, boxRange β Λ (mixedField m a g) (closedCube x L) F ∂fieldLaw ν
            ≤ 1 / 2 * ∫ g, boxRange β Λ (mixedField m a g) (closedCube z L) F ∂fieldLaw ν := by
  obtain ⟨_, c, hc0, hscale⟩ := exists_scale hratio hodds
  set ρ₀ := lam criticalCoupling with hρ₀
  obtain ⟨η, hη, hlamη⟩ := Metric.continuousAt_iff.mp hlam (ρ₀ / 2) (by linarith)
  obtain ⟨C₀, hC₀, havg⟩ := exists_sum_integral_boxRange_le ν hν (βmax := criticalCoupling + 1)
    (ρmin := ρ₀ / 2) (ρmax := 2 * ρ₀) (by linarith) (by linarith)
  set E := Real.exp c with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hc0
  have hE0 : 0 < E := Real.exp_pos c
  set κ : ℝ := 1 / (2 * (54 * E * C₀ * (2 * (E * E) * 4913))) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hM : 54 * E * C₀ * κ * (2 * (E * E) * 4913) = 1 / 2 := by
    rw [hκdef]; field_simp
  obtain ⟨L, δ, b, hL, hδ, hb0, hκ, hodd⟩ := hscale κ hκ0
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨L, min (min δ η) 1, hL, lt_min (lt_min hδ hη) one_pos, fun β hβ => ?_⟩
  have hβδ : |β - criticalCoupling| < δ := hβ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hβη : |β - criticalCoupling| < η := hβ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hβ1 : |β - criticalCoupling| < 1 := hβ.trans_le (min_le_right _ _)
  obtain ⟨hβ0, hbounds⟩ := hodd β hβδ
  refine ⟨hβ0, fun Λ x m a F hΛ hfield hF hF1 hFx => ?_⟩
  obtain ⟨hb, hcv, hc8⟩ := hbounds x
  have hlamβ : ρ₀ / 2 ≤ lam β ∧ lam β ≤ 2 * ρ₀ := by
    have h := hlamη (x := β) (by rw [Real.dist_eq]; exact hβη)
    rw [Real.dist_eq] at h
    have := abs_lt.mp h
    constructor <;> linarith
  have hsub : ∀ k : ℕ, k ≤ 9 → closedCube x (k * L) ⊆ closedCube x (9 * L) := fun k hk =>
    closedCube_mono x (Nat.mul_le_mul_right L hk)
  have hdep : ∀ k : ℕ, k ≤ 9 → DependsOn F ((closedCube x (k * L) : Set Site)ᶜ) := fun k hk =>
    hFx.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (hsub k hk)))
  have hint := fun B : Finset Site => integrable_boxRange hβ0 ν Λ m a B hF1
  have hint1 : ∀ i : Site, Integrable (fun g => boxRange β Λ (mixedField m a g) {i} F) (fieldLaw ν) :=
    fun i => by simpa only [Finset.coe_singleton] using hint {i}
  have hnn := fun B : Set Site => integral_boxRange_nonneg hβ0 ν Λ m a B hF
  have h1 : (L : ℝ) * ∫ g, boxRange β Λ (mixedField m a g) (closedCube x L) F ∂fieldLaw ν
      ≤ 2 * (E * (Real.exp b - 1)) * ∑ i ∈ closedCube x (4 * L) \ closedCube x (3 * L),
        ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν := by
    rw [← integral_finsetSum _ fun i _ => hint1 i, ← integral_const_mul, ← integral_const_mul]
    exact integral_mono ((hint _).const_mul _) ((integrable_finsetSum _ fun i _ => hint1 i).const_mul _)
      fun g => mul_boxRange_le_sum hβ0 hL ((hsub 4 (by norm_num)).trans hΛ) hb0 hb hcv _ hF
        (hdep 4 (by norm_num))
  have h2 := havg β ⟨hβ0, by linarith [(abs_lt.mp hβ1).2]⟩ (lam β) hlamβ Λ
    (closedCube x (4 * L) \ closedCube x (3 * L)) (closedCube x (4 * L)) m a F Finset.sdiff_subset
    ((hsub 4 (by norm_num)).trans hΛ)
    (fun y hy => hfield y (hsub 4 (by norm_num) (Finset.sdiff_subset hy))) hF hF1
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (centres x L)
    (fun z => ∫ g, boxRange β Λ (mixedField m a g) (closedCube z L) F ∂fieldLaw ν) (centres_nonempty x hL)
  have h3 : ∫ g, boxRange β Λ (mixedField m a g) (closedCube x (4 * L)) F ∂fieldLaw ν
      ≤ 2 * (E * E) * (4913 * ∫ g, boxRange β Λ (mixedField m a g) (closedCube z L) F ∂fieldLaw ν) := by
    have h : ∫ g, boxRange β Λ (mixedField m a g) (closedCube x (4 * L)) F ∂fieldLaw ν
        ≤ 2 * (E * (E - 1)) * ∑ z ∈ centres x L,
          ∫ g, boxRange β Λ (mixedField m a g) (closedCube z L) F ∂fieldLaw ν := by
      rw [← integral_finsetSum _ fun i _ => hint _, ← integral_const_mul]
      exact integral_mono (hint _) ((integrable_finsetSum _ fun i _ => hint _).const_mul _)
        fun g => boxRange_le_centres hβ0 hL ((hsub 8 (by norm_num)).trans hΛ) hc0 hc8 _ hF
          (hdep 8 (by norm_num))
    have hsum : ∑ z ∈ centres x L, ∫ g, boxRange β Λ (mixedField m a g) (closedCube z L) F ∂fieldLaw ν
        ≤ 4913 * ∫ g, boxRange β Λ (mixedField m a g) (closedCube z L) F ∂fieldLaw ν := by
      refine (Finset.sum_le_card_nsmul _ _ _ hmax).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_centres_le x L) (hnn _)
    refine h.trans (mul_le_mul ?_ hsum (Finset.sum_nonneg fun z _ => hnn _) (by positivity))
    nlinarith
  exact ⟨z, (dist_of_mem_centres hz).le, step_arith hL' hE1 hC₀
    (sub_nonneg.mpr (Real.one_le_exp hb0)) (sqrt_card_le x hL) hκ (hnn _) (hnn _) h1 h2 h3 hM hκ0.le⟩

/-- **Iteration:** if a step of length at most `D L` halves the mean range, then after `n` steps the mean range over the cube of radius `L` is at most `2 · 2⁻ⁿ`. -/
theorem integral_boxRange_le_pow {β : ℝ} (hβ : 0 ≤ β) (ν : Measure ℝ) [IsProbabilityMeasure ν] {ρ : ℝ}
    {D L : ℕ} {Λ : Finset Site} {m a : Site → ℝ} {F : (Site → Bool) → ℝ} (hF : Monotone F)
    (hF1 : ∀ σ, |F σ| ≤ 1)
    (hstep : ∀ x : Site, closedCube x ((D + 1) * L) ⊆ Λ → (∀ y ∈ closedCube x ((D + 1) * L), m y = 0 ∧ a y = ρ) →
      DependsOn F ((closedCube x ((D + 1) * L) : Set Site)ᶜ) → ∃ z : Site, dist z x ≤ D * L ∧
        ∫ g, boxRange β Λ (mixedField m a g) (closedCube x L) F ∂fieldLaw ν
          ≤ 1 / 2 * ∫ g, boxRange β Λ (mixedField m a g) (closedCube z L) F ∂fieldLaw ν)
    (n : ℕ) (x : Site) (hΛ : closedCube x ((D * n + 1) * L) ⊆ Λ)
    (hfield : ∀ y ∈ closedCube x ((D * n + 1) * L), m y = 0 ∧ a y = ρ)
    (hFx : DependsOn F ((closedCube x ((D * n + 1) * L) : Set Site)ᶜ)) :
    ∫ g, boxRange β Λ (mixedField m a g) (closedCube x L) F ∂fieldLaw ν ≤ 2 * (1 / 2) ^ n := by
  induction n generalizing x with
  | zero => simpa using integral_boxRange_le_two hβ ν Λ m a (closedCube x L) hF1
  | succ n ih =>
    have h9 : closedCube x ((D + 1) * L) ⊆ closedCube x ((D * (n + 1) + 1) * L) :=
      closedCube_mono x (Nat.mul_le_mul_right L (by rw [Nat.mul_add, Nat.mul_one]; omega))
    obtain ⟨z, hz, hle⟩ := hstep x (h9.trans hΛ) (fun y hy => hfield y (h9 hy))
      (hFx.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h9)))
    have hsub : closedCube z ((D * n + 1) * L) ⊆ closedCube x ((D * (n + 1) + 1) * L) := by
      refine closedCube_subset ?_
      push_cast
      nlinarith
    have h := ih z (hsub.trans hΛ) (fun y hy => hfield y (hsub hy))
      (hFx.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hsub)))
    rw [pow_succ]
    linarith

end RandomFieldIsing
