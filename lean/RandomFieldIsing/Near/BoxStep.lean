-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.BoxContraction
public import RandomFieldIsing.Field.Contraction

/-!
# One step of the iteration at a coupling `β₀ + s`

The contraction of `Near/BoxContraction.lean` compares the cube of radius `L` with the cube of radius `8 L`.  The cube of
radius `8 L` is moved twice, first to cubes of radius `2 L` at distance `16 L`, then to cubes of radius `L`.  So the mean
range over the cube of radius `L` is at most half the mean range over a cube of the same radius at distance at most
`24 L`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- **Moving a cube, for means:** the mean range over the cube of radius `4 L` is at most a constant times the mean range
over one of the cubes of radius `L` centred at distance `8 L`. -/
theorem exists_centre_boxMeanRange_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {x : Site} {L : ℕ} (hL : 1 ≤ L) (hΛ : closedCube x (8 * L) ⊆ Λ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : OddsBound β (closedCube x (4 * L)) (sphere x (8 * L)) c) (m a : Site → ℝ) {F : (Site → Bool) → ℝ}
    (hF : Monotone F) (hFx : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ) :
    ∃ z : Site, dist z x = 8 * L ∧ boxMeanRange β Λ ν m a (closedCube x (4 * L)) F
      ≤ 2 * (Real.exp c * Real.exp c) * 4913 * boxMeanRange β Λ ν m a (closedCube z L) F := by
  have hE0 : 0 < Real.exp c := Real.exp_pos c
  have hE1 : 1 ≤ Real.exp c := Real.one_le_exp hc0
  have hint := fun B : Finset Site => integrable_boxRange_of_monotone hβ Λ ν m a B hF
  have hnn := fun B : Finset Site => boxMeanRange_nonneg hβ Λ ν m a B hF
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (centres x L)
    (fun z => boxMeanRange β Λ ν m a (closedCube z L) F) (centres_nonempty x hL)
  refine ⟨z, dist_of_mem_centres hz, ?_⟩
  have h : boxMeanRange β Λ ν m a (closedCube x (4 * L)) F
      ≤ 2 * (Real.exp c * (Real.exp c - 1)) * ∑ z ∈ centres x L, boxMeanRange β Λ ν m a (closedCube z L) F := by
    have h1 := integral_mono (hint (closedCube x (4 * L)))
      ((integrable_finsetSum (centres x L) fun i _ => hint (closedCube i L)).const_mul
        (2 * (Real.exp c * (Real.exp c - 1))))
      fun g => boxRange_le_centres hβ hL hΛ hc0 hc (mixedField m a g) hF hFx
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint (closedCube i L)] at h1
    exact h1
  have hsum : ∑ z ∈ centres x L, boxMeanRange β Λ ν m a (closedCube z L) F
      ≤ 4913 * boxMeanRange β Λ ν m a (closedCube z L) F := by
    refine (Finset.sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_centres_le x L) (hnn _)
  have h2 : 2 * (Real.exp c * (Real.exp c - 1)) ≤ 2 * (Real.exp c * Real.exp c) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hE0.le) two_pos.le
  calc _ ≤ _ := h
    _ ≤ 2 * (Real.exp c * Real.exp c) * (4913 * boxMeanRange β Λ ν m a (closedCube z L) F) :=
        mul_le_mul h2 hsum (Finset.sum_nonneg fun z _ => hnn _) (by positivity)
    _ = _ := by ring

variable {β₀ e K : ℝ}

/-- **One step:** at the crossover scale the mean range over a cube of radius `L` is at most half the mean range over a
cube of the same radius at distance at most `24 L`, in every box and for all couplings `β₀ + s` with `s χ_N` small. -/
theorem exists_box_step (hA : CriticalBounds β₀ e K) (hratio : AverageRatioBound (stateCorr β₀))
    (hodds : ConditionalOdds β₀ (avg β₀)) (hsat : UniformSaturation β₀ (avg β₀)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {θ Θ : ℝ} (hθ : 0 < θ) (hΘ : 0 < Θ) :
    ∃ (N₁ : ℕ) (κ₀ : ℝ), 1 ≤ N₁ ∧ 0 < κ₀ ∧ ∀ N : ℕ, N₁ ≤ N → ∃ L : ℕ, 1 ≤ L ∧
      ∀ ε s : ℝ, 0 < ε → ε ≤ 1 → θ ≤ ε ^ 2 * chi β₀ N → ε ^ 2 * chi β₀ N ≤ Θ → 0 ≤ s → s * chi β₀ N ≤ κ₀ →
        ∀ (Λ : Finset Site) (x : Site) (m a : Site → ℝ) (F : (Site → Bool) → ℝ), closedCube x ((24 + 1) * L) ⊆ Λ →
          (∀ y ∈ closedCube x ((24 + 1) * L), m y = 0 ∧ a y = ε) → Monotone F →
          DependsOn F ((closedCube x ((24 + 1) * L) : Finset Site) : Set Site)ᶜ →
          ∃ z : Site, dist z x ≤ 24 * L ∧ boxMeanRange (β₀ + s) Λ ν m a (closedCube x L) F
            ≤ 1 / 2 * boxMeanRange (β₀ + s) Λ ν m a (closedCube z L) F := by
  have hβ₀ := hA.nonneg
  have hK := hA.K_pos hβ₀
  obtain ⟨K₀, C₀, c, lam₁, hK₀, hC₀, hc, hlam₁, hoddsN⟩ := exists_odds_near hA hodds
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2 * (Real.exp c * Real.exp c) * 4913 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hAdef]; positivity
  obtain ⟨l, N₁, κ₀, hN₁, hκ₀, hcontr⟩ := exists_box_contraction hA hratio hodds hsat ν hsymm hint hvar hθ hΘ
    (η := 1 / (2 * (A * A))) (by positivity)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((24 * l + 1 : ℕ) : ℝ) ^ 3 * K := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  refine ⟨N₁, min κ₀ (lam₁ / P), hN₁, by positivity, fun N hN => ?_⟩
  obtain ⟨L, hNL, hLl, hstep⟩ := hcontr N hN
  have hN1 : 1 ≤ N := hN₁.trans hN
  have hL : 1 ≤ L := hN1.trans hNL
  refine ⟨L, hL, fun ε s hε0 hε1 hlow hup hs hsκ Λ x m a F hΛ hfield hmono hdep => ?_⟩
  have hβ : 0 ≤ β₀ + s := by linarith
  have hslam : s * chi β₀ (24 * L) ≤ lam₁ := by
    have h1 := chi_le_of_le_mul hA hN1 (by omega : N ≤ 24 * L) (q := 24 * l + 1) (by nlinarith)
    rw [← hP] at h1
    have h2 := mul_le_mul_of_nonneg_left (hsκ.trans (min_le_right _ _)) hP0.le
    rw [mul_div_cancel₀ _ hP0.ne'] at h2
    calc s * chi β₀ (24 * L) ≤ s * (P * chi β₀ N) := mul_le_mul_of_nonneg_left h1 hs
      _ = P * (s * chi β₀ N) := by ring
      _ ≤ lam₁ := h2
  obtain ⟨_, hfarodds⟩ := hoddsN (24 * L) s (by omega) hs hslam
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsub : ∀ k : ℕ, k ≤ 25 → closedCube x (k * L) ⊆ closedCube x ((24 + 1) * L) := fun k hk =>
    closedCube_mono x (Nat.mul_le_mul_right L hk)
  have hdepsub : ∀ {Q : Finset Site}, Q ⊆ closedCube x ((24 + 1) * L) → DependsOn F ((Q : Finset Site) : Set Site)ᶜ :=
    fun h => hdep.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h))
  -- the contraction
  have h1 := hstep ε s hε0 hε1 hlow hup hs (hsκ.trans (min_le_left _ _)) Λ x m a ((hsub 8 (by norm_num)).trans hΛ)
    (fun y hy => hfield y (hsub 8 (by norm_num) hy)) F hmono (hdepsub (hsub 8 (by norm_num)))
  -- the first move
  have h16 : closedCube x (8 * (2 * L)) ⊆ closedCube x ((24 + 1) * L) := closedCube_mono x (by omega)
  obtain ⟨z₁, hz₁, h2⟩ := exists_centre_boxMeanRange_le hβ Λ ν (x := x) (L := 2 * L) (by omega) (h16.trans hΛ) hc
    (hfarodds x (4 * (2 * L)) _ _ (by omega) (by omega) Finset.Subset.rfl fun y hy => by
      rw [mem_sphere.mp hy]
      push_cast
      exact ⟨by linarith, by linarith⟩) m a hmono (hdepsub h16)
  -- the second move
  have h24 : closedCube z₁ (8 * L) ⊆ closedCube x ((24 + 1) * L) := closedCube_subset (by
    rw [hz₁]
    push_cast
    linarith)
  obtain ⟨z₂, hz₂, h3⟩ := exists_centre_boxMeanRange_le hβ Λ ν (x := z₁) (L := L) hL (h24.trans hΛ) hc
    (hfarodds z₁ (4 * L) _ _ (by omega) (by omega) Finset.Subset.rfl fun y hy => by
      rw [mem_sphere.mp hy]
      push_cast
      exact ⟨by linarith, by linarith⟩) m a hmono (hdepsub h24)
  rw [← hAdef] at h2 h3
  have h4 : boxMeanRange (β₀ + s) Λ ν m a (closedCube z₁ (2 * L)) F
      ≤ boxMeanRange (β₀ + s) Λ ν m a (closedCube z₁ (4 * L)) F :=
    boxMeanRange_mono hβ Λ ν m a (closedCube_mono z₁ (by omega)) hmono
  refine ⟨z₂, ?_, ?_⟩
  · have h5 := dist_triangle z₂ z₁ x
    rw [hz₁, hz₂] at h5
    push_cast at h5
    linarith
  · have h6 : 4 * (2 * L) = 8 * L := by ring
    rw [h6] at h2
    have h7 := mul_le_mul_of_nonneg_left (h4.trans h3) hA0.le
    calc boxMeanRange (β₀ + s) Λ ν m a (closedCube x L) F
        ≤ 1 / (2 * (A * A)) * (A * (A * boxMeanRange (β₀ + s) Λ ν m a (closedCube z₂ L) F)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans h7) (by positivity))
      _ = _ := by field_simp

end RandomFieldIsing
