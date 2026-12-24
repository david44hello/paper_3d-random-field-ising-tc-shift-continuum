-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Restore

/-!
# Restoring the random fields on the cube `H B`

Paper, (10): with the same constant pin on `B`, or with a small tilt and without pins, the fields on `H B` change
the mean of `F` on the average by at most a constant times `ε² χ_d D(F, 2 H B)`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

theorem dist_lt_of_mem_openCube {x y : Site} {r : ℕ} (h : y ∈ openCube x r) : dist y x < r := by
  have h1 := mem_openCube.mp h
  have hr : 0 < r := by have := h1 0; omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine (dist_pi_lt_iff hr').mpr fun i => ?_
  rw [Int.dist_eq, abs_lt]
  have h2 := h1 i
  constructor
  · have : ((x i - r : ℤ) : ℝ) < y i := by exact_mod_cast h2.1
    push_cast at this; linarith
  · have : (y i : ℝ) < ((x i + r : ℤ) : ℝ) := by exact_mod_cast h2.2
    push_cast at this; linarith

theorem chi_mono (hβ : 0 ≤ β) {r s : ℕ} (h : r ≤ s) : chi β r ≤ chi β s :=
  Finset.sum_le_sum_of_subset_of_nonneg (cube_mono h) fun _ _ _ => stateCorr_nonneg hβ _

section Block

variable {e K : ℝ} (hA : CriticalBounds β e K)

include hA

/-- The covariance of a function of far spins with a spin of the cube `H B`, in a field that is `m` outside the
cube `2 H B`. -/
theorem abs_boxPin_cov_block_le {Λ P : Finset Site} {z i : Site} {n : ℕ} (hn : 1 ≤ n)
    (hΛ : closedCube z (2 * n) ⊆ Λ) (hP : P ⊆ closedCube z n) (hi : i ∈ closedCube z n) (k m : Site → ℝ)
    (hkm : ∀ x, x ∉ closedCube z (2 * n) → k x = m x) (η : Site → Bool) {F : (Site → Bool) → ℝ}
    (hF : Monotone F) (hdep : DependsOn F ((closedCube z (2 * n) : Finset Site) : Set Site)ᶜ) :
    |boxPin β Λ k P η (fun σ => F σ * spin (σ i))
        - boxPin β Λ k P η F * boxPin β Λ k P η fun σ => spin (σ i)|
      ≤ 2 * plusMean β n * boxRange β Λ m (closedCube z (2 * n)) F := by
  have hβ := hA.nonneg
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hiz := mem_closedCube.mp hi
  have hsphere : sphere z (2 * n) ⊆ closedCube z (2 * n) := fun y hy =>
    mem_closedCube.mpr (mem_sphere.mp hy).le
  have hopen : ∀ y ∈ openCube i n, dist y z < ((2 * n : ℕ) : ℝ) := fun y hy => by
    have h1 := dist_lt_of_mem_openCube hy
    have h2 := dist_triangle y i z
    push_cast
    linarith
  have h := abs_boxPin_cov_spin_le hβ (Λ := Λ) (S := sphere z (2 * n)) (P := P)
    (I := {y : Site | dist y z < ((2 * n : ℕ) : ℝ)}) (hsphere.trans hΛ)
    (fun y hy => by
      have := mem_closedCube.mp (hP (Finset.mem_coe.mp hy))
      change dist y z < ((2 * n : ℕ) : ℝ)
      push_cast
      linarith)
    (fun y hy hyI => by
      have h1 : dist y z < ((2 * n : ℕ) : ℝ) := hyI
      rw [mem_sphere.mp hy] at h1
      exact lt_irrefl _ h1)
    (fun u hu w huw => ball_boundary hu huw)
    (i := i) (by change dist i z < ((2 * n : ℕ) : ℝ); push_cast; linarith) (r := n) hn
    (fun y hy => hΛ (mem_closedCube.mpr (hopen y hy).le))
    (Finset.disjoint_left.mpr fun y hy hy' => by
      have h1 := hopen y hy'
      rw [mem_sphere.mp hy] at h1
      exact lt_irrefl _ h1)
    k η hF
    (hdep.mono (Set.compl_subset_compl.mpr fun y hy => by
      have h1 : dist y z < ((2 * n : ℕ) : ℝ) := hy
      exact Finset.mem_coe.mpr (mem_closedCube.mpr h1.le)))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg two_pos.le (plusMean_nonneg hβ n)))
  refine (boxRange_mono hβ Λ k (B' := ((closedCube z (2 * n) : Finset Site) : Set Site))
    (Finset.coe_subset.mpr hsphere) hF).trans (le_of_eq ?_)
  exact boxRange_congr β hΛ (fun x _ hx => hkm x hx) F

/-- **Restoring the fields on `W ⊆ H B`,** where `l i` is a radius about `i` without pins. -/
theorem abs_integral_block_sub_le {Θ Cs : ℝ} (hΘ : 0 < Θ)
    (hs : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (l : ℕ), 1 ≤ l →
      ε ^ 2 * ((l : ℝ) ^ 3 * avg β l) ≤ Θ → ∀ (Λ P : Finset Site) (a m : Site → ℝ) (i : Site)
      (η : Site → Bool) (τ : ℝ), openCube i (l / 2) ⊆ Λ → Disjoint P (openCube i (l / 2)) →
      (∀ x, |a x| ≤ |ε|) → (∀ x ∈ openCube i (l / 2), |m x| ≤ τ) → τ * chi β l ≤ √(avg β l) →
      ∫ g, |boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i)| ∂fieldLaw ν ≤ Cs * √(avg β l))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) {ε : ℝ} {z : Site} {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hε : ε ^ 2 * chi β d ≤ Θ) {Λ P W : Finset Site}
    (hΛ : closedCube z (2 * n) ⊆ Λ) (hP : P ⊆ closedCube z n) (hW : W ⊆ closedCube z n)
    (hWP : Disjoint W P) (η : Site → Bool) {m a₀ : Site → ℝ} (ha₀ : ∀ x, |a₀ x| ≤ |ε|)
    (ha₀W : ∀ x ∈ W, a₀ x = 0) (ha₀o : ∀ x, x ∉ closedCube z (2 * n) → a₀ x = 0) {τ : ℝ} (hτ1 : τ ≤ 1)
    (hm : ∀ x ∈ closedCube z (2 * n), |m x| ≤ τ) (l : Site → ℕ) (hl : ∀ i ∈ W, 1 ≤ l i ∧ l i ≤ d)
    (hlP : ∀ i ∈ W, Disjoint P (openCube i (l i / 2))) (hlτ : ∀ i ∈ W, τ * chi β (l i) ≤ √(avg β (l i)))
    {F : (Site → Bool) → ℝ} {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) (hF : Monotone F)
    (hdep : DependsOn F ((closedCube z (2 * n) : Finset Site) : Set Site)ᶜ) :
    |∫ g, boxPin β Λ (mixedField m (restored a₀ ε W) g) P η F ∂fieldLaw ν
        - ∫ g, boxPin β Λ (mixedField m a₀ g) P η F ∂fieldLaw ν|
      ≤ ε ^ 2 / (1 - Real.tanh (6 * β + 1) ^ 2)
          * (2 * plusMean β n * boxRange β Λ m (closedCube z (2 * n)) F)
          * ∑ i ∈ W, Cs * √(avg β (l i)) := by
  have hβ := hA.nonneg
  have hn : 1 ≤ n := hd.trans hdn
  have hWs : W ⊆ closedCube z (2 * n) := hW.trans (closedCube_mono z (by omega))
  have ht : Real.tanh (6 * β + 1) ∈ Set.Ioo (-1 : ℝ) 1 := Real.tanh_bijOn.mapsTo (Set.mem_univ _)
  have ht0 : 0 ≤ Real.tanh (6 * β + 1) := by
    have := tanh_mono (show (0 : ℝ) ≤ 6 * β + 1 by linarith)
    rwa [Real.tanh_zero] at this
  have hrest : ∀ T : Finset Site, ∀ x, |restored a₀ ε T x| ≤ |ε| := fun T x => by
    by_cases hx : x ∈ T
    · rw [restored_of_mem a₀ ε hx]
    · rw [restored_of_notMem a₀ ε hx]; exact ha₀ x
  refine abs_integral_restored_sub_le hβ ν hsymm hint hvar Λ P η hM m a₀ ε (hWs.trans hΛ) ha₀W ht0 ht.2
    (mul_nonneg (mul_nonneg two_pos.le (plusMean_nonneg hβ n)) (boxRange_nonneg hβ Λ m _ hF)) _
    (fun T hT i hi hiT g => ?_) (fun T hT i hi hiT => ?_) fun T hT i hi hiT g => ?_
  · -- the bound below one
    have hiP : i ∉ P := Finset.disjoint_left.mp hWP hi
    refine (abs_boxPin_spin_le_tanh hβ (hΛ (hWs hi)) hiP _ η).trans (tanh_mono ?_)
    have h1 : mixedField m (restored a₀ ε T) g i = m i := by
      simp only [mixedField, restored_of_notMem a₀ ε hiT, ha₀W i hi]; ring
    rw [h1]
    linarith [hm i (hWs hi)]
  · -- the mean over the fields
    obtain ⟨hl1, hld⟩ := hl i hi
    have hcube : openCube i (l i / 2) ⊆ closedCube z (2 * n) := fun y hy => by
      have h1 := dist_lt_of_mem_openCube hy
      have h2 := mem_closedCube.mp (hW hi)
      have h3 := dist_triangle y i z
      have h4 : ((l i / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : l i / 2 ≤ n)
      refine mem_closedCube.mpr ?_
      push_cast
      linarith
    refine hs ν hsymm hint hvar ε (l i) hl1 ?_ Λ P (restored a₀ ε T) m i η τ (hcube.trans hΛ) (hlP i hi)
      (hrest T) (fun x hx => hm x (hcube hx)) (hlτ i hi)
    rw [← chi_eq β hl1]
    exact (mul_le_mul_of_nonneg_left (chi_mono hβ hld) (sq_nonneg _)).trans hε
  · -- the covariance
    refine abs_boxPin_cov_block_le hA hn hΛ hP (hW hi) _ m (fun x hx => ?_) η hF hdep
    have hxT : x ∉ T := fun h => hx (hWs (hT h))
    simp only [mixedField, restored_of_notMem a₀ ε hxT, ha₀o x hx, zero_mul, add_zero]

end Block

end RandomFieldIsing
