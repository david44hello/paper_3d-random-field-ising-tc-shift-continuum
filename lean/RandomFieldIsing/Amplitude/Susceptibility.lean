-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.KernelDecay
public import RandomFieldIsing.Amplitude.Translate

/-!
# The limits of the susceptibilities and of the second moments

The scaled kernels at `⌊R y⌋` have limits for every `y ≠ 0`, the same for all symmetric laws of variance one, and the bounds
of `KernelDecay.lean`.  So their sums over the lattice, divided by `R³`, converge, with and without the weight `|x|² / R²`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

variable {β Δ e K : ℝ}

/-- What is shown for each of the two kernels `κ ν R x`: a nonnegative limit function `k`, the same for all laws. -/
def HasKernelLimit (κ : Measure ℝ → ℝ → Site → ℝ) (k : (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ y, 0 ≤ k y) ∧ (Integrable fun y => (∑ i, y i ^ 2) * k y) ∧ ∀ ν : Measure ℝ, IsNoiseLaw ν →
    (∀ᶠ R : ℝ in atTop, Summable (κ ν R) ∧ Summable fun x => (∑ i, (x i : ℝ) ^ 2) * κ ν R x) ∧
      Tendsto (fun R : ℝ => (R ^ 3)⁻¹ * ∑' x, κ ν R x) atTop (𝓝 (∫ y, k y)) ∧
      Tendsto (fun R : ℝ => (R ^ 3)⁻¹ * ((R ^ 2)⁻¹ * ∑' x, (∑ i, (x i : ℝ) ^ 2) * κ ν R x)) atTop
        (𝓝 (∫ y, (∑ i, y i ^ 2) * k y))

/-- The limits at the points `y ≠ 0` and the uniform bounds give the limits of the sums. -/
theorem exists_hasKernelLimit {κ : Measure ℝ → ℝ → Site → ℝ}
    (hlim : ∀ y : Fin 3 → ℝ, y ≠ 0 → ∃ ℓ : ℝ, ∀ ν, IsNoiseLaw ν → Tendsto (fun R => κ ν R (cellSite R y)) atTop (𝓝 ℓ))
    (hnn : ∀ ν, IsNoiseLaw ν → ∀ᶠ R : ℝ in atTop, ∀ x, 0 ≤ κ ν R x)
    (hbound : ∀ ν, IsNoiseLaw ν → ∃ q c C : ℝ, 0 < q ∧ q < 3 / 2 ∧ 0 < c ∧ 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ x,
      |κ ν R x| ≤ C * kernelShape q c R x) : ∃ k : (Fin 3 → ℝ) → ℝ, HasKernelLimit κ k := by
  classical
  obtain ⟨ν₀, hν₀⟩ := exists_noiseLaw
  choose ℓ hℓ using hlim
  set k : (Fin 3 → ℝ) → ℝ := fun y => if hy : y ≠ 0 then ℓ y hy else 0 with hk
  have hkl : ∀ ν, IsNoiseLaw ν → ∀ y : Fin 3 → ℝ, y ≠ 0 → Tendsto (fun R => κ ν R (cellSite R y)) atTop (𝓝 (k y)) :=
    fun ν hν y hy => by
      simp only [hk, dif_pos hy]
      exact hℓ y hy ν hν
  have hall : ∀ ν, IsNoiseLaw ν →
      (∀ᶠ R : ℝ in atTop, Summable (κ ν R) ∧ Summable fun x => (∑ i, (x i : ℝ) ^ 2) * κ ν R x) ∧
      Tendsto (fun R : ℝ => (R ^ 3)⁻¹ * ∑' x, κ ν R x) atTop (𝓝 (∫ y, k y)) ∧
      Tendsto (fun R : ℝ => (R ^ 3)⁻¹ * ((R ^ 2)⁻¹ * ∑' x, (∑ i, (x i : ℝ) ^ 2) * κ ν R x)) atTop
        (𝓝 (∫ y, (∑ i, y i ^ 2) * k y)) ∧ Integrable fun y => (∑ i, y i ^ 2) * k y := fun ν hν => by
    obtain ⟨q, c, C, hq0, hq, hc, hC, hb⟩ := hbound ν hν
    exact tendsto_cell_sums (K := κ ν) (k := k) hC hq0 hq hc hb (hkl ν hν)
  refine ⟨k, fun y => ?_, (hall ν₀ hν₀).2.2.2, fun ν hν => ⟨(hall ν hν).1, (hall ν hν).2.1, (hall ν hν).2.2.1⟩⟩
  by_cases hy : y ≠ 0
  · exact ge_of_tendsto (hkl ν₀ hν₀ y hy) ((hnn ν₀ hν₀).mono fun R hR => hR _)
  · simp only [hk, dif_neg hy, le_refl]

/-- **The connected kernel.** -/
theorem exists_connected_kernel (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) (hodds : ConditionalOdds β (avg β))
    (hosc : OscillationBound β (avg β)) : ∃ k : (Fin 3 → ℝ) → ℝ, HasKernelLimit (scaledConnected β) k := by
  refine exists_hasKernelLimit (fun y hy => exists_covar_limit hA hpair hratio hmom hodds hosc hy) (fun ν hν => ?_) fun ν hν => ?_
  · obtain ⟨q, c, C, -, -, -, -, h⟩ := exists_connected_bound hA hpair hratio hodds hosc hν
    exact h.mono fun R hR x => (hR x).1
  · obtain ⟨q, c, C, hq0, hq, hc, hC, h⟩ := exists_connected_bound hA hpair hratio hodds hosc hν
    exact ⟨q, c, C, hq0, hq, hc, hC, h.mono fun R hR x => by rw [abs_of_nonneg (hR x).1]; exact (hR x).2⟩

/-- The disconnected kernel is not negative. -/
theorem scaledDisconnected_nonneg (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {ν : Measure ℝ}
    (hν : IsNoiseLaw ν) {R : ℝ} (hR : 0 ≤ R) (x : Site) : 0 ≤ scaledDisconnected β ν R x := by
  haveI := hν.prob
  have h1 : ∀ g : Site → ℝ, (bOf β R * siteMean β (fun z => strength β R * g z) 0)
      * (bOf β R * siteMean β (fun z => strength β R * g z) x)
      = bOf β R ^ 2 * (siteMean β (fun z => strength β R * g z) 0 * siteMean β (fun z => strength β R * g z) x) := fun g => by ring
  rw [scaledDisconnected]
  simp only [h1]
  rw [integral_const_mul]
  exact mul_nonneg (sq_nonneg _) (integral_siteMean_mul_nonneg hβ hplus ν hν.symm (strength_nonneg β hR) 0 x)

/-- **The disconnected kernel.** -/
theorem exists_disconnected_kernel (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) (hodds : ConditionalOdds β (avg β))
    (hosc : OscillationBound β (avg β)) : ∃ k : (Fin 3 → ℝ) → ℝ, HasKernelLimit (scaledDisconnected β) k := by
  refine exists_hasKernelLimit (fun y hy => ?_) (fun ν hν => ?_) fun ν hν => ?_
  · set z : Fin 2 → Fin 3 → ℝ := ![0, y] with hz
    have hz01 : z 0 ≠ z 1 := fun h => hy h.symm
    have hz0 : ∀ R, markSites z R 0 = 0 := fun R => funext fun k => by simp [markSites, hz]
    have hz1 : ∀ R, markSites z R 1 = cellSite R y := fun R => rfl
    obtain ⟨ℓ, hℓ⟩ := exists_product_limit hA hpair hratio hmom hodds hosc hz01 0 1
    simp only [hz0, hz1] at hℓ
    exact ⟨ℓ, hℓ⟩
  · exact (eventually_ge_atTop 0).mono fun R hR x => scaledDisconnected_nonneg hA.nonneg hA.tendsto_plusMean hν hR x
  · obtain ⟨c, C, hc, hC, h⟩ := exists_disconnected_bound hA hpair hratio hodds hosc hν
    refine ⟨1, c, C, one_pos, by norm_num, hc, hC, ?_⟩
    filter_upwards [h, eventually_gt_atTop 0] with R hR hR0 x
    refine (hR x).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_shape hR0 x)

/-- **The local overlap** `b_R² E[⟨σ_0⟩²]` converges, and the limit does not depend on the law. -/
theorem exists_overlap_limit (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) (hodds : ConditionalOdds β (avg β))
    (hosc : OscillationBound β (avg β)) :
    ∃ q : ℝ, ∀ ν : Measure ℝ, IsNoiseLaw ν → Tendsto (fun R => scaledDisconnected β ν R 0) atTop (𝓝 q) := by
  set z : Fin 2 → Fin 3 → ℝ := ![0, fun _ => 1] with hz
  have hz01 : z 0 ≠ z 1 := fun h => by
    have h1 := congrFun h 0
    simp [hz] at h1
  have hz0 : ∀ R, markSites z R 0 = 0 := fun R => funext fun k => by simp [markSites, hz]
  obtain ⟨ℓ, hℓ⟩ := exists_product_limit hA hpair hratio hmom hodds hosc hz01 0 0
  simp only [hz0] at hℓ
  exact ⟨ℓ, hℓ⟩

end RandomFieldIsing
