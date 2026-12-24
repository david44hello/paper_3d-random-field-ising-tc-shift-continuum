-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Kernel.Approx

/-!
# The zero-field kernels with a factor `c^|S|`

The approximation by step kernels holds for `c^|S| κ(S)` with every constant `c ≥ 1`, because the sums over the sets with `n`
sites decrease faster than every geometric series.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RandomFieldIsing

/-- The bounds for a kernel with the factor `c^|S|`. -/
theorem KernelBounds.pow_mul {L : ℕ} {p C c : ℝ} (hp : 0 < p) (hC : 1 ≤ C) (hc : 1 ≤ c) {κ : ℝ → Finset Site → ℝ}
    (h : KernelBounds L p C κ) : KernelBounds L p (C * c ^ p * c ^ (4 / 3 : ℝ)) fun R S => c ^ S.card * κ R S := by
  have hC0 : 0 < C := by linarith
  have hc0 : 0 < c := by linarith
  have h1 : 1 ≤ c ^ p := Real.one_le_rpow hc hp.le
  have h2 : 1 ≤ c ^ (4 / 3 : ℝ) := Real.one_le_rpow hc (by norm_num)
  have hCle : C ≤ C * c ^ p * c ^ (4 / 3 : ℝ) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right hC0.le (one_le_mul_of_one_le_of_one_le h1 h2)
  refine ⟨fun R hR S => mul_nonneg (by positivity) (h.nonneg R hR S), fun R hR t ht n => ?_, fun R hR n => ?_⟩
  · have hct : 1 ≤ c * t := one_le_mul_of_one_le_of_one_le hc ht
    have h3 := h.first R hR (c * t) hct n
    have h4 : ∑ S ∈ (window L R).powersetCard n, c ^ S.card * κ R S = c ^ n * ∑ S ∈ (window L R).powersetCard n, κ R S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
    rw [h4]
    have h5 : (c * t) ^ (4 / 3 : ℝ) = c ^ (4 / 3 : ℝ) * t ^ (4 / 3 : ℝ) := Real.mul_rpow hc0.le (by linarith)
    have ht0 : 0 ≤ t ^ (4 / 3 : ℝ) := by positivity
    calc _ = (∑ S ∈ (window L R).powersetCard n, κ R S) * ((R ^ 3)⁻¹) ^ n * (c * t) ^ n := by rw [mul_pow]; ring
      _ ≤ C * Real.exp (C * (c * t) ^ (4 / 3 : ℝ)) := h3
      _ ≤ _ := by
          refine mul_le_mul hCle (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          rw [h5, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ ht0
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0.le h1) (by positivity)
  · have h3 := h.power R hR n
    have h4 : ∑ S ∈ (window L R).powersetCard n, (c ^ S.card * κ R S) ^ p
        = (c ^ p) ^ n * ∑ S ∈ (window L R).powersetCard n, κ R S ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Real.mul_rpow (by positivity) (h.nonneg R hR S), (Finset.mem_powersetCard.mp hS).2]
      congr 1
      rw [← Real.rpow_natCast c n, ← Real.rpow_mul hc0.le, mul_comm, Real.rpow_mul hc0.le, Real.rpow_natCast]
    have hn : 0 ≤ (n : ℝ) ^ ((p - 2) * n / 2) := by positivity
    calc _ = (c ^ p) ^ n * ((∑ S ∈ (window L R).powersetCard n, κ R S ^ p) * ((R ^ 3)⁻¹) ^ n) := by rw [h4]; ring
      _ ≤ (c ^ p) ^ n * (C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (c ^ p) ^ n * C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hn
          calc (c ^ p) ^ n * C ^ (n + 1) ≤ (c ^ p) ^ (n + 1) * C ^ (n + 1) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (Nat.le_succ n)) (by positivity)
            _ = (C * c ^ p) ^ (n + 1) := by rw [mul_pow]; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) h2) _

/-- **The zero-field kernels `b^|S| ⟨σ_S⟩` with a factor `c^|S|` are close to step kernels.** -/
theorem stepApprox_pow_mul {β Δ e K : ℝ} (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) {y : Fin 2 → Fin 3 → ℝ}
    (hy : y 0 ≠ y 1) (L : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    StepApprox L fun R S => c ^ S.card * markKernel β (bOf β R) (markSites y R) ∅ S := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hc0 : 0 < c := by linarith
  obtain ⟨p, hp, hbounds⟩ := exists_kernelBounds hA hpair hratio
  obtain ⟨C₀, hC₀⟩ := exists_markPair_le hβ hpair hratio hy
  obtain ⟨C', hC', hker'⟩ := hbounds L (markSites y) _ hC₀ ∅
  have hker := hker'.pow_mul (by linarith) hC' hc
  have hC1 : 1 ≤ C' * c ^ p * c ^ (4 / 3 : ℝ) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC' (Real.one_le_rpow hc (by linarith))) (Real.one_le_rpow hc (by norm_num))
  refine stepApprox_of_limits (U := Finset.univ.image y) hp (fun j η δ hη hδ => ?_) (power_of_bounds hker) fun δ hδ => tail_of_bounds hp hC1 hker hδ
  obtain ⟨m₀, hm₀, h⟩ := markKernel_close hy (exists_scaledCorr_limit hβ hplus hpair hratio hmom) ∅ L j hη
    (show 0 < δ / c ^ j by positivity)
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  obtain ⟨d, hd⟩ := h m hm
  refine ⟨fun T => c ^ j * d T, hd.mono fun R hR S hS hcard hinj hsep => ?_⟩
  have h1 := hR S hS hcard hinj hsep
  rw [hcard, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < c ^ j)]
  rw [le_div_iff₀ (by positivity)] at h1
  linarith

/-- The factor `c^|S|` can be taken out of a step kernel. -/
theorem stepKernel_div_pow {L m : ℕ} {c : ℝ} (hc : c ≠ 0) (d : Finset Site → ℝ) (R : ℝ) (S : Finset Site) :
    c ^ S.card * stepKernel L m (fun T => d T / c ^ T.card) R S = stepKernel L m d R S := by
  classical
  rw [stepKernel, stepKernel]
  split_ifs with h
  · rw [Finset.card_image_of_injOn h.1, mul_div_cancel₀ _ (pow_ne_zero _ hc)]
  · rw [mul_zero]

end RandomFieldIsing
