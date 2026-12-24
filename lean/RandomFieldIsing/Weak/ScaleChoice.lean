-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Patches

/-!
# The choice of the scales: inequalities between averages
-/

@[expose] public section

open Filter Topology Finset

namespace RandomFieldIsing

variable {β ε K : ℝ}

section Scales

variable (hβ : 0 ≤ β) (hA : AvgBounds β ε K)

include hβ hA

/-- The averages at the scales `H ^ i d`. -/
theorem sqrt_avg_scale_le {H d : ℕ} (hH : 2 ≤ H) (hd : 1 ≤ d) (i : ℕ) :
    √(avg β d) ≤ K * (H : ℝ) ^ i * √(avg β (H ^ i * d)) := by
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  have hH0 : (0 : ℝ) < H := by positivity
  have hle : d ≤ H ^ i * d := Nat.le_mul_of_pos_left d (by positivity)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hAi := avg_pos hβ (hd.trans hle)
  have hg := hA.growth d (H ^ i * d) hd hle
  have hq : ((H ^ i * d : ℕ) : ℝ) / d = (H : ℝ) ^ i := by push_cast; field_simp
  have hq1 : (1 : ℝ) ≤ (H : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ H))
  rw [hq] at hg
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hAi.le]
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ hAi.le)
  calc K * ((H : ℝ) ^ i) ^ (3 / 2 : ℝ) ≤ K * ((H : ℝ) ^ i) ^ (2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hK.le
        exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    _ = K * ((H : ℝ) ^ i) ^ 2 := by norm_cast
    _ ≤ K ^ 2 * ((H : ℝ) ^ i) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = _ := by ring

/-- The sum of the weights of the scales. -/
theorem sum_scale_weights_le {H d : ℕ} (hH : 2 ≤ H) (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδH : δ * (H : ℝ) ^ 2 ≤ 1 / 2) (j : ℕ) :
    ∑ i ∈ range j, δ ^ i * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d))))
      ≤ 48 * K / ((d : ℝ) ^ 2 * √(avg β d)) := by
  have hK := hA.K_pos hβ
  have hH0 : (0 : ℝ) < H := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hAd := avg_pos hβ hd
  have hs := Real.sqrt_pos.mpr hAd
  have hterm : ∀ i ∈ range j, δ ^ i * (24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d))))
      ≤ 24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * (1 / 2) ^ i := by
    intro i _
    have hAi := avg_pos hβ (hd.trans (Nat.le_mul_of_pos_left d (by positivity : 0 < H ^ i)))
    have hsi := Real.sqrt_pos.mpr hAi
    have h1 := sqrt_avg_scale_le hβ hA hH hd i
    have h2 : 24 * ((H ^ i * d : ℕ) : ℝ) / (d ^ 3 * √(avg β (H ^ i * d)))
        ≤ 24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * ((H : ℝ) ^ 2) ^ i := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have h3 : (24 * ((H : ℝ) ^ i * d)) * (d ^ 2 * √(avg β d))
          ≤ (24 * ((H : ℝ) ^ i * d)) * (d ^ 2 * (K * (H : ℝ) ^ i * √(avg β (H ^ i * d)))) := by
        gcongr
      refine h3.trans (le_of_eq ?_)
      rw [← pow_mul, mul_comm 2 i, pow_mul]
      ring
    calc _ ≤ δ ^ i * (24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * ((H : ℝ) ^ 2) ^ i) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ i)
      _ = 24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * (δ * (H : ℝ) ^ 2) ^ i := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ i ∈ range j, (1 / 2 : ℝ) ^ i ≤ 2 := by
    have := Summable.sum_le_tsum (range j) (fun i _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num), (by norm_num : (1 - 1 / 2 : ℝ)⁻¹ = 2)]
      at this
  calc _ ≤ 24 * K / ((d : ℝ) ^ 2 * √(avg β d)) * 2 := by gcongr
    _ = _ := by ring

/-- The number of patches of one shell between `3 L` and `4 L`. -/
theorem card_shellKeys_le' {x : Site} {L d v : ℕ} (hd : 1 ≤ d) (hdL : d ≤ L) (h3 : 3 * L ≤ v)
    (h4 : v ≤ 4 * L) : ((shellKeys x d v).card : ℝ) ≤ (16 * L / d) ^ 3 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine (card_shellKeys_le hd (by omega)).trans ?_
  have : (v : ℝ) ≤ 4 * L := by exact_mod_cast h4
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by linarith) hd0.le) 3

/-- The decay of the averages between two scales. -/
theorem avg_mul_le {r L : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) :
    avg β L * L ≤ K * r * avg β r * ((r : ℝ) / L) ^ ε := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hr.trans hrL
  have h1 := hA.decay r L hr hrL
  rw [Real.rpow_add (by positivity), Real.rpow_one] at h1
  calc avg β L * L ≤ K * ((r : ℝ) / L * ((r : ℝ) / L) ^ ε) * avg β r * L :=
        mul_le_mul_of_nonneg_right h1 hL0.le
    _ = _ := by field_simp

/-- The averages at the three scales `d ≤ N ≤ L` with `L = Q ^ m N` and `N ≤ 2 Q d`. -/
theorem three_scales_le {Q : ℝ} (hQ : 1 ≤ Q) {m d N L : ℕ} (hm : 2 ≤ m * ε) (hd : 1 ≤ d)
    (hdN : d * Q ≤ N) (hNd : N ≤ 2 * Q * d) (hL : (L : ℝ) = Q ^ m * N) :
    avg β L * L * ((N : ℝ) ^ 3 * avg β N)
      ≤ (2 * K ^ 2 * (Q⁻¹) ^ ε * (avg β d * d ^ 2)) ^ 2 := by
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  have hε := hA.eps_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ0 : 0 < Q := by linarith
  have hdN' : d ≤ N := by
    have : (d : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hN : 1 ≤ N := hd.trans hdN'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNL : N ≤ L := by
    have h1 : (1 : ℝ) ≤ Q ^ m := one_le_pow₀ hQ
    have : (N : ℝ) ≤ L := by rw [hL]; nlinarith
    exact_mod_cast this
  have hAd := avg_pos hβ hd
  have hAN := avg_pos hβ hN
  have hAL := avg_pos hβ (hN.trans hNL)
  set ρ : ℝ := (Q⁻¹) ^ ε with hρ
  have hρ0 : 0 < ρ := by positivity
  have h1 := avg_mul_le hβ hA hN hNL
  have h2 := avg_mul_le hβ hA hd hdN'
  have h3 : ((N : ℝ) / L) ^ ε ≤ (Q⁻¹) ^ 2 := by
    have : (N : ℝ) / L = (Q⁻¹) ^ m := by rw [hL, inv_pow]; field_simp
    rw [this, ← Real.rpow_natCast (Q⁻¹) m, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (Q⁻¹) 2]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (inv_le_one_of_one_le₀ hQ)
      (by push_cast; exact hm)
  have h4 : ((d : ℝ) / N) ^ ε ≤ ρ := by
    refine Real.rpow_le_rpow (by positivity) ?_ hε.le
    rw [div_le_iff₀ hN0, inv_mul_eq_div, le_div_iff₀ hQ0]
    exact hdN
  have h5 : avg β L * L ≤ K * N * avg β N * (Q⁻¹) ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h6 : avg β N * N ≤ K * d * avg β d * ρ :=
    h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h7 : (N : ℝ) * Q⁻¹ ≤ 2 * d := by
    rw [← div_eq_mul_inv, div_le_iff₀ hQ0]; linarith
  calc avg β L * L * ((N : ℝ) ^ 3 * avg β N)
      ≤ K * N * avg β N * (Q⁻¹) ^ 2 * ((N : ℝ) ^ 3 * avg β N) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = K * (avg β N * N) ^ 2 * (N * Q⁻¹) ^ 2 := by ring
    _ ≤ K * (K * d * avg β d * ρ) ^ 2 * (2 * d) ^ 2 := by gcongr
    _ = K ^ 3 * (2 * ρ * (avg β d * d ^ 2)) ^ 2 := by ring
    _ ≤ K ^ 4 * (2 * ρ * (avg β d * d ^ 2)) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ hK1 (by norm_num)
    _ = _ := by ring

/-- The ranges at the last scale. -/
theorem last_scale_le {Q δ : ℝ} {H s s₀ j J m d N L : ℕ} (hH0 : (0 : ℝ) < H)
    (hQ : Q = (H : ℝ) ^ s) (hJ : J = 3 * (m + 1) + 1) (hδ : δ = ((H : ℝ) ^ J)⁻¹)
    (hsj : s = s₀ + j) (hd1 : 1 ≤ d) (hdL : d ≤ L) (hNd : (N : ℝ) ≤ 2 * Q * d)
    (hLreal : (L : ℝ) = Q ^ m * N) :
    √(avg β L / avg β d) * ((L + 1) * (16 * (L : ℝ) / d) ^ 3 * δ ^ j / (L + 1))
      ≤ K * 32 ^ 3 * (H : ℝ) ^ (J * s₀) * ((H : ℝ)⁻¹) ^ s := by
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hAd := avg_pos hβ hd1
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have h1 : √(avg β L / avg β d) ≤ K := by
    refine Real.sqrt_le_iff.mpr ⟨hK.le, ?_⟩
    rw [div_le_iff₀ hAd]
    exact (hA.avg_le hβ hd1 hdL).trans (mul_le_mul_of_nonneg_right (by nlinarith) hAd.le)
  have h2 : (16 * (L : ℝ) / d) ≤ 32 * Q ^ (m + 1) := by
    rw [div_le_iff₀ hd0, hLreal]
    calc 16 * (Q ^ m * N) ≤ 16 * (Q ^ m * (2 * Q * d)) := by gcongr
      _ = _ := by ring
  have h3 : (L + 1) * (16 * (L : ℝ) / d) ^ 3 * δ ^ j / (L + 1) = (16 * (L : ℝ) / d) ^ 3 * δ ^ j := by
    have : (L : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have h4 : (32 * Q ^ (m + 1)) ^ 3 * δ ^ j = 32 ^ 3 * (H : ℝ) ^ (J * s₀) * ((H : ℝ)⁻¹) ^ s := by
    have e1 : (Q ^ (m + 1)) ^ 3 = (H : ℝ) ^ (s * (3 * (m + 1))) := by
      rw [hQ, ← pow_mul, ← pow_mul]; congr 1; ring
    have e2 : δ ^ j = ((H : ℝ) ^ (J * j))⁻¹ := by rw [hδ, inv_pow, ← pow_mul]
    have e3 : (H : ℝ) ^ (J * s₀) * (H : ℝ) ^ (J * j) = (H : ℝ) ^ (s * (3 * (m + 1))) * (H : ℝ) ^ s := by
      rw [← pow_add, ← pow_add]; congr 1; rw [hsj, hJ]; ring
    rw [mul_pow, e1, e2, inv_pow]
    field_simp
    linear_combination (-1 : ℝ) * e3
  rw [h3]
  calc √(avg β L / avg β d) * ((16 * (L : ℝ) / d) ^ 3 * δ ^ j)
      ≤ K * ((32 * Q ^ (m + 1)) ^ 3 * δ ^ j) := by gcongr
    _ = _ := by rw [h4]; ring

/-- The covariances at all scales. -/
theorem covariance_scales_le {Q M Θ : ℝ} (hQ1 : 1 ≤ Q) (hM : 0 ≤ M) (hΘ : 0 < Θ) {m d N L : ℕ}
    (hm : 2 ≤ m * ε) (hd1 : 1 ≤ d) (hN : 1 ≤ N) (hL1 : 1 ≤ L) (hdN : d * Q ≤ N)
    (hNd : (N : ℝ) ≤ 2 * Q * d) (hLreal : (L : ℝ) = Q ^ m * N) :
    √(avg β L / avg β d) * (M * (48 * K / ((d : ℝ) ^ 2 * √(avg β d)))
        * √(1331 * Θ * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))) / (L + 1))
      ≤ M * (48 * K) * √(1331 * Θ) * (2 * K ^ 2) * (Q⁻¹) ^ ε := by
  have hK := hA.K_pos hβ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hAd := avg_pos hβ hd1
  have hAN := avg_pos hβ hN
  have hAL := avg_pos hβ hL1
  have h1 := three_scales_le hβ hA hQ1 hm hd1 hdN hNd hLreal
  have hQ0 : 0 < Q := by linarith
  set ρ := (Q⁻¹) ^ ε with hρ
  have hρ0 : 0 < ρ := by positivity
  have h2 : √(avg β L * L * ((N : ℝ) ^ 3 * avg β N)) ≤ 2 * K ^ 2 * ρ * (avg β d * d ^ 2) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
  have h3 : √(avg β L / avg β d) * √((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))
      = √(avg β L * L * ((N : ℝ) ^ 3 * avg β N)) * L / √(avg β d) := by
    rw [← Real.sqrt_mul (by positivity), eq_div_iff (Real.sqrt_pos.mpr hAd).ne',
      ← Real.sqrt_mul (by positivity)]
    have : avg β L / avg β d * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N)) * avg β d
        = avg β L * L * ((N : ℝ) ^ 3 * avg β N) * (L : ℝ) ^ 2 := by field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hL0.le]
  have hsd := Real.sqrt_pos.mpr hAd
  have hsq : √(avg β d) * √(avg β d) = avg β d := Real.mul_self_sqrt hAd.le
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1331 * Θ), mul_div_assoc', div_le_iff₀ (by positivity)]
  calc √(avg β L / avg β d) * (M * (48 * K / ((d : ℝ) ^ 2 * √(avg β d)))
          * (√(1331 * Θ) * √((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))))
      = M * (48 * K) * √(1331 * Θ) * (√(avg β L / avg β d)
          * √((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N))) / ((d : ℝ) ^ 2 * √(avg β d)) := by ring
    _ = M * (48 * K) * √(1331 * Θ) * (√(avg β L * L * ((N : ℝ) ^ 3 * avg β N)) * L)
          / ((d : ℝ) ^ 2 * avg β d) := by
        rw [h3, (by rw [mul_assoc, hsq] : (d : ℝ) ^ 2 * avg β d
          = (d : ℝ) ^ 2 * √(avg β d) * √(avg β d))]
        field_simp
    _ ≤ M * (48 * K) * √(1331 * Θ) * (2 * K ^ 2 * ρ * (avg β d * d ^ 2) * L)
          / ((d : ℝ) ^ 2 * avg β d) := by gcongr
    _ = M * (48 * K) * √(1331 * Θ) * (2 * K ^ 2) * ρ * L := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Scales

end RandomFieldIsing
