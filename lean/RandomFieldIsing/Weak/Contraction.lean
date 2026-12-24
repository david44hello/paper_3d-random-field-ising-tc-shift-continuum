-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.MeanShell
public import RandomFieldIsing.Weak.Oscillation
public import RandomFieldIsing.Weak.Band
public import RandomFieldIsing.Lattice.Odds

/-!
# Contraction at the crossover scale

Paper, (13): in a weak random field with `ε² χ_N` between two positive constants there is a radius `L` between `N`
and a fixed multiple of `N` such that the mean range of an increasing function outside the cube of radius `8 L`
shrinks by a small factor times `√(A_L / A_u)` on sets in cubes of radius `u ≤ L`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β e K : ℝ}

/-- The field is weak at all scales `r` with `H ^ s₀ r ≤ N`. -/
theorem weak_scale_le (hA : CriticalBounds β e K) {ε Θ κ : ℝ} {N H s₀ r : ℕ} (hH1 : (1 : ℝ) < H)
    (hκ : 0 < κ) (hs₀ : K * Θ ≤ (H : ℝ) ^ s₀ * κ) (hN : 1 ≤ N) (hr1 : 1 ≤ r)
    (hrs : (H : ℝ) ^ s₀ * r ≤ N) (hw : ε ^ 2 * chi β N ≤ Θ) : ε ^ 2 * chi β r ≤ κ := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hAN := avg_pos hβ hN
  have hHs1 : (1 : ℝ) ≤ (H : ℝ) ^ s₀ := one_le_pow₀ hH1.le
  have hrN' : (r : ℝ) ≤ N := by nlinarith
  have hrN : r ≤ N := by exact_mod_cast hrN'
  have hg := hA.growth r N hr1 hrN
  have hq1 : 1 ≤ (N : ℝ) / r := by rw [le_div_iff₀ hr0, one_mul]; exact hrN'
  have hg2 : ((N : ℝ) / r) ^ (3 / 2 : ℝ) ≤ ((N : ℝ) / r) ^ 2 := by
    calc _ ≤ ((N : ℝ) / r) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ = _ := by norm_cast
  have h1 : chi β r ≤ K * (r / N) * chi β N := by
    rw [chi_eq β hr1, chi_eq β hN]
    calc (r : ℝ) ^ 3 * avg β r ≤ (r : ℝ) ^ 3 * (K * ((N : ℝ) / r) ^ 2 * avg β N) := by
          refine mul_le_mul_of_nonneg_left (hg.trans ?_) (by positivity)
          gcongr
      _ = _ := by field_simp
  calc ε ^ 2 * chi β r ≤ ε ^ 2 * (K * (r / N) * chi β N) := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    _ = K * (r / N) * (ε ^ 2 * chi β N) := by ring
    _ ≤ K * (r / N) * Θ := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = K * Θ * r / N := by ring
    _ ≤ κ := by
        rw [div_le_iff₀ hN0]
        calc K * Θ * r ≤ (H : ℝ) ^ s₀ * κ * r := mul_le_mul_of_nonneg_right hs₀ hr0.le
          _ = κ * ((H : ℝ) ^ s₀ * r) := by ring
          _ ≤ κ * N := mul_le_mul_of_nonneg_left hrs hκ.le

/-- The band estimate at the crossover scale. -/
theorem sum_meanCovar_cube_le (hA : CriticalBounds β e K) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c₀ θ ε : ℝ} (hc₀ : 0 < c₀) (hθ : 0 < θ) (hε : 0 < ε) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hw : θ ≤ ε ^ 2 * chi β N) {x : Site} {m a : Site → ℝ} {F : (Site → Bool) → ℝ} (hF : IsLocal F)
    (hmono : Monotone F)
    (hband : c₀ * ε * ∑ i ∈ closedCube x (5 * L), meanCovar β ν m a F (fun σ => spin (σ i))
      ≤ √(closedCube x (5 * L)).card * meanRange β ν m a (closedCube x (8 * L)) F) :
    ∑ i ∈ closedCube x (5 * L), meanCovar β ν m a F (fun σ => spin (σ i))
      ≤ √(1331 * (1 / (c₀ ^ 2 * θ)) * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N)))
        * meanRange β ν m a (closedCube x (8 * L)) F := by
  have hβ := hA.nonneg
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hD := meanRange_nonneg hβ hA.tendsto_plusMean ν m a (closedCube x (8 * L)) hF hmono
  rw [mul_comm (c₀ * ε), ← le_div_iff₀ (by positivity)] at hband
  refine hband.trans ?_
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) hD
  have hcard : ((closedCube x (5 * L)).card : ℝ) ≤ 1331 * (L : ℝ) ^ 3 := by
    rw [card_closedCube]
    push_cast
    calc (2 * (5 * (L : ℝ)) + 1) ^ 3 ≤ (11 * (L : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_le_iff₀ (by positivity)]
  rw [chi_eq β hN] at hw
  have h1 : 1331 * (L : ℝ) ^ 3 * θ ≤ 1331 * (L : ℝ) ^ 3 * (ε ^ 2 * ((N : ℝ) ^ 3 * avg β N)) :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  have h2 : 1331 * (1 / (c₀ ^ 2 * θ)) * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β N)) * (c₀ * ε) ^ 2
      = 1331 * (L : ℝ) ^ 3 * (ε ^ 2 * ((N : ℝ) ^ 3 * avg β N)) / θ := by field_simp
  rw [h2, le_div_iff₀ hθ]
  exact (mul_le_mul_of_nonneg_right hcard hθ.le).trans h1

/-- **The contraction** (paper, (13)) at the crossover scale. -/
theorem exists_weak_contraction (hA : CriticalBounds β e K) (hratio : AverageRatioBound (stateCorr β))
    (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {θ Θ : ℝ} (hθ : 0 < θ) (hΘ : 0 < Θ) {η : ℝ} (hη : 0 < η) :
    ∃ lam N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → ∃ L : ℕ, N ≤ L ∧ L ≤ lam * N ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → θ ≤ ε ^ 2 * chi β N → ε ^ 2 * chi β N ≤ Θ →
        ∀ (x : Site) (m a : Site → ℝ), (∀ y ∈ closedCube x (8 * L), m y = 0 ∧ a y = ε) →
          ∀ (u : ℕ) (B : Finset Site) (F : (Site → Bool) → ℝ), 1 ≤ u → u ≤ L →
          B ⊆ closedCube x u → IsLocal F → Monotone F →
          DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ →
          meanRange β ν m a B F
            ≤ η * √(avg β L / avg β u) * meanRange β ν m a (closedCube x (8 * L)) F := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hK := hA.K_pos hβ
  have hε := hA.eps_pos
  have hAv := hA.toAvgBounds
  obtain ⟨K₀, C, c, hK₀, hC, hc, hshell, hfar⟩ := exists_odds_bounds hAv hβ hodds
  obtain ⟨H, hH, hoscH⟩ := exists_weak_oscillation hA hratio hosc
  obtain ⟨c₀, hc₀, hband⟩ := exists_band hβ hplus ν (singleton_lt_one_of_symmetric ν hsymm hvar)
  set Θ' : ℝ := 1 / (c₀ ^ 2 * θ) with hΘ'
  have hΘ'0 : 0 < Θ' := by positivity
  set E := 2 * Real.exp c * Real.exp (C * K) * C with hE
  have hE0 : 0 < E := by positivity
  have hH1 : (1 : ℝ) < H := by exact_mod_cast (by omega : 1 < H)
  have hH0 : (0 : ℝ) < H := by linarith
  -- the exponents
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / e)
  rw [div_le_iff₀ hε] at hm
  set J := 3 * (m + 1) + 1 with hJ
  set δ : ℝ := ((H : ℝ) ^ J)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδH : δ * (H : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [hδ, inv_mul_le_iff₀ (by positivity)]
    have h1 : (H : ℝ) ^ 2 * 2 ≤ (H : ℝ) ^ 2 * H :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hH) (by positivity)
    have h2 : (H : ℝ) ^ 3 ≤ (H : ℝ) ^ J := pow_le_pow_right₀ hH1.le (by omega)
    nlinarith
  obtain ⟨M, κ, hM, hκ, hoscδ⟩ := hoscH δ hδ0
  -- the distance of the last scale from the crossover scale
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, K * Θ / κ ≤ (H : ℝ) ^ s₀ :=
    (pow_unbounded_of_one_lt (K * Θ / κ) hH1).imp fun _ h => h.le
  rw [div_le_iff₀ hκ] at hs₀
  -- the number of scales
  set G₁ : ℝ := E * (K * 32 ^ 3 * (H : ℝ) ^ (J * s₀)) with hG₁
  set G₂ : ℝ := E * (M * (48 * K) * √(1331 * Θ') * (2 * K ^ 2)) with hG₂
  have hlim : Tendsto (fun s : ℕ => G₁ * ((H : ℝ)⁻¹) ^ s + G₂ * (((H : ℝ)⁻¹) ^ e) ^ s) atTop
      (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hH0.le)
      (inv_lt_one_of_one_lt₀ hH1)).const_mul G₁
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (inv_nonneg.mpr hH0.le) e)
      (Real.rpow_lt_one (inv_nonneg.mpr hH0.le) (inv_lt_one_of_one_lt₀ hH1) hε)).const_mul G₂
    simpa using h1.add h2
  obtain ⟨s, hsη, hss₀, hsK⟩ := ((hlim.eventually_le_const hη).and
    ((eventually_ge_atTop s₀).and
      ((tendsto_pow_atTop_atTop_of_one_lt hH1).eventually_gt_atTop K₀))).exists
  set N₁ := H ^ s with hN₁
  have hN₁0 : 0 < N₁ := by positivity
  refine ⟨H ^ (s * m), N₁, hN₁0, fun N hlargeN => ?_⟩
  have hN : 1 ≤ N := hN₁0.trans_le hlargeN
  set Q : ℝ := (H : ℝ) ^ s with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hH1.le
  have hQN : (N₁ : ℝ) = Q := by rw [hN₁, hQ]; push_cast; rfl
  set L := H ^ (s * m) * N with hL
  set d := N / N₁ with hd
  have hd1 : 1 ≤ d := (Nat.one_le_div_iff hN₁0).mpr hlargeN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdN : (d : ℝ) * Q ≤ N := by
    rw [← hQN]; exact_mod_cast Nat.div_mul_le_self N N₁
  have hNd : (N : ℝ) ≤ 2 * Q * d := by
    have h1 : N < N₁ * (d + 1) := Nat.lt_mul_div_succ N hN₁0
    have h2 : (N : ℝ) < Q * (d + 1) := by rw [← hQN]; exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    nlinarith
  have hLreal : (L : ℝ) = Q ^ m * N := by rw [hL, hQ, ← pow_mul]; push_cast; rfl
  have hNL : N ≤ L := Nat.le_mul_of_pos_left N (by positivity)
  have hL1 : 1 ≤ L := hN.trans hNL
  have hNL' : (N : ℝ) ≤ L := by exact_mod_cast hNL
  refine ⟨L, hNL, le_rfl, fun ε hε0 hε1 hlow hup x m' a hfield u B F hu huL hB hF hmono hdep => ?_⟩
  set j := s - s₀ with hj
  -- the scales up to `j` stay below `N / H ^ s₀`
  have hscale : ∀ i ≤ j, H ^ s₀ * (H ^ i * d) ≤ N := fun i hi => by
    calc H ^ s₀ * (H ^ i * d) = H ^ (s₀ + i) * d := by rw [pow_add]; ring
      _ ≤ N₁ * d := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ N := Nat.mul_div_le N N₁
  have hjL : H ^ j * d ≤ L :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans ((hscale j le_rfl).trans hNL)
  have hdL : d ≤ L := (Nat.div_le_self N N₁).trans hNL
  have hsmall : ∀ i < j, ε ^ 2 * chi β (H ^ (i + 1) * d) ≤ κ := by
    intro i hi
    exact weak_scale_le hA hH1 hκ hs₀ hN
      (hd1.trans (Nat.le_mul_of_pos_left d (by positivity)))
      (by exact_mod_cast hscale (i + 1) (by omega)) hup
  have h58 : closedCube x (5 * L) ⊆ closedCube x (8 * L) := closedCube_mono x (by omega)
  have hY := sum_meanCovar_cube_le hA hc₀ hθ hε0 hN hL1 hlow hF hmono
    (hband ε hε0 hε1 (closedCube x (5 * L)) (closedCube x (8 * L)) m' a F h58
      (fun y hy => hfield y (h58 hy)) hF hmono)
  have hX := sum_patch_meanRanges_le hβ hplus hAv ν hH hδ0.le hM hδH
    (fun z d hd hsm m a hf F hF hm hdep => hoscδ ν hsymm hint hvar ε z d hd hsm m a hf F hF hm hdep)
    hd1 hjL hsmall x m' a hfield hF hmono hdep hY
  have hK₀d : K₀ * d < L := by
    calc K₀ * d < Q * d := mul_lt_mul_of_pos_right hsK hd0
      _ = d * Q := mul_comm _ _
      _ ≤ N := hdN
      _ ≤ L := hNL'
  refine (meanRange_le_average hβ hplus hAv ν hC hshell hfar m' a hu huL hd1 hK₀d hdL hB hF hmono hdep
    hX).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans ?_ hsη)
    (Real.sqrt_nonneg _)) (meanRange_nonneg hβ hplus ν m' a _ hF hmono)
  rw [← hE, hG₁, hG₂, mul_assoc E, mul_assoc E, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hE0.le
  rw [add_div, mul_add]
  have hρ : (Q⁻¹) ^ e = (((H : ℝ)⁻¹) ^ e) ^ s := by
    rw [hQ, ← inv_pow, ← Real.rpow_natCast ((H : ℝ)⁻¹) s, ← Real.rpow_mul (by positivity),
      mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [← hρ]
  exact add_le_add (last_scale_le hβ hAv hH0 hQ hJ hδ (by omega) hd1 hdL hNd hLreal)
    (covariance_scales_le hβ hAv hQ1 hM hΘ'0 hm hd1 hN hL1 hdN hNd hLreal)

end RandomFieldIsing
