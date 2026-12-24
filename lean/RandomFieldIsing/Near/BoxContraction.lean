-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.BoxLemma22
public import RandomFieldIsing.Near.BoxShell
public import RandomFieldIsing.Near.NearOdds
public import RandomFieldIsing.Weak.Contraction

/-!
# Contraction at the crossover scale, at a coupling `β₀ + s`

In a weak random field with `ε² χ_N` between two positive constants, and with `s χ_N` small, there is a radius `L` between
`N` and a fixed multiple of `N` such that in every box the mean range of an increasing function outside the cube of radius
`8 L` over the cube of radius `L` is a small multiple of its mean range over the cube of radius `8 L`.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

variable {β₀ e K : ℝ}

/-- The band estimate at the crossover scale, for a sum `S` and a range `D`. -/
theorem sum_le_of_band (hβ₀ : 0 ≤ β₀) {c₀ θ ε S D : ℝ} (hc₀ : 0 < c₀) (hθ : 0 < θ) (hε : 0 < ε) (hD : 0 ≤ D)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hw : θ ≤ ε ^ 2 * chi β₀ N) (x : Site)
    (hband : c₀ * ε * S ≤ √(closedCube x (5 * L)).card * D) :
    S ≤ √(1331 * (1 / (c₀ ^ 2 * θ)) * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β₀ N))) * D := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hAN := avg_pos hβ₀ hN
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
  rw [chi_eq β₀ hN] at hw
  have h1 : 1331 * (L : ℝ) ^ 3 * θ ≤ 1331 * (L : ℝ) ^ 3 * (ε ^ 2 * ((N : ℝ) ^ 3 * avg β₀ N)) :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  have h2 : 1331 * (1 / (c₀ ^ 2 * θ)) * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β₀ N)) * (c₀ * ε) ^ 2
      = 1331 * (L : ℝ) ^ 3 * (ε ^ 2 * ((N : ℝ) ^ 3 * avg β₀ N)) / θ := by field_simp
  rw [h2, le_div_iff₀ hθ]
  exact (mul_le_mul_of_nonneg_right hcard hθ.le).trans h1

/-- The susceptibility at a fixed multiple of the scale `N`. -/
theorem chi_le_of_le_mul (hA : CriticalBounds β₀ e K) {N L q : ℕ} (hN : 1 ≤ N) (hNL : N ≤ L) (hL : L ≤ q * N) :
    chi β₀ L ≤ (q : ℝ) ^ 3 * K * chi β₀ N := by
  have hβ₀ := hA.nonneg
  have hL' : (L : ℝ) ≤ q * N := by exact_mod_cast hL
  have hAN := avg_pos hβ₀ hN
  have hK := hA.K_pos hβ₀
  rw [chi_eq β₀ (hN.trans hNL), chi_eq β₀ hN]
  calc (L : ℝ) ^ 3 * avg β₀ L ≤ ((q : ℝ) * N) ^ 3 * (K * avg β₀ N) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg L) hL' 3) (hA.avg_le hβ₀ hN hNL)
          (avg_pos hβ₀ (hN.trans hNL)).le (by positivity)
    _ = _ := by ring

/-- What a small shift `s` of the coupling means at the scales `3 L` and `L`, for `L ≤ l N` and `L ≤ q d`. -/
theorem shift_bounds (hA : CriticalBounds β₀ e K) {N L d q l : ℕ} {lam₁ s P : ℝ} (hP : P = ((3 * l : ℕ) : ℝ) ^ 3 * K)
    (hl : 0 < l) (hq : 0 < q) (hN : 1 ≤ N) (hNL : N ≤ L) (hL : L ≤ l * N) (hd1 : 1 ≤ d) (hdL : d ≤ L) (hLq : L ≤ q * d)
    (hs : 0 ≤ s) (hsκ : s * chi β₀ N ≤ min 1 (min (lam₁ / P) (1 / (K * q) / P))) :
    s ≤ 1 ∧ s * chi β₀ N ≤ 1 ∧ s * chi β₀ (3 * L) ≤ lam₁ ∧ s * chi β₀ L ≤ √(avg β₀ L / avg β₀ d) := by
  have hβ₀ := hA.nonneg
  have hK := hA.K_pos hβ₀
  have hP0 : 0 < P := by rw [hP]; positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hAd := avg_pos hβ₀ hd1
  have hAL := avg_pos hβ₀ (hN.trans hNL)
  have h1 := hsκ.trans (min_le_left _ _)
  have h2 := mul_le_mul_of_nonneg_left (hsκ.trans ((min_le_right _ _).trans (min_le_left _ _))) hP0.le
  have h3 := mul_le_mul_of_nonneg_left (hsκ.trans ((min_le_right _ _).trans (min_le_right _ _))) hP0.le
  rw [mul_div_cancel₀ _ hP0.ne'] at h2 h3
  have h4 : s * chi β₀ (3 * L) ≤ P * (s * chi β₀ N) := by
    have h5 := chi_le_of_le_mul hA hN (by omega : N ≤ 3 * L) (q := 3 * l) (by rw [mul_assoc]; omega)
    rw [← hP] at h5
    calc s * chi β₀ (3 * L) ≤ s * (P * chi β₀ N) := mul_le_mul_of_nonneg_left h5 hs
      _ = _ := by ring
  refine ⟨(le_mul_of_one_le_right hs (one_le_chi hβ₀ N)).trans h1, h1, h4.trans h2, ?_⟩
  have h6 : s * chi β₀ L ≤ s * chi β₀ (3 * L) := mul_le_mul_of_nonneg_left (chi_mono hβ₀ (by omega)) hs
  refine h6.trans (h4.trans (h3.trans ?_))
  rw [Real.sqrt_div hAL.le, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hAd), one_mul]
  have h7 := hA.sqrt_avg_le hd1 hdL hLq
  linarith

/-- The shell argument with all its inputs, before the choice of the constants. -/
theorem boxMeanRange_le_of_scales (hA : CriticalBounds β₀ e K) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {β C c c₀ θ Θ κ δ M ε w : ℝ} {H N L d j s₀ : ℕ} (hβ : 0 ≤ β) (hH : 2 ≤ H) (hC : 0 < C) (hc₀ : 0 < c₀) (hθ : 0 < θ)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hκ : 0 < κ) (hδH : δ * (H : ℝ) ^ 2 ≤ 1 / 2) (hε : 0 < ε) (hw : 0 ≤ w) (hN : 1 ≤ N)
    (hNL : N ≤ L) (hd1 : 1 ≤ d) (hdL : d ≤ L) (hs₀ : K * Θ ≤ (H : ℝ) ^ s₀ * κ)
    (hscale : ∀ i ≤ j, H ^ s₀ * (H ^ i * d) ≤ N) (hlow : θ ≤ ε ^ 2 * chi β₀ N) (hup : w * chi β₀ N ≤ Θ)
    {Λ : Finset Site} {x : Site} {m a : Site → ℝ} (hΛ : closedCube x (8 * L) ⊆ Λ) {F : (Site → Bool) → ℝ}
    (hmono : Monotone F) (hdep : DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ)
    (hshell : ∀ (v : ℕ) (z : Site) (T : Finset Site), 3 * L ≤ v → dist z x = v → T ⊆ closedCube z d →
      OddsBound β (closedCube x L) T (C * √(avg β₀ L / avg β₀ d)))
    (hfar : ∀ v : ℕ, 3 * L ≤ v → OddsBound β (closedCube x L) (sphere x v) c)
    (hband : c₀ * ε * ∑ i ∈ closedCube x (5 * L), boxMeanCovar β Λ ν m a F (fun σ => spin (σ i))
      ≤ √(closedCube x (5 * L)).card * boxMeanRange β Λ ν m a (closedCube x (8 * L)) F)
    (hosc : ∀ (z : Site) (d : ℕ), 1 ≤ d → w * chi β₀ (H * d) ≤ κ → closedCube z (H * d) ⊆ closedCube x (8 * L) →
      boxMeanRange β Λ ν m a (closedCube z d) F
        ≤ δ * boxMeanRange β Λ ν m a (closedCube z (H * d)) F
          + M * boxMeanCovar β Λ ν m a F (blockSpin (closedCube z d) (avg β₀ d))) :
    boxMeanRange β Λ ν m a (closedCube x L) F
      ≤ 2 * Real.exp c * Real.exp (C * K) * C * (√(avg β₀ L / avg β₀ d)
          * (((L + 1) * (16 * L / d) ^ 3 * δ ^ j + M * (48 * K / ((d : ℝ) ^ 2 * √(avg β₀ d)))
            * √(1331 * (1 / (c₀ ^ 2 * θ)) * ((L : ℝ) ^ 3 * ((N : ℝ) ^ 3 * avg β₀ N)))) / (L + 1)))
        * boxMeanRange β Λ ν m a (closedCube x (8 * L)) F := by
  have hβ₀ := hA.nonneg
  have hAv := hA.toAvgBounds
  have hH1 : (1 : ℝ) < H := by exact_mod_cast (by omega : 1 < H)
  have hL1 : 1 ≤ L := hN.trans hNL
  have hjL : H ^ j * d ≤ L :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans ((hscale j le_rfl).trans hNL)
  have hsmall : ∀ i < j, w * chi β₀ (H ^ (i + 1) * d) ≤ κ := by
    intro i hi
    have h1 := weak_scale_le hA (ε := √w) hH1 hκ hs₀ hN
      (hd1.trans (Nat.le_mul_of_pos_left d (by positivity : 0 < H ^ (i + 1))))
      (by exact_mod_cast hscale (i + 1) (by omega)) (by rw [Real.sq_sqrt hw]; exact hup)
    rwa [Real.sq_sqrt hw] at h1
  have hD0 := boxMeanRange_nonneg hβ Λ ν m a (closedCube x (8 * L)) hmono
  have hY := sum_le_of_band hβ₀ hc₀ hθ hε hD0 hN hL1 hlow x hband
  have hX := sum_patch_boxMeanRanges_le hβ hβ₀ hAv Λ ν hH hδ hM hδH hmono x hosc hd1 hjL hsmall hY
  exact boxMeanRange_le_average hβ hβ₀ hAv Λ ν hC hL1 hd1 hdL hΛ hshell hfar hmono hdep hX

/-- **The contraction** at the crossover scale, in every box and for all couplings `β₀ + s` with `s χ_N` small. -/
theorem exists_box_contraction (hA : CriticalBounds β₀ e K) (hratio : AverageRatioBound (stateCorr β₀))
    (hodds : ConditionalOdds β₀ (avg β₀)) (hsat : UniformSaturation β₀ (avg β₀)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {θ Θ : ℝ} (hθ : 0 < θ) (hΘ : 0 < Θ) {η : ℝ} (hη : 0 < η) :
    ∃ (lam N₁ : ℕ) (κ₀ : ℝ), 1 ≤ N₁ ∧ 0 < κ₀ ∧ ∀ N : ℕ, N₁ ≤ N → ∃ L : ℕ, N ≤ L ∧ L ≤ lam * N ∧
      ∀ ε s : ℝ, 0 < ε → ε ≤ 1 → θ ≤ ε ^ 2 * chi β₀ N → ε ^ 2 * chi β₀ N ≤ Θ → 0 ≤ s → s * chi β₀ N ≤ κ₀ →
        ∀ (Λ : Finset Site) (x : Site) (m a : Site → ℝ), closedCube x (8 * L) ⊆ Λ →
          (∀ y ∈ closedCube x (8 * L), m y = 0 ∧ a y = ε) → ∀ F : (Site → Bool) → ℝ, Monotone F →
          DependsOn F ((closedCube x (8 * L) : Finset Site) : Set Site)ᶜ →
          boxMeanRange (β₀ + s) Λ ν m a (closedCube x L) F
            ≤ η * boxMeanRange (β₀ + s) Λ ν m a (closedCube x (8 * L)) F := by
  have hβ₀ := hA.nonneg
  have hK := hA.K_pos hβ₀
  have he := hA.eps_pos
  have hAv := hA.toAvgBounds
  obtain ⟨K₀, C₀, c, lam₁, hK₀, hC₀, hc, hlam₁, hoddsN⟩ := exists_odds_near hA hodds
  obtain ⟨C, hC'⟩ : ∃ C : ℝ, C = 2 * C₀ := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hC']; positivity
  obtain ⟨H, hH, hoscH⟩ := exists_box_oscillation hA hratio hodds hsat
  obtain ⟨c₀, hc₀, hband⟩ := exists_box_band ν (singleton_lt_one_of_symmetric ν hsymm hvar) (β₀ + 1)
  set Θ' : ℝ := 1 / (c₀ ^ 2 * θ) with hΘ'
  have hΘ'0 : 0 < Θ' := by positivity
  set E := 2 * Real.exp c * Real.exp (C * K) * C with hE
  have hE0 : 0 < E := by positivity
  have hH1 : (1 : ℝ) < H := by exact_mod_cast (by omega : 1 < H)
  have hH0 : (0 : ℝ) < H := by linarith
  -- the exponents
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / e)
  rw [div_le_iff₀ he] at hm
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
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, K * (Θ + 1) / κ ≤ (H : ℝ) ^ s₀ :=
    (pow_unbounded_of_one_lt (K * (Θ + 1) / κ) hH1).imp fun _ h => h.le
  rw [div_le_iff₀ hκ] at hs₀
  -- the number of scales
  set G₁ : ℝ := E * (K * 32 ^ 3 * (H : ℝ) ^ (J * s₀)) with hG₁
  set G₂ : ℝ := E * (M * (48 * K) * √(1331 * Θ') * (2 * K ^ 2)) with hG₂
  have hlim : Tendsto (fun n : ℕ => G₁ * ((H : ℝ)⁻¹) ^ n + G₂ * (((H : ℝ)⁻¹) ^ e) ^ n) atTop
      (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hH0.le)
      (inv_lt_one_of_one_lt₀ hH1)).const_mul G₁
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (inv_nonneg.mpr hH0.le) e)
      (Real.rpow_lt_one (inv_nonneg.mpr hH0.le) (inv_lt_one_of_one_lt₀ hH1) he)).const_mul G₂
    simpa using h1.add h2
  obtain ⟨n, hnη, hns₀, hnK⟩ := ((hlim.eventually_le_const hη).and
    ((eventually_ge_atTop s₀).and
      ((tendsto_pow_atTop_atTop_of_one_lt hH1).eventually_gt_atTop K₀))).exists
  set N₁ := H ^ n with hN₁
  have hN₁0 : 0 < N₁ := by positivity
  -- the bound on the shift of the coupling
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((3 * H ^ (n * m) : ℕ) : ℝ) ^ 3 * K := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = H ^ (n * m) * (2 * N₁) := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < q := by rw [hq]; positivity
  refine ⟨H ^ (n * m), N₁, min 1 (min (lam₁ / P) (1 / (K * q) / P)), hN₁0, by positivity, fun N hlargeN => ?_⟩
  have hN : 1 ≤ N := hN₁0.trans_le hlargeN
  set Q : ℝ := (H : ℝ) ^ n with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hH1.le
  have hQN : (N₁ : ℝ) = Q := by rw [hN₁, hQ]; push_cast; rfl
  set L := H ^ (n * m) * N with hL
  set d := N / N₁ with hd
  have hd1 : 1 ≤ d := (Nat.one_le_div_iff hN₁0).mpr hlargeN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdN : (d : ℝ) * Q ≤ N := by
    rw [← hQN]; exact_mod_cast Nat.div_mul_le_self N N₁
  have hNdnat : N ≤ 2 * N₁ * d := by
    have h1 : N < N₁ * (d + 1) := Nat.lt_mul_div_succ N hN₁0
    have h2 : N₁ * (d + 1) ≤ 2 * N₁ * d := by nlinarith
    omega
  have hNd : (N : ℝ) ≤ 2 * Q * d := by rw [← hQN]; exact_mod_cast hNdnat
  have hLreal : (L : ℝ) = Q ^ m * N := by rw [hL, hQ, ← pow_mul]; push_cast; rfl
  have hNL : N ≤ L := Nat.le_mul_of_pos_left N (by positivity)
  have hL1 : 1 ≤ L := hN.trans hNL
  have hNL' : (N : ℝ) ≤ L := by exact_mod_cast hNL
  have hdL : d ≤ L := (Nat.div_le_self N N₁).trans hNL
  have hLq : L ≤ q * d := by
    rw [hL, hq, mul_assoc]
    exact Nat.mul_le_mul_left _ hNdnat
  refine ⟨L, hNL, le_rfl, fun ε s hε0 hε1 hlow hup hs hsκ Λ x m' a hΛ hfield F hmono hdep => ?_⟩
  obtain ⟨hs1, hsN, hslam, hsL⟩ := shift_bounds hA hP (by positivity) (by rw [hq]; positivity) hN hNL le_rfl hd1 hdL hLq
    hs hsκ
  have hβ : 0 ≤ β₀ + s := by linarith
  obtain ⟨hnearodds, hfarodds⟩ := hoddsN (3 * L) s (by omega) hs hslam
  have hK₀d : K₀ * d < L := by
    calc K₀ * d < Q * d := mul_lt_mul_of_pos_right hnK hd0
      _ = d * Q := mul_comm _ _
      _ ≤ N := hdN
      _ ≤ L := hNL'
  have hshell : ∀ (v : ℕ) (z : Site) (T : Finset Site), 3 * L ≤ v → dist z x = v → T ⊆ closedCube z d →
      OddsBound (β₀ + s) (closedCube x L) T (C * √(avg β₀ L / avg β₀ d)) := by
    intro v z T hv hz hT Λ' D' g τ h1 h2 h3
    refine (hnearodds x z L v d (closedCube x L) T hd1 hK₀d (by omega) hv Finset.Subset.rfl hz hT Λ' D' g τ h1 h2
      h3).trans ?_
    calc C₀ * (√(avg β₀ L / avg β₀ d) + s * chi β₀ L)
        ≤ C₀ * (√(avg β₀ L / avg β₀ d) + √(avg β₀ L / avg β₀ d)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      _ = _ := by rw [hC']; ring
  have hfar : ∀ v : ℕ, 3 * L ≤ v → OddsBound (β₀ + s) (closedCube x L) (sphere x v) c := fun v hv =>
    hfarodds x L (closedCube x L) (sphere x v) hL1 le_rfl Finset.Subset.rfl fun y hy => by
      rw [mem_sphere.mp hy]
      have h1 : 3 * (L : ℝ) ≤ v := by exact_mod_cast hv
      have h2 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      exact ⟨by linarith, by linarith⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = n - s₀ := ⟨_, rfl⟩
  -- the scales up to `j` stay below `N / H ^ s₀`
  have hscale : ∀ i ≤ j, H ^ s₀ * (H ^ i * d) ≤ N := fun i hi => by
    calc H ^ s₀ * (H ^ i * d) = H ^ (s₀ + i) * d := by rw [pow_add]; ring
      _ ≤ N₁ * d := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ N := Nat.mul_div_le N N₁
  have h58 : closedCube x (5 * L) ⊆ closedCube x (8 * L) := closedCube_mono x (by omega)
  have hD0 := boxMeanRange_nonneg hβ Λ ν m' a (closedCube x (8 * L)) hmono
  refine (boxMeanRange_le_of_scales hA ν hβ hH hC hc₀ hθ hδ0.le hM hκ hδH hε0 (add_nonneg (sq_nonneg ε) hs) hN hNL hd1
    hdL hs₀ hscale hlow (by rw [add_mul]; exact add_le_add hup hsN) hΛ hmono hdep hshell hfar
    (hband (β₀ + s) hβ (by linarith) ε hε0 hε1 Λ (closedCube x (5 * L)) (closedCube x (8 * L)) m' a F h58 hΛ
      (fun y hy => hfield y (h58 hy)) hmono)
    fun z d hd hsm hsub => hoscδ ν hsymm hint hvar ε s z d hs hd hsm m' a (fun y hy => hfield y (hsub hy)) F hmono
      (dependsOn_mono_set (Set.compl_subset_compl.mpr (coe_subset.mpr hsub)) hdep) Λ (hsub.trans hΛ)).trans ?_
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hnη) hD0
  rw [← hE, hG₁, hG₂, mul_assoc E, mul_assoc E, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hE0.le
  rw [add_div, mul_add]
  have hρ : (Q⁻¹) ^ e = (((H : ℝ)⁻¹) ^ e) ^ n := by
    rw [hQ, ← inv_pow, ← Real.rpow_natCast ((H : ℝ)⁻¹) n, ← Real.rpow_mul (by positivity),
      mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [← hρ]
  exact add_le_add (last_scale_le hβ₀ hAv hH0 hQ hJ hδ (by omega) hd1 hdL hNd hLreal)
    (covariance_scales_le hβ₀ hAv hQ1 hM hΘ'0 hm hd1 hN hL1 hdN hNd hLreal)

end RandomFieldIsing
