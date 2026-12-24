-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.BlockCut
public import RandomFieldIsing.Weak.MeanVariance
public import RandomFieldIsing.Weak.ZeroVariance
public import RandomFieldIsing.Weak.Contraction

/-!
# Lemma 2.3: two variances of a block spin at the crossover scale

* `exists_le_meanCovar_blockSpin`: in a weak random field the mean over the fields of the variance of the
  normalized block spin stays above a constant.
* `exists_block_variances`: for a block of radius `⌊a R⌋ ≥ 1`, with small `a`, at the crossover scale `R` both the
  mean over the fields of the variance of the block spin and the variance over the fields of its mean stay above a constant.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β e K : ℝ}

theorem cube_eq_closedCube (d : ℕ) : cube d = closedCube 0 d := by
  ext y
  simp [cube, closedCube]

/-! ### The mean over the fields of the variance -/

/-- The estimate in a box, with the errors `E₁` of the cut-off and `E₂` of the restored fields. -/
private theorem mean_boxCov_ge (hA : CriticalBounds β e K) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {ε E₁ E₂ s w : ℝ} {Q W Λ : Finset Site} {Z : (Site → Bool) → ℝ} (hZ : Z = linearSum Q fun _ => w)
    (hw : 0 ≤ w) (hV : quadForm β Q (fun _ => w) ≤ 4 * K) (hQ : Q ⊆ Λ) (hs : 0 < s)
    (hcut : ∀ k k' : Site → ℝ, (∀ x ∈ W, k x = k' x) → |boxExpect β Λ k Z - boxExpect β Λ k' Z| ≤ E₁)
    (hrest : ∀ u : ℝ, 0 ≤ u → u ≤ s →
      |∫ g, boxExpect β Λ (raise (mixedField 0 (restored 0 ε W) g) Q (u * w)) Z ∂fieldLaw ν
        - boxExpect β Λ (raise 0 Q (u * w)) Z| ≤ E₂) :
    s * boxCov β Λ 0 Z Z - 24 * Real.exp (2 * K) * s ^ 2 - 2 * (E₁ + E₂)
      ≤ s * ∫ g, boxCov β Λ (mixedField 0 (fun _ => ε) g) Z Z ∂fieldLaw ν := by
  have hβ := hA.nonneg
  have hZloc : IsLocal Z := by rw [hZ]; exact isLocal_of_dependsOn (dependsOn_linearSum _ _)
  obtain ⟨M, hM⟩ := hZloc.exists_bound
  have h0 : ∀ k : Site → ℝ, raise k Q (0 * w) = k := fun k => funext fun x => by simp [raise]
  have htilt : ∀ k : Site → ℝ, |boxExpect β Λ (raise k Q (s * w)) Z - boxExpect β Λ (raise k Q (0 * w)) Z
      - s * boxCov β Λ k Z Z| ≤ 12 * Real.exp (2 * K) * s ^ 2 := fun k => by
    have h := abs_boxExpect_self_raise_sub_le hβ hQ k hw hV hs.le
    rw [← hZ, show 4 * K / 2 = 2 * K by ring] at h
    rwa [h0]
  have hfield : ∀ (a : Site → ℝ) (u : ℝ) (g : Site → ℝ),
      raise (mixedField 0 a g) Q (u * w) = mixedField (raise 0 Q (u * w)) a g := fun a u g => funext fun x => by
    simp only [raise, mixedField, Pi.zero_apply]; ring
  have hint : ∀ (a : Site → ℝ) (u : ℝ), Integrable (fun g : Site → ℝ =>
      boxExpect β Λ (raise (mixedField 0 a g) Q (u * w)) Z) (fieldLaw ν) := fun a u => by
    simp only [hfield]
    exact integrable_of_continuous_bounded ν ((continuous_boxExpect β Λ Z).comp (continuous_mixedField _ a))
      fun g => abs_boxExpect_le β Λ _ hM
  have hcovint : Integrable (fun g : Site → ℝ => boxCov β Λ (mixedField 0 (fun _ => ε) g) Z Z) (fieldLaw ν) :=
    integrable_of_continuous_bounded ν ((continuous_boxCov β Λ Z Z).comp (continuous_mixedField 0 _))
      fun g => abs_boxCov_le β Λ _ hM hM
  -- the forward difference, averaged over the fields
  have h1 : |(∫ g, boxExpect β Λ (raise (mixedField 0 (fun _ => ε) g) Q (s * w)) Z ∂fieldLaw ν)
      - (∫ g, boxExpect β Λ (raise (mixedField 0 (fun _ => ε) g) Q (0 * w)) Z ∂fieldLaw ν)
      - s * ∫ g, boxCov β Λ (mixedField 0 (fun _ => ε) g) Z Z ∂fieldLaw ν|
      ≤ 12 * Real.exp (2 * K) * s ^ 2 := by
    have hi2 : Integrable (fun g : Site → ℝ =>
        boxExpect β Λ (raise (mixedField 0 (fun _ => ε) g) Q (s * w)) Z
          - boxExpect β Λ (raise (mixedField 0 (fun _ => ε) g) Q (0 * w)) Z) (fieldLaw ν) :=
      (hint (fun _ => ε) s).sub (hint (fun _ => ε) 0)
    rw [← integral_sub (hint _ s) (hint _ 0), ← integral_const_mul,
      ← integral_sub hi2 (hcovint.const_mul s)]
    have hpt : ∀ g : Site → ℝ, ‖boxExpect β Λ (raise (mixedField 0 (fun _ => ε) g) Q (s * w)) Z
        - boxExpect β Λ (raise (mixedField 0 (fun _ => ε) g) Q (0 * w)) Z
        - s * boxCov β Λ (mixedField 0 (fun _ => ε) g) Z Z‖ ≤ 12 * Real.exp (2 * K) * s ^ 2 := fun g => by
      rw [Real.norm_eq_abs]; exact htilt _
    have h := norm_integral_le_of_norm_le_const (μ := fieldLaw ν) (Eventually.of_forall hpt)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  -- the fields outside `W`
  have h2 : ∀ u : ℝ, |(∫ g, boxExpect β Λ (raise (mixedField 0 (fun _ => ε) g) Q (u * w)) Z ∂fieldLaw ν)
      - ∫ g, boxExpect β Λ (raise (mixedField 0 (restored 0 ε W) g) Q (u * w)) Z ∂fieldLaw ν| ≤ E₁ := by
    intro u
    rw [← integral_sub (hint _ u) (hint _ u)]
    have hpt : ∀ g : Site → ℝ, ‖boxExpect β Λ (raise (mixedField 0 (fun _ => ε) g) Q (u * w)) Z
        - boxExpect β Λ (raise (mixedField 0 (restored 0 ε W) g) Q (u * w)) Z‖ ≤ E₁ := fun g => by
      rw [Real.norm_eq_abs]
      exact hcut _ _ fun x hx => by simp only [raise, mixedField, restored_of_mem 0 ε hx]
    have h := norm_integral_le_of_norm_le_const (μ := fieldLaw ν) (Eventually.of_forall hpt)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have h3 := abs_le.mp (htilt 0)
  have h4 := abs_le.mp (h2 s)
  have h5 := abs_le.mp (h2 0)
  have h6 := abs_le.mp (hrest s hs.le le_rfl)
  have h7 := abs_le.mp (hrest 0 le_rfl hs.le)
  have h8 := abs_le.mp h1
  linarith [h3.1, h4.1, h5.2, h6.1, h7.2, h8.2]

/-- **The mean variance of the normalized block spin** in a weak random field stays above a constant. -/
theorem exists_le_meanCovar_blockSpin (hA : CriticalBounds β e K) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (d : ℕ), 1 ≤ d → ε ^ 2 * chi β d ≤ κ →
      c ≤ meanCovar β ν 0 (fun _ => ε) (blockSpin (closedCube 0 d) (avg β d))
        (blockSpin (closedCube 0 d) (avg β d)) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hK := hA.K_pos hβ
  obtain ⟨c₀, hc₀, hzero⟩ := exists_le_quadForm_blockSpin hβ hA.toAvgBounds
  obtain ⟨C, hC, hrestore⟩ := exists_blockSpin_restore hA
  -- the size of the tilt
  set D := 24 * Real.exp (2 * K) with hD
  have hD0 : 0 < D := by positivity
  set s : ℝ := min 1 (c₀ / (8 * D)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hDs : D * s ≤ c₀ / 8 := by
    calc D * s ≤ D * (c₀ / (8 * D)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hD0.le
      _ = c₀ / 8 := by field_simp
  -- the size of the cut-off
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (K / (c₀ * s / (32 * K)) ^ 2)
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM1
  have hcutoff : 2 * K * √(K / M) ≤ c₀ * s / 16 := by
    have h1 : √(K / M) ≤ c₀ * s / (32 * K) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hMreal, mul_comm, ← div_le_iff₀ (by positivity)]
      exact hM₀.trans (by exact_mod_cast le_max_right 1 M₀)
    calc 2 * K * √(K / M) ≤ 2 * K * (c₀ * s / (32 * K)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c₀ * s / 16 := by field_simp; ring
  set B : ℝ := C * ((M + 1 : ℕ) : ℝ) ^ 3 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨c₀ / 2, min 1 (c₀ * s / (16 * B)), by positivity, by positivity, ?_⟩
  intro ν _ hsymm hint hvar ε d hd hκ
  have hχ1 := hκ.trans (min_le_left _ _)
  have hχ2 : B * (ε ^ 2 * chi β d) ≤ c₀ * s / 16 := by
    calc B * (ε ^ 2 * chi β d) ≤ B * (c₀ * s / (16 * B)) :=
          mul_le_mul_of_nonneg_left (hκ.trans (min_le_right _ _)) hB0.le
      _ = c₀ * s / 16 := by field_simp
  obtain ⟨hw0, -, -⟩ := hA.coefficient_bounds hd (0 : Site)
  have hZ := hA.blockSpin_eq hβ β (closedCube 0 d) (avg β d)
  have hV := hA.quadForm_blockSpin_le hβ (0 : Site) hd
  have hlow := hzero d hd
  rw [cube_eq_closedCube] at hlow
  have hlim0 := tendsto_boxCov_zero_field hβ (closedCube 0 d)
    fun _ => ((closedCube (0 : Site) d).card * √(avg β d))⁻¹
  rw [← hZ] at hlim0
  have hZloc : IsLocal (blockSpin (closedCube 0 d) (avg β d)) := by
    rw [hZ]; exact isLocal_of_dependsOn (dependsOn_linearSum _ _)
  obtain ⟨N, hN⟩ := exists_cube_superset (closedCube (0 : Site) ((M + 1 + 1) * d))
  have hbox : ∀ n ≥ N, boxCov β (cube n) 0 (blockSpin (closedCube 0 d) (avg β d))
        (blockSpin (closedCube 0 d) (avg β d)) - 3 * c₀ / 8
      ≤ ∫ g, boxCov β (cube n) (mixedField 0 (fun _ => ε) g) (blockSpin (closedCube 0 d) (avg β d))
        (blockSpin (closedCube 0 d) (avg β d)) ∂fieldLaw ν := by
    intro n hn
    have hsub1 : closedCube (0 : Site) ((M + 1) * d) ⊆ cube n :=
      (closedCube_mono 0 (Nat.mul_le_mul_right d (Nat.le_succ _))).trans (hN n hn)
    have h := mean_boxCov_ge hA ν (ε := ε) (E₁ := c₀ * s / 16) (E₂ := c₀ * s / 16) (s := s)
      (W := closedCube 0 ((M + 1) * d)) hZ hw0 hV
      ((closedCube_mono 0 (Nat.le_mul_of_pos_left d (Nat.succ_pos M))).trans hsub1) hs0
      (fun k k' hkk => (abs_boxExpect_blockSpin_sub_le hA hd hM1 hsub1 hkk).trans hcutoff)
      fun u hu0 hus => (hrestore ν hsymm hint hvar ε 0 d (M + 1) hd (Nat.succ_pos M) hχ1 (cube n) (hN n hn)
        u hu0 (hus.trans hs1)).trans hχ2
    refine le_of_mul_le_mul_left (le_trans ?_ h) hs0
    have h2 : D * s ^ 2 ≤ c₀ / 8 * s := by
      calc D * s ^ 2 = D * s * s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hDs hs0.le
    rw [← hD]
    linarith
  have hfin := le_of_tendsto_of_tendsto (hlim0.sub_const (3 * c₀ / 8))
    (tendsto_integral_boxCov hβ hplus ν 0 (fun _ => ε) hZloc hZloc)
    ((eventually_ge_atTop N).mono fun n hn => hbox n hn)
  linarith

/-! ### Both variances at the crossover scale -/

/-- The susceptibilities at two scales whose ratio is bounded. -/
private theorem mul_chi_le (hA : CriticalBounds β e K) {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) (haR : 1 ≤ a * R)
    (hdN : ⌊a * R⌋₊ ≤ ⌊R⌋₊) : (a / 2) ^ 3 * chi β ⌊R⌋₊ ≤ K * chi β ⌊a * R⌋₊ := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hd : 1 ≤ ⌊a * R⌋₊ := Nat.le_floor (by exact_mod_cast haR)
  have hAd := avg_pos hβ hd
  have hNR : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hd2 : a / 2 * R ≤ ⌊a * R⌋₊ := by
    have h1 := Nat.lt_floor_add_one (a * R)
    have h2 : (1 : ℝ) ≤ ⌊a * R⌋₊ := by exact_mod_cast hd
    linarith
  rw [chi_eq β (hd.trans hdN), chi_eq β hd]
  have hAN := avg_pos hβ (hd.trans hdN)
  calc (a / 2) ^ 3 * ((⌊R⌋₊ : ℝ) ^ 3 * avg β ⌊R⌋₊) ≤ (a / 2) ^ 3 * (R ^ 3 * (K * avg β ⌊a * R⌋₊)) := by
        have h3 := hA.avg_le hβ hd hdN
        gcongr
    _ = (a / 2 * R) ^ 3 * (K * avg β ⌊a * R⌋₊) := by ring
    _ ≤ (⌊a * R⌋₊ : ℝ) ^ 3 * (K * avg β ⌊a * R⌋₊) := by gcongr
    _ = _ := by ring

/-- **Lemma 2.3** for the critical model, in the form used for Theorem 1.3. -/
theorem exists_block_variances (hA : CriticalBounds β e K) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {θ Θ : ℝ} (hθ : 0 < θ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c : ℝ, 0 < c ∧ ∀ ε R : ℝ, 0 < ε → ε ≤ 1 → 1 ≤ R →
      1 ≤ a * R → θ ≤ ε ^ 2 * chi β ⌊R⌋₊ → ε ^ 2 * chi β ⌊R⌋₊ ≤ Θ →
      c ≤ ∫ g, ProbabilityTheory.variance (blockSpin (cube ⌊a * R⌋₊) (avg β ⌊a * R⌋₊))
          (fieldState β (fun x => ε * g x) : Measure (Site → Bool)) ∂fieldLaw ν ∧
      MemLp (fun g => ∫ σ, blockSpin (cube ⌊a * R⌋₊) (avg β ⌊a * R⌋₊) σ
          ∂(fieldState β (fun x => ε * g x) : Measure (Site → Bool))) 2 (fieldLaw ν) ∧
      c ≤ ProbabilityTheory.variance (fun g => ∫ σ, blockSpin (cube ⌊a * R⌋₊) (avg β ⌊a * R⌋₊) σ
          ∂(fieldState β (fun x => ε * g x) : Measure (Site → Bool))) (fieldLaw ν) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hK := hA.K_pos hβ
  obtain ⟨c₁, κ, hc₁, hκ, hmean⟩ := exists_le_meanCovar_blockSpin hA
  obtain ⟨c₂, hc₂, hsecond⟩ := exists_sq_meanCovar_le_variance ν (singleton_lt_one_of_symmetric ν hsymm hvar)
    hβ hplus
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, K * Θ / κ ≤ (2 : ℝ) ^ s₀ :=
    (pow_unbounded_of_one_lt (K * Θ / κ) one_lt_two).imp fun _ h => h.le
  rw [div_le_iff₀ hκ] at hs₀
  refine ⟨((2 : ℝ) ^ (s₀ + 1))⁻¹, by positivity, fun a ha haa => ?_⟩
  set b : ℝ := (a / 2) ^ 3 * θ / K with hb
  have hb0 : 0 < b := by positivity
  refine ⟨min c₁ (c₂ ^ 2 * b * c₁ ^ 2), by positivity, fun ε R hε0 hε1 hR haR hlow hup => ?_⟩
  set d := ⌊a * R⌋₊ with hd
  set N := ⌊R⌋₊ with hN
  have hR0 : 0 < R := by linarith
  have hd1 : 1 ≤ d := Nat.le_floor (by exact_mod_cast haR)
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hR)
  have hdaR : (d : ℝ) ≤ a * R := Nat.floor_le (by positivity)
  have hRN : R ≤ 2 * N := by
    have h1 := Nat.lt_floor_add_one R
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [← hN] at h1
    linarith
  have hscale : (2 : ℝ) ^ s₀ * d ≤ N := by
    have h1 : (2 : ℝ) ^ (s₀ + 1) * a ≤ 1 := by
      calc (2 : ℝ) ^ (s₀ + 1) * a ≤ (2 : ℝ) ^ (s₀ + 1) * ((2 : ℝ) ^ (s₀ + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left haa (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have h2 : 2 * ((2 : ℝ) ^ s₀ * d) ≤ R := by
      calc 2 * ((2 : ℝ) ^ s₀ * d) ≤ 2 * ((2 : ℝ) ^ s₀ * (a * R)) := by gcongr
        _ = (2 : ℝ) ^ (s₀ + 1) * a * R := by rw [pow_succ]; ring
        _ ≤ 1 * R := mul_le_mul_of_nonneg_right h1 hR0.le
        _ = R := one_mul R
    linarith
  have hdN : d ≤ N := by
    have h1 : (d : ℝ) ≤ N := (le_mul_of_one_le_left (Nat.cast_nonneg d) (one_le_pow₀ one_le_two)).trans hscale
    exact_mod_cast h1
  have hweak : ε ^ 2 * chi β d ≤ κ :=
    weak_scale_le hA (H := 2) (by norm_num) hκ (by exact_mod_cast hs₀) hN1 hd1 (by exact_mod_cast hscale) hup
  have hstrong : b ≤ ε ^ 2 * chi β d := by
    have h1 := mul_chi_le hA ha hR haR hdN
    rw [hb, div_le_iff₀ hK]
    calc (a / 2) ^ 3 * θ ≤ (a / 2) ^ 3 * (ε ^ 2 * chi β N) := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = ε ^ 2 * ((a / 2) ^ 3 * chi β N) := by ring
      _ ≤ ε ^ 2 * (K * chi β d) := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
      _ = _ := by ring
  rw [cube_eq_closedCube]
  have hZ := hA.blockSpin_eq hβ β (closedCube 0 d) (avg β d)
  obtain ⟨hw0, -, -⟩ := hA.coefficient_bounds hd1 (0 : Site)
  have hZloc : IsLocal (blockSpin (closedCube 0 d) (avg β d)) := by
    rw [hZ]; exact isLocal_of_dependsOn (dependsOn_linearSum _ _)
  have hfield : ∀ g : Site → ℝ, mixedField 0 (fun _ => ε) g = fun x => ε * g x := fun g => funext fun x => by
    simp only [mixedField, Pi.zero_apply, zero_add]
  have h1 := hmean ν hsymm hint hvar ε d hd1 hweak
  have h2 : meanCovar β ν 0 (fun _ => ε) (blockSpin (closedCube 0 d) (avg β d))
        (blockSpin (closedCube 0 d) (avg β d))
      = ∫ g, ProbabilityTheory.variance (blockSpin (closedCube 0 d) (avg β d))
          (fieldState β (fun x => ε * g x) : Measure (Site → Bool)) ∂fieldLaw ν := by
    rw [meanCovar]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    change covar β (mixedField 0 (fun _ => ε) g) _ _ = _
    rw [hfield, covar, ProbabilityTheory.covariance_self hZloc.continuous.measurable.aemeasurable]
  obtain ⟨h3, h4⟩ := hsecond ε hε0 hε1 (closedCube 0 d) _ 0 (fun _ => ε) hw0 fun _ _ => ⟨rfl, rfl⟩
  rw [← hZ] at h3 h4
  simp only [hfield] at h3 h4
  refine ⟨(min_le_left _ _).trans (h1.trans_eq h2), h3, (min_le_right _ _).trans ?_⟩
  set V := ProbabilityTheory.variance (fun g => ∫ σ, blockSpin (closedCube 0 d) (avg β d) σ
    ∂(fieldState β (fun x => ε * g x) : Measure (Site → Bool))) (fieldLaw ν) with hVdef
  have hV0 : 0 ≤ V := ProbabilityTheory.variance_nonneg _ _
  have hAd := avg_pos hβ hd1
  have hχ : 0 < chi β d := zero_lt_one.trans_le (one_le_chi hβ d)
  have hcoef : (((closedCube (0 : Site) d).card * √(avg β d))⁻¹) ^ 2 * (closedCube (0 : Site) d).card
      ≤ (chi β d)⁻¹ := by
    have hcard : (d : ℝ) ^ 3 ≤ (closedCube (0 : Site) d).card := by
      rw [card_closedCube]
      push_cast
      gcongr
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd1
      positivity
    have hc0 := hd3.trans_le hcard
    rw [inv_pow, mul_pow, Real.sq_sqrt hAd.le, chi_eq β hd1]
    calc (((closedCube (0 : Site) d).card : ℝ) ^ 2 * avg β d)⁻¹ * (closedCube (0 : Site) d).card
        = ((closedCube (0 : Site) d).card * avg β d)⁻¹ := by field_simp
      _ ≤ _ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hcard hAd.le)
  have h5 := h4.trans (mul_le_mul_of_nonneg_right hcoef hV0)
  rw [inv_mul_eq_div, le_div_iff₀ hχ] at h5
  refine le_trans ?_ h5
  calc c₂ ^ 2 * b * c₁ ^ 2 ≤ c₂ ^ 2 * (ε ^ 2 * chi β d) * (meanCovar β ν 0 (fun _ => ε)
        (blockSpin (closedCube 0 d) (avg β d)) (blockSpin (closedCube 0 d) (avg β d))) ^ 2 := by gcongr
    _ = _ := by ring

end RandomFieldIsing
