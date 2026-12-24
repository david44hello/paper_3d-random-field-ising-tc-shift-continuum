-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.BoxOscillation

/-!
# Lemma 2.2 at a coupling near `β₀`, in a finite box: the statement for means

The oscillation bound for a cube without field, and the two transfers of `Near/BoxOscillation.lean`, give the bound for the
field `ε g x` on the cube of radius `H d`, as long as `(ε² + s) χ_{H d}` is small.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β₀ e K : ℝ}

/-- The bound for the clean cube and the two transfers, put together. -/
private theorem oscillation_arith {δ M C₁ C₂ χ t D r₁ r₀ c₁ c₀ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hr : |r₁ - r₀| ≤ C₁ * χ * D) (hc : |c₁ - c₀| ≤ C₂ * (t + χ / t) * D) (hp : r₀ ≤ δ / 2 * D + M * c₀)
    (h1 : C₁ * χ ≤ δ / 8) (h2 : M * C₂ * t ≤ δ / 8) (h3 : M * C₂ * (χ / t) ≤ δ / 8) :
    r₁ ≤ δ * D + M * c₁ := by
  have h4 := (abs_le.mp hr).2
  have h5 := mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hM
  have h6 := mul_le_mul_of_nonneg_right h1 hD
  have h7 := mul_le_mul_of_nonneg_right h2 hD
  have h8 := mul_le_mul_of_nonneg_right h3 hD
  have h9 : M * -(C₂ * (t + χ / t) * D) = -(M * C₂ * t * D) - M * C₂ * (χ / t) * D := by ring
  rw [h9, mul_sub] at h5
  have h10 : 0 ≤ δ * D := mul_nonneg hδ.le hD
  linarith

/-- **Lemma 2.2 in a box, at the coupling `β₀ + s`.**  Let the fields on the cube of radius `H d` be `ε g x`, with
independent `g x` of a symmetric law of variance one, and let all other fields be of the form `m x + a x * g x`.  If
`(ε² + s) χ_{H d}` is small, the mean range of an increasing function `F` of spins outside that cube over the spins of the
cube of radius `d` is at most a small multiple of its mean range over the large cube, plus a multiple of its mean
covariance with the block spin. -/
theorem exists_box_oscillation (hA : CriticalBounds β₀ e K) (hratio : AverageRatioBound (stateCorr β₀))
    (hodds : ConditionalOdds β₀ (avg β₀)) (hsat : UniformSaturation β₀ (avg β₀)) :
    ∃ H : ℕ, 2 ≤ H ∧ ∀ δ : ℝ, 0 < δ → ∃ M κ : ℝ, 0 ≤ M ∧ 0 < κ ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε s : ℝ) (z : Site) (d : ℕ), 0 ≤ s → 1 ≤ d →
      (ε ^ 2 + s) * chi β₀ (H * d) ≤ κ → ∀ m a : Site → ℝ,
      (∀ x ∈ closedCube z (H * d), m x = 0 ∧ a x = ε) → ∀ F : (Site → Bool) → ℝ, Monotone F →
      DependsOn F ((closedCube z (H * d) : Finset Site) : Set Site)ᶜ →
      ∀ Λ : Finset Site, closedCube z (H * d) ⊆ Λ →
      boxMeanRange (β₀ + s) Λ ν m a (closedCube z d) F
        ≤ δ * boxMeanRange (β₀ + s) Λ ν m a (closedCube z (H * d)) F
          + M * boxMeanCovar (β₀ + s) Λ ν m a F (blockSpin (closedCube z d) (avg β₀ d)) := by
  classical
  have hβ₀ := hA.nonneg
  obtain ⟨H, hH, hclean⟩ := exists_clean_oscillation hA hodds hsat
  obtain ⟨K', lam₁, hK', hlam₁, hnear⟩ := exists_nearBounds hA
  obtain ⟨C₁, hC₁, hrange⟩ := exists_box_range_transfer hA hK' hratio (β₀ + 1) H (by omega) one_pos
  obtain ⟨C₂, hC₂, hcovar⟩ := exists_box_covar_transfer hA hK' (β₀ + 1) H (by omega) one_pos
  refine ⟨2 * H, by omega, fun δ hδ => ?_⟩
  obtain ⟨M, lam₂, hM0, hlam₂, hbound⟩ := hclean (δ / 2) (by positivity)
  have hMC : 0 ≤ M * C₂ := mul_nonneg hM0 hC₂.le
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = δ / (8 * (M * C₂ + 1)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqδ : (M * C₂ + 1) * q = δ / 8 := by rw [hq]; field_simp
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 q := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min one_pos hq0
  have ht1 : t ≤ 1 := by rw [ht]; exact min_le_left _ _
  have htq : t ≤ q := by rw [ht]; exact min_le_right _ _
  have hMt : M * C₂ * t ≤ δ / 8 := by
    rw [← hqδ]
    exact mul_le_mul (by linarith) htq ht0.le (by linarith)
  refine ⟨M, min (min 1 lam₁) (min lam₂ (min (δ / (8 * C₁)) (t * q))), hM0, by positivity, ?_⟩
  intro ν _ hsymm hint hvar ε s z d hs hd hκ m a hfield F hmono hdep Λ hΛ
  have hassoc : 2 * H * d = 2 * (H * d) := by ring
  rw [hassoc] at hκ hfield hdep hΛ ⊢
  have hHd : d ≤ H * d := Nat.le_mul_of_pos_left d (by omega)
  have hHd1 : 1 ≤ H * d := hd.trans hHd
  have hX0 : 1 ≤ chi β₀ (2 * (H * d)) := one_le_chi hβ₀ _
  have hsX : s * chi β₀ (2 * (H * d)) ≤ (ε ^ 2 + s) * chi β₀ (2 * (H * d)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) (by linarith)
  have hεX : ε ^ 2 * chi β₀ (2 * (H * d)) ≤ (ε ^ 2 + s) * chi β₀ (2 * (H * d)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hsκ := hsX.trans hκ
  have hs1 : s ≤ 1 := by
    have h1 := hsκ.trans ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith
  have hN := hnear (H * d) s hHd1 hs (hsκ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hsl : s * chi β₀ (2 * (H * d)) ≤ lam₂ := hsκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβ : 0 ≤ β₀ + s := by linarith
  have hβm : β₀ + s ≤ β₀ + 1 := by linarith
  have hχ : ε ^ 2 * chi β₀ d ≤ min (min 1 lam₁) (min lam₂ (min (δ / (8 * C₁)) (t * q))) :=
    (mul_le_mul_of_nonneg_left (chi_mono hβ₀ (by omega)) (sq_nonneg ε)).trans (hεX.trans hκ)
  have hχ1 : ε ^ 2 * chi β₀ d ≤ 1 := hχ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hχr := hχ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hχ2 : C₁ * (ε ^ 2 * chi β₀ d) ≤ δ / 8 := by
    calc C₁ * (ε ^ 2 * chi β₀ d) ≤ C₁ * (δ / (8 * C₁)) :=
          mul_le_mul_of_nonneg_left (hχr.trans (min_le_left _ _)) hC₁.le
      _ = δ / 8 := by field_simp
  have hχ3 : M * C₂ * (ε ^ 2 * chi β₀ d / t) ≤ δ / 8 := by
    have h1 : ε ^ 2 * chi β₀ d / t ≤ q := by
      rw [div_le_iff₀ ht0, mul_comm q t]
      exact hχr.trans (min_le_right _ _)
    rw [← hqδ]
    exact mul_le_mul (by linarith) h1
      (div_nonneg (mul_nonneg (sq_nonneg ε) (zero_le_one.trans (one_le_chi hβ₀ d))) ht0.le) (by linarith)
  have hsub : closedCube z (H * d) ⊆ closedCube z (2 * (H * d)) := closedCube_mono z (by omega)
  have hZ := hA.blockSpin_eq hβ₀ β₀ (closedCube z d) (avg β₀ d)
  have hZmono : Monotone (blockSpin (closedCube z d) (avg β₀ d)) := by
    rw [hZ]; exact linearSum_mono _ fun _ _ => by positivity
  obtain ⟨R, hR⟩ := exists_bound_of_monotone hmono
  obtain ⟨R', hR'⟩ := exists_bound_of_monotone hZmono
  have hsplit : ∀ m' a' : Site → ℝ,
      ∫ g, (δ * boxRange (β₀ + s) Λ (mixedField m' a' g) (closedCube z (2 * (H * d))) F
        + M * boxCov (β₀ + s) Λ (mixedField m' a' g) F (blockSpin (closedCube z d) (avg β₀ d))) ∂fieldLaw ν
      = δ * boxMeanRange (β₀ + s) Λ ν m' a' (closedCube z (2 * (H * d))) F
        + M * boxMeanCovar (β₀ + s) Λ ν m' a' F (blockSpin (closedCube z d) (avg β₀ d)) := fun m' a' => by
    rw [integral_add ((integrable_boxRange_of_monotone hβ Λ ν m' a' _ hmono).const_mul _)
      ((integrable_boxCov_of_monotone Λ ν (β₀ + s) m' a' hmono hZmono).const_mul _), integral_const_mul,
      integral_const_mul]
    rfl
  rw [← hsplit, boxMeanRange]
  refine mean_le_of_conditional ν ((closedCube z (2 * (H * d)) : Finset Site) : Set Site) m a
    (f₁ := fun k => boxRange (β₀ + s) Λ k (closedCube z d) F)
    (f₂ := fun k => δ * boxRange (β₀ + s) Λ k (closedCube z (2 * (H * d))) F
      + M * boxCov (β₀ + s) Λ k F (blockSpin (closedCube z d) (avg β₀ d)))
    (continuous_boxRange (β₀ + s) Λ (closedCube z d) F).measurable
    (((continuous_boxRange (β₀ + s) Λ (closedCube z (2 * (H * d))) F).measurable.const_mul δ).add
      ((continuous_boxCov (β₀ + s) Λ F _).measurable.const_mul M))
    (M₂ := δ * (2 * R) + M * (2 * (R * R'))) (fun k => abs_boxRange_le hβ Λ k _ hR) (fun k => ?_) fun m' hm' => ?_
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_left (abs_boxRange_le hβ Λ k _ hR) hδ.le
    · rw [abs_mul, abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_left (abs_boxCov_le (β₀ + s) Λ k hR hR') hM0
  -- now the fields outside the cube of radius `2 H d` are fixed
  have hm0 : ∀ x ∈ closedCube z (2 * (H * d)), m' x = 0 := fun x hx =>
    (hm' x (Finset.mem_coe.mpr hx)).trans (hfield x hx).1
  set a₀ : Site → ℝ := fun x =>
    if x ∈ closedCube z (2 * (H * d)) \ closedCube z (H * d) then ε else 0 with ha₀
  have ha₀1 : ∀ x, |a₀ x| ≤ |ε| := fun x => by
    simp only [ha₀]; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg ε
  have ha₀2 : ∀ x ∈ closedCube z (H * d), a₀ x = 0 := fun x hx =>
    if_neg fun h => (Finset.mem_sdiff.mp h).2 hx
  have ha₀3 : ∀ x, x ∉ closedCube z (2 * (H * d)) → a₀ x = 0 := fun x hx =>
    if_neg fun h => hx (Finset.mem_sdiff.mp h).1
  have ha' : (fun x => @ite ℝ (x ∈ ((closedCube z (2 * (H * d)) : Finset Site) : Set Site))
        (Classical.propDecidable _) (a x) 0)
      = restored a₀ ε (closedCube z (H * d)) := by
    funext x
    by_cases hx : x ∈ closedCube z (H * d)
    · rw [restored_of_mem a₀ ε hx, if_pos (Finset.mem_coe.mpr (hsub hx)), (hfield x (hsub hx)).2]
    · rw [restored_of_notMem a₀ ε hx]
      by_cases hx2 : x ∈ closedCube z (2 * (H * d))
      · rw [if_pos (Finset.mem_coe.mpr hx2), (hfield x hx2).2]
        simp only [ha₀, if_pos (Finset.mem_sdiff.mpr ⟨hx2, hx⟩)]
      · rw [if_neg fun h => hx2 (Finset.mem_coe.mp h), ha₀3 x hx2]
  rw [ha', hsplit]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = boxRange (β₀ + s) Λ m' (closedCube z (2 * (H * d))) F := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact boxRange_nonneg hβ Λ m' _ hmono
  have hconst : ∀ a' : Site → ℝ, (∀ x, x ∉ closedCube z (2 * (H * d)) → a' x = 0) → ∀ g : Site → ℝ,
      boxRange (β₀ + s) Λ (mixedField m' a' g) (closedCube z (2 * (H * d))) F = D := fun a' ha g => by
    rw [hD]
    exact boxRange_congr (β₀ + s) hΛ (fun x _ hx => by
      simp only [mixedField, ha x hx, zero_mul, add_zero]) F
  have hDmean : boxMeanRange (β₀ + s) Λ ν m' (restored a₀ ε (closedCube z (H * d))) (closedCube z (2 * (H * d))) F
      = D := by
    have h1 := hconst (restored a₀ ε (closedCube z (H * d))) fun x hx => by
      rw [restored_of_notMem a₀ ε fun h => hx (hsub h), ha₀3 x hx]
    rw [boxMeanRange]
    simp only [h1]
    rw [integral_const, probReal_univ, one_smul]
  -- the bound for the field that vanishes on `H B`
  have hprinted : boxMeanRange (β₀ + s) Λ ν m' a₀ (closedCube z d) F
      ≤ δ / 2 * D + M * boxMeanCovar (β₀ + s) Λ ν m' a₀ F (blockSpin (closedCube z d) (avg β₀ d)) := by
    have hi1 := integrable_boxRange_of_monotone hβ Λ ν m' a₀ (closedCube z d) hmono
    have hi2 := (integrable_boxCov_of_monotone Λ ν (β₀ + s) m' a₀ hmono hZmono).const_mul M
    have h1 := integral_mono hi1 ((integrable_const (δ / 2 * D)).add hi2) fun g => by
      have h2 := hbound s z d hs hd hsl Λ (hsub.trans hΛ) (mixedField m' a₀ g)
        (fun x hx => by simp only [mixedField, hm0 x (hsub hx), ha₀2 x hx, zero_mul, add_zero])
        F hmono (hdep.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hsub)))
      have h3 : boxRange (β₀ + s) Λ (mixedField m' a₀ g) (closedCube z (H * d)) F ≤ D := by
        rw [← hconst a₀ ha₀3 g]
        exact boxRange_mono hβ Λ _ (Finset.coe_subset.mpr hsub) hmono
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ δ / 2)
      change boxRange (β₀ + s) Λ (mixedField m' a₀ g) (closedCube z d) F
        ≤ δ / 2 * D + M * boxCov (β₀ + s) Λ (mixedField m' a₀ g) F (blockSpin (closedCube z d) (avg β₀ d))
      linarith
    refine h1.trans (le_of_eq ?_)
    have h6 : ∫ g, (δ / 2 * D
          + M * boxCov (β₀ + s) Λ (mixedField m' a₀ g) F (blockSpin (closedCube z d) (avg β₀ d))) ∂fieldLaw ν
        = δ / 2 * D + M * boxMeanCovar (β₀ + s) Λ ν m' a₀ F (blockSpin (closedCube z d) (avg β₀ d)) := by
      rw [integral_add (integrable_const _) hi2, integral_const, probReal_univ, one_smul,
        integral_const_mul]
      rfl
    exact h6
  have h1 := hrange (β₀ + s) (H * d) hN hβm ν hsymm hint hvar ε z d hd le_rfl hχ1 m' a₀ ha₀1 ha₀2 ha₀3 hm0 F hmono
    hdep Λ hΛ
  have h2 := hcovar (β₀ + s) (H * d) hN hβm ν hsymm hint hvar ε z d hd le_rfl hχ1 m' a₀ ha₀1 ha₀2 ha₀3 hm0 F hmono
    hdep Λ hΛ t ht0 ht1
  rw [← hD] at h1 h2
  rw [hDmean]
  exact oscillation_arith hδ hM0 hD0 h1 h2 hprinted hχ2 hMt hχ3

end RandomFieldIsing
