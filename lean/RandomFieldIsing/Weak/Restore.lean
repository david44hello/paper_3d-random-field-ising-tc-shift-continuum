-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.SmallMean
public import RandomFieldIsing.Weak.OneSite

/-!
# Restoring the random fields on a small cube

A weak symmetric random field on a cube changes the mean of an increasing function of the spins far away only
by the order `ε² χ_d` times its range (the central estimate in the proof of Lemma 2.2).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

/-! ### One site -/

/-- A random field at one site of a box. -/
theorem abs_integral_boxPin_add_le (hβ : 0 ≤ β) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) (Λ : Finset Site) (P : Set Site) (η : Site → Bool) (k : Site → ℝ)
    {i : Site} (hi : i ∈ Λ) (F : (Site → Bool) → ℝ) {m₀ : ℝ} (hm₀ : m₀ < 1)
    (hm : |boxPin β Λ k P η fun σ => spin (σ i)| ≤ m₀) (ε : ℝ) :
    |∫ x, boxPin β Λ (fun v => k v + ε * x * if v = i then 1 else 0) P η F ∂ν - boxPin β Λ k P η F|
      ≤ ε ^ 2 / (1 - m₀ ^ 2) * |boxPin β Λ k P η fun σ => spin (σ i)|
        * |boxPin β Λ k P η (fun σ => F σ * spin (σ i))
            - boxPin β Λ k P η F * boxPin β Λ k P η fun σ => spin (σ i)| := by
  have hspin : (fun σ : Λ → Bool => spin (extend Λ σ i)) = fun σ => spin (σ ⟨i, hi⟩) := funext fun σ => by
    simp only [extend, dif_pos hi]
  have hmean : boxPin β Λ k P η (fun σ => spin (σ i))
      = pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => k u) (Subtype.val ⁻¹' P)
          (fun v => η v) fun σ => spin (σ ⟨i, hi⟩) := by
    rw [← hspin]; rfl
  have hcov : boxPin β Λ k P η (fun σ => F σ * spin (σ i))
      - boxPin β Λ k P η F * boxPin β Λ k P η (fun σ => spin (σ i))
      = pinCov (weight (fun u v : Λ => coupling β u v) fun u : Λ => k u) (Subtype.val ⁻¹' P)
          (fun v => η v) (fun σ => F (extend Λ σ)) fun σ => spin (σ ⟨i, hi⟩) := by
    rw [hmean, pinCov]
    have hprod : (fun σ : Λ → Bool => F (extend Λ σ) * spin (extend Λ σ i))
        = fun σ => F (extend Λ σ) * spin (σ ⟨i, hi⟩) := funext fun σ => by rw [← congrFun hspin σ]
    rw [← hprod]
    rfl
  have h := abs_integral_pinMean_sub_le (fun u v : Λ => coupling β u v)
    (fun u v => coupling_nonneg hβ _ _) (fun u : Λ => k u) (Subtype.val ⁻¹' P) (fun v => η v) ⟨i, hi⟩
    (fun σ => F (extend Λ σ)) ν hsymm hint hvar hm₀ (by rw [← hmean]; exact hm) ε
  rw [hcov, hmean]
  have hfield : ∀ x : ℝ, (fun v : Λ => k v + ε * x * if v = (⟨i, hi⟩ : Λ) then (1 : ℝ) else 0)
      = fun v : Λ => k v + ε * x * if (v : Site) = i then (1 : ℝ) else 0 := fun x => funext fun v => by
    simp only [Subtype.ext_iff]
  simp only [hfield] at h
  exact h

/-! ### All sites of a set -/

/-- The coefficients of the random fields: `ε` on `T`, and `a₀` elsewhere. -/
noncomputable def restored (a₀ : Site → ℝ) (ε : ℝ) (T : Finset Site) (x : Site) : ℝ :=
  open scoped Classical in if x ∈ T then ε else a₀ x

theorem restored_of_mem (a₀ : Site → ℝ) (ε : ℝ) {T : Finset Site} {x : Site} (h : x ∈ T) :
    restored a₀ ε T x = ε := by simp only [restored, if_pos h]

theorem restored_of_notMem (a₀ : Site → ℝ) (ε : ℝ) {T : Finset Site} {x : Site} (h : x ∉ T) :
    restored a₀ ε T x = a₀ x := by simp only [restored, if_neg h]

/-- **Restoring one field after the other.**  `u i` bounds the mean of `|E σ_i|` and `κ` the covariance of `F`
with `σ_i`, while the field at `i` is not yet restored. -/
theorem abs_integral_restored_sub_le (hβ : 0 ≤ β) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) (Λ : Finset Site) (P : Finset Site) (η : Site → Bool)
    {F : (Site → Bool) → ℝ} {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) (m a₀ : Site → ℝ) (ε : ℝ) {W : Finset Site}
    (hWΛ : W ⊆ Λ) (ha₀ : ∀ i ∈ W, a₀ i = 0) {m₀ κ : ℝ} (hm₀0 : 0 ≤ m₀) (hm₀ : m₀ < 1) (hκ : 0 ≤ κ)
    (u : Site → ℝ)
    (hmean : ∀ T ⊆ W, ∀ i ∈ W, i ∉ T → ∀ g,
      |boxPin β Λ (mixedField m (restored a₀ ε T) g) P η fun σ => spin (σ i)| ≤ m₀)
    (hsmall : ∀ T ⊆ W, ∀ i ∈ W, i ∉ T →
      ∫ g, |boxPin β Λ (mixedField m (restored a₀ ε T) g) P η fun σ => spin (σ i)| ∂fieldLaw ν ≤ u i)
    (hcov : ∀ T ⊆ W, ∀ i ∈ W, i ∉ T → ∀ g,
      |boxPin β Λ (mixedField m (restored a₀ ε T) g) P η (fun σ => F σ * spin (σ i))
        - boxPin β Λ (mixedField m (restored a₀ ε T) g) P η F
          * boxPin β Λ (mixedField m (restored a₀ ε T) g) P η fun σ => spin (σ i)| ≤ κ) :
    |∫ g, boxPin β Λ (mixedField m (restored a₀ ε W) g) P η F ∂fieldLaw ν
        - ∫ g, boxPin β Λ (mixedField m a₀ g) P η F ∂fieldLaw ν|
      ≤ ε ^ 2 / (1 - m₀ ^ 2) * κ * ∑ i ∈ W, u i := by
  classical
  have hden : 0 < 1 - m₀ ^ 2 := by nlinarith
  have hcont : ∀ (a : Site → ℝ) (K : (Site → Bool) → ℝ),
      Continuous fun g : Site → ℝ => boxPin β Λ (mixedField m a g) P η K := fun a K =>
    (continuous_boxPin β Λ P η K).comp (continuous_mixedField m a)
  have hbd : ∀ (a : Site → ℝ) (g : Site → ℝ), |boxPin β Λ (mixedField m a g) P η F| ≤ M := fun a g =>
    abs_boxPin_le hβ Λ _ _ η hM
  have key : ∀ T ⊆ W, |∫ g, boxPin β Λ (mixedField m (restored a₀ ε T) g) P η F ∂fieldLaw ν
        - ∫ g, boxPin β Λ (mixedField m a₀ g) P η F ∂fieldLaw ν|
      ≤ ε ^ 2 / (1 - m₀ ^ 2) * κ * ∑ i ∈ T, u i := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have h0 : restored a₀ ε ∅ = a₀ := funext fun x => restored_of_notMem a₀ ε (Finset.notMem_empty x)
      simp [h0]
    | insert i T hiT ih =>
      intro hT
      have hTW : T ⊆ W := (Finset.subset_insert i T).trans hT
      have hiW : i ∈ W := hT (Finset.mem_insert_self i T)
      have hiΛ : i ∈ Λ := hWΛ hiW
      have h1 := ih hTW
      have hup : ∀ (g : Site → ℝ) (t : ℝ),
          mixedField m (restored a₀ ε (insert i T)) (Function.update g i t)
            = fun v => mixedField m (restored a₀ ε T) g v + ε * t * if v = i then 1 else 0 := by
        intro g t
        funext v
        by_cases hv : v = i
        · subst hv
          simp only [mixedField, restored_of_mem a₀ ε (Finset.mem_insert_self v T),
            restored_of_notMem a₀ ε hiT, ha₀ v hiW, Function.update_self, if_true]
          ring
        · have h2 : restored a₀ ε (insert i T) v = restored a₀ ε T v := by
            simp only [restored, Finset.mem_insert, hv, false_or]
          simp only [mixedField, h2, Function.update_of_ne hv, if_neg hv]
          ring
      have h2 := integral_update_field ν i
        (hcont (restored a₀ ε (insert i T)) F).measurable (hbd (restored a₀ ε (insert i T)))
      simp only [hup] at h2
      have hi1 := integrable_of_continuous_bounded ν (hcont (restored a₀ ε T) F) (hbd (restored a₀ ε T))
      have hi2 : Integrable (fun g : Site → ℝ =>
          |boxPin β Λ (mixedField m (restored a₀ ε T) g) P η fun σ => spin (σ i)|) (fieldLaw ν) :=
        (integrable_of_continuous_bounded ν (hcont (restored a₀ ε T) fun σ => spin (σ i)) (M := 1)
          fun g => abs_boxPin_le hβ Λ _ _ η fun σ => (abs_spin _).le).abs
      have h3 : |∫ g, boxPin β Λ (mixedField m (restored a₀ ε (insert i T)) g) P η F ∂fieldLaw ν
            - ∫ g, boxPin β Λ (mixedField m (restored a₀ ε T) g) P η F ∂fieldLaw ν|
          ≤ ε ^ 2 / (1 - m₀ ^ 2) * κ * u i := by
        rw [h2.2, ← integral_sub h2.1 hi1]
        refine (abs_integral_le_integral_abs).trans ?_
        refine (integral_mono (h2.1.sub hi1).abs (hi2.const_mul (ε ^ 2 / (1 - m₀ ^ 2) * κ)) fun g => ?_).trans ?_
        · refine (abs_integral_boxPin_add_le hβ ν hsymm hint hvar Λ P η _ hiΛ F hm₀
            (hmean T hTW i hiW hiT g) ε).trans ?_
          have h4 := hcov T hTW i hiW hiT g
          have h5 : 0 ≤ ε ^ 2 / (1 - m₀ ^ 2)
              * |boxPin β Λ (mixedField m (restored a₀ ε T) g) P η fun σ => spin (σ i)| := by positivity
          refine (mul_le_mul_of_nonneg_left h4 h5).trans (le_of_eq ?_)
          ring
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hsmall T hTW i hiW hiT) (by positivity)
      rw [Finset.sum_insert hiT, mul_add]
      have h6 := abs_sub_le (∫ g, boxPin β Λ (mixedField m (restored a₀ ε (insert i T)) g) P η F ∂fieldLaw ν)
        (∫ g, boxPin β Λ (mixedField m (restored a₀ ε T) g) P η F ∂fieldLaw ν)
        (∫ g, boxPin β Λ (mixedField m a₀ g) P η F ∂fieldLaw ν)
      linarith
  exact key W Finset.Subset.rfl

end RandomFieldIsing
