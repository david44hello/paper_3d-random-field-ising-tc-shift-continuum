-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.SiteMean
public import RandomFieldIsing.Field.Average

/-!
# Thinned fields

A field with the law `(1 - s) δ_0 + s ν` is kept with probability `s` and is zero otherwise.  The mean of a function of
finitely many thinned fields is the polynomial `∑_S s^|S| (1 - s)^|V ∖ S| F(S)`, where `F(S)` is the mean when exactly the
fields in `S` are kept (`integral_thinLaw_fields`).  The derivative of such a polynomial in `s` is a sum over the sites
(`hasDerivAt_thinSum`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-! ### The polynomial -/

/-- The mean of `F(S)` when each site of `V` belongs to `S` with probability `s`, independently. -/
noncomputable def thinSum (s : ℝ) (V : Finset Site) (F : Finset Site → ℝ) : ℝ :=
  ∑ S ∈ V.powerset, s ^ S.card * (1 - s) ^ (V.card - S.card) * F S

theorem thinSum_empty (s : ℝ) (F : Finset Site → ℝ) : thinSum s ∅ F = F ∅ := by
  simp [thinSum]

theorem thinSum_sub (s : ℝ) (V : Finset Site) (F G : Finset Site → ℝ) :
    thinSum s V (fun S => F S - G S) = thinSum s V F - thinSum s V G := by
  rw [thinSum, thinSum, thinSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem thinSum_congr (s : ℝ) {V : Finset Site} {F G : Finset Site → ℝ} (h : ∀ S, S ⊆ V → F S = G S) :
    thinSum s V F = thinSum s V G :=
  Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.mp hS)]

theorem thinSum_const_mul (s c : ℝ) (V : Finset Site) (F : Finset Site → ℝ) :
    thinSum s V (fun S => c * F S) = c * thinSum s V F := by
  rw [thinSum, thinSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem continuous_thinSum (V : Finset Site) (F : Finset Site → ℝ) : Continuous fun s : ℝ => thinSum s V F :=
  continuous_finset_sum _ fun S _ =>
    ((continuous_id'.pow _).mul ((continuous_const.sub continuous_id').pow _)).mul continuous_const

/-- One more site. -/
theorem thinSum_insert {V : Finset Site} {a : Site} (ha : a ∉ V) (s : ℝ) (F : Finset Site → ℝ) :
    thinSum s (insert a V) F = (1 - s) * thinSum s V F + s * thinSum s V fun S => F (insert a S) := by
  classical
  rw [thinSum, Finset.sum_powerset_insert ha, thinSum, thinSum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [Finset.card_insert_of_notMem ha, show V.card + 1 - S.card = V.card - S.card + 1 by omega, pow_succ]
    ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS,
      show V.card + 1 - (S.card + 1) = V.card - S.card by omega, pow_succ]
    ring

/-- **The derivative** is the sum over the sites of the effect of keeping one more site. -/
theorem hasDerivAt_thinSum (V : Finset Site) : ∀ (F : Finset Site → ℝ) (s : ℝ),
    HasDerivAt (fun s : ℝ => thinSum s V F) (∑ u ∈ V, thinSum s (V.erase u) fun S => F (insert u S) - F S) s := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    intro F s
    simp only [thinSum_empty, Finset.sum_empty]
    exact hasDerivAt_const s _
  | insert a V ha ih =>
    intro F s
    have h1 := ((hasDerivAt_id' s).const_sub 1).mul (ih F s)
    have h2 := (hasDerivAt_id' s).mul (ih (fun S => F (insert a S)) s)
    have h3 : (fun t : ℝ => thinSum t (insert a V) F)
        = fun t : ℝ => (1 - t) * thinSum t V F + t * thinSum t V fun S => F (insert a S) :=
      funext fun t => thinSum_insert ha t F
    rw [h3]
    refine (h1.add h2).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, thinSum_sub]
    have h4 : ∀ u ∈ V, thinSum s ((insert a V).erase u) (fun S => F (insert u S) - F S)
        = (1 - s) * thinSum s (V.erase u) (fun S => F (insert u S) - F S)
          + s * thinSum s (V.erase u) fun S => F (insert a (insert u S)) - F (insert a S) := fun u hu => by
      have hau : a ≠ u := fun h => ha (h ▸ hu)
      rw [Finset.erase_insert_of_ne hau, thinSum_insert fun h => ha (Finset.mem_of_mem_erase h)]
      simp only [Finset.insert_comm u a]
    rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-- The value at `s = 1` is the value at `s = 0` plus the integral of the derivative. -/
theorem sub_eq_integral_thinSum (V : Finset Site) (F : Finset Site → ℝ) :
    F V - F ∅ = ∫ s in (0 : ℝ)..1, ∑ u ∈ V, thinSum s (V.erase u) fun S => F (insert u S) - F S := by
  classical
  have h0 : thinSum 0 V F = F ∅ := by
    rw [thinSum, Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)), zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.empty_mem_powerset V) h
  have h1 : thinSum 1 V F = F V := by
    rw [thinSum, Finset.sum_eq_single V]
    · simp
    · intro S hS hSV
      have h2 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS, hSV⟩)
      rw [sub_self, zero_pow (by omega), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_powerset_self V) h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_thinSum V F s)
    ((continuous_finset_sum _ fun u _ => continuous_thinSum _ _).intervalIntegrable _ _), h0, h1]

/-! ### The law -/

/-- The number `s`, moved to the interval `[0, 1]`. -/
noncomputable def unitPart (s : ℝ) : ℝ := max 0 (min 1 s)

theorem unitPart_nonneg (s : ℝ) : 0 ≤ unitPart s := le_max_left _ _

theorem unitPart_le_one (s : ℝ) : unitPart s ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem unitPart_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : unitPart s = s := by
  rw [unitPart, min_eq_right h1, max_eq_right h0]

theorem continuous_unitPart : Continuous unitPart := continuous_const.max (continuous_const.min continuous_id')

/-- The law `(1 - s) δ_0 + s ν` of a field that is kept with probability `s`. -/
noncomputable def thinLaw (ν : Measure ℝ) (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - unitPart s) • Measure.dirac 0 + ENNReal.ofReal (unitPart s) • ν

instance isProbabilityMeasure_thinLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ) :
    IsProbabilityMeasure (thinLaw ν s) := by
  refine ⟨?_⟩
  rw [thinLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith [unitPart_le_one s]) (unitPart_nonneg s),
    sub_add_cancel, ENNReal.ofReal_one]

theorem integrable_thinLaw {ν : Measure ℝ} (s : ℝ) {f : ℝ → ℝ} (hf : Integrable f ν) : Integrable f (thinLaw ν s) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    (hf.smul_measure ENNReal.ofReal_ne_top)

theorem integral_thinLaw {ν : Measure ℝ} (s : ℝ) {f : ℝ → ℝ} (hf : Integrable f ν) :
    ∫ x, f x ∂thinLaw ν s = (1 - unitPart s) * f 0 + unitPart s * ∫ x, f x ∂ν := by
  rw [thinLaw, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (hf.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by linarith [unitPart_le_one s]), ENNReal.toReal_ofReal (unitPart_nonneg s), smul_eq_mul,
    smul_eq_mul]

theorem measurable_cutField (Q : Finset Site) : Measurable fun g : Site → ℝ => cutField Q g :=
  measurable_pi_iff.mpr fun x => by
    by_cases hx : x ∈ Q
    · simp only [cutField, if_pos hx]
      exact measurable_pi_apply x
    · simp only [cutField, if_neg hx]
      exact measurable_const

theorem cutField_insert_update {S : Finset Site} {a : Site} (ha : a ∉ S) (g : Site → ℝ) (t : ℝ) :
    cutField (insert a S) (Function.update g a t) = Function.update (cutField S g) a t := by
  classical
  funext x
  by_cases hx : x = a
  · subst hx
    rw [cutField, if_pos (Finset.mem_insert_self x S), Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hx]
    by_cases hxS : x ∈ S
    · rw [cutField, if_pos (Finset.mem_insert_of_mem hxS), Function.update_of_ne hx, cutField, if_pos hxS]
    · rw [cutField, if_neg fun h => (Finset.mem_insert.mp h).elim hx hxS, cutField, if_neg hxS]

theorem update_cutField_zero {S : Finset Site} {a : Site} (ha : a ∉ S) (g : Site → ℝ) :
    Function.update (cutField S g) a 0 = cutField S g := by
  classical
  refine Function.update_eq_self_iff.mpr ?_
  rw [cutField, if_neg ha]

/-- **The mean over thinned fields.**  The function `H` depends only on the fields in `Q`. -/
theorem integral_thinLaw_fields (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ) (Q : Finset Site) :
    ∀ {H : (Site → ℝ) → ℝ}, Measurable H → ∀ {M : ℝ}, (∀ g, |H g| ≤ M) →
      ∫ g, H (cutField Q g) ∂fieldLaw (thinLaw ν s)
        = thinSum (unitPart s) Q fun S => ∫ g, H (cutField S g) ∂fieldLaw ν := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    intro H hH M hM
    have h : ∀ g : Site → ℝ, cutField ∅ g = fun _ => 0 := fun g => funext fun x => by simp [cutField]
    simp only [thinSum_empty, h, integral_const, probReal_univ, one_smul]
  | insert a Q ha ih =>
    intro H hH M hM
    have hup : Measurable fun p : (Site → ℝ) × ℝ => Function.update p.1 a p.2 := measurable_update'
    set Ha : (Site → ℝ) → ℝ := fun k => ∫ t, H (Function.update k a t) ∂ν with hHa
    have hHam : Measurable Ha := ((hH.comp hup).stronglyMeasurable.integral_prod_right').measurable
    have hint : ∀ k : Site → ℝ, Integrable (fun t => H (Function.update k a t)) ν := fun k =>
      Integrable.of_bound (hH.comp (measurable_update k)).aestronglyMeasurable M (Eventually.of_forall fun t => hM _)
    have hHab : ∀ k, |Ha k| ≤ M := fun k => by
      have h1 := norm_integral_le_of_norm_le_const (μ := ν) (f := fun t => H (Function.update k a t)) (C := M)
        (Eventually.of_forall fun t => hM _)
      rwa [probReal_univ, mul_one] at h1
    have hins : ∀ S : Finset Site, a ∉ S → ∫ g, H (cutField (insert a S) g) ∂fieldLaw ν = ∫ g, Ha (cutField S g) ∂fieldLaw ν :=
      fun S haS => by
        rw [(integral_update_field ν a (H := fun g => H (cutField (insert a S) g))
          (hH.comp (measurable_cutField _)) fun g => hM _).2]
        simp only [cutField_insert_update haS, hHa]
    have hQ := (integral_update_field (thinLaw ν s) a (H := fun g => H (cutField (insert a Q) g))
      (hH.comp (measurable_cutField _)) fun g => hM _).2
    rw [hQ]
    simp only [cutField_insert_update ha]
    have hinner : ∀ g : Site → ℝ, ∫ t, H (Function.update (cutField Q g) a t) ∂thinLaw ν s
        = (1 - unitPart s) * H (cutField Q g) + unitPart s * Ha (cutField Q g) := fun g => by
      rw [integral_thinLaw s (hint _), update_cutField_zero ha]
    simp only [hinner]
    have hi1 : Integrable (fun g : Site → ℝ => H (cutField Q g)) (fieldLaw (thinLaw ν s)) :=
      Integrable.of_bound (hH.comp (measurable_cutField _)).aestronglyMeasurable M (Eventually.of_forall fun g => hM _)
    have hi2 : Integrable (fun g : Site → ℝ => Ha (cutField Q g)) (fieldLaw (thinLaw ν s)) :=
      Integrable.of_bound (hHam.comp (measurable_cutField _)).aestronglyMeasurable M (Eventually.of_forall fun g => hHab _)
    rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul, ih hH hM, ih hHam hHab,
      thinSum_insert ha]
    congr 2
    exact thinSum_congr _ fun S hS => (hins S fun h => ha (hS h)).symm

end RandomFieldIsing
