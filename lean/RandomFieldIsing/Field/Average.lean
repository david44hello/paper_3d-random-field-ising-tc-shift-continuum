-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.SingleSite
public import RandomFieldIsing.Proofs.Intervals

/-!
# Averaging the range of one spin over the random fields
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-! ### Changing one field -/

/-- An independent new value of one field does not change the law of the fields. -/
theorem measurePreserving_update_field (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Site) :
    MeasurePreserving (fun p : (Site → ℝ) × ℝ => Function.update p.1 i p.2) ((fieldLaw ν).prod ν)
      (fieldLaw ν) := by
  classical
  refine ⟨measurable_update', ?_⟩
  refine Measure.eq_infinitePi (μ := fun _ : Site => ν) fun s t ht => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
  have hpre : (fun p : (Site → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.pi s t)
      = (Set.pi (s.erase i : Finset Site) t) ×ˢ (if i ∈ s then t i else Set.univ) := by
    ext ⟨g, u⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun j hj => by simpa [Function.update_of_ne hj.1] using h j hj.2, ?_⟩
      split_ifs with hi
      · simpa using h i hi
      · trivial
    · rintro ⟨h1, h2⟩ j hj
      by_cases hji : j = i
      · subst hji
        rw [if_pos hj] at h2
        simpa using h2
      · rw [Function.update_of_ne hji]
        exact h1 j ⟨hji, hj⟩
  rw [hpre, Measure.prod_prod, fieldLaw, Measure.infinitePi_pi _ fun j _ => ht j]
  split_ifs with hi
  · exact Finset.prod_erase_mul s (fun j => ν (t j)) hi
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hi]

/-- One may average over the field at `i` first. -/
theorem integral_update_field (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Site) {H : (Site → ℝ) → ℝ}
    (hH : Measurable H) {M : ℝ} (hM : ∀ g, |H g| ≤ M) :
    Integrable (fun g => ∫ t, H (Function.update g i t) ∂ν) (fieldLaw ν) ∧
      ∫ g, H g ∂fieldLaw ν = ∫ g, ∫ t, H (Function.update g i t) ∂ν ∂fieldLaw ν := by
  have hmp := measurePreserving_update_field ν i
  have hint : Integrable (fun p : (Site → ℝ) × ℝ => H (Function.update p.1 i p.2))
      ((fieldLaw ν).prod ν) :=
    Integrable.of_bound (hH.comp hmp.measurable).aestronglyMeasurable M
      (Eventually.of_forall fun p => hM _)
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [← integral_prod _ hint, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hH.aestronglyMeasurable)]
  rw [hmp.map_eq]

/-- A centred function of the field at `i` is orthogonal to every function of the other fields. -/
theorem integral_centred_mul (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Site) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ1 : ∀ x, |ψ x| ≤ 1) (hψ0 : ∫ x, ψ x ∂ν = 0) {K : (Site → ℝ) → ℝ}
    (hK : Measurable K) {M : ℝ} (hM : ∀ g, |K g| ≤ M) (hKi : ∀ g t, K (Function.update g i t) = K g) :
    ∫ g, ψ (g i) * K g ∂fieldLaw ν = 0 := by
  have hb : ∀ g : Site → ℝ, |ψ (g i) * K g| ≤ M := fun g => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hψ1 _)).trans (hM g)
  have h := (integral_update_field ν i (H := fun g => ψ (g i) * K g)
    ((hψ.comp (measurable_pi_apply i)).mul hK) hb).2
  rw [h]
  simp only [Function.update_self, hKi, integral_mul_const, hψ0, zero_mul, integral_zero]

/-! ### The square of a sum of centred independent terms -/

/-- `E |∑ ψ(g i)| K ≤ √|P| E K` for a nonnegative function `K` of the fields outside `P`. -/
theorem integral_abs_sum_mul_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ1 : ∀ x, |ψ x| ≤ 1) (hψ0 : ∫ x, ψ x ∂ν = 0) (P : Finset Site)
    {K : (Site → ℝ) → ℝ} (hK : Measurable K) (hK0 : ∀ g, 0 ≤ K g) {M : ℝ} (hM : ∀ g, |K g| ≤ M)
    (hKi : ∀ i ∈ P, ∀ g t, K (Function.update g i t) = K g) :
    ∫ g, |∑ i ∈ P, ψ (g i)| * K g ∂fieldLaw ν ≤ √P.card * ∫ g, K g ∂fieldLaw ν := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  have hcard : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
  set s := √(P.card : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hcard
  have hs2 : s * s = P.card := Real.mul_self_sqrt hcard.le
  have hψi : ∀ i : Site, Measurable fun g : Site → ℝ => ψ (g i) := fun i => hψ.comp (measurable_pi_apply i)
  have hψa : ∀ x, ψ x * ψ x ≤ 1 := fun x => by
    have := abs_le.mp (hψ1 x); nlinarith
  have hKint : Integrable K (fieldLaw ν) :=
    Integrable.of_bound hK.aestronglyMeasurable M (Eventually.of_forall hM)
  have hprod : ∀ i j : Site, ∀ g : Site → ℝ, |ψ (g i) * (ψ (g j) * K g)| ≤ M := fun i j g => by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (hψ1 _)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hψ1 _)).trans (hM g))
  have hijint : ∀ i j : Site, Integrable (fun g : Site → ℝ => ψ (g i) * (ψ (g j) * K g)) (fieldLaw ν) :=
    fun i j => Integrable.of_bound ((hψi i).mul ((hψi j).mul hK)).aestronglyMeasurable M
      (Eventually.of_forall (hprod i j))
  have hij : ∀ i ∈ P, ∀ j ∈ P, ∫ g, ψ (g i) * (ψ (g j) * K g) ∂fieldLaw ν
      ≤ if i = j then ∫ g, K g ∂fieldLaw ν else 0 := by
    intro i hi j hj
    split_ifs with h
    · subst h
      refine integral_mono (hijint i i) hKint fun g => ?_
      change ψ (g i) * (ψ (g i) * K g) ≤ K g
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (hK0 g) (hψa _)
    · refine le_of_eq (integral_centred_mul ν i hψ hψ1 hψ0 ((hψi j).mul hK) (M := M) (fun g => ?_)
        fun g t => ?_)
      · change |ψ (g j) * K g| ≤ M
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hψ1 _)).trans (hM g)
      · change ψ (Function.update g i t j) * K (Function.update g i t) = ψ (g j) * K g
        rw [Function.update_of_ne (Ne.symm h), hKi i hi]
  have hsq : ∀ g : Site → ℝ, (∑ i ∈ P, ψ (g i)) ^ 2 * K g
      = ∑ i ∈ P, ∑ j ∈ P, ψ (g i) * (ψ (g j) * K g) := fun g => by
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hsqint : Integrable (fun g : Site → ℝ => (∑ i ∈ P, ψ (g i)) ^ 2 * K g) (fieldLaw ν) := by
    simp only [hsq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hijint i j
  have hsqle : ∫ g, (∑ i ∈ P, ψ (g i)) ^ 2 * K g ∂fieldLaw ν ≤ P.card * ∫ g, K g ∂fieldLaw ν := by
    simp only [hsq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hijint i j]
    calc ∑ i ∈ P, ∫ g, ∑ j ∈ P, ψ (g i) * (ψ (g j) * K g) ∂fieldLaw ν
        ≤ ∑ i ∈ P, ∫ g, K g ∂fieldLaw ν := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [integral_finsetSum _ fun j _ => hijint i j]
          refine (Finset.sum_le_sum fun j hj => hij i hi j hj).trans ?_
          rw [Finset.sum_ite_eq P i, if_pos hi]
      _ = P.card * ∫ g, K g ∂fieldLaw ν := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpt : ∀ g : Site → ℝ, |∑ i ∈ P, ψ (g i)| * K g
      ≤ (2 * s)⁻¹ * ((∑ i ∈ P, ψ (g i)) ^ 2 * K g) + s / 2 * K g := fun g => by
    have h1 : |∑ i ∈ P, ψ (g i)| ≤ (2 * s)⁻¹ * (∑ i ∈ P, ψ (g i)) ^ 2 + s / 2 := by
      rw [← sq_abs (∑ i ∈ P, ψ (g i))]
      set y := |∑ i ∈ P, ψ (g i)|
      have h2 : (2 * s)⁻¹ * y ^ 2 + s / 2 - y = (2 * s)⁻¹ * (y - s) ^ 2 := by field_simp; ring
      have h3 : 0 ≤ (2 * s)⁻¹ * (y - s) ^ 2 := by positivity
      linarith
    calc |∑ i ∈ P, ψ (g i)| * K g ≤ ((2 * s)⁻¹ * (∑ i ∈ P, ψ (g i)) ^ 2 + s / 2) * K g :=
          mul_le_mul_of_nonneg_right h1 (hK0 g)
      _ = _ := by ring
  have hsum : Measurable fun g : Site → ℝ => ∑ i ∈ P, ψ (g i) := Finset.measurable_sum _ fun i _ => hψi i
  have habsint : Integrable (fun g : Site → ℝ => |∑ i ∈ P, ψ (g i)| * K g) (fieldLaw ν) := by
    refine Integrable.of_bound ((measurable_norm.comp hsum).mul hK).aestronglyMeasurable (P.card * M)
      (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (hM g) (abs_nonneg _) hcard.le
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => hψ1 (g i)).trans_eq ?_
    rw [nsmul_eq_mul, mul_one]
  refine (integral_mono habsint ((hsqint.const_mul _).add (hKint.const_mul _)) hpt).trans ?_
  rw [integral_add' (hsqint.const_mul _) (hKint.const_mul _), integral_const_mul, integral_const_mul]
  have h4 : (2 * s)⁻¹ * (P.card * ∫ g, K g ∂fieldLaw ν) + s / 2 * ∫ g, K g ∂fieldLaw ν
      = s * ∫ g, K g ∂fieldLaw ν := by
    rw [← hs2]; field_simp; ring
  rw [← h4]
  exact add_le_add (mul_le_mul_of_nonneg_left hsqle (by positivity)) le_rfl

/-- The summation over the sites: `G - G₀` lies between `0` and `K`, and the fields on `P` enter only in `G`. -/
private theorem sum_le_of_centred (ν : Measure ℝ) [IsProbabilityMeasure ν] {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ1 : ∀ x, |ψ x| ≤ 1) (hψ0 : ∫ x, ψ x ∂ν = 0) (P : Finset Site)
    {G G₀ K : (Site → ℝ) → ℝ} (hG : Measurable G) (hG₀ : Measurable G₀) (hK : Measurable K)
    (hG1 : ∀ g, |G g| ≤ 3) (hG₀1 : ∀ g, |G₀ g| ≤ 3) (hK1 : ∀ g, |K g| ≤ 2) (hK0 : ∀ g, 0 ≤ K g)
    (hdiff : ∀ g, 0 ≤ G g - G₀ g ∧ G g - G₀ g ≤ K g)
    (hG₀i : ∀ i ∈ P, ∀ g t, G₀ (Function.update g i t) = G₀ g)
    (hKi : ∀ i ∈ P, ∀ g t, K (Function.update g i t) = K g) {c : ℝ} {S : Site → ℝ}
    (hone : ∀ i ∈ P, c * S i ≤ ∫ g, ψ (g i) * G g ∂fieldLaw ν) :
    c * ∑ i ∈ P, S i ≤ √P.card * ∫ g, K g ∂fieldLaw ν := by
  have hψi : ∀ i : Site, Measurable fun g : Site → ℝ => ψ (g i) := fun i => hψ.comp (measurable_pi_apply i)
  have hint : ∀ (H : (Site → ℝ) → ℝ), Measurable H → (∀ g, |H g| ≤ 3) → ∀ i : Site,
      Integrable (fun g : Site → ℝ => ψ (g i) * H g) (fieldLaw ν) := fun H hH hH1 i =>
    Integrable.of_bound ((hψi i).mul hH).aestronglyMeasurable 3 (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hψ1 _)).trans (hH1 g))
  have habsint : Integrable (fun g : Site → ℝ => |∑ i ∈ P, ψ (g i)| * K g) (fieldLaw ν) := by
    refine Integrable.of_bound ((measurable_norm.comp (Finset.measurable_sum _ fun i _ => hψi i)).mul
      hK).aestronglyMeasurable (P.card * 2) (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (hK1 g) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => hψ1 (g i)).trans_eq ?_
    rw [nsmul_eq_mul, mul_one]
  refine le_trans ?_ (integral_abs_sum_mul_le ν hψ hψ1 hψ0 P hK hK0 hK1 hKi)
  calc c * ∑ i ∈ P, S i ≤ ∑ i ∈ P, ∫ g, ψ (g i) * G g ∂fieldLaw ν := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hone
    _ = ∑ i ∈ P, ∫ g, (ψ (g i) * G g - ψ (g i) * G₀ g) ∂fieldLaw ν := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [integral_sub (hint G hG hG1 i) (hint G₀ hG₀ hG₀1 i),
          integral_centred_mul ν i hψ hψ1 hψ0 hG₀ hG₀1 (hG₀i i hi), sub_zero]
    _ = ∫ g, ∑ i ∈ P, (ψ (g i) * G g - ψ (g i) * G₀ g) ∂fieldLaw ν :=
        (integral_finsetSum _ fun i _ => (hint G hG hG1 i).sub (hint G₀ hG₀ hG₀1 i)).symm
    _ ≤ ∫ g, |∑ i ∈ P, ψ (g i)| * K g ∂fieldLaw ν := by
        refine integral_mono (integrable_finsetSum _ fun i _ =>
          (hint G hG hG1 i).sub (hint G₀ hG₀ hG₀1 i)) habsint fun g => ?_
        have h1 : ∑ i ∈ P, (ψ (g i) * G g - ψ (g i) * G₀ g) = (∑ i ∈ P, ψ (g i)) * (G g - G₀ g) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        change ∑ i ∈ P, (ψ (g i) * G g - ψ (g i) * G₀ g) ≤ |∑ i ∈ P, ψ (g i)| * K g
        rw [h1]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hdiff g).1).trans
          (mul_le_mul_of_nonneg_left (hdiff g).2 (abs_nonneg _))

/-- A new value of the field at `i` in a mixed field. -/
private theorem mixedField_update {m a : Site → ℝ} {i : Site} {ρ : ℝ} (hi : m i = 0 ∧ a i = ρ)
    (g : Site → ℝ) (t : ℝ) :
    mixedField m a (Function.update g i t) = Function.update (mixedField m a g) i (ρ * t) := by
  funext x
  by_cases hx : x = i
  · subst hx
    simp [mixedField, hi.1, hi.2]
  · simp [mixedField, Function.update_of_ne hx]

/-- The estimate for one site, from the lower bound for the law `ν`. -/
theorem mul_integral_boxRange_single_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hψ1 : ∀ x, |ψ x| ≤ 1) {β U c ρ : ℝ} (hβ : 0 ≤ β) (hU : 6 * β ≤ U)
    (hlow : ∀ u : ℝ, |u| ≤ U → ∀ D : ℝ, 0 ≤ D → ∀ A : ℝ,
      c * ρ * D ≤ ∫ x, ψ x * (A + D / 2 * Real.tanh (u + ρ * x)) ∂ν)
    {Λ : Finset Site} {i : Site} (hiΛ : i ∈ Λ) {m a : Site → ℝ} (hi : m i = 0 ∧ a i = ρ)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) (hF1 : ∀ σ, |F σ| ≤ 1) :
    c * ρ * ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν
      ≤ ∫ g, ψ (g i) * boxExpect β Λ (mixedField m a g) F ∂fieldLaw ν := by
  have hG1 : ∀ g, |boxExpect β Λ (mixedField m a g) F| ≤ 1 := fun g =>
    abs_gibbsMean_le _ _ _ 1 fun σ => hF1 _
  have hGm : Measurable fun g => boxExpect β Λ (mixedField m a g) F :=
    ((continuous_boxExpect β Λ F).comp (continuous_mixedField m a)).measurable
  obtain ⟨hint, heq⟩ := integral_update_field ν i
    (H := fun g => ψ (g i) * boxExpect β Λ (mixedField m a g) F) (M := 1)
    ((hψ.comp (measurable_pi_apply i)).mul hGm) fun g => by
      rw [abs_mul]; exact mul_le_one₀ (hψ1 _) (abs_nonneg _) (hG1 g)
  have hDint : Integrable (fun g => boxRange β Λ (mixedField m a g) {i} F) (fieldLaw ν) := by
    simpa only [Finset.coe_singleton] using integrable_boxRange hβ ν Λ m a {i} hF1
  rw [heq, ← integral_const_mul]
  refine integral_mono (hDint.const_mul _) hint fun g => ?_
  obtain ⟨u, A, hu, hA⟩ := exists_boxExpect_update hβ hiΛ (mixedField m a g) F
  refine (hlow u (hu.trans hU) (boxRange β Λ (mixedField m a g) {i} F)
    (boxRange_nonneg hβ Λ _ _ hF) A).trans_eq (integral_congr_ae (Eventually.of_forall fun t => ?_))
  simp only [Function.update_self, mixedField_update hi, hA]

/-- The centred indicator of a half line. -/
private theorem centred_indicator (ν : Measure ℝ) [IsProbabilityMeasure ν] (q : ℝ) :
    (Measurable fun x : ℝ => (if q ≤ x then (1 : ℝ) else 0) - ν.real (Set.Ici q)) ∧
      (∀ x : ℝ, |(if q ≤ x then (1 : ℝ) else 0) - ν.real (Set.Ici q)| ≤ 1) ∧
      ∫ x, ((if q ≤ x then (1 : ℝ) else 0) - ν.real (Set.Ici q)) ∂ν = 0 := by
  have hp0 : 0 ≤ ν.real (Set.Ici q) := measureReal_nonneg
  have hp1 : ν.real (Set.Ici q) ≤ 1 := measureReal_le_one
  refine ⟨(Measurable.ite measurableSet_Ici measurable_const measurable_const).sub measurable_const,
    fun x => ?_, ?_⟩
  · split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have hind : (fun x => if q ≤ x then (1 : ℝ) else 0) = (Set.Ici q).indicator fun _ => 1 := by
      funext x; simp [Set.indicator, Set.mem_Ici]
    have hi : Integrable (fun x => if q ≤ x then (1 : ℝ) else 0) ν := by
      rw [hind]; exact (integrable_const 1).indicator measurableSet_Ici
    rw [integral_sub hi (integrable_const _), hind, integral_indicator_const _ measurableSet_Ici]
    simp

/-- A bounded centred test function that sees the change of a `tanh` in the field. -/
theorem exists_test_function (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1)
    {U ρmax : ℝ} (hU : 0 ≤ U) (hρ : 0 < ρmax) :
    ∃ (c : ℝ) (ψ : ℝ → ℝ), 0 < c ∧ Measurable ψ ∧ (∀ x, |ψ x| ≤ 1) ∧ ∫ x, ψ x ∂ν = 0 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax → ∀ u : ℝ, |u| ≤ U → ∀ D : ℝ, 0 ≤ D → ∀ A : ℝ,
        c * ρ * D ≤ ∫ x, ψ x * (A + D / 2 * Real.tanh (u + ρ * x)) ∂ν := by
  obtain ⟨a₁, b₁, a₂, b₂, hba, h₁, h₂⟩ := nonconstant_two_intervals_proof ν hν
  obtain ⟨c, hc, hlow⟩ := two_interval_lower_bound_proof ν (m := a₂) hba le_rfl h₁ h₂ hU hρ
  obtain ⟨hψ, hψ1, hψ0⟩ := centred_indicator ν a₂
  exact ⟨c, _, hc, hψ, hψ1, hψ0, fun ρ h1 h2 => hlow ρ ⟨h1, h2⟩⟩

/-- The averaged field derivative with the strength `ρ` of the field on the left. -/
theorem exists_mul_sum_integral_boxRange_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ a : ℝ, ν {a} < 1) {βmax ρmax : ℝ} (hmax : 0 < ρmax) :
    ∃ c : ℝ, 0 < c ∧ ∀ β ∈ Set.Icc 0 βmax, ∀ ρ ∈ Set.Ioc 0 ρmax, ∀ (Λ P Q : Finset Site)
      (m a : Site → ℝ) (F : (Site → Bool) → ℝ), P ⊆ Q → Q ⊆ Λ → (∀ x ∈ P, m x = 0 ∧ a x = ρ) →
      Monotone F → (∀ σ, |F σ| ≤ 1) →
      c * ρ * ∑ i ∈ P, ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν
        ≤ √P.card * ∫ g, boxRange β Λ (mixedField m a g) Q F ∂fieldLaw ν := by
  obtain ⟨c, ψ, hc, hψ, hψ1, hψ0, hlow⟩ := exists_test_function ν hν (U := 6 * |βmax|) (by positivity)
    hmax
  refine ⟨c, hc, ?_⟩
  intro β hβ ρ hρ Λ P Q m a F hPQ hQ hfield hF hF1
  have hβ0 : 0 ≤ β := hβ.1
  have hU : 6 * β ≤ 6 * |βmax| := by
    have := hβ.2.trans (le_abs_self βmax)
    linarith
  have hw := continuous_mixedField m a
  have hoff : ∀ i ∈ P, ∀ (g : Site → ℝ) (t : ℝ), ∀ x ∈ Λ, x ∉ Q →
      Function.update (mixedField m a g) i (ρ * t) x = mixedField m a g x := by
    intro i hi g t x _ hx
    refine Function.update_of_ne (fun h => hx ?_) _ _
    rw [h]
    exact hPQ hi
  have hG₀i : ∀ i ∈ P, ∀ (g : Site → ℝ) (t : ℝ),
      boxPin β Λ (mixedField m a (Function.update g i t)) Q (fun _ => false) F
        = boxPin β Λ (mixedField m a g) Q (fun _ => false) F := by
    intro i hi g t
    rw [mixedField_update (hfield i hi)]
    exact boxPin_congr_field β (B := (Q : Set Site)) (hoff i hi g t) _ F
  have hKi : ∀ i ∈ P, ∀ (g : Site → ℝ) (t : ℝ),
      boxRange β Λ (mixedField m a (Function.update g i t)) Q F
        = boxRange β Λ (mixedField m a g) Q F := by
    intro i hi g t
    rw [mixedField_update (hfield i hi)]
    exact boxRange_congr β hQ (hoff i hi g t) F
  have hdiff : ∀ g : Site → ℝ, 0 ≤ boxExpect β Λ (mixedField m a g) F
        - boxPin β Λ (mixedField m a g) Q (fun _ => false) F ∧
      boxExpect β Λ (mixedField m a g) F - boxPin β Λ (mixedField m a g) Q (fun _ => false) F
        ≤ boxRange β Λ (mixedField m a g) Q F :=
    fun g => boxExpect_sub_bot_le hβ0 Λ (mixedField m a g) Q hF
  have hG1 : ∀ g : Site → ℝ, |boxExpect β Λ (mixedField m a g) F| ≤ 1 := fun g =>
    abs_gibbsMean_le _ _ _ 1 fun σ => hF1 _
  have hK1 : ∀ g : Site → ℝ, |boxRange β Λ (mixedField m a g) Q F| ≤ 2 := fun g =>
    boxRange_le_two hβ0 Λ (mixedField m a g) Q hF1
  have hG₀1 : ∀ g : Site → ℝ, |boxPin β Λ (mixedField m a g) Q (fun _ => false) F| ≤ 3 := fun g => by
    obtain ⟨h1, h2⟩ := hdiff g
    obtain ⟨h3, h4⟩ := abs_le.mp (hG1 g)
    obtain ⟨h5, h6⟩ := abs_le.mp (hK1 g)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hone : ∀ i ∈ P, c * ρ * ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν
      ≤ ∫ g, ψ (g i) * boxExpect β Λ (mixedField m a g) F ∂fieldLaw ν := fun i hi =>
    mul_integral_boxRange_single_le ν hψ hψ1 hβ0 hU (hlow ρ hρ.1 hρ.2) (hQ (hPQ hi)) (hfield i hi) hF hF1
  have hfin := sum_le_of_centred ν hψ hψ1 hψ0 P
    ((continuous_boxExpect β Λ F).comp hw).measurable
    ((continuous_boxPin β Λ Q (fun _ => false) F).comp hw).measurable
    ((continuous_boxRange β Λ Q F).comp hw).measurable
    (fun g => (hG1 g).trans (by norm_num)) hG₀1 hK1 (fun g => boxRange_nonneg hβ0 Λ _ Q hF) hdiff hG₀i hKi
    hone
  exact hfin

/-- **The averaged field derivative** (Section 2.2).  Let the fields on `P ⊆ Q` be `ρ g x` with independent
`g x` of a law that is not a point mass, and let `F` be increasing and independent of the spins on `Q`.  The
sum over `i ∈ P` of the mean ranges of `F` over the spin at `i` is at most a constant times `√|P|` times the
mean range of `F` over the spins of `Q`.  The constant depends only on the law and on bounds for `β` and `ρ`. -/
theorem exists_sum_integral_boxRange_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ a : ℝ, ν {a} < 1) {βmax ρmin ρmax : ℝ} (hmin : 0 < ρmin) (hmax : ρmin ≤ ρmax) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc 0 βmax, ∀ ρ ∈ Set.Icc ρmin ρmax, ∀ (Λ P Q : Finset Site)
      (m a : Site → ℝ) (F : (Site → Bool) → ℝ), P ⊆ Q → Q ⊆ Λ → (∀ x ∈ P, m x = 0 ∧ a x = ρ) →
      Monotone F → (∀ σ, |F σ| ≤ 1) →
      ∑ i ∈ P, ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν
        ≤ C * √P.card * ∫ g, boxRange β Λ (mixedField m a g) Q F ∂fieldLaw ν := by
  obtain ⟨c, hc, h⟩ := exists_mul_sum_integral_boxRange_le ν hν (βmax := βmax) (hmin.trans_le hmax)
  refine ⟨(c * ρmin)⁻¹, by positivity, ?_⟩
  intro β hβ ρ hρ Λ P Q m a F hPQ hQ hfield hF hF1
  have hSnn : 0 ≤ ∑ i ∈ P, ∫ g, boxRange β Λ (mixedField m a g) {i} F ∂fieldLaw ν :=
    Finset.sum_nonneg fun i _ => integral_boxRange_nonneg hβ.1 ν Λ m a _ hF
  have h5 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ.1 hc.le) hSnn).trans
    (h β hβ ρ ⟨hmin.trans_le hρ.1, hρ.2⟩ Λ P Q m a F hPQ hQ hfield hF hF1)
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact h5

end RandomFieldIsing
