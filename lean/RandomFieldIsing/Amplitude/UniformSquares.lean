-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.Denominator
public import RandomFieldIsing.Weak.Bounds
public import RandomFieldIsing.Proofs.Tail

/-!
# The squares of the scaled spin means are uniformly integrable

In a symmetric random field with amplitudes at most `ε = b_R / R^(3/2)` the squares of `b_R` times the mean of a spin are
uniformly integrable, uniformly in the scale, in the site and in the amplitudes (paper, Lemma 5.1 and Lemma 5.2, part 1).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-! ### Functions of finitely many fields -/

/-- The fields at the sites of `Q`, numbered. -/
theorem measurePreserving_select (ν : Measure ℝ) [IsProbabilityMeasure ν] (Q : Finset Site) :
    MeasurePreserving (fun (g : Site → ℝ) (i : Fin Q.card) => g (Q.equivFin.symm i)) (fieldLaw ν)
      (Measure.pi fun _ : Fin Q.card => ν) := by
  classical
  have hm : Measurable fun (g : Site → ℝ) (i : Fin Q.card) => g (Q.equivFin.symm i) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (g : Site → ℝ) (i : Fin Q.card) => g (Q.equivFin.symm i)) ⁻¹' (Set.univ.pi s)
      = Set.pi (Q : Set Site) fun x => if hx : x ∈ Q then s (Q.equivFin ⟨x, hx⟩) else Set.univ := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe]
    constructor
    · intro h x hx
      rw [dif_pos hx]
      have h1 := h (Q.equivFin ⟨x, hx⟩)
      rwa [Equiv.symm_apply_apply] at h1
    · intro h i
      have h1 := h (Q.equivFin.symm i) (Q.equivFin.symm i).2
      rw [dif_pos (Q.equivFin.symm i).2] at h1
      simpa using h1
  rw [hpre, fieldLaw, Measure.infinitePi_pi _ fun x hx => by rw [dif_pos hx]; exact hs _]
  rw [← Finset.prod_coe_sort, ← Equiv.prod_comp Q.equivFin]
  exact Finset.prod_congr rfl fun x _ => by rw [dif_pos x.2]

/-- **Uniform integrability of squares** for centred Lipschitz functions of finitely many fields. -/
theorem exists_fields_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ A : ℝ, M ≤ A → ∀ (Q : Finset Site) (Y : (Site → ℝ) → ℝ), Measurable Y →
      DependsOn Y (Q : Set Site) → ∫ g, Y g ∂fieldLaw ν = 0 → ∀ c : Site → ℝ, (∀ j, 0 ≤ c j) →
      ∑ j ∈ Q, c j ^ 2 ≤ B ^ 2 → (∀ (g : Site → ℝ), ∀ j ∈ Q, ∀ t, |Y (Function.update g j t) - Y g| ≤ c j * |t - g j|) →
        ∫ g in {g | A < |Y g|}, Y g ^ 2 ∂fieldLaw ν < δ := by
  classical
  obtain ⟨M, hM, h⟩ := lemma_5_1_uniform_proof ν hint hvar hB hδ
  refine ⟨M, hM, fun A hA Q Y hY hdep hmean c hc hsum hlip => ?_⟩
  -- the same function of the numbered fields
  set back : (Fin Q.card → ℝ) → Site → ℝ := fun k x => if hx : x ∈ Q then k (Q.equivFin ⟨x, hx⟩) else 0 with hback
  have hbackm : Measurable back := measurable_pi_iff.mpr fun x => by
    by_cases hx : x ∈ Q
    · simp only [hback, dif_pos hx]
      exact measurable_pi_apply _
    · simp only [hback, dif_neg hx]
      exact measurable_const
  have hY' : Measurable fun k => Y (back k) := hY.comp hbackm
  have hmp := measurePreserving_select ν Q
  have hsame : ∀ g : Site → ℝ, Y (back fun i => g (Q.equivFin.symm i)) = Y g := fun g => hdep fun x hx => by
    have hx' : x ∈ Q := hx
    simp only [hback, dif_pos hx', Equiv.symm_apply_apply]
  have hup : ∀ (k : Fin Q.card → ℝ) (i : Fin Q.card) (t : ℝ),
      back (Function.update k i t) = Function.update (back k) (Q.equivFin.symm i) t := fun k i t => by
    funext x
    by_cases hx : x = Q.equivFin.symm i
    · subst hx
      simp [hback]
    · rw [Function.update_of_ne hx]
      by_cases hxQ : x ∈ Q
      · have h1 : Q.equivFin ⟨x, hxQ⟩ ≠ i := fun h2 => hx (by rw [← h2, Equiv.symm_apply_apply])
        simp only [hback, dif_pos hxQ, Function.update_of_ne h1]
      · simp only [hback, dif_neg hxQ]
  have h1 := h A hA Q.card (fun k => Y (back k)) hY' (by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hY'.aestronglyMeasurable)]
      simp only [hsame]
      exact hmean) (fun i => c (Q.equivFin.symm i)) (fun i => hc _) (by
      rw [Equiv.sum_comp Q.equivFin.symm (fun x : Q => c x ^ 2), Finset.sum_coe_sort Q fun x => c x ^ 2]
      exact hsum) fun k i t => by
      rw [hup]
      refine (hlip (back k) _ (Q.equivFin.symm i).2 t).trans (le_of_eq ?_)
      have h2 : back k (Q.equivFin.symm i) = k i := by simp [hback]
      rw [h2]
  have hset : MeasurableSet {k : Fin Q.card → ℝ | A < |Y (back k)|} := measurableSet_lt measurable_const hY'.abs
  rw [← hmp.map_eq, setIntegral_map hset (by rw [hmp.map_eq]; exact (hY'.pow_const 2).aestronglyMeasurable)
    hmp.measurable.aemeasurable] at h1
  simpa only [hsame, Set.preimage_setOf_eq] using h1

/-! ### Spin means -/

theorem mixedField_zero_update (a g : Site → ℝ) (j : Site) (t : ℝ) :
    mixedField 0 a (Function.update g j t) = Function.update (mixedField 0 a g) j (a j * t) := by
  classical
  funext x
  by_cases hx : x = j
  · subst hx; simp [mixedField]
  · simp [mixedField, Function.update_of_ne hx]

variable {β e K : ℝ}

/-- `b_R √A_R` is bounded. -/
theorem exists_bOf_mul_sqrt_avg_le (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → bOf β R * √(avg β ⌊R⌋₊) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_bOf_sq_mul_avg_le hβ hpair hratio
  refine ⟨√C, Real.sqrt_pos.mpr hC, fun R hR => ?_⟩
  have hb := bOf_nonneg β (by linarith : 0 ≤ R)
  rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (h R hR)

/-- The scaled mean of a spin is, up to a bounded error, a Lipschitz function of the fields in a cube of radius `R`. -/
theorem exists_siteMean_split (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a : Site → ℝ, (∀ x, |a x| ≤ strength β R) → ∀ x : Site,
      (∀ k : Site → ℝ, |bOf β R * siteMean β k x - bOf β R * boxMean β (openCube x ⌊R⌋₊) k x| ≤ C) ∧
      ∑ j ∈ openCube x ⌊R⌋₊, (bOf β R * (|a j| * stateCorr β 2 ![x, j])) ^ 2 ≤ C ^ 2 := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hK := hA.K_pos hβ
  obtain ⟨C₁, hC₁, h1⟩ := exists_bOf_mul_sqrt_avg_le hβ hpair hratio
  refine ⟨2 * K * C₁ + (K + 1) * C₁ ^ 2, by positivity, fun R hR a ha x => ?_⟩
  have hR0 : 0 < R := by linarith
  have hb := bOf_nonneg β hR0.le
  set r := ⌊R⌋₊ with hr
  have hr1 : 1 ≤ r := Nat.le_floor (by simpa using hR)
  have hrR : (r : ℝ) ≤ R := Nat.floor_le hR0.le
  have hav := avg_pos hβ hr1
  have h2 := h1 R hR
  constructor
  · intro k
    rw [← mul_sub, abs_mul, abs_of_nonneg hb]
    calc bOf β R * |siteMean β k x - boxMean β (openCube x r) k x| ≤ bOf β R * (2 * (K * √(avg β r))) :=
          mul_le_mul_of_nonneg_left ((abs_siteMean_sub_boxMean_le hβ hplus k x r).trans
            (mul_le_mul_of_nonneg_left (hA.plus_le r hr1) (by norm_num))) hb
      _ = 2 * K * (bOf β R * √(avg β r)) := by ring
      _ ≤ 2 * K * C₁ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by linarith [show 0 ≤ (K + 1) * C₁ ^ 2 by positivity]
  · have hsum : ∑ j ∈ openCube x r, stateCorr β 2 ![x, j] ^ 2 ≤ K * ((r : ℝ) ^ 3 * avg β r ^ 2) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [pair_eq_sub hβ x j]))
        ((sum_openCube_le le_rfl x (f := fun z => stateCorr β 2 ![0, z] ^ 2) fun z => sq_nonneg _).trans (hA.sq_le r hr1))
    have hs := strength_nonneg β hR0.le
    have h3 : (bOf β R * √(avg β r)) ^ 4 = bOf β R ^ 4 * avg β r ^ 2 := by
      rw [mul_pow, show (√(avg β r)) ^ 4 = ((√(avg β r)) ^ 2) ^ 2 by ring, Real.sq_sqrt hav.le]
    have h4 : (bOf β R * √(avg β r)) ^ 4 ≤ C₁ ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    calc ∑ j ∈ openCube x r, (bOf β R * (|a j| * stateCorr β 2 ![x, j])) ^ 2
        ≤ ∑ j ∈ openCube x r, bOf β R ^ 2 * strength β R ^ 2 * stateCorr β 2 ![x, j] ^ 2 :=
          Finset.sum_le_sum fun j _ => by
            rw [mul_pow, mul_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (ha j) 2)
              (sq_nonneg _)) (sq_nonneg _)
      _ = bOf β R ^ 2 * strength β R ^ 2 * ∑ j ∈ openCube x r, stateCorr β 2 ![x, j] ^ 2 := by rw [Finset.mul_sum]
      _ ≤ bOf β R ^ 2 * strength β R ^ 2 * (K * ((r : ℝ) ^ 3 * avg β r ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = K * ((bOf β R * √(avg β r)) ^ 4 * ((r : ℝ) ^ 3 * (R ^ 3)⁻¹)) := by
          rw [h3, strength_sq β hR0.le]
          ring
      _ ≤ K * (C₁ ^ 4 * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h4 ?_ (by positivity) (by positivity)) hK.le
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hrR 3
      _ ≤ (2 * K * C₁ + (K + 1) * C₁ ^ 2) ^ 2 := by
          have h5 : K * (C₁ ^ 4 * 1) ≤ ((K + 1) * C₁ ^ 2) ^ 2 := by
            have h6 : K ≤ (K + 1) ^ 2 := by nlinarith
            calc K * (C₁ ^ 4 * 1) ≤ (K + 1) ^ 2 * C₁ ^ 4 := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_right h6 (by positivity)
              _ = _ := by ring
          exact h5.trans (pow_le_pow_left₀ (by positivity) (by linarith [show 0 ≤ 2 * K * C₁ by positivity]) 2)

/-- The mean square of the scaled mean of a spin is bounded, uniformly in the law. -/
theorem exists_siteMean_sq_le (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ R : ℝ, 1 ≤ R → ∀ a : Site → ℝ, (∀ x, |a x| ≤ strength β R) →
      ∀ x : Site, ∫ g, (bOf β R * boxMean β (openCube x ⌊R⌋₊) (mixedField 0 a g) x) ^ 2 ∂fieldLaw ν ≤ D ∧
        ∫ g, (bOf β R * siteMean β (mixedField 0 a g) x) ^ 2 ∂fieldLaw ν ≤ D := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨C, hC, hsplit⟩ := exists_siteMean_split hA hpair hratio
  refine ⟨4 * C ^ 2, by positivity, fun ν _ hsymm hint hvar R hR a ha x => ?_⟩
  obtain ⟨h1, h2⟩ := hsplit R hR a ha x
  have hr1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hcont : Continuous fun g : Site → ℝ => boxMean β (openCube x ⌊R⌋₊) (mixedField 0 a g) x :=
    (continuous_boxExpect β _ _).comp (continuous_mixedField 0 a)
  have hY : ∫ g, (bOf β R * boxMean β (openCube x ⌊R⌋₊) (mixedField 0 a g) x) ^ 2 ∂fieldLaw ν ≤ C ^ 2 := by
    simp only [mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_sq_boxMean_le hβ ν hsymm hint hvar _ a (self_mem_openCube x hr1))
      (sq_nonneg _)).trans (le_trans (le_of_eq ?_) h2)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hYi : Integrable (fun g => (bOf β R * boxMean β (openCube x ⌊R⌋₊) (mixedField 0 a g) x) ^ 2) (fieldLaw ν) := by
    refine integrable_of_continuous_bounded ν ((continuous_const.mul hcont).pow 2) (M := bOf β R ^ 2) fun g => ?_
    rw [abs_of_nonneg (sq_nonneg _), mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_boxMean_le_one β _ _ x)
  have hXi : Integrable (fun g => (bOf β R * siteMean β (mixedField 0 a g) x) ^ 2) (fieldLaw ν) := by
    simp only [mul_pow]
    exact (integrable_siteMean_sq hβ hplus ν 0 a x).const_mul _
  refine ⟨hY.trans (by nlinarith [sq_nonneg C]), ?_⟩
  refine (integral_mono hXi ((hYi.const_mul 2).add (integrable_const (2 * C ^ 2))) fun g => ?_).trans ?_
  · simp only [Pi.add_apply]
    have h3 := h1 (mixedField 0 a g)
    set X := bOf β R * siteMean β (mixedField 0 a g) x
    set Y := bOf β R * boxMean β (openCube x ⌊R⌋₊) (mixedField 0 a g) x
    have h4 : (X - Y) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    nlinarith [sq_nonneg (X - 2 * Y)]
  · rw [integral_add' (hYi.const_mul 2) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith

/-- **Uniform integrability** of the squares of the scaled spin means. -/
theorem exists_siteMean_tail (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ A : ℝ, M ≤ A → ∀ R : ℝ, 1 ≤ R → ∀ a : Site → ℝ, (∀ x, |a x| ≤ strength β R) → ∀ x : Site,
      ∫ g in {g | A < |bOf β R * siteMean β (mixedField 0 a g) x|}, (bOf β R * siteMean β (mixedField 0 a g) x) ^ 2
        ∂fieldLaw ν ≤ η := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨C, hC, hsplit⟩ := exists_siteMean_split hA hpair hratio
  obtain ⟨M, hM, htail⟩ := exists_fields_tail ν hint hvar (B := C) (δ := η / 4) hC (by positivity)
  refine ⟨2 * M + 2 * C, by positivity, fun A hA' R hR a ha x => ?_⟩
  have hR0 : 0 < R := by linarith
  have hb := bOf_nonneg β hR0.le
  obtain ⟨h1, h2⟩ := hsplit R hR a ha x
  have hr1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hx := self_mem_openCube x hr1
  have hcont : Continuous fun g : Site → ℝ => boxMean β (openCube x ⌊R⌋₊) (mixedField 0 a g) x :=
    (continuous_boxExpect β _ _).comp (continuous_mixedField 0 a)
  set X : (Site → ℝ) → ℝ := fun g => bOf β R * siteMean β (mixedField 0 a g) x with hX
  set Y : (Site → ℝ) → ℝ := fun g => bOf β R * boxMean β (openCube x ⌊R⌋₊) (mixedField 0 a g) x with hYdef
  have hYc : Continuous Y := continuous_const.mul hcont
  have hYi : Integrable (fun g => Y g ^ 2) (fieldLaw ν) := by
    refine integrable_of_continuous_bounded ν (hYc.pow 2) (M := bOf β R ^ 2) fun g => ?_
    rw [abs_of_nonneg (sq_nonneg _), hYdef, mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_boxMean_le_one β _ _ x)
  have hXm : Measurable X := measurable_const.mul (measurable_siteMean_mixed hβ hplus 0 a x)
  have hXi : Integrable (fun g => X g ^ 2) (fieldLaw ν) := by
    simp only [hX, mul_pow]
    exact (integrable_siteMean_sq hβ hplus ν 0 a x).const_mul _
  have h3 := htail (A / 2) (by linarith) (openCube x ⌊R⌋₊) Y hYc.measurable (by
      intro g g' h
      simp only [hYdef]
      congr 1
      exact boxExpect_congr_field β (fun y hy => by simp only [mixedField, h y hy]) _) (by
      simp only [hYdef]
      rw [integral_const_mul, integral_boxMean_eq_zero ν hsymm _ a hx, mul_zero])
    (fun j => bOf β R * (|a j| * stateCorr β 2 ![x, j]))
    (fun j => mul_nonneg hb (mul_nonneg (abs_nonneg _) (stateCorr_nonneg hβ _))) h2 fun g j _ t => by
      simp only [hYdef]
      rw [← mul_sub, abs_mul, abs_of_nonneg hb, mixedField_zero_update]
      refine (mul_le_mul_of_nonneg_left (abs_boxMean_update_sub_le hβ _ _ x j _) hb).trans (le_of_eq ?_)
      have h4 : a j * t - mixedField 0 a g j = a j * (t - g j) := by
        simp only [mixedField, Pi.zero_apply]; ring
      rw [h4, abs_mul]
      ring
  have hsub : {g | A < |X g|} ⊆ {g | A / 2 < |Y g|} := fun g hg => by
    have h4 := h1 (mixedField 0 a g)
    have h5 : |X g| ≤ |Y g| + C := by linarith [abs_sub_abs_le_abs_sub (X g) (Y g)]
    have h6 : A < |X g| := hg
    change A / 2 < |Y g|
    linarith
  have hmX : MeasurableSet {g | A < |X g|} := measurableSet_lt measurable_const hXm.abs
  have hmY : MeasurableSet {g | A / 2 < |Y g|} := measurableSet_lt measurable_const hYc.measurable.abs
  calc ∫ g in {g | A < |X g|}, X g ^ 2 ∂fieldLaw ν ≤ ∫ g in {g | A < |X g|}, 4 * Y g ^ 2 ∂fieldLaw ν := by
        refine setIntegral_mono_on hXi.integrableOn (hYi.const_mul 4).integrableOn hmX fun g hg => ?_
        have h4 := h1 (mixedField 0 a g)
        have h5 : |X g| ≤ |Y g| + C := by linarith [abs_sub_abs_le_abs_sub (X g) (Y g)]
        have h6 : A / 2 < |Y g| := hsub hg
        rw [← sq_abs (X g), ← sq_abs (Y g)]
        nlinarith [abs_nonneg (X g), abs_nonneg (Y g)]
    _ ≤ ∫ g in {g | A / 2 < |Y g|}, 4 * Y g ^ 2 ∂fieldLaw ν :=
        setIntegral_mono_set (hYi.const_mul 4).integrableOn (Eventually.of_forall fun g => by positivity)
          (Eventually.of_forall fun g hg => hsub hg)
    _ = 4 * ∫ g in {g | A / 2 < |Y g|}, Y g ^ 2 ∂fieldLaw ν := integral_const_mul _ _
    _ ≤ η := by linarith

end RandomFieldIsing
