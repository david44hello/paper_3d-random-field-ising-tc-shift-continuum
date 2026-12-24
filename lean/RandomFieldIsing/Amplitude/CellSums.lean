-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import RandomFieldIsing.Lattice.Auxiliary

/-!
# Lattice sums as integrals of step functions

`cellSite R y = ⌊R y⌋`.  A sum over the lattice, divided by `R³`, is the integral of the function `y ↦ G ⌊R y⌋`.  If kernels
`K R` have a pointwise limit at `⌊R y⌋` and an integrable majorant, the sums of `K R` and of `|x|² K R` converge.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RandomFieldIsing

/-- The site `⌊R y⌋`. -/
noncomputable def cellSite (R : ℝ) (y : Fin 3 → ℝ) : Site := fun k => ⌊R * y k⌋

theorem measurable_cellSite (R : ℝ) : Measurable (cellSite R) :=
  measurable_pi_iff.mpr fun k => Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply k))

theorem volume_cellSite {R : ℝ} (hR : 0 < R) (z : Site) :
    volume (cellSite R ⁻¹' {z}) = ENNReal.ofReal (R ^ 3)⁻¹ := by
  have hbox : cellSite R ⁻¹' {z} = univ.pi fun i => Ico ((z i : ℝ) / R) ((z i + 1) / R) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, mem_Ico, funext_iff, cellSite, Int.floor_eq_iff,
      div_le_iff₀ hR, lt_div_iff₀ hR, mul_comm R]
  rw [hbox, Real.volume_pi_Ico]
  have hside : ∀ i, ((z i : ℝ) + 1) / R - (z i : ℝ) / R = R⁻¹ := fun i => by field_simp; ring
  simp only [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), inv_pow]

/-- **A lattice sum as an integral.** -/
theorem cell_sum {R : ℝ} (hR : 0 < R) {G : Site → ℝ} (h : Integrable fun y => G (cellSite R y)) :
    Summable G ∧ ∫ y, G (cellSite R y) = (R ^ 3)⁻¹ * ∑' z, G z := by
  have hv : 0 < (R ^ 3)⁻¹ := by positivity
  have hF := measurable_cellSite R
  have hmap : (volume : Measure (Fin 3 → ℝ)).map (cellSite R) = ENNReal.ofReal (R ^ 3)⁻¹ • Measure.count := by
    refine Measure.ext_of_singleton fun z => ?_
    rw [Measure.map_apply hF (measurableSet_singleton z), volume_cellSite hR, Measure.smul_apply, Measure.count_singleton,
      smul_eq_mul, mul_one]
  have hG : AEStronglyMeasurable G ((volume : Measure (Fin 3 → ℝ)).map (cellSite R)) :=
    (Measurable.of_discrete (f := G)).aestronglyMeasurable
  have h1 : Integrable G (ENNReal.ofReal (R ^ 3)⁻¹ • Measure.count) := by
    rw [← hmap]
    exact (integrable_map_measure hG hF.aemeasurable).mpr h
  have h2 : Integrable G (Measure.count : Measure Site) :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr hv).ne' ENNReal.ofReal_ne_top).mp h1
  have hsum : Summable G := (integrable_count_iff.mp h2).of_norm
  refine ⟨hsum, ?_⟩
  rw [← integral_map (φ := cellSite R) (f := G) hF.aemeasurable hG, hmap, integral_smul_measure, integral_countable h2,
    ENNReal.toReal_ofReal hv.le, smul_eq_mul]
  congr 1
  refine tsum_congr fun z => ?_
  rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

/-! ### The majorant -/

/-- The majorant is integrable. -/
theorem integrable_majorant {q c : ℝ} (hq : q < 3 / 2) (hc : 0 < c) :
    Integrable fun y : Fin 3 → ℝ => (1 + ‖y‖ ^ (-q)) * (1 + ‖y‖ ^ 2) * Real.exp (-(c * ‖y‖)) := by
  have h := integrable_fun_norm_addHaar (volume : Measure (Fin 3 → ℝ))
    (f := fun t : ℝ => (1 + t ^ (-q)) * (1 + t ^ 2) * Real.exp (-(c * t)))
  refine h.mpr ?_
  have hint : ∀ s : ℝ, -1 < s → IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(c * t))) (Ioi 0) := fun s hs => by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs one_pos hc
    simpa only [Real.rpow_one, neg_mul] using h1
  have hall := ((hint 2 (by norm_num)).add (hint (2 - q) (by linarith))).add
    ((hint 4 (by norm_num)).add (hint (4 - q) (by linarith)))
  refine hall.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := ht
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have e2 : t ^ (2 : ℝ) = t ^ 2 := Real.rpow_two t
  have e4 : t ^ (4 : ℝ) = t ^ 4 := by
    have := Real.rpow_natCast t 4
    push_cast at this
    exact this
  have e2q : t ^ (2 - q) = t ^ 2 * t ^ (-q) := by rw [sub_eq_add_neg, Real.rpow_add ht0, e2]
  have e4q : t ^ (4 - q) = t ^ 4 * t ^ (-q) := by rw [sub_eq_add_neg, Real.rpow_add ht0, e4]
  simp only [Pi.add_apply, hdim, smul_eq_mul]
  rw [e2, e4, e2q, e4q]
  ring

/-! ### Sums of kernels -/

theorem norm_le_cellSite {R : ℝ} (hR : 0 < R) (y : Fin 3 → ℝ) :
    ‖y‖ ≤ (‖cellSite R y‖ + 1) / R ∧ ‖cellSite R y‖ ≤ R * ‖y‖ + 1 := by
  constructor
  · rw [le_div_iff₀ hR, mul_comm]
    have h1 : ∀ k, |y k| ≤ (‖cellSite R y‖ + 1) / R := fun k => by
      rw [le_div_iff₀ hR]
      have h2 := norm_le_pi_norm (cellSite R y) k
      rw [Int.norm_eq_abs] at h2
      have h3 := Int.floor_le (R * y k)
      have h4 := Int.lt_floor_add_one (R * y k)
      have h5 : |R * y k| ≤ |((cellSite R y k : ℤ) : ℝ)| + 1 := by
        have h6 : |R * y k - (cellSite R y k : ℝ)| ≤ 1 := by
          rw [cellSite, abs_le]
          constructor <;> linarith
        linarith [abs_sub_abs_le_abs_sub (R * y k) (cellSite R y k : ℝ)]
      rw [abs_mul, abs_of_pos hR] at h5
      linarith
    have h2 : ‖y‖ ≤ (‖cellSite R y‖ + 1) / R := (pi_norm_le_iff_of_nonneg (by positivity)).mpr h1
    rwa [le_div_iff₀ hR, mul_comm] at h2
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [Int.norm_eq_abs]
    have h2 := norm_le_pi_norm y k
    rw [Real.norm_eq_abs] at h2
    have h3 := Int.floor_le (R * y k)
    have h4 := Int.lt_floor_add_one (R * y k)
    have h6 : |((cellSite R y k : ℤ) : ℝ) - R * y k| ≤ 1 := by
      rw [cellSite, abs_le]
      constructor <;> linarith
    have h7 : |R * y k| ≤ R * ‖y‖ := by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left h2 hR.le
    linarith [abs_sub_abs_le_abs_sub ((cellSite R y k : ℤ) : ℝ) (R * y k)]

theorem tendsto_cellSite_div (t : ℝ) : Tendsto (fun R : ℝ => ((⌊R * t⌋ : ℤ) : ℝ) / R) atTop (𝓝 t) := by
  have h1 : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [Real.dist_eq]
  have h2 : ((⌊R * t⌋ : ℤ) : ℝ) / R - t = (((⌊R * t⌋ : ℤ) : ℝ) - R * t) / R := by field_simp
  rw [h2, abs_div, abs_of_pos hR]
  refine div_le_div_of_nonneg_right ?_ hR.le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (R * t), Int.lt_floor_add_one (R * t)]

/-- The shape of the bound for the kernels at the scale `R`. -/
noncomputable def kernelShape (q c R : ℝ) (x : Site) : ℝ :=
  (1 + ((‖x‖ + 1) / R) ^ (-q)) * Real.exp (-(c * ‖x‖ / R))

theorem kernelShape_nonneg (q c : ℝ) {R : ℝ} (hR : 0 < R) (x : Site) : 0 ≤ kernelShape q c R x := by
  unfold kernelShape
  positivity

theorem kernelShape_cellSite_le {q c R : ℝ} (hq : 0 < q) (hc : 0 < c) (hR : 1 ≤ R) {y : Fin 3 → ℝ} (hy : y ≠ 0) :
    kernelShape q c R (cellSite R y) ≤ Real.exp c * ((1 + ‖y‖ ^ (-q)) * Real.exp (-(c * ‖y‖))) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨h1, -⟩ := norm_le_cellSite hR0 y
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h2 : ((‖cellSite R y‖ + 1) / R) ^ (-q) ≤ ‖y‖ ^ (-q) := Real.rpow_le_rpow_of_nonpos hy0 h1 (by linarith)
  have h3 : Real.exp (-(c * ‖cellSite R y‖ / R)) ≤ Real.exp c * Real.exp (-(c * ‖y‖)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h4 : ‖y‖ ≤ ‖cellSite R y‖ / R + 1 := by
      refine h1.trans ?_
      rw [add_div]
      have : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hc.le
    rw [mul_add, mul_one, ← mul_div_assoc] at h5
    linarith
  calc kernelShape q c R (cellSite R y) ≤ (1 + ‖y‖ ^ (-q)) * (Real.exp c * Real.exp (-(c * ‖y‖))) :=
        mul_le_mul (by linarith) h3 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- **The sums of the kernels converge**, with and without the weight `|x|²`. -/
theorem tendsto_cell_sums {K : ℝ → Site → ℝ} {k : (Fin 3 → ℝ) → ℝ} {C q c : ℝ} (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < 3 / 2)
    (hc : 0 < c) (hbound : ∀ᶠ R : ℝ in atTop, ∀ x, |K R x| ≤ C * kernelShape q c R x)
    (hlim : ∀ y : Fin 3 → ℝ, y ≠ 0 → Tendsto (fun R => K R (cellSite R y)) atTop (𝓝 (k y))) :
    (∀ᶠ R : ℝ in atTop, Summable (K R) ∧ Summable fun x => (∑ i, (x i : ℝ) ^ 2) * K R x) ∧
      Tendsto (fun R : ℝ => (R ^ 3)⁻¹ * ∑' x, K R x) atTop (𝓝 (∫ y, k y)) ∧
      Tendsto (fun R : ℝ => (R ^ 3)⁻¹ * ((R ^ 2)⁻¹ * ∑' x, (∑ i, (x i : ℝ) ^ 2) * K R x)) atTop
        (𝓝 (∫ y, (∑ i, y i ^ 2) * k y)) ∧ Integrable fun y => (∑ i, y i ^ 2) * k y := by
  set g : (Fin 3 → ℝ) → ℝ := fun y => 6 * (C * Real.exp c * ((1 + ‖y‖ ^ (-q)) * (1 + ‖y‖ ^ 2) * Real.exp (-(c * ‖y‖)))) with hg
  have hgi : Integrable g := ((integrable_majorant hq hc).const_mul _).const_mul 6
  have hne : ∀ᵐ y : Fin 3 → ℝ, y ≠ 0 := by
    rw [ae_iff]
    simp only [not_not, Set.setOf_eq_eq_singleton, measure_singleton]
  have hm : ∀ (G : Site → ℝ) R, AEStronglyMeasurable (fun y => G (cellSite R y)) (volume : Measure (Fin 3 → ℝ)) := fun G R =>
    ((Measurable.of_discrete (f := G)).comp (measurable_cellSite R)).aestronglyMeasurable
  -- both bounds
  have hbasic : ∀ᶠ R : ℝ in atTop, ∀ y : Fin 3 → ℝ, y ≠ 0 → |K R (cellSite R y)| ≤ g y ∧
      |(R ^ 2)⁻¹ * ((∑ i, ((cellSite R y i : ℤ) : ℝ) ^ 2) * K R (cellSite R y))| ≤ g y := by
    filter_upwards [hbound, eventually_ge_atTop 1] with R hR hR1 y hy
    have hR0 : 0 < R := by linarith
    have h1 := (hR (cellSite R y)).trans (mul_le_mul_of_nonneg_left (kernelShape_cellSite_le hq0 hc hR1 hy) hC)
    set B : ℝ := C * Real.exp c * ((1 + ‖y‖ ^ (-q)) * Real.exp (-(c * ‖y‖))) with hB
    have hB0 : 0 ≤ B := by positivity
    have h2 : |K R (cellSite R y)| ≤ B := h1.trans (le_of_eq (by rw [hB]; ring))
    have h3 : g y = 6 * ((1 + ‖y‖ ^ 2) * B) := by rw [hg, hB]; ring
    have hw : (R ^ 2)⁻¹ * ∑ i, ((cellSite R y i : ℤ) : ℝ) ^ 2 ≤ 6 * (1 + ‖y‖ ^ 2) := by
      have h4 : ∀ i, ((cellSite R y i : ℤ) : ℝ) ^ 2 ≤ (R * (‖y‖ + 1)) ^ 2 := fun i => by
        have h5 := norm_le_pi_norm (cellSite R y) i
        rw [Int.norm_eq_abs] at h5
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) (h5.trans ((norm_le_cellSite hR0 y).2.trans ?_)) 2
        nlinarith
      have h6 : ∑ i, ((cellSite R y i : ℤ) : ℝ) ^ 2 ≤ 3 * (R * (‖y‖ + 1)) ^ 2 := by
        refine (Finset.sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
        simp
      rw [inv_mul_le_iff₀ (by positivity)]
      refine h6.trans ?_
      have h7 : (‖y‖ + 1) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
      calc 3 * (R * (‖y‖ + 1)) ^ 2 = R ^ 2 * (3 * (‖y‖ + 1) ^ 2) := by ring
        _ ≤ R ^ 2 * (6 * (1 + ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hw0 : 0 ≤ (R ^ 2)⁻¹ * ∑ i, ((cellSite R y i : ℤ) : ℝ) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    constructor
    · rw [h3]
      nlinarith [mul_nonneg (sq_nonneg ‖y‖) hB0]
    · rw [← mul_assoc, abs_mul, abs_of_nonneg hw0, h3, ← mul_assoc]
      exact mul_le_mul hw h2 (abs_nonneg _) (by positivity)
  have hInt : ∀ᶠ R : ℝ in atTop, Integrable (fun y : Fin 3 → ℝ => K R (cellSite R y)) ∧
      Integrable fun y : Fin 3 → ℝ => (R ^ 2)⁻¹ * ((∑ i, ((cellSite R y i : ℤ) : ℝ) ^ 2) * K R (cellSite R y)) := by
    filter_upwards [hbasic] with R hR
    constructor
    · exact hgi.mono' (hm (K R) R) (hne.mono fun y hy => (hR y hy).1)
    · exact hgi.mono' (hm (fun x => (R ^ 2)⁻¹ * ((∑ i, (x i : ℝ) ^ 2) * K R x)) R) (hne.mono fun y hy => (hR y hy).2)
  have hweight : ∀ y : Fin 3 → ℝ, y ≠ 0 → Tendsto (fun R : ℝ => (R ^ 2)⁻¹ * ((∑ i, ((cellSite R y i : ℤ) : ℝ) ^ 2)
      * K R (cellSite R y))) atTop (𝓝 ((∑ i, y i ^ 2) * k y)) := fun y hy => by
    have h2 : Tendsto (fun R : ℝ => ∑ i, (((⌊R * y i⌋ : ℤ) : ℝ) / R) ^ 2) atTop (𝓝 (∑ i, y i ^ 2)) :=
      tendsto_finsetSum _ fun i _ => (tendsto_cellSite_div (y i)).pow 2
    refine (h2.mul (hlim y hy)).congr fun R => ?_
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, cellSite]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hInt, eventually_gt_atTop 0] with R hR hR0
    refine ⟨(cell_sum hR0 hR.1).1, ?_⟩
    have h1 := (cell_sum hR0 (G := fun x => (R ^ 2)⁻¹ * ((∑ i, (x i : ℝ) ^ 2) * K R x)) hR.2).1
    exact (summable_mul_left_iff (inv_ne_zero (by positivity : R ^ 2 ≠ 0))).mp h1
  · have h1 := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Fin 3 → ℝ))) (l := atTop)
      (F := fun R y => K R (cellSite R y)) (f := k) g (Eventually.of_forall fun R => hm (K R) R)
      (hbasic.mono fun R hR => hne.mono fun y hy => (hR y hy).1) hgi (hne.mono fun y hy => hlim y hy)
    refine h1.congr' ?_
    filter_upwards [hInt, eventually_gt_atTop 0] with R hR hR0
    exact (cell_sum hR0 hR.1).2
  · have h1 := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Fin 3 → ℝ))) (l := atTop)
      (F := fun R y => (R ^ 2)⁻¹ * ((∑ i, ((cellSite R y i : ℤ) : ℝ) ^ 2) * K R (cellSite R y)))
      (f := fun y => (∑ i, y i ^ 2) * k y) g
      (Eventually.of_forall fun R => hm (fun x => (R ^ 2)⁻¹ * ((∑ i, (x i : ℝ) ^ 2) * K R x)) R)
      (hbasic.mono fun R hR => hne.mono fun y hy => (hR y hy).2) hgi (hne.mono fun y hy => hweight y hy)
    refine h1.congr' ?_
    filter_upwards [hInt, eventually_gt_atTop 0] with R hR hR0
    rw [(cell_sum hR0 (G := fun x => (R ^ 2)⁻¹ * ((∑ i, (x i : ℝ) ^ 2) * K R x)) hR.2).2, tsum_mul_left]
  · have hmeas : AEStronglyMeasurable (fun y : Fin 3 → ℝ => (∑ i, y i ^ 2) * k y) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun R => hm (fun x => (R ^ 2)⁻¹ * ((∑ i, (x i : ℝ) ^ 2) * K R x)) R)
        (hne.mono fun y hy => hweight y hy)
    refine hgi.mono' hmeas (hne.mono fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hweight y hy).abs (hbasic.mono fun R hR => (hR y hy).2)

/-- If the integral of a nonnegative function is positive, so is its second moment. -/
theorem moment_pos {k : (Fin 3 → ℝ) → ℝ} (hk : ∀ y, 0 ≤ k y) (hi : Integrable fun y => (∑ i, y i ^ 2) * k y)
    (hpos : 0 < ∫ y, k y) : 0 < ∫ y, (∑ i, y i ^ 2) * k y := by
  have hnn : ∀ y : Fin 3 → ℝ, 0 ≤ (∑ i, y i ^ 2) * k y := fun y =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hk y)
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg hnn hi).mp h0.symm
  have hne : ∀ᵐ y : Fin 3 → ℝ, y ≠ 0 := by
    rw [ae_iff]
    simp only [not_not, Set.setOf_eq_eq_singleton, measure_singleton]
  have h2 : k =ᵐ[volume] 0 := by
    filter_upwards [h1, hne] with y hy hy0
    have h3 : (∑ i, y i ^ 2) * k y = 0 := hy
    rcases mul_eq_zero.mp h3 with h4 | h4
    · refine absurd (funext fun i => ?_) hy0
      exact pow_eq_zero_iff (two_ne_zero) |>.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h4 i (Finset.mem_univ i))
    · exact h4
  rw [integral_congr_ae h2] at hpos
  simp at hpos

end RandomFieldIsing
