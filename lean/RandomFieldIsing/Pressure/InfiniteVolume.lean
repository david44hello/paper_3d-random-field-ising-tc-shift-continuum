-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Pressure.BoxFormula
public import RandomFieldIsing.Lattice.Pressure
public import RandomFieldIsing.Amplitude.Translate

/-!
# The pressure in infinite volume

The mean of `-log (boxMass)` per site of the cube of radius `n` tends to
`pressureGap β ν ε = 1/2 ∫₀¹ E_s [gain ν ε m] ds`, where `m` is the mean of the spin at `0` in infinite volume with the field
at `0` replaced by zero.  Away from the boundary the mean in the cube differs from `m` by at most `2 plusMean β r`,
uniformly in the fields and in `s`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The mean over the fields that are kept with probability `s` of a function `ψ` of the mean of the spin at `0`, with the
field at `0` replaced by zero. -/
noncomputable def holeAverage (β : ℝ) (ν : Measure ℝ) (ε : ℝ) (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ g, ψ (siteMean β (holeField ε 0 g) 0) ∂fieldLaw (thinLaw ν s)

/-- The limit of the mean of `-log (boxMass)` per site. -/
noncomputable def pressureGap (β : ℝ) (ν : Measure ℝ) (ε : ℝ) : ℝ :=
  1 / 2 * ∫ s in (0 : ℝ)..1, holeAverage β ν ε (gain ν ε) s

/-- The mean of a function of finitely many thinned fields is continuous in `s`. -/
theorem continuous_integral_thinLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (Q : Finset Site) {H : (Site → ℝ) → ℝ}
    (hH : Measurable H) {M : ℝ} (hM : ∀ g, |H g| ≤ M) (hdep : ∀ g, H (cutField Q g) = H g) :
    Continuous fun s : ℝ => ∫ g, H g ∂fieldLaw (thinLaw ν s) := by
  have h : (fun s : ℝ => ∫ g, H g ∂fieldLaw (thinLaw ν s))
      = fun s => thinSum (unitPart s) Q fun S => ∫ g, H (cutField S g) ∂fieldLaw ν := funext fun s => by
    rw [← integral_thinLaw_fields ν s Q hH hM]
    simp only [hdep]
  rw [h]
  exact (continuous_thinSum Q _).comp continuous_unitPart

theorem tanh_coupling_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh (6 * β) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le

theorem tanh_coupling_lt_one (β : ℝ) : Real.tanh (6 * β) < 1 := (abs_lt.mp (Real.abs_tanh_lt_one (6 * β))).2

/-- The mean of a spin in the box depends only on the fields in the box. -/
theorem boxMean_holeField_cutField (β ε : ℝ) (V : Finset Site) (u : Site) (g : Site → ℝ) :
    boxMean β V (holeField ε u (cutField V g)) u = boxMean β V (holeField ε u g) u := by
  rw [boxMean, boxMean]
  refine boxExpect_congr_field β (fun y hy => ?_) _
  by_cases hyu : y = u
  · subst hyu
    rw [holeField_self, holeField_self]
  · rw [holeField_of_ne ε hyu, holeField_of_ne ε hyu, cutField, if_pos hy]

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- The mean of a spin in infinite volume and in a box that contains the cube of radius `r` about the site. -/
theorem abs_boxMean_sub_siteMean_le {V : Finset Site} (k : Site → ℝ) (x : Site) (r : ℕ) (hV : openCube x r ⊆ V) :
    |boxMean β V k x - siteMean β k x| ≤ 2 * plusMean β r := by
  obtain ⟨N, hN⟩ := exists_cube_superset (openCube x r)
  exact le_of_tendsto (tendsto_const_nhds.sub (tendsto_siteMean hβ hplus k x)).abs
    ((eventually_ge_atTop N).mono fun n hn => abs_boxMean_sub_boxMean_le dingSongSunComparison hβ r hV (hN n hn)
      k k fun y _ => rfl)

variable {ψ : ℝ → ℝ} (hψ : Measurable ψ) {B D : ℝ} (hB : ∀ m, |m| ≤ Real.tanh (6 * β) → |ψ m| ≤ B)
  (hD : ∀ m m', |m| ≤ Real.tanh (6 * β) → |m'| ≤ Real.tanh (6 * β) → |ψ m - ψ m'| ≤ D * |m - m'|)

include hψ

theorem measurable_hole (ε : ℝ) (u : Site) : Measurable fun g : Site → ℝ => ψ (siteMean β (holeField ε u g) u) :=
  hψ.comp ((measurable_siteMean hβ hplus u).comp (measurable_holeField ε u))

omit hβ hplus in
theorem measurable_boxHole (ε : ℝ) (V : Finset Site) (u : Site) :
    Measurable fun g : Site → ℝ => ψ (boxMean β V (holeField ε u g) u) :=
  hψ.comp ((continuous_boxExpect β V fun σ => spin (σ u)).measurable.comp (measurable_holeField ε u))

/-- The mean does not depend on the site. -/
theorem integral_hole_translate (ν : Measure ℝ) [IsProbabilityMeasure ν] (ε : ℝ) (u : Site) :
    ∫ g, ψ (siteMean β (holeField ε u g) u) ∂fieldLaw ν = ∫ g, ψ (siteMean β (holeField ε 0 g) 0) ∂fieldLaw ν := by
  rw [← integral_shift_field ν u (measurable_hole hβ hplus hψ ε 0)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have h1 : holeField ε 0 (fun z => g (u + z)) = fun z => holeField ε u g (u + z) := funext fun z => by
    by_cases hz : z = 0
    · subst hz
      rw [holeField_self, add_zero, holeField_self]
    · have hz' : u + z ≠ u := fun h => hz (by simpa using h)
      rw [holeField_of_ne ε hz, holeField_of_ne ε hz']
  simp only [h1]
  rw [siteMean_translate hβ hplus, add_zero]

include hB hD

/-- In a box the mean over the fields differs by at most `2 D plusMean β r` from the mean in infinite volume. -/
theorem abs_integral_boxHole_sub_le (hD0 : 0 ≤ D) (ν : Measure ℝ) [IsProbabilityMeasure ν] (ε : ℝ) {V : Finset Site} {u : Site}
    (hu : u ∈ V) (r : ℕ) (hV : openCube u r ⊆ V) :
    |(∫ g, ψ (boxMean β V (holeField ε u g) u) ∂fieldLaw ν) - ∫ g, ψ (siteMean β (holeField ε 0 g) 0) ∂fieldLaw ν|
      ≤ D * (2 * plusMean β r) := by
  have h1 : ∀ g, |boxMean β V (holeField ε u g) u| ≤ Real.tanh (6 * β) := fun g =>
    abs_boxMean_le_tanh hβ hu (holeField_self ε u g)
  have h2 : ∀ g, |siteMean β (holeField ε u g) u| ≤ Real.tanh (6 * β) := fun g =>
    abs_siteMean_le_tanh hβ hplus (holeField_self ε u g)
  have hi1 : Integrable (fun g => ψ (boxMean β V (holeField ε u g) u)) (fieldLaw ν) :=
    Integrable.of_bound (measurable_boxHole hψ ε V u).aestronglyMeasurable B (Eventually.of_forall fun g => hB _ (h1 g))
  have hi2 : Integrable (fun g => ψ (siteMean β (holeField ε u g) u)) (fieldLaw ν) :=
    Integrable.of_bound (measurable_hole hβ hplus hψ ε u).aestronglyMeasurable B (Eventually.of_forall fun g => hB _ (h2 g))
  rw [← integral_hole_translate hβ hplus hψ ν ε u, ← integral_sub hi1 hi2]
  have h3 := norm_integral_le_of_norm_le_const (μ := fieldLaw ν) (C := D * (2 * plusMean β r))
    (f := fun g => ψ (boxMean β V (holeField ε u g) u) - ψ (siteMean β (holeField ε u g) u))
    (Eventually.of_forall fun g => (hD _ _ (h1 g) (h2 g)).trans
      (mul_le_mul_of_nonneg_left (abs_boxMean_sub_siteMean_le hβ hplus _ u r hV) hD0))
  rwa [probReal_univ, mul_one] at h3

theorem abs_integral_boxHole_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (ε : ℝ) {V : Finset Site} {u : Site} (hu : u ∈ V) :
    |∫ g, ψ (boxMean β V (holeField ε u g) u) ∂fieldLaw ν| ≤ B := by
  have h3 := norm_integral_le_of_norm_le_const (μ := fieldLaw ν) (C := B) (f := fun g => ψ (boxMean β V (holeField ε u g) u))
    (Eventually.of_forall fun g => hB _ (abs_boxMean_le_tanh hβ hu (holeField_self ε u g)))
  rwa [probReal_univ, mul_one] at h3

theorem abs_integral_hole_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (ε : ℝ) :
    |∫ g, ψ (siteMean β (holeField ε 0 g) 0) ∂fieldLaw ν| ≤ B := by
  have h3 := norm_integral_le_of_norm_le_const (μ := fieldLaw ν) (C := B) (f := fun g => ψ (siteMean β (holeField ε 0 g) 0))
    (Eventually.of_forall fun g => hB _ (abs_siteMean_le_tanh hβ hplus (holeField_self ε 0 g)))
  rwa [probReal_univ, mul_one] at h3

/-- The mean in infinite volume is continuous in the probability `s`. -/
theorem continuous_holeAverage (hD0 : 0 ≤ D) (ν : Measure ℝ) [IsProbabilityMeasure ν] (ε : ℝ) :
    Continuous (holeAverage β ν ε ψ) := by
  have hcube : ∀ n : ℕ, openCube 0 n ⊆ cube n := fun n y hy => mem_cube.mpr fun i => by
    have h := mem_openCube.mp hy i
    rw [abs_le]
    simp only [Pi.zero_apply] at h
    constructor <;> linarith [h.1, h.2]
  have hlim : TendstoUniformly (fun (n : ℕ) (s : ℝ) => ∫ g, ψ (boxMean β (cube n) (holeField ε 0 g) 0) ∂fieldLaw (thinLaw ν s))
      (holeAverage β ν ε ψ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    have h1 : Tendsto (fun n => D * (2 * plusMean β n)) atTop (𝓝 0) := by simpa using (hplus.const_mul 2).const_mul D
    filter_upwards [h1.eventually_lt_const hη] with n hn s
    rw [dist_comm, Real.dist_eq]
    exact (abs_integral_boxHole_sub_le hβ hplus hψ hB hD hD0 (thinLaw ν s) ε (zero_mem_cube n) n (hcube n)).trans_lt hn
  refine hlim.continuous (Eventually.of_forall fun n => ?_).frequently
  refine continuous_integral_thinLaw ν (cube n) (M := B) (measurable_boxHole hψ ε (cube n) 0)
    (fun g => hB _ (abs_boxMean_le_tanh hβ (zero_mem_cube n) (holeField_self ε 0 g))) fun g => ?_
  rw [boxMean_holeField_cutField]

/-- **The average over the sites of a large cube**, integrated over `s`. -/
theorem tendsto_cube_average (hD0 : 0 ≤ D) (ν : Measure ℝ) [IsProbabilityMeasure ν] (ε : ℝ) :
    Tendsto (fun n : ℕ => (∫ s in (0 : ℝ)..1, ∑ u ∈ cube n, ∫ g, ψ (boxMean β (cube n) (holeField ε u g) u)
      ∂fieldLaw (thinLaw ν s)) / (cube n).card) atTop (𝓝 (∫ s in (0 : ℝ)..1, holeAverage β ν ε ψ s)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by rw [abs_zero]; exact tanh_coupling_nonneg hβ))
  have hcontA := continuous_holeAverage hβ hplus hψ hB hD hD0 ν ε
  have hcontB : ∀ n : ℕ, Continuous fun s : ℝ => ∑ u ∈ cube n, ∫ g, ψ (boxMean β (cube n) (holeField ε u g) u)
      ∂fieldLaw (thinLaw ν s) := fun n => continuous_finsetSum _ fun u hu =>
    continuous_integral_thinLaw ν (cube n) (M := B) (measurable_boxHole hψ ε (cube n) u)
      (fun g => hB _ (abs_boxMean_le_tanh hβ hu (holeField_self ε u g))) fun g => by rw [boxMean_holeField_cutField]
  -- the error for a fixed distance `r` from the boundary, uniform in `s`
  have herr : ∀ (r n : ℕ), r ≤ n → ∀ s : ℝ,
      |(∑ u ∈ cube n, ∫ g, ψ (boxMean β (cube n) (holeField ε u g) u) ∂fieldLaw (thinLaw ν s)) / (cube n).card
        - holeAverage β ν ε ψ s| ≤ D * (2 * plusMean β r) + 2 * B * (1 - ((cube (n - r)).card : ℝ) / (cube n).card) := by
    intro r n hrn s
    have hN := card_cube_pos n
    have hsub : cube (n - r) ⊆ cube n := cube_mono (Nat.sub_le n r)
    have hp := plusMean_nonneg hβ r
    have hdiff : (∑ u ∈ cube n, ∫ g, ψ (boxMean β (cube n) (holeField ε u g) u) ∂fieldLaw (thinLaw ν s)) / (cube n).card
        - holeAverage β ν ε ψ s = (∑ u ∈ cube n, ((∫ g, ψ (boxMean β (cube n) (holeField ε u g) u) ∂fieldLaw (thinLaw ν s))
          - holeAverage β ν ε ψ s)) / (cube n).card := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp
    rw [hdiff, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_sdiff hsub]
    have h1 : ∑ u ∈ cube n \ cube (n - r), |(∫ g, ψ (boxMean β (cube n) (holeField ε u g) u) ∂fieldLaw (thinLaw ν s))
        - holeAverage β ν ε ψ s| ≤ (((cube n).card : ℝ) - (cube (n - r)).card) * (2 * B) := by
      refine (Finset.sum_le_sum fun u hu => ?_).trans_eq (b := ∑ _u ∈ cube n \ cube (n - r), 2 * B) ?_
      · have h2 := abs_integral_boxHole_le hβ hplus hψ hB hD (thinLaw ν s) ε (Finset.mem_sdiff.mp hu).1
        have h3 := abs_integral_hole_le hβ hplus hψ hB hD (thinLaw ν s) ε
        refine (abs_sub _ _).trans ?_
        rw [holeAverage]
        linarith
      · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have h2 : ∑ u ∈ cube (n - r), |(∫ g, ψ (boxMean β (cube n) (holeField ε u g) u) ∂fieldLaw (thinLaw ν s))
        - holeAverage β ν ε ψ s| ≤ (cube (n - r)).card * (D * (2 * plusMean β r)) := by
      refine (Finset.sum_le_sum fun u hu => abs_integral_boxHole_sub_le hβ hplus hψ hB hD hD0 (thinLaw ν s) ε (hsub hu) r
        (openCube_subset_of_mem hrn hu)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : ((cube (n - r)).card : ℝ) ≤ (cube n).card := by exact_mod_cast Finset.card_le_card hsub
    have h4 : ((cube (n - r)).card : ℝ) * (D * (2 * plusMean β r)) ≤ (cube n).card * (D * (2 * plusMean β r)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : (D * (2 * plusMean β r) + 2 * B * (1 - ((cube (n - r)).card : ℝ) / (cube n).card)) * (cube n).card
        = (cube n).card * (D * (2 * plusMean β r)) + (((cube n).card : ℝ) - (cube (n - r)).card) * (2 * B) := by
      field_simp
    rw [h5]
    linarith
  rw [Metric.tendsto_nhds]
  intro η hη
  have hsmall : Tendsto (fun r => D * (2 * plusMean β r)) atTop (𝓝 0) := by simpa using (hplus.const_mul 2).const_mul D
  obtain ⟨r, hr⟩ := (hsmall.eventually_lt_const hη).exists
  have hlim : Tendsto (fun n : ℕ => D * (2 * plusMean β r) + 2 * B * (1 - ((cube (n - r)).card : ℝ) / (cube n).card)) atTop
      (𝓝 (D * (2 * plusMean β r))) := by
    simpa using (((tendsto_card_ratio r).const_sub 1).const_mul (2 * B)).const_add (D * (2 * plusMean β r))
  filter_upwards [hlim.eventually_lt_const hr, eventually_ge_atTop r] with n hn hrn
  refine lt_of_le_of_lt ?_ hn
  rw [Real.dist_eq, ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub
    (((hcontB n).div_const _).intervalIntegrable _ _) (hcontA.intervalIntegrable _ _)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => (∑ u ∈ cube n, ∫ g, ψ (boxMean β (cube n) (holeField ε u g) u) ∂fieldLaw (thinLaw ν s)) / (cube n).card
      - holeAverage β ν ε ψ s) (C := D * (2 * plusMean β r) + 2 * B * (1 - ((cube (n - r)).card : ℝ) / (cube n).card))
    fun s _ => herr r n hrn s
  rwa [sub_zero, abs_one, mul_one] at h1

omit hψ hB hD in
/-- **The mean of `-log (boxMass)` per site** converges. -/
theorem tendsto_neg_log_boxMass (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) (ε : ℝ) :
    Tendsto (fun n : ℕ => (-∫ g, Real.log (boxMass β (cube n) (cube n) fun x => ε * g x) ∂fieldLaw ν) / (cube n).card) atTop
      (𝓝 (pressureGap β ν ε)) := by
  have hτ0 := tanh_coupling_nonneg hβ
  have hτ := tanh_coupling_lt_one β
  have hD0 : 0 ≤ 2 * (1 - Real.tanh (6 * β) ^ 2)⁻¹ := mul_nonneg zero_le_two (inv_nonneg.mpr (by nlinarith))
  have h := (tendsto_cube_average hβ hplus (ψ := gain ν ε) (measurable_gain ν ε)
    (fun m hm => abs_gain_le ν ε hτ0 hτ hm) (fun m m' hm hm' => abs_gain_sub_le ν ε hτ0 hτ hm hm') hD0 ν ε).const_mul (1 / 2)
  refine h.congr fun n => ?_
  rw [neg_integral_log_boxMass hβ ν hsymm ε (cube n)]
  ring

end State

end RandomFieldIsing
