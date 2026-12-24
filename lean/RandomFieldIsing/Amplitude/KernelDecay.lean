-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.CovarRemoval

/-!
# Uniform bounds for the two kernels

At the scale `R` the scaled mean covariance of `σ_0` and `σ_x`, and the mean of the product of the scaled means of `σ_0` and
`σ_x`, are at most `C (1 + ((|x| + 1) / R)^(-q)) exp (-c |x| / R)` with `q < 3/2` (paper, (5) and Lemma 5.2, part 2).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

variable {β Δ e K : ℝ}

/-- `b_R² E Cov(σ_0, σ_x)` in the field `ε g`, `ε = b_R / R^(3/2)`. -/
noncomputable def scaledConnected (β : ℝ) (ν : Measure ℝ) (R : ℝ) (x : Site) : ℝ :=
  ∫ g, bOf β R ^ 2 * covar β (fun z => strength β R * g z) (fun σ => spin (σ 0)) (fun σ => spin (σ x)) ∂fieldLaw ν

/-- `b_R² E[⟨σ_0⟩ ⟨σ_x⟩]` in the field `ε g`, `ε = b_R / R^(3/2)`. -/
noncomputable def scaledDisconnected (β : ℝ) (ν : Measure ℝ) (R : ℝ) (x : Site) : ℝ :=
  ∫ g, (bOf β R * siteMean β (fun z => strength β R * g z) 0) * (bOf β R * siteMean β (fun z => strength β R * g z) x)
    ∂fieldLaw ν

theorem one_le_shape {q R : ℝ} (hR : 0 < R) (x : Site) : 1 ≤ 1 + ((‖x‖ + 1) / R) ^ (-q) := by
  have h : 0 ≤ ((‖x‖ + 1) / R) ^ (-q) := by positivity
  linarith

/-- **The bound for the scaled covariance.** -/
theorem exists_connected_bound (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β))
    {ν : Measure ℝ} (hν : IsNoiseLaw ν) :
    ∃ q c C : ℝ, 0 < q ∧ q < 3 / 2 ∧ 0 < c ∧ 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ x,
      0 ≤ scaledConnected β ν R x ∧ scaledConnected β ν R x ≤ C * kernelShape q c R x := by
  haveI := hν.prob
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨θ, Θ, hθ, hΘ, hχ⟩ := exists_strength_bounds hβ hA.toAvgBounds
  obtain ⟨c, C₁, N₁, hc, hC₁, hdec⟩ := exists_covar_decay hA hratio hodds hosc ν hν.symm hν.square hν.variance hθ hΘ
  obtain ⟨C₂, hC₂, hb2⟩ := exists_bOf_sq_mul_avg_le hβ hpair hratio
  obtain ⟨q, C₃, hq0, hq, hC₃, hker⟩ := exists_pairKernel_le hβ hpair hratio
  refine ⟨q, c, max (C₁ * C₂) (C₃ * Real.exp (c * C₁)), hq0, hq, hc, le_max_of_le_left (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (N₁ : ℝ),
    (tendsto_strength hβ hA.toAvgBounds).eventually_le_const one_pos] with R hR hRN hε1 x
  have hR0 : 0 < R := by linarith
  have hi : Integrable (fun g : Site → ℝ => covar β (fun z => strength β R * g z) (fun σ => spin (σ 0))
      (fun σ => spin (σ x))) (fieldLaw ν) := by
    have h := integrable_covar hβ hplus ν 0 (fun _ => strength β R) (isLocal_spin 0) (isLocal_spin x)
    simpa only [mixedField_zero_const] using h
  have hnn : ∀ g : Site → ℝ, 0 ≤ covar β (fun z => strength β R * g z) (fun σ => spin (σ 0)) (fun σ => spin (σ x)) := fun g =>
    covar_nonneg hβ hplus _ (continuous_spin_apply 0) (continuous_spin_apply x) (spin_monotone _) (spin_monotone _)
  have hdist : dist x 0 = ‖x‖ := dist_zero_right x
  refine ⟨integral_nonneg fun g => mul_nonneg (sq_nonneg _) (hnn g), ?_⟩
  have h1shape := one_le_shape (q := q) hR0 x
  rcases le_or_gt (C₁ * R) ‖x‖ with hfar | hnear
  · obtain ⟨hlow, hup⟩ := hχ R hR
    have h1 := hdec (strength β R) R (strength_pos hβ hR) hε1 hR (Nat.le_floor hRN) hlow hup x (by rw [hdist]; exact hfar)
    rw [meanCovar] at h1
    simp only [mixedField_zero_const, hdist] at h1
    rw [scaledConnected, integral_const_mul]
    calc bOf β R ^ 2 * ∫ g, covar β (fun z => strength β R * g z) (fun σ => spin (σ 0)) (fun σ => spin (σ x)) ∂fieldLaw ν
        ≤ bOf β R ^ 2 * (C₁ * avg β ⌊R⌋₊ * Real.exp (-(c * ‖x‖ / R))) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = C₁ * (bOf β R ^ 2 * avg β ⌊R⌋₊) * Real.exp (-(c * ‖x‖ / R)) := by ring
      _ ≤ C₁ * C₂ * Real.exp (-(c * ‖x‖ / R)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb2 R hR) hC₁.le) (Real.exp_pos _).le
      _ ≤ max (C₁ * C₂) (C₃ * Real.exp (c * C₁)) * kernelShape q c R x := by
          refine mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le (le_max_of_le_left (by positivity))
          exact le_mul_of_one_le_left (Real.exp_pos _).le h1shape
  · have h1 : scaledConnected β ν R x ≤ pairKernel β (bOf β R) 0 x := by
      rw [scaledConnected, integral_const_mul, pairKernel]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h2 := integral_mono hi (integrable_const (stateCorr β 2 ![0, x])) fun g => covar_spin_le hβ hplus _ 0 x
      rwa [integral_const, probReal_univ, one_smul] at h2
    have h2 := hker R hR 0 x
    rw [zero_sub, norm_neg] at h2
    have h3 : 1 ≤ Real.exp (c * C₁) * Real.exp (-(c * ‖x‖ / R)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h4 : c * ‖x‖ / R ≤ c * C₁ := by
        rw [div_le_iff₀ hR0]
        calc c * ‖x‖ ≤ c * (C₁ * R) := mul_le_mul_of_nonneg_left hnear.le hc.le
          _ = c * C₁ * R := by ring
      linarith
    calc scaledConnected β ν R x ≤ C₃ * (1 + ((‖x‖ + 1) / R) ^ (-q)) := h1.trans h2
      _ ≤ C₃ * (1 + ((‖x‖ + 1) / R) ^ (-q)) * (Real.exp (c * C₁) * Real.exp (-(c * ‖x‖ / R))) :=
          le_mul_of_one_le_right (by positivity) h3
      _ = C₃ * Real.exp (c * C₁) * kernelShape q c R x := by rw [kernelShape]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (kernelShape_nonneg q c hR0 x)

/-- Functions of the fields on `S` and of the fields outside `S` are independent. -/
theorem integral_mul_of_dependsOn (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Set Site) {f h : (Site → ℝ) → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hfS : DependsOn f S) (hhS : DependsOn h Sᶜ) :
    ∫ g, f g * h g ∂fieldLaw ν = (∫ g, f g ∂fieldLaw ν) * ∫ g, h g ∂fieldLaw ν := by
  classical
  have hmp := measurePreserving_piecewise_field ν S
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by
    rw [hmp.map_eq]; exact (hf.mul hh).aestronglyMeasurable), hmp.map_eq]
  have h1 : ∀ p : (Site → ℝ) × (Site → ℝ), f (fun x => if x ∈ S then p.2 x else p.1 x) * h (fun x => if x ∈ S then p.2 x else p.1 x)
      = h p.1 * f p.2 := fun p => by
    rw [mul_comm]
    congr 1
    · exact hhS fun x hx => if_neg hx
    · exact hfS fun x hx => if_pos hx
  simp only [h1]
  rw [integral_prod_mul, mul_comm]

/-- The mean in infinite volume and in a free cube differ by at most the influence of the boundary of the cube. -/
theorem abs_siteMean_sub_boxMean_le_influence (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (k : Site → ℝ)
    (x : Site) {r : ℕ} (hr : 1 ≤ r) :
    |siteMean β k x - boxMean β (openCube x r) k x| ≤ influence β (fun y => k (x + y)) r := by
  obtain ⟨N, hN⟩ := exists_cube_superset (openCube x r)
  have h1 := le_of_tendsto (tendsto_siteMean hβ hplus k x) ((eventually_ge_atTop N).mono fun n hn =>
    boxMean_le_plus hβ hr (hN n hn) k)
  have h2 := ge_of_tendsto (tendsto_siteMean hβ hplus k x) ((eventually_ge_atTop N).mono fun n hn =>
    minus_le_boxMean hβ hr (hN n hn) k)
  have h3 := boxMean_le_plus hβ hr (Finset.Subset.refl (openCube x r)) k
  have h4 := minus_le_boxMean hβ hr (Finset.Subset.refl (openCube x r)) k
  rw [influence_eq, abs_le]
  constructor <;> linarith

/-- **The bound for the product of the scaled means.** -/
theorem exists_disconnected_bound (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hodds : ConditionalOdds β (avg β)) (hosc : OscillationBound β (avg β))
    {ν : Measure ℝ} (hν : IsNoiseLaw ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ x, |scaledDisconnected β ν R x| ≤ C * Real.exp (-(c * ‖x‖ / R)) := by
  haveI := hν.prob
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨c, C₁, R₀, hc, hC₁, hR₀, hdec⟩ := exists_influence_sq_decay hA hpair hratio hodds hosc ν hν.symm hν.square hν.variance
  obtain ⟨D, hD, hsq⟩ := exists_siteMean_sq_le hA hpair hratio
  obtain ⟨C₂, hC₂, hinf⟩ := exists_bOf_mul_influence_le hA hpair hratio
  set D' : ℝ := 2 * D + 2 * C₂ ^ 2 with hD'
  have hDD' : D ≤ D' := by rw [hD']; nlinarith [sq_nonneg C₂]
  refine ⟨c / 4, max (D * Real.exp (c / 4 * (2 * (C₁ + 1)))) ((D' + C₁) * Real.exp (c / 2)), by positivity,
    le_max_of_le_left (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR x
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  have hb := bOf_nonneg β hR0.le
  have hst := strength_nonneg β hR0.le
  have hfull : ∀ g : Site → ℝ, (fun x => strength β R * g x) = mixedField 0 (fun _ => strength β R) g := fun g =>
    (mixedField_zero_const _ g).symm
  have haε : ∀ x : Site, |(fun _ : Site => strength β R) x| ≤ strength β R := fun x => (abs_of_nonneg hst).le
  set X : Site → (Site → ℝ) → ℝ := fun u g => bOf β R * siteMean β (fun z => strength β R * g z) u with hX
  have hXm : ∀ u, Measurable (X u) := fun u => by
    simp only [hX, hfull]
    exact measurable_const.mul (measurable_siteMean_mixed hβ hplus 0 _ u)
  have hXi : ∀ u, Integrable (fun g => X u g ^ 2) (fieldLaw ν) := fun u => by
    simp only [hX, hfull, mul_pow]
    exact (integrable_siteMean_sq hβ hplus ν 0 _ u).const_mul _
  have hXD : ∀ u, ∫ g, X u g ^ 2 ∂fieldLaw ν ≤ D := fun u => by
    simp only [hX, hfull]
    exact (hsq ν hν.symm hν.square hν.variance R hR1 _ haε u).2
  have hXX : ∀ u v, Integrable (fun g => X u g * X v g) (fieldLaw ν) := fun u v => by
    refine ((hXi u).add (hXi v)).mono' ((hXm u).mul (hXm v)).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, ← sq_abs (X u g), ← sq_abs (X v g)]
    nlinarith [sq_nonneg (|X u g| - |X v g|), mul_nonneg (abs_nonneg (X u g)) (abs_nonneg (X v g))]
  change |∫ g, X 0 g * X x g ∂fieldLaw ν| ≤ _
  rcases le_or_gt (2 * (C₁ + 1) * R) ‖x‖ with hfar | hnear
  · -- two disjoint cubes
    set r := ⌊‖x‖ / 2⌋₊ with hr
    have hr2 : (r : ℝ) ≤ ‖x‖ / 2 := Nat.floor_le (by positivity)
    have hr3 : ‖x‖ / 2 - 1 ≤ r := by linarith [Nat.lt_floor_add_one (‖x‖ / 2)]
    have hCr : C₁ * R ≤ r := by nlinarith
    have hRr : R ≤ r := (le_mul_of_one_le_left hR0.le hC₁).trans hCr
    have hr1 : 1 ≤ r := by
      have h1 : (1 : ℝ) ≤ r := hR1.trans hRr
      exact_mod_cast h1
    set Y : Site → (Site → ℝ) → ℝ := fun u g => bOf β R * boxMean β (openCube u r) (fun z => strength β R * g z) u with hY
    set W : Site → (Site → ℝ) → ℝ := fun u g => bOf β R * influence β (fun z => strength β R * g (u + z)) r with hW
    have hYc : ∀ u, Continuous (Y u) := fun u => by
      simp only [hY, hfull]
      exact continuous_const.mul ((continuous_boxExpect β _ _).comp (continuous_mixedField 0 _))
    have hXY : ∀ u g, |X u g - Y u g| ≤ W u g := fun u g => by
      simp only [hX, hY, hW]
      rw [← mul_sub, abs_mul, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (abs_siteMean_sub_boxMean_le_influence hβ hplus _ u hr1) hb
    have hWC : ∀ u g, W u g ≤ C₂ := fun u g => (hinf R hR1 r hRr _).2
    have hYpt : ∀ u g, Y u g ^ 2 ≤ 2 * X u g ^ 2 + 2 * C₂ ^ 2 := fun u g => by
      have h1 := (hXY u g).trans (hWC u g)
      have h2 : (X u g - Y u g) ^ 2 ≤ C₂ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg (2 * X u g - Y u g)]
    have hXi2 : ∀ u, Integrable (fun g => 2 * X u g ^ 2 + 2 * C₂ ^ 2) (fieldLaw ν) := fun u =>
      ((hXi u).const_mul 2).add (integrable_const _)
    have hYi : ∀ u, Integrable (fun g => Y u g ^ 2) (fieldLaw ν) := fun u =>
      (hXi2 u).mono' ((hYc u).pow 2).aestronglyMeasurable (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hYpt u g)
    have hYD : ∀ u, ∫ g, Y u g ^ 2 ∂fieldLaw ν ≤ D' := fun u => by
      refine (integral_mono (hYi u) (hXi2 u) (hYpt u)).trans ?_
      rw [integral_add ((hXi u).const_mul 2) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
      linarith [hXD u]
    have hYY : Integrable (fun g => Y 0 g * Y x g) (fieldLaw ν) := by
      refine ((hYi 0).add (hYi x)).mono' ((hYc 0).mul (hYc x)).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, ← sq_abs (Y 0 g), ← sq_abs (Y x g)]
      nlinarith [sq_nonneg (|Y 0 g| - |Y x g|), mul_nonneg (abs_nonneg (Y 0 g)) (abs_nonneg (Y x g))]
    -- the two free means are independent and centred
    have hdep : ∀ u, DependsOn (Y u) (openCube u r : Set Site) := fun u g g' h => by
      simp only [hY]
      congr 1
      exact boxExpect_congr_field β (fun z hz => by rw [h z (Finset.mem_coe.mpr hz)]) _
    have hdisj : (openCube x r : Set Site) ⊆ ((openCube 0 r : Finset Site) : Set Site)ᶜ := fun z hz hz' => by
      have h1 := (mem_openCube_iff_dist hr1).mp (Finset.mem_coe.mp hz)
      have h2 := (mem_openCube_iff_dist hr1).mp (Finset.mem_coe.mp hz')
      have h3 := dist_triangle_left x 0 z
      rw [dist_zero_right] at h3
      linarith
    have hzero : ∫ g, Y 0 g * Y x g ∂fieldLaw ν = 0 := by
      rw [integral_mul_of_dependsOn ν (openCube 0 r : Set Site) (hYc 0).measurable (hYc x).measurable (hdep 0)
        (fun g g' h => hdep x fun z hz => h z (hdisj hz))]
      have h1 : ∫ g, Y 0 g ∂fieldLaw ν = 0 := by
        simp only [hY, hfull]
        rw [integral_const_mul, integral_boxMean_eq_zero ν hν.symm _ _ (self_mem_openCube 0 hr1), mul_zero]
      rw [h1, zero_mul]
    set s : ℝ := Real.exp (-(c * r / R)) with hs
    set θ : ℝ := Real.exp (-(c * r / R) / 2) with hθ
    have hθ0 : 0 < θ := Real.exp_pos _
    have hθs : θ * θ = s := by rw [hθ, hs, ← Real.exp_add]; congr 1; ring
    have hmain := abs_integral_sub_le_of_products (P := fieldLaw ν) (F := fun g => X 0 g * X x g) (G := fun g => Y 0 g * Y x g)
      (S := fun g => |X 0 g|) (T := fun g => |Y x g|) (V := W x) (W := W 0) (D := D') (s := C₁ * s) (θ := θ)
      (hXX 0 x) hYY (by simp only [sq_abs]; exact hXi 0) (by simp only [sq_abs]; exact hYi x)
      (hdec R hR r hCr x).1 (hdec R hR r hCr 0).1 (fun g => by
        have h1 := hXY 0 g
        have h2 := hXY x g
        have h3 : X 0 g * X x g - Y 0 g * Y x g = X 0 g * (X x g - Y x g) + (X 0 g - Y 0 g) * Y x g := by ring
        rw [h3]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (X 0 g) (X x g - Y x g), abs_mul (X 0 g - Y 0 g) (Y x g), mul_comm |X 0 g - Y 0 g|]
        exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
      hθ0 (by simp only [sq_abs]; exact (hXD 0).trans hDD') (by simp only [sq_abs]; exact hYD x)
      (hdec R hR r hCr x).2 (hdec R hR r hCr 0).2
    rw [hzero, sub_zero] at hmain
    have h1 : C₁ * s / θ = C₁ * θ := by rw [← hθs]; field_simp
    have h2 : θ ≤ Real.exp (c / 2) * Real.exp (-(c / 4 * ‖x‖ / R)) := by
      rw [hθ, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 : c / 4 * ‖x‖ / R - c / 2 ≤ c * r / R / 2 := by
        have h4 : c / 4 * ‖x‖ / R - c / 2 ≤ (c / 4 * ‖x‖ - c / 2) / R := by
          rw [sub_div]
          have h5 : c / 2 / R ≤ c / 2 := div_le_self (by positivity) hR1
          linarith
        refine h4.trans ?_
        rw [div_div, div_le_div_iff₀ hR0 (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hr3 hc.le, mul_pos hc hR0]
      linarith
    calc |∫ g, X 0 g * X x g ∂fieldLaw ν| ≤ θ * D' + C₁ * s / θ := hmain
      _ = (D' + C₁) * θ := by rw [h1]; ring
      _ ≤ (D' + C₁) * (Real.exp (c / 2) * Real.exp (-(c / 4 * ‖x‖ / R))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (D' + C₁) * Real.exp (c / 2) * Real.exp (-(c / 4 * ‖x‖ / R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have h1 : |∫ g, X 0 g * X x g ∂fieldLaw ν| ≤ D := by
      have hhalf : Integrable (fun g => 1 / 2 * X 0 g ^ 2 + 1 / 2 * X x g ^ 2) (fieldLaw ν) :=
        ((hXi 0).const_mul _).add ((hXi x).const_mul _)
      refine (abs_integral_le_integral_abs).trans ((integral_mono (hXX 0 x).abs hhalf fun g => ?_).trans ?_)
      · simp only
        rw [abs_mul, ← sq_abs (X 0 g), ← sq_abs (X x g)]
        nlinarith [sq_nonneg (|X 0 g| - |X x g|)]
      · rw [integral_add ((hXi 0).const_mul _) ((hXi x).const_mul _), integral_const_mul, integral_const_mul]
        linarith [hXD 0, hXD x]
    have h3 : 1 ≤ Real.exp (c / 4 * (2 * (C₁ + 1))) * Real.exp (-(c / 4 * ‖x‖ / R)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h4 : c / 4 * ‖x‖ / R ≤ c / 4 * (2 * (C₁ + 1)) := by
        rw [div_le_iff₀ hR0, mul_assoc]
        exact mul_le_mul_of_nonneg_left hnear.le (by positivity)
      linarith
    calc |∫ g, X 0 g * X x g ∂fieldLaw ν| ≤ D * (Real.exp (c / 4 * (2 * (C₁ + 1))) * Real.exp (-(c / 4 * ‖x‖ / R))) :=
          h1.trans (le_mul_of_one_le_right hD.le h3)
      _ = D * Real.exp (c / 4 * (2 * (C₁ + 1))) * Real.exp (-(c / 4 * ‖x‖ / R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end RandomFieldIsing
