-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.CutoffLimits
public import RandomFieldIsing.Amplitude.Decay

/-!
# The limits for the field on the whole lattice

The field outside a window of size `L R` changes the scaled mean of a spin near the origin by at most a scaled influence,
whose mean square is `O(exp (-c L))`.  So the limits for the window fields converge as `L → ∞`, and they are the limits for the
field `ε g` on the whole lattice.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-! ### Preparations -/

/-- Two functions whose difference is at most a sum of two products. -/
theorem abs_integral_sub_le_of_products {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F G S T V W : Ω → ℝ}
    (hF : Integrable F P) (hG : Integrable G P) (hS : Integrable (fun ω => S ω ^ 2) P) (hT : Integrable (fun ω => T ω ^ 2) P)
    (hV : Integrable (fun ω => V ω ^ 2) P) (hW : Integrable (fun ω => W ω ^ 2) P)
    (hpt : ∀ ω, |F ω - G ω| ≤ S ω * V ω + T ω * W ω) {D s θ : ℝ} (hθ : 0 < θ) (hSD : ∫ ω, S ω ^ 2 ∂P ≤ D)
    (hTD : ∫ ω, T ω ^ 2 ∂P ≤ D) (hVs : ∫ ω, V ω ^ 2 ∂P ≤ s) (hWs : ∫ ω, W ω ^ 2 ∂P ≤ s) :
    |∫ ω, F ω ∂P - ∫ ω, G ω ∂P| ≤ θ * D + s / θ := by
  have hyoung : ∀ a b : ℝ, a * b ≤ θ / 2 * a ^ 2 + 1 / (2 * θ) * b ^ 2 := fun a b => by
    have h2 : θ / 2 * a ^ 2 + 1 / (2 * θ) * b ^ 2 - a * b = 1 / (2 * θ) * (θ * a - b) ^ 2 := by
      field_simp
      ring
    have h3 : 0 ≤ 1 / (2 * θ) * (θ * a - b) ^ 2 := by positivity
    linarith
  have i1 : Integrable (fun ω => θ / 2 * S ω ^ 2 + θ / 2 * T ω ^ 2) P := (hS.const_mul _).add (hT.const_mul _)
  have i2 : Integrable (fun ω => 1 / (2 * θ) * V ω ^ 2 + 1 / (2 * θ) * W ω ^ 2) P := (hV.const_mul _).add (hW.const_mul _)
  have hsum : ∫ ω, (θ / 2 * S ω ^ 2 + θ / 2 * T ω ^ 2 + (1 / (2 * θ) * V ω ^ 2 + 1 / (2 * θ) * W ω ^ 2)) ∂P
      = θ / 2 * ∫ ω, S ω ^ 2 ∂P + θ / 2 * ∫ ω, T ω ^ 2 ∂P
        + (1 / (2 * θ) * ∫ ω, V ω ^ 2 ∂P + 1 / (2 * θ) * ∫ ω, W ω ^ 2 ∂P) := by
    rw [integral_add i1 i2, integral_add (hS.const_mul _) (hT.const_mul _), integral_add (hV.const_mul _) (hW.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [← integral_sub hF hG]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hF.sub hG).abs (i1.add i2) fun ω => ?_).trans ?_)
  · have h1 := hpt ω
    have h2 := hyoung (S ω) (V ω)
    have h3 := hyoung (T ω) (W ω)
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  · refine (le_of_eq hsum).trans ?_
    have hθ2 : 0 ≤ 1 / (2 * θ) := by positivity
    have f1 := mul_le_mul_of_nonneg_left hSD (by positivity : 0 ≤ θ / 2)
    have f2 := mul_le_mul_of_nonneg_left hTD (by positivity : 0 ≤ θ / 2)
    have f3 := mul_le_mul_of_nonneg_left hVs hθ2
    have f4 := mul_le_mul_of_nonneg_left hWs hθ2
    have f5 : 1 / (2 * θ) * s + 1 / (2 * θ) * s = s / θ := by field_simp; ring
    linarith

theorem openCube_subset_window {u : Site} {m : ℝ} (hu : ∀ k, |(u k : ℝ)| ≤ m) {L r : ℕ} {R : ℝ} (h : m + r ≤ L * R) :
    openCube u r ⊆ window L R := fun z hz => mem_window.mpr fun k => by
  have h1 := mem_openCube.mp hz k
  have h2 : (u k : ℝ) - r < z k := by exact_mod_cast h1.1
  have h3 : (z k : ℝ) < u k + r := by exact_mod_cast h1.2
  have h4 := abs_le.mp (hu k)
  constructor <;> linarith

theorem noiseField_of_mem (β : ℝ) {L : ℕ} {R : ℝ} (g : Site → ℝ) {z : Site} (hz : z ∈ window L R) :
    noiseField β L R g z = strength β R * g z := by rw [noiseField, cutField, if_pos hz]

/-- The radius of a cube that still fits into the window of size `p R`. -/
theorem window_radius {Y C R : ℝ} {p : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C) (hp : C + Y + 2 ≤ p) :
    C * R ≤ ⌊((p : ℝ) - Y - 1) * R⌋₊ ∧ (Y + 1) * R + ⌊((p : ℝ) - Y - 1) * R⌋₊ ≤ p * R ∧
      ((p : ℝ) - Y - 2) * R ≤ ⌊((p : ℝ) - Y - 1) * R⌋₊ := by
  have hR0 : 0 < R := by linarith
  have h1 : 0 ≤ ((p : ℝ) - Y - 1) * R := mul_nonneg (by linarith) hR0.le
  have h2 := Nat.floor_le h1
  have h3 := Nat.lt_floor_add_one (((p : ℝ) - Y - 1) * R)
  have h4 : ((p : ℝ) - Y - 2) * R ≤ ⌊((p : ℝ) - Y - 1) * R⌋₊ := by nlinarith
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) hR0.le) h4, by linarith, h4⟩

theorem eventually_mul_exp_le {c : ℝ} (hc : 0 < c) (C Y : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, C * Real.exp (-(c * ((p : ℝ) - Y))) ≤ η := by
  have h1 : Tendsto (fun p : ℕ => c * ((p : ℝ) - Y)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-Y) tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C)
  rw [mul_zero] at h2
  exact (h2.eventually_lt_const hη).mono fun p hp => hp.le

/-- The marked sites lie in a cube of radius `(Y + 1) R`. -/
theorem abs_markSites_le (y : Fin 2 → Fin 3 → ℝ) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ R : ℝ, 1 ≤ R → ∀ i k,
    |((markSites y R i k : ℤ) : ℝ)| ≤ (Y + 1) * R := by
  refine ⟨∑ i, ∑ k, |y i k|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun R hR i k => ?_⟩
  have h1 := Finset.single_le_sum (f := fun k => |y i k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  have h2 := Finset.single_le_sum (f := fun i => ∑ k, |y i k|) (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _)
    (Finset.mem_univ i)
  have h3 : |y i k| ≤ ∑ i, ∑ k, |y i k| := le_trans h1 h2
  have h4 := Int.floor_le (R * y i k)
  have h5 := Int.lt_floor_add_one (R * y i k)
  have h6 : |R * y i k| ≤ R * ∑ i, ∑ k, |y i k| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ R)]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  obtain ⟨h7, h8⟩ := abs_le.mp h6
  rw [markSites, abs_le]
  constructor <;> nlinarith

section Limits

variable {β Δ e K : ℝ}

/-- The window field changes the scaled mean of a spin by at most the scaled influence. -/
theorem abs_bOf_mul_siteMean_sub_le (hA : CriticalBounds β e K) {R : ℝ} (hR : 0 ≤ R) {u : Site} {r L : ℕ} (hr : 1 ≤ r)
    (h : openCube u r ⊆ window L R) (g : Site → ℝ) :
    |bOf β R * siteMean β (fun x => strength β R * g x) u - bOf β R * siteMean β (noiseField β L R g) u|
      ≤ bOf β R * influence β (fun z => strength β R * g (u + z)) r := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (bOf_nonneg β hR)]
  exact mul_le_mul_of_nonneg_left (abs_siteMean_sub_le_influence hA.nonneg hA.tendsto_plusMean (k := fun x => strength β R * g x)
    u hr (fun _ _ => rfl) fun z hz => noiseField_of_mem β g (h hz)) (bOf_nonneg β hR)

/-- **The product of two scaled means** in the field `ε g`. -/
theorem exists_product_limit (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) (hodds : ConditionalOdds β (avg β))
    (hosc : OscillationBound β (avg β)) {y : Fin 2 → Fin 3 → ℝ} (hy : y 0 ≠ y 1) (i j : Fin 2) :
    ∃ ℓ : ℝ, ∀ ν : Measure ℝ, IsNoiseLaw ν →
      Tendsto (fun R : ℝ => ∫ g, (bOf β R * siteMean β (fun x => strength β R * g x) (markSites y R i))
        * (bOf β R * siteMean β (fun x => strength β R * g x) (markSites y R j)) ∂fieldLaw ν) atTop (𝓝 ℓ) := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨D, hD, hsq⟩ := exists_siteMean_sq_le hA hpair hratio
  obtain ⟨Y, hY, hYb⟩ := abs_markSites_le y
  have h := exists_common_limit_of_approx (σ := {ν : Measure ℝ // IsNoiseLaw ν}) (l := (atTop : Filter ℝ))
    (Φ := fun s R => ∫ g, (bOf β R * siteMean β (fun x => strength β R * g x) (markSites y R i))
        * (bOf β R * siteMean β (fun x => strength β R * g x) (markSites y R j)) ∂fieldLaw s.1)
    (Ψ := fun p s R => ∫ g, (bOf β R * siteMean β (noiseField β p R g) (markSites y R i))
        * (bOf β R * siteMean β (noiseField β p R g) (markSites y R j)) ∂fieldLaw s.1)
    (fun p => by
      obtain ⟨ℓ, hℓ⟩ := exists_window_product_limit hA hpair hratio hmom hy p i j
      exact ⟨ℓ, fun s => hℓ s.1 s.2⟩)
    (fun s η hη => by
      obtain ⟨ν, hν⟩ := s
      haveI := hν.prob
      obtain ⟨c, C, R₀, hc, hC, hR₀, hdec⟩ := exists_influence_sq_decay hA hpair hratio hodds hosc ν hν.symm hν.square hν.variance
      set θ : ℝ := η / (2 * D) with hθ
      have hθ0 : 0 < θ := by positivity
      filter_upwards [eventually_mul_exp_le hc C (Y + 2) (η := η / 2 * θ) (by positivity),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C + Y + 2)] with p hp1 hp2
      filter_upwards [eventually_ge_atTop R₀] with R hR
      have hR1 : 1 ≤ R := hR₀.trans hR
      have hR0 : 0 < R := by linarith
      have hb := bOf_nonneg β hR0.le
      obtain ⟨w1, w2, w3⟩ := window_radius (Y := Y) hR1 hC hp2
      set r := ⌊((p : ℝ) - Y - 1) * R⌋₊ with hr
      have hr1 : 1 ≤ r := by
        have h1 : (1 : ℝ) ≤ r := by nlinarith
        exact_mod_cast h1
      have hsub : ∀ k, openCube (markSites y R k) r ⊆ window p R := fun k =>
        openCube_subset_window (fun l => hYb R hR1 k l) (by linarith)
      have hfull : ∀ g : Site → ℝ, (fun x => strength β R * g x) = mixedField 0 (fun _ => strength β R) g := fun g =>
        (mixedField_zero_const _ g).symm
      have hs := strength_nonneg β hR0.le
      have haε : ∀ x : Site, |(fun _ : Site => strength β R) x| ≤ strength β R := fun x => (abs_of_nonneg hs).le
      have haε' := abs_ite_strength_le β hR0.le (window p R)
      have hi : ∀ (a : Site → ℝ) x, Integrable (fun g => (bOf β R * siteMean β (mixedField 0 a g) x) ^ 2) (fieldLaw ν) :=
        fun a x => by
          simp only [mul_pow]
          exact (integrable_siteMean_sq hβ hplus ν 0 a x).const_mul _
      have hm : ∀ (a : Site → ℝ) x, Measurable fun g => bOf β R * siteMean β (mixedField 0 a g) x := fun a x =>
        measurable_const.mul (measurable_siteMean_mixed hβ hplus 0 a x)
      have hb1 : ∀ k x, |bOf β R * siteMean β k x| ≤ bOf β R := fun k x => by
        rw [abs_mul, abs_of_nonneg hb]
        exact mul_le_of_le_one_right hb (abs_siteMean_le_one hβ hplus k x)
      have hprod : ∀ (a : Site → ℝ) x z, Integrable (fun g => (bOf β R * siteMean β (mixedField 0 a g) x)
          * (bOf β R * siteMean β (mixedField 0 a g) z)) (fieldLaw ν) := fun a x z =>
        Integrable.of_bound ((hm a x).mul (hm a z)).aestronglyMeasurable (bOf β R * bOf β R) (Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb1 _ _) (hb1 _ _) (abs_nonneg _) hb)
      have hexp : ∀ k, ∫ g, (bOf β R * influence β (fun z => strength β R * g (markSites y R k + z)) r) ^ 2 ∂fieldLaw ν
          ≤ η / 2 * θ := fun k => by
        refine (hdec R hR r w1 (markSites y R k)).2.trans (le_trans ?_ hp1)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by linarith)
        rw [le_div_iff₀ hR0]
        calc c * ((p : ℝ) - (Y + 2)) * R = c * (((p : ℝ) - Y - 2) * R) := by ring
          _ ≤ c * r := mul_le_mul_of_nonneg_left w3 hc.le
      have hmain := abs_integral_sub_le_of_products (P := fieldLaw ν)
        (F := fun g => (bOf β R * siteMean β (fun x => strength β R * g x) (markSites y R i))
          * (bOf β R * siteMean β (fun x => strength β R * g x) (markSites y R j)))
        (G := fun g => (bOf β R * siteMean β (noiseField β p R g) (markSites y R i))
          * (bOf β R * siteMean β (noiseField β p R g) (markSites y R j)))
        (S := fun g => |bOf β R * siteMean β (fun x => strength β R * g x) (markSites y R i)|)
        (T := fun g => |bOf β R * siteMean β (noiseField β p R g) (markSites y R j)|)
        (V := fun g => bOf β R * influence β (fun z => strength β R * g (markSites y R j + z)) r)
        (W := fun g => bOf β R * influence β (fun z => strength β R * g (markSites y R i + z)) r)
        (D := D) (s := η / 2 * θ) (θ := θ)
        (by simp only [hfull]; exact hprod _ _ _) (by simp only [noiseField_eq]; exact hprod _ _ _)
        (by simp only [sq_abs, hfull]; exact hi _ _) (by simp only [sq_abs, noiseField_eq]; exact hi _ _)
        (hdec R hR r w1 _).1 (hdec R hR r w1 _).1 (fun g => by
          have h1 := abs_bOf_mul_siteMean_sub_le hA hR0.le hr1 (hsub i) g
          have h2 := abs_bOf_mul_siteMean_sub_le hA hR0.le hr1 (hsub j) g
          set X := bOf β R * siteMean β (fun x => strength β R * g x) (markSites y R i)
          set X' := bOf β R * siteMean β (noiseField β p R g) (markSites y R i)
          set Z := bOf β R * siteMean β (fun x => strength β R * g x) (markSites y R j)
          set Z' := bOf β R * siteMean β (noiseField β p R g) (markSites y R j)
          have h3 : X * Z - X' * Z' = X * (Z - Z') + (X - X') * Z' := by ring
          rw [h3]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul X (Z - Z'), abs_mul (X - X') Z', mul_comm |X - X'|]
          exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
        hθ0 (by simp only [sq_abs, hfull]; exact (hsq ν hν.symm hν.square hν.variance R hR1 _ haε _).2)
        (by simp only [sq_abs, noiseField_eq]; exact (hsq ν hν.symm hν.square hν.variance R hR1 _ haε' _).2)
        (hexp j) (hexp i)
      refine hmain.trans ?_
      have e1 : θ * D = η / 2 := by rw [hθ]; field_simp
      have e2 : η / 2 * θ / θ = η / 2 := mul_div_cancel_right₀ _ hθ0.ne'
      rw [e1, e2]
      linarith)
  obtain ⟨ℓ, hℓ⟩ := h
  exact ⟨ℓ, fun ν hν => hℓ ⟨ν, hν⟩⟩

end Limits

end RandomFieldIsing
