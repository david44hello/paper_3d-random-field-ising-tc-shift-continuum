-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Near
public import RandomFieldIsing.Field.Critical
public import RandomFieldIsing.Lattice.Odds

/-!
# The choice of the scale `L` and of the interval of couplings
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

private theorem scale_oddsBound_mono {β b b' : ℝ} {B D : Finset Site}
    (h : OddsBound β B D b) (hbb' : b ≤ b') : OddsBound β B D b' := by
  intro Λ D' g τ hD' hBΛ hD'Λ
  exact (h Λ D' g τ hD' hBΛ hD'Λ).trans hbb'

private theorem scale_logOdds_empty_right (μ : Measure (Site → Bool))
    [IsProbabilityMeasure μ] (B : Finset Site) (τ : Site → Bool) :
    logOdds μ B ∅ τ = 0 := by
  have hempty : assignmentMass μ ∅ τ = 1 := by
    simp [assignmentMass]
  by_cases hmass : assignmentMass μ B τ = 0 <;>
    simp [logOdds, hempty, hmass]

private theorem scale_oddsBound_singleton_comm {β b : ℝ} {B : Finset Site}
    {z : Site} (hb : 0 ≤ b) (h : OddsBound β {z} B b) :
    OddsBound β B {z} b := by
  intro Λ D' g τ hD' hBΛ hD'Λ
  by_cases hz : z ∈ D'
  · have hEq : D' = {z} := Finset.Subset.antisymm hD' (by
      intro y hy
      have hyz : y = z := Finset.mem_singleton.mp hy
      simpa [hyz] using hz)
    subst D'
    rw [logOdds_comm]
    exact h Λ B g τ (by intro y hy; exact hy) hD'Λ hBΛ
  · have hEq : D' = ∅ := by
      refine Finset.Subset.antisymm ?_ (Finset.empty_subset _)
      intro y hy
      have hyz : y = z := Finset.mem_singleton.mp (hD' hy)
      have hz' : z ∈ D' := by
        simpa [hyz] using hy
      exact False.elim (hz hz')
    subst D'
    rw [scale_logOdds_empty_right, abs_zero]
    exact hb

private theorem scale_openCube_subset_closedCube (x : Site) (r : ℕ) :
    openCube x r ⊆ closedCube x r := by
  intro y hy
  have hy' := mem_openCube.mp hy
  have hcoord :
      ∀ i : Fin 3, x i - (r : ℤ) ≤ y i ∧ y i ≤ x i + (r : ℤ) :=
    fun i => ⟨(hy' i).1.le, (hy' i).2.le⟩
  simpa [closedCube] using hcoord

private theorem scale_closedCube_subset_openCube (x : Site) {r s : ℕ}
    (hrs : r < s) : closedCube x r ⊆ openCube x s := by
  intro y hy
  have hy' :
      ∀ i : Fin 3, x i - (r : ℤ) ≤ y i ∧ y i ≤ x i + (r : ℤ) := by
    simpa [closedCube] using hy
  have hrs' : (r : ℤ) < (s : ℤ) := by
    exact_mod_cast hrs
  apply mem_openCube.mpr
  intro i
  have hi := hy' i
  constructor <;> omega

private theorem scale_openCube_card_le (x : Site) {r s : ℕ} (hrs : r ≤ s) :
    ((openCube x r).card : ℝ) ≤ (((2 * s + 1) ^ 3 : ℕ) : ℝ) := by
  have hcard : (openCube x r).card ≤ (2 * s + 1) ^ 3 := by
    calc
      (openCube x r).card ≤ (closedCube x s).card := by
        apply Finset.card_le_card
        exact (scale_openCube_subset_closedCube x r).trans (closedCube_mono x hrs)
      _ = (2 * s + 1) ^ 3 := card_closedCube x s
  exact_mod_cast hcard

private theorem scale_disjoint_closedCube_openCube (x z : Site) (L : ℕ)
    (hz : 3 * (L : ℝ) < dist z x) :
    Disjoint (closedCube x L) (openCube z L) := by
  apply Finset.disjoint_left.mpr
  intro y hyx hyz
  have hyx' : dist y x ≤ (L : ℝ) := mem_closedCube.mp hyx
  have hyz' : dist y z ≤ (L : ℝ) :=
    mem_closedCube.mp (scale_openCube_subset_closedCube z L hyz)
  have hzy : dist z y ≤ (L : ℝ) := by
    simpa only [dist_comm] using hyz'
  have htriangle := dist_triangle z y x
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  linarith

private theorem scale_disjoint_sphere_openCube (x : Site) {r s : ℕ}
    (hrs : r < s) : Disjoint (sphere x s) (openCube x r) := by
  apply Finset.disjoint_left.mpr
  intro y hys hyr
  have hys' : dist y x = (s : ℝ) := (Finset.mem_filter.mp hys).2
  have hyr' : dist y x ≤ (r : ℝ) :=
    mem_closedCube.mp (scale_openCube_subset_closedCube x r hyr)
  have hrs' : (r : ℝ) < (s : ℝ) := by
    exact_mod_cast hrs
  linarith

private theorem scale_dist_ge_of_not_mem_openCube {x y : Site} {r : ℕ}
    (hy : y ∉ openCube x r) : (r : ℝ) ≤ dist y x := by
  by_contra h
  have hdist : dist y x < (r : ℝ) := lt_of_not_ge h
  apply hy
  apply mem_openCube.mpr
  intro i
  have hi : dist (y i) (x i) < (r : ℝ) :=
    (dist_le_pi_dist y x i).trans_lt hdist
  rw [Int.dist_eq] at hi
  have hi' : |y i - x i| < (r : ℤ) := by
    exact_mod_cast hi
  rcases abs_lt.mp hi' with ⟨hlo, hhi⟩
  constructor <;> omega

private theorem scale_layer_dist (x : Site) (r : ℕ) {y : Site}
    (hy : y ∈ outerLayer (openCube x r)) : (r : ℝ) ≤ dist y x := by
  apply scale_dist_ge_of_not_mem_openCube
  exact (Finset.mem_sdiff.mp hy).2

/-- The bounded-ratio estimate applied to a cube and the layer of a larger cube. -/
private theorem scale_uniform_layer_bound {β : ℝ} {A : ℕ → ℝ}
    (hodds : ConditionalOdds β A) (c₁ C₁ : ℝ) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Site) (r s L : ℕ), 1 ≤ L →
      2 * (r : ℝ) ≤ C₁ * L →
      (r : ℝ) + c₁ * L ≤ (s : ℝ) →
      OddsBound β (closedCube x r) (outerLayer (openCube x s)) C := by
  rcases hodds.bounded_ratio c₁ C₁ hc₁ hC₁ with ⟨C, hC⟩
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro x r s L hL hdiam hgap Λ D' g τ hD' hBΛ hD'Λ
  have hdistD (d : Site) (hd : d ∈ D') : (s : ℝ) ≤ dist d x :=
    scale_layer_dist x s (hD' hd)
  have hdiam' :
      ∀ b ∈ closedCube x r, ∀ b' ∈ closedCube x r, dist b b' ≤ C₁ * L := by
    intro b hb b' hb'
    have hbx : dist b x ≤ (r : ℝ) := mem_closedCube.mp hb
    have hxb' : dist x b' ≤ (r : ℝ) := by
      simpa only [dist_comm] using mem_closedCube.mp hb'
    have ht := dist_triangle b x b'
    linarith
  have hsep :
      ∀ b ∈ closedCube x r, ∀ d ∈ D', c₁ * L ≤ dist b d := by
    intro b hb d hd
    have hbx : dist b x ≤ (r : ℝ) := mem_closedCube.mp hb
    have hdx := hdistD d hd
    have ht := dist_triangle d b x
    rw [dist_comm d b] at ht
    linarith
  have hLpos : (0 : ℝ) < L := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hcl : 0 < c₁ * (L : ℝ) := mul_pos hc₁ hLpos
  have hBD : Disjoint (closedCube x r) D' := by
    apply Finset.disjoint_left.mpr
    intro b hb hd
    have hh := hsep b hb b hd
    simp only [dist_self] at hh
    linarith
  exact (hC Λ (closedCube x r) D' g τ hBΛ hD'Λ hBD L hL hdiam' hsep).trans
    (le_abs_self C)

/-- The exterior estimate with a singleton as its inner set. -/
private theorem scale_singleton_layer_bounds {β : ℝ} {A : ℕ → ℝ}
    (hodds : ConditionalOdds β A) :
    ∃ K C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L → K < (L : ℝ) → ∀ z : Site,
      OddsBound β {z} (outerLayer (openCube z L)) (C * √(A L / A 1)) := by
  rcases hodds.exterior with ⟨K, C, hC⟩
  refine ⟨K, |C|, abs_nonneg _, ?_⟩
  intro L hL hKL z Λ D' g τ hD' hzΛ hD'Λ
  have hdistD (d : Site) (hd : d ∈ D') : (L : ℝ) ≤ dist d z :=
    scale_layer_dist z L (hD' hd)
  have hLpos : (0 : ℝ) < L := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hBD : Disjoint ({z} : Finset Site) D' := by
    apply Finset.disjoint_left.mpr
    intro y hy hyD
    have hyz : y = z := Finset.mem_singleton.mp hy
    subst y
    have hh := hdistD z hyD
    simp only [dist_self] at hh
    linarith
  have hBdist : ∀ b ∈ ({z} : Finset Site), dist b z ≤ ((1 : ℕ) : ℝ) := by
    intro b hb
    have hbz : b = z := Finset.mem_singleton.mp hb
    subst b
    norm_num
  have hh := hC Λ {z} D' g τ hzΛ hD'Λ hBD z 1 L (by omega)
    (by simpa using hKL) hBdist hdistD
  exact hh.trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

private theorem scale_exp_sub_one_le (t : ℝ) :
    Real.exp t - 1 ≤ Real.exp t * t := by
  have h := Real.add_one_le_exp (-t)
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos t).le
  have he : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  rw [he] at hm
  nlinarith

/-- A scalar decay estimate suffices for choosing the singleton scale. -/
private theorem scale_decay_choice (A : ℕ → ℝ)
    (hdecay : Tendsto (fun L : ℕ => √(L : ℝ) * √(A L / A 1)) atTop (𝓝 0))
    (C K κ : ℝ) (hκ : 0 < κ) :
    ∃ L : ℕ, 1 ≤ L ∧ K < (L : ℝ) ∧
      (Real.exp (2 * (C * √(A L / A 1))) - 1) * √(L : ℝ) < κ := by
  let q : ℕ → ℝ := fun L => √(A L / A 1)
  let p : ℕ → ℝ := fun L => √(L : ℝ) * q L
  have hp : Tendsto p atTop (𝓝 0) := hdecay
  have hqnonneg : ∀ L, 0 ≤ q L := fun L => Real.sqrt_nonneg _
  have hqp : ∀ᶠ L : ℕ in atTop, q L ≤ p L := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLreal : (1 : ℝ) ≤ L := by
      exact_mod_cast hL
    have hsqrt : (1 : ℝ) ≤ √(L : ℝ) := by
      simpa using Real.sqrt_le_sqrt hLreal
    change q L ≤ √(L : ℝ) * q L
    nlinarith [hqnonneg L]
  have hq : Tendsto q atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall hqnonneg) hqp hp
  have ht : Tendsto (fun L => 2 * (C * q L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hq.const_mul C).const_mul 2
  have hexp :
      Tendsto (fun L => Real.exp (2 * (C * q L))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp ht
  have hp' : Tendsto (fun L => 2 * C * p L) atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul (2 * C)
  have hw :
      Tendsto (fun L => Real.exp (2 * (C * q L)) * (2 * C * p L))
        atTop (𝓝 0) := by
    simpa only [Real.exp_zero, mul_zero] using hexp.mul hp'
  have hupper (L : ℕ) :
      (Real.exp (2 * (C * q L)) - 1) * √(L : ℝ) ≤
        Real.exp (2 * (C * q L)) * (2 * C * p L) := by
    calc
      (Real.exp (2 * (C * q L)) - 1) * √(L : ℝ)
          ≤ (Real.exp (2 * (C * q L)) * (2 * (C * q L))) * √(L : ℝ) :=
        mul_le_mul_of_nonneg_right (scale_exp_sub_one_le _) (Real.sqrt_nonneg _)
      _ = Real.exp (2 * (C * q L)) * (2 * C * p L) := by
        dsimp only [p]
        ring
  have hevent :
      ∀ᶠ L : ℕ in atTop, Real.exp (2 * (C * q L)) * (2 * C * p L) < κ :=
    hw.eventually (gt_mem_nhds hκ)
  obtain ⟨N, hN⟩ := exists_nat_gt K
  obtain ⟨L, hLN, hLsmall⟩ :=
    ((eventually_ge_atTop (max 1 N)).and hevent).exists
  refine ⟨L, (le_max_left 1 N).trans hLN, ?_, ?_⟩
  · have hNL : N ≤ L := (le_max_right 1 N).trans hLN
    have hNL' : (N : ℝ) ≤ L := by
      exact_mod_cast hNL
    exact hN.trans_le hNL'
  · exact (hupper L).trans_lt hLsmall

private theorem scale_critical_nonneg : 0 ≤ criticalCoupling := by
  unfold criticalCoupling
  exact Real.sInf_nonneg fun β hβ => hβ.1

/-- Excluding the zero-coupling averages from the upper ratio bound gives strict positivity. -/
private theorem scale_critical_pos (hratio : AverageRatioBound criticalCorr) :
    0 < criticalCoupling :=
  criticalCoupling_pos hratio

/-- The remaining input is purely about the critical coupling and scalar averages. -/
private theorem scale_critical_decay (hratio : AverageRatioBound criticalCorr) :
    0 < criticalCoupling ∧
      Tendsto (fun L : ℕ =>
        √(L : ℝ) * √(cubeAverage criticalCorr L / cubeAverage criticalCorr 1))
        atTop (𝓝 0) := by
  have hnonneg : 0 ≤ criticalCoupling := scale_critical_nonneg
  refine ⟨scale_critical_pos hratio, ?_⟩
  let A : ℕ → ℝ := cubeAverage criticalCorr
  have hApos (L : ℕ) (hL : 1 ≤ L) : 0 < A L := by
    simpa only [A, criticalCorr, avg] using (avg_pos hnonneg hL)
  have hA1 : 0 < A 1 := hApos 1 (by omega)
  rcases hratio with ⟨ε, ξ, c, C, hε, hξ, hc, hratio⟩
  have hnat : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hbound :
      Tendsto (fun L : ℕ => (L : ℝ) ^ (-ε) / c) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div] using
      ((tendsto_rpow_neg_atTop hε).comp hnat).div_const c
  have hlower :
      ∀ᶠ L : ℕ in atTop, 0 ≤ (L : ℝ) * (A L / A 1) := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact mul_nonneg (Nat.cast_nonneg L) (div_pos (hApos L hL) hA1).le
  have hupper :
      ∀ᶠ L : ℕ in atTop, (L : ℝ) * (A L / A 1) ≤ (L : ℝ) ^ (-ε) / c := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < L := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
    have hAL : 0 < A L := hApos L hL
    have hratioL : c * (L : ℝ) ^ (1 + ε) ≤ A 1 / A L := by
      simpa only [Nat.cast_one, div_one] using
        (hratio 1 L (by omega) hL).1
    have hprod : c * (L : ℝ) ^ (1 + ε) * A L ≤ A 1 :=
      (le_div_iff₀ hAL).mp hratioL
    have hunit : c * (L : ℝ) ^ (1 + ε) * (A L / A 1) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hA1
      calc
        (c * (L : ℝ) ^ (1 + ε) * (A L / A 1)) * A 1
            = c * (L : ℝ) ^ (1 + ε) * ((A L / A 1) * A 1) := by ring
        _ = c * (L : ℝ) ^ (1 + ε) * A L := by
          rw [div_mul_cancel₀ _ hA1.ne']
        _ ≤ 1 * A 1 := by
          simpa only [one_mul] using hprod
    have hpow :
        (L : ℝ) ^ (1 + ε) * (L : ℝ) ^ (-ε) = (L : ℝ) := by
      rw [← Real.rpow_add hLpos]
      have hexponent : (1 + ε) + -ε = (1 : ℝ) := by ring
      rw [hexponent, Real.rpow_one]
    have hweighted : c * (L : ℝ) * (A L / A 1) ≤ (L : ℝ) ^ (-ε) := by
      calc
        c * (L : ℝ) * (A L / A 1)
            = c * ((L : ℝ) ^ (1 + ε) * (L : ℝ) ^ (-ε)) * (A L / A 1) := by
              rw [hpow]
        _ = (c * (L : ℝ) ^ (1 + ε) * (A L / A 1)) * (L : ℝ) ^ (-ε) := by
          ring
        _ ≤ 1 * (L : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right hunit
            (Real.rpow_nonneg (Nat.cast_nonneg L) _)
        _ = (L : ℝ) ^ (-ε) := one_mul _
    apply (le_div_iff₀ hc).2
    nlinarith only [hweighted]
  have hp :
      Tendsto (fun L : ℕ => (L : ℝ) * (A L / A 1)) atTop (𝓝 0) :=
    squeeze_zero' hlower hupper hbound
  have hsqrt :
      Tendsto (fun L : ℕ => √((L : ℝ) * (A L / A 1))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hp
    rw [Real.sqrt_zero] at h
    exact h
  have heq :
      (fun L : ℕ => √(L : ℝ) * √(A L / A 1)) =
        (fun L : ℕ => √((L : ℝ) * (A L / A 1))) := by
    funext L
    exact (Real.sqrt_mul (Nat.cast_nonneg L) _).symm
  change Tendsto (fun L : ℕ => √(L : ℝ) * √(A L / A 1)) atTop (𝓝 0)
  rw [heq]
  exact hsqrt

/-- The remaining input concerns only the critical coupling.  In particular, its shell
bounds do not involve either a neighbourhood of the coupling or a volume error. -/
private theorem scale_critical_data (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr)) :
    0 < criticalCoupling ∧ ∃ c₀ : ℝ, 0 ≤ c₀ ∧
      ∀ κ : ℝ, 0 < κ → ∃ (L : ℕ) (a : ℝ), 1 ≤ L ∧ 0 ≤ a ∧
        (Real.exp (2 * a) - 1) * √L < κ ∧
        (∀ z : Site,
          OddsBound criticalCoupling {z} (outerLayer (openCube z L)) a) ∧
        (∀ x : Site,
          OddsBound criticalCoupling (closedCube x L)
            (outerLayer (openCube x (2 * L))) c₀) ∧
        (∀ x : Site,
          OddsBound criticalCoupling (closedCube x (4 * L))
            (outerLayer (openCube x (6 * L))) c₀) := by
  rcases scale_critical_decay hratio with ⟨hcrit, hdecay⟩
  rcases scale_singleton_layer_bounds hodds with ⟨K, C, hC, hsingle⟩
  rcases scale_uniform_layer_bound hodds 1 2 (by norm_num) (by norm_num) with
    ⟨C₂, hC₂, h₂⟩
  rcases scale_uniform_layer_bound hodds 2 8 (by norm_num) (by norm_num) with
    ⟨C₃, hC₃, h₃⟩
  refine ⟨hcrit, C₂ + C₃, add_nonneg hC₂ hC₃, ?_⟩
  intro κ hκ
  rcases scale_decay_choice (cubeAverage criticalCorr) hdecay C K κ hκ with
    ⟨L, hL, hKL, hsmall⟩
  refine ⟨L, C * √(cubeAverage criticalCorr L / cubeAverage criticalCorr 1),
    hL, mul_nonneg hC (Real.sqrt_nonneg _), hsmall, ?_, ?_, ?_⟩
  · exact hsingle L hL hKL
  · intro x
    have h := h₂ x L (2 * L) L hL (by norm_num) (by push_cast; linarith)
    exact scale_oddsBound_mono h (by linarith)
  · intro x
    have h := h₃ x (4 * L) (6 * L) L hL
      (by push_cast; linarith) (by push_cast; linarith)
    exact scale_oddsBound_mono h (by linarith)

/-- **Constants near `β_c`** (Section 2.4).  By (7.12) and Corollary 14.7 of Huang there is one constant `c`
such that for every `κ > 0` a scale `L` and an interval around the critical coupling exist on which a single
spin at distance between `3 L` and `4 L` has log odds at most `b` against a cube of radius `L`, with
`(e^b - 1) √L ≤ κ`, and whole spheres have log odds at most `c`. -/
theorem exists_scale (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr)) :
    0 < criticalCoupling ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ κ : ℝ, 0 < κ → ∃ (L : ℕ) (δ b : ℝ), 1 ≤ L ∧ 0 < δ ∧
      0 ≤ b ∧ (Real.exp b - 1) * √L ≤ κ ∧ ∀ β : ℝ, |β - criticalCoupling| < δ → 0 ≤ β ∧ ∀ x : Site,
        (∀ z : Site, 3 * (L : ℝ) < dist z x → dist z x ≤ 4 * L →
          OddsBound β (closedCube x L) {z} b) ∧
        (∀ v : ℕ, 3 * L < v → v ≤ 4 * L → OddsBound β (closedCube x L) (sphere x v) c) ∧
        OddsBound β (closedCube x (4 * L)) (sphere x (8 * L)) c := by
  rcases scale_critical_data hratio hodds with ⟨hcrit, c₀, hc₀, hdata⟩
  refine ⟨hcrit, 2 * c₀ + 1, by positivity, ?_⟩
  intro κ hκ
  rcases hdata κ hκ with
    ⟨L, a, hL, ha, hsmall, hsingle, hsphere, hlarge⟩
  let s : ℝ := √(L : ℝ)
  have hLpos : (0 : ℝ) < L := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hs : 0 < s := Real.sqrt_pos.2 hLpos
  let b : ℝ := Real.log (1 + κ / s)
  have hlogarg : 0 < 1 + κ / s := by
    positivity
  have hexp : Real.exp b = 1 + κ / s := Real.exp_log hlogarg
  have hb : 0 ≤ b := by
    change 0 ≤ Real.log (1 + κ / s)
    apply Real.log_nonneg
    have hdiv : 0 ≤ κ / s := (div_pos hκ hs).le
    linarith
  have hgap : 2 * a < b := by
    have hdiv : Real.exp (2 * a) - 1 < κ / s := by
      apply (lt_div_iff₀ hs).2
      simpa only [s] using hsmall
    apply Real.exp_lt_exp.mp
    rw [hexp]
    linarith
  let η : ℝ := min (b - 2 * a) 1
  have hη : 0 < η := lt_min (sub_pos.mpr hgap) zero_lt_one
  have hηgap : η ≤ b - 2 * a := min_le_left _ _
  have hηone : η ≤ 1 := min_le_right _ _
  let N : ℝ := (((2 * (6 * L) + 1) ^ 3 : ℕ) : ℝ)
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hden : 0 < 24 * N + 1 := by
    positivity
  let δ : ℝ := min (criticalCoupling / 2) (η / (24 * N + 1))
  have hδ : 0 < δ := lt_min (half_pos hcrit) (div_pos hη hden)
  refine ⟨L, δ, b, hL, hδ, hb, ?_, ?_⟩
  · change (Real.exp b - 1) * s ≤ κ
    rw [hexp]
    have heq : κ / s * s = κ := div_mul_cancel₀ κ hs.ne'
    nlinarith
  · intro β hβδ
    have hβhalf : |β - criticalCoupling| < criticalCoupling / 2 :=
      lt_of_lt_of_le hβδ (min_le_left _ _)
    have hβ : 0 ≤ β := by
      have hneg := neg_le_abs (β - criticalCoupling)
      linarith
    have hdiff : |β - criticalCoupling| < η / (24 * N + 1) :=
      lt_of_lt_of_le hβδ (min_le_right _ _)
    have hprod : |β - criticalCoupling| * (24 * N + 1) < η :=
      (lt_div_iff₀ hden).1 hdiff
    have herr : 24 * |β - criticalCoupling| * N ≤ η := by
      have habs := abs_nonneg (β - criticalCoupling)
      nlinarith
    have herrcard (z : Site) (r : ℕ) (hr : r ≤ 6 * L) :
        24 * |β - criticalCoupling| * ((openCube z r).card : ℝ) ≤ η := by
      have hcard : ((openCube z r).card : ℝ) ≤ N := by
        dsimp [N]
        exact scale_openCube_card_le z hr
      calc
        24 * |β - criticalCoupling| * ((openCube z r).card : ℝ)
            ≤ 24 * |β - criticalCoupling| * N :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
        _ ≤ η := herr
    refine ⟨hβ, ?_⟩
    intro x
    refine ⟨?_, ?_, ?_⟩
    · intro z hz hzupper
      have hpin : ({z} : Finset Site) ⊆ openCube z L := by
        intro y hy
        have hyz : y = z := Finset.mem_singleton.mp hy
        subst y
        exact self_mem_openCube z hL
      have hnear := oddsBound_near hcrit.le hβ hpin
        (scale_disjoint_closedCube_openCube x z L hz) (hsingle z)
      have hnear' : OddsBound β {z} (closedCube x L) b := by
        apply scale_oddsBound_mono hnear
        have he := herrcard z L (by omega)
        linarith
      exact scale_oddsBound_singleton_comm hb hnear'
    · intro v hv hvupper
      have hBI : closedCube x L ⊆ openCube x (2 * L) :=
        scale_closedCube_subset_openCube x (by omega)
      have hsep : Disjoint (sphere x v) (openCube x (2 * L)) :=
        scale_disjoint_sphere_openCube x (by omega)
      have hnear := oddsBound_near hcrit.le hβ hBI hsep (hsphere x)
      apply scale_oddsBound_mono hnear
      have he := herrcard x (2 * L) (by omega)
      linarith
    · have hBI : closedCube x (4 * L) ⊆ openCube x (6 * L) :=
        scale_closedCube_subset_openCube x (by omega)
      have hsep : Disjoint (sphere x (8 * L)) (openCube x (6 * L)) :=
        scale_disjoint_sphere_openCube x (by omega)
      have hnear := oddsBound_near hcrit.le hβ hBI hsep (hlarge x)
      apply scale_oddsBound_mono hnear
      have he := herrcard x (6 * L) (by omega)
      linarith

end RandomFieldIsing
