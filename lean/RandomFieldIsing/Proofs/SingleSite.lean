-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
-- (fixes the `ContinuousSMul ℝ ℝ` instance inside `HasDerivAt` to the one the statements use)
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Changing the field at a single site

For a site `i`, the Gibbs weight depends on the field `h_i` only through the factor
`exp (h_i σ_i)`, and `exp (x s) = cosh x (1 + s tanh x)` for `s = ±1`. This gives:

* the exact effect of shifting `h_i` by `u` on a mean: the change is
  `tanh u · Cov(F, σ_i) / (1 + m_i tanh u)` with `m_i` the mean of `σ_i`;
* the single-site formula `μ_h(σ_i) - m = (1 - m²) tanh h_i / (1 + m tanh h_i)`;
* at a site that is not pinned, splitting the configurations by the spin at `i`, the mean of `F`
  as a function of `h_i = t` is `A + ½ D(F,{i}) tanh (u + t)` with `|u| ≤ ∑_j J_ij`;
* at a site that is not pinned, `|m_i| ≤ tanh (∑_j J_ij + |h_i|)`.
-/

@[expose] public section

namespace RandomFieldIsing

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Hyperbolic functions -/

lemma singlesite_tanh_eq_one_sub (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have hx := Real.exp_pos x
  rw [Real.tanh_eq, Real.exp_neg, h1]
  field_simp
  ring

lemma singlesite_tanh_mul (x : ℝ) :
    Real.tanh x * (Real.exp (2 * x) + 1) = Real.exp (2 * x) - 1 := by
  have hx : 0 < Real.exp (2 * x) + 1 := by positivity
  rw [singlesite_tanh_eq_one_sub]
  field_simp
  ring

lemma singlesite_tanh_mono {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [singlesite_tanh_eq_one_sub, singlesite_tanh_eq_one_sub]
  have h1 : Real.exp (2 * a) ≤ Real.exp (2 * b) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 0 < Real.exp (2 * a) + 1 := by positivity
  have : 2 / (Real.exp (2 * b) + 1) ≤ 2 / (Real.exp (2 * a) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) h2 (by linarith)
  linarith

lemma singlesite_abs_tanh_le {a K : ℝ} (h : |a| ≤ K) : |Real.tanh a| ≤ Real.tanh K := by
  rw [abs_le] at h ⊢
  constructor
  · have := singlesite_tanh_mono h.1
    rw [Real.tanh_neg] at this
    linarith
  · exact singlesite_tanh_mono h.2

lemma singlesite_one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = (1 / Real.cosh x) ^ 2 := by
  have hc := Real.cosh_pos x
  have := Real.cosh_sq_sub_sinh_sq x
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

lemma singlesite_hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh ((1 / Real.cosh x) ^ 2) x := by
  have hc := Real.cosh_pos x
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc.ne'
  have hfun : Real.sinh / Real.cosh = Real.tanh := by
    funext y; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [hfun] at h
  convert h using 1
  have := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith

omit [Fintype V] [DecidableEq V] in
lemma singlesite_exp_mul_spin (u : ℝ) (σ : V → Bool) (i : V) :
    Real.exp (u * spin σ i) = Real.cosh u * (1 + spin σ i * Real.tanh u) := by
  have hc := (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  by_cases hs : σ i
  · simp only [spin, hs, ite_true, mul_one, one_mul]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc, Real.cosh_add_sinh]
  · simp only [spin, hs, Bool.false_eq_true, ite_false]
    rw [mul_neg_one, ← Real.cosh_sub_sinh]
    field_simp
    ring

/-! ### The field at one site -/

lemma singlesite_energy_update_field (J : V → V → ℝ) (h : V → ℝ) (i : V) (x : ℝ)
    (σ : V → Bool) :
    energy J (Function.update h i x) σ = energy J h σ + (x - h i) * spin σ i := by
  unfold energy
  have hpt : ∀ v, Function.update h i x v * spin σ v =
      h v * spin σ v + (if v = i then (x - h i) * spin σ i else 0) := by
    intro v
    by_cases hv : v = i
    · subst hv; simp only [Function.update_self, ite_true]; ring
    · simp [hv]
  rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

lemma singlesite_weight_update_field (J : V → V → ℝ) (h : V → ℝ) (i : V) (x : ℝ)
    (σ : V → Bool) :
    weight J (Function.update h i x) σ = weight J h σ * Real.exp ((x - h i) * spin σ i) := by
  rw [weight, weight, singlesite_energy_update_field, Real.exp_add]

omit [DecidableEq V] in
lemma singlesite_weight_pos (J : V → V → ℝ) (h : V → ℝ) (σ : V → Bool) : 0 < weight J h σ :=
  Real.exp_pos _

omit [DecidableEq V] in
lemma singlesite_partition_pos (J : V → V → ℝ) (h : V → ℝ) {S : Finset (V → Bool)}
    (hS : S.Nonempty) : 0 < partitionOn J h S :=
  Finset.sum_pos (fun σ _ => singlesite_weight_pos J h σ) hS

omit [Fintype V] [DecidableEq V] in
lemma singlesite_abs_spin (σ : V → Bool) (i : V) : |spin σ i| = 1 := by
  unfold spin; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
lemma singlesite_spin_mul_self (σ : V → Bool) (i : V) : spin σ i * spin σ i = 1 := by
  unfold spin; split_ifs <;> norm_num

omit [DecidableEq V] in
lemma singlesite_abs_sum_spin_le (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) (i : V) :
    |∑ σ ∈ S, spin σ i * weight J h σ| ≤ partitionOn J h S := by
  unfold partitionOn
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [abs_mul, abs_of_pos (singlesite_weight_pos J h σ), singlesite_abs_spin, one_mul]

omit [DecidableEq V] in
lemma singlesite_abs_mean_spin_le_one (J : V → V → ℝ) (h : V → ℝ) {S : Finset (V → Bool)}
    (hS : S.Nonempty) (i : V) : |meanOn J h S (fun σ => spin σ i)| ≤ 1 := by
  have hZ := singlesite_partition_pos J h hS
  unfold meanOn
  rw [abs_div, abs_of_pos hZ, div_le_one hZ]
  exact singlesite_abs_sum_spin_le J h S i

omit [DecidableEq V] in
lemma singlesite_one_add_pos (J : V → V → ℝ) (h : V → ℝ) {S : Finset (V → Bool)}
    (hS : S.Nonempty) (i : V) (u : ℝ) :
    0 < 1 + meanOn J h S (fun σ => spin σ i) * Real.tanh u := by
  have hm := singlesite_abs_mean_spin_le_one J h hS i
  have hT := Real.abs_tanh_lt_one u
  have : |meanOn J h S (fun σ => spin σ i) * Real.tanh u| < 1 := by
    rw [abs_mul]
    calc _ ≤ 1 * |Real.tanh u| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
      _ < 1 := by rw [one_mul]; exact hT
  linarith [neg_abs_le (meanOn J h S (fun σ => spin σ i) * Real.tanh u)]

lemma singlesite_sum_shift (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) (i : V)
    (G : (V → Bool) → ℝ) (u : ℝ) :
    ∑ σ ∈ S, G σ * weight J (Function.update h i (h i + u)) σ =
      Real.cosh u * (∑ σ ∈ S, G σ * weight J h σ +
        Real.tanh u * ∑ σ ∈ S, G σ * spin σ i * weight J h σ) := by
  have hpt : ∀ σ, G σ * weight J (Function.update h i (h i + u)) σ =
      Real.cosh u * (G σ * weight J h σ) +
        Real.cosh u * Real.tanh u * (G σ * spin σ i * weight J h σ) := by
    intro σ
    rw [singlesite_weight_update_field, show h i + u - h i = u by ring,
      singlesite_exp_mul_spin]
    ring
  rw [Finset.sum_congr rfl (fun σ _ => hpt σ), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- Shifting the field at `i` by `u` changes the mean of `F` by
`tanh u · Cov(F, σ_i) / (1 + m_i tanh u)`. -/
lemma singlesite_mean_shift (J : V → V → ℝ) (h : V → ℝ) {S : Finset (V → Bool)}
    (hS : S.Nonempty) (i : V) (F : (V → Bool) → ℝ) (u : ℝ) :
    meanOn J (Function.update h i (h i + u)) S F - meanOn J h S F =
      Real.tanh u * covOn J h S F (fun σ => spin σ i) /
        (1 + meanOn J h S (fun σ => spin σ i) * Real.tanh u) := by
  have hZ := singlesite_partition_pos J h hS
  have hpos := singlesite_one_add_pos J h hS i u
  have hnum := singlesite_sum_shift J h S i F u
  have hden : partitionOn J (Function.update h i (h i + u)) S =
      Real.cosh u * (partitionOn J h S +
        Real.tanh u * ∑ σ ∈ S, spin σ i * weight J h σ) := by
    have := singlesite_sum_shift J h S i (fun _ => 1) u
    simpa [partitionOn] using this
  have hc := (Real.cosh_pos u).ne'
  unfold covOn
  unfold meanOn at hpos ⊢
  rw [hnum, hden]
  set Z := partitionOn J h S
  set a := ∑ σ ∈ S, F σ * weight J h σ
  set b := ∑ σ ∈ S, F σ * spin σ i * weight J h σ
  set c := ∑ σ ∈ S, spin σ i * weight J h σ
  have hZ' : Z + Real.tanh u * c ≠ 0 := by
    have : 0 < 1 + c / Z * Real.tanh u := hpos
    have h2 : Z + Real.tanh u * c = Z * (1 + c / Z * Real.tanh u) := by field_simp
    rw [h2]; positivity
  field_simp
  ring

/-! ### Restoring the field at one site -/

theorem restore_step_proof (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (hS : S.Nonempty) (i : V) (F : (V → Bool) → ℝ) (u : ℝ) :
    meanOn J (Function.update h i (h i + u)) S F - meanOn J h S F =
        Real.tanh u * covOn J h S F (fun σ => spin σ i) /
          (1 + meanOn J h S (fun σ => spin σ i) * Real.tanh u) ∧
      ((meanOn J (Function.update h i (h i + u)) S F - meanOn J h S F) +
          (meanOn J (Function.update h i (h i - u)) S F - meanOn J h S F)) / 2 =
        -(meanOn J h S (fun σ => spin σ i) * Real.tanh u ^ 2 /
            (1 - meanOn J h S (fun σ => spin σ i) ^ 2 * Real.tanh u ^ 2)) *
          covOn J h S F (fun σ => spin σ i) := by
  have h1 := singlesite_mean_shift J h hS i F u
  have h2 := singlesite_mean_shift J h hS i F (-u)
  have hp := singlesite_one_add_pos J h hS i u
  have hq := singlesite_one_add_pos J h hS i (-u)
  rw [← sub_eq_add_neg] at h2
  refine ⟨h1, ?_⟩
  rw [h1, h2]
  rw [Real.tanh_neg] at hq ⊢
  set m := meanOn J h S (fun σ => spin σ i)
  set C := covOn J h S F (fun σ => spin σ i)
  set T := Real.tanh u
  have hr : 1 - m ^ 2 * T ^ 2 ≠ 0 := by
    have : 1 - m ^ 2 * T ^ 2 = (1 + m * T) * (1 + m * -T) := by ring
    rw [this]; positivity
  have hp' : 1 + m * T ≠ 0 := hp.ne'
  have hq' : 1 + m * -T ≠ 0 := hq.ne'
  have hden : 1 - m ^ 2 * T ^ 2 = (1 + m * T) * (1 + m * -T) := by ring
  rw [div_add_div _ _ hp' hq', div_div, hden,
    show -(m * T ^ 2 / ((1 + m * T) * (1 + m * -T))) * C =
      -(m * T ^ 2 * C) / ((1 + m * T) * (1 + m * -T)) by ring,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hp' hq') two_ne_zero) (mul_ne_zero hp' hq')]
  ring

/-! ### The single-site formula for the mean spin -/

theorem thm_5_5_single_site_proof (J : V → V → ℝ) (h : V → ℝ)
    (S : Finset (V → Bool)) (hS : S.Nonempty) (i : V) :
    meanOn J h S (fun σ => spin σ i) - meanOn J (Function.update h i 0) S (fun σ => spin σ i) =
        (1 - meanOn J (Function.update h i 0) S (fun σ => spin σ i) ^ 2) * Real.tanh (h i) /
          (1 + meanOn J (Function.update h i 0) S (fun σ => spin σ i) * Real.tanh (h i)) ∧
      |meanOn J h S (fun σ => spin σ i) -
          meanOn J (Function.update h i 0) S (fun σ => spin σ i)| ≤ 2 * |Real.tanh (h i)| := by
  have hh : Function.update (Function.update h i 0) i (Function.update h i 0 i + h i) = h := by
    simp
  have key := singlesite_mean_shift J (Function.update h i 0) hS i (fun σ => spin σ i) (h i)
  rw [hh] at key
  have hp := singlesite_one_add_pos J (Function.update h i 0) hS i (h i)
  have hm := singlesite_abs_mean_spin_le_one J (Function.update h i 0) hS i
  have hZ := singlesite_partition_pos J (Function.update h i 0) hS
  have hss : meanOn J (Function.update h i 0) S (fun σ => spin σ i * spin σ i) = 1 := by
    unfold meanOn
    simp only [singlesite_spin_mul_self, one_mul]
    exact div_self hZ.ne'
  have hcov : covOn J (Function.update h i 0) S (fun σ => spin σ i) (fun σ => spin σ i) =
      1 - meanOn J (Function.update h i 0) S (fun σ => spin σ i) ^ 2 := by
    unfold covOn; rw [hss]; ring
  rw [hcov] at key
  refine ⟨by rw [key]; ring, ?_⟩
  rw [key]
  set m := meanOn J (Function.update h i 0) S (fun σ => spin σ i)
  set T := Real.tanh (h i)
  have hT := Real.tanh_sq_lt_one (h i)
  have h1m : 0 ≤ 1 - m ^ 2 := by
    have := abs_le.mp hm; nlinarith
  have h3 : 1 - m ^ 2 ≤ 2 * (1 + m * T) := by nlinarith [sq_nonneg (m + T)]
  rw [abs_div, abs_mul, abs_of_nonneg h1m, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith [abs_nonneg T]

/-! ### Flipping the spin at one site -/

/-- The local field at `i`, `∑_{j ≠ i} J_ij σ_j + h_i`. -/
noncomputable def singlesite_localField (J : V → V → ℝ) (h : V → ℝ) (σ : V → Bool) (i : V) :
    ℝ :=
  ∑ v, J i v * (if v = i then 0 else spin σ v) + h i

/-- For symmetric couplings, setting the spin at `i` to `+1` instead of `-1` raises the energy by
twice the local field at `i`. -/
lemma singlesite_energy_flip {J : V → V → ℝ} (hsymm : ∀ u v, J u v = J v u) (h : V → ℝ)
    (σ : V → Bool) (i : V) :
    energy J h (Function.update σ i true) - energy J h (Function.update σ i false) =
      2 * singlesite_localField J h σ i := by
  unfold energy singlesite_localField
  set t : V → ℝ := fun v => if v = i then 0 else spin σ v with ht
  set δ : V → ℝ := fun v => if v = i then 1 else 0 with hδ
  have hp : ∀ v, spin (Function.update σ i true) v = t v + δ v := by
    intro v
    by_cases hv : v = i
    · subst hv; simp [spin, ht, hδ]
    · simp [spin, ht, hδ, hv]
  have hm : ∀ v, spin (Function.update σ i false) v = t v - δ v := by
    intro v
    by_cases hv : v = i
    · subst hv; simp [spin, ht, hδ]
    · simp [spin, ht, hδ, hv]
  have e1 : ∀ u v, J u v * (t u + δ u) * (t v + δ v) =
      J u v * (t u - δ u) * (t v - δ v) + 2 * (J u v * t u * δ v) +
        2 * (J u v * δ u * t v) := by
    intros; ring
  have e2 : ∀ v, h v * (t v + δ v) = h v * (t v - δ v) + 2 * (h v * δ v) := by
    intros; ring
  have s1 : ∑ u, ∑ v, J u v * t u * δ v = ∑ u, J u i * t u := by
    apply Finset.sum_congr rfl
    intro u _
    simp [hδ]
  have s2 : ∑ u, ∑ v, J u v * δ u * t v = ∑ v, J i v * t v := by
    rw [Finset.sum_eq_single i]
    · simp [hδ]
    · intro u _ hu; simp [hδ, hu]
    · simp
  have s3 : ∑ v, h v * δ v = h i := by simp [hδ]
  have s4 : ∑ u, J u i * t u = ∑ v, J i v * t v := by
    apply Finset.sum_congr rfl; intro u _; rw [hsymm]
  simp only [hp, hm, e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [s1, s2, s3, s4]
  ring

lemma singlesite_weight_flip {J : V → V → ℝ} (hsymm : ∀ u v, J u v = J v u) (h : V → ℝ)
    {σ : V → Bool} {i : V} (hσ : σ i = true) :
    weight J h σ = weight J h (Function.update σ i false) *
      Real.exp (2 * singlesite_localField J h σ i) := by
  have e := singlesite_energy_flip hsymm h σ i
  rw [Function.update_eq_self_iff.mpr hσ.symm] at e
  rw [weight, weight, ← Real.exp_add, ← e]
  congr 1
  ring

lemma singlesite_abs_localField_le {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ) (σ : V → Bool)
    (i : V) : |singlesite_localField J h σ i| ≤ ∑ j, J i j + |h i| := by
  unfold singlesite_localField
  have hsum : |∑ v, J i v * (if v = i then 0 else spin σ v)| ≤ ∑ j, J i j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_of_nonneg (hJ.nonneg i v)]
    have hle : |(if v = i then (0 : ℝ) else spin σ v)| ≤ 1 := by
      split_ifs
      · simp
      · rw [singlesite_abs_spin]
    calc J i v * |(if v = i then (0 : ℝ) else spin σ v)| ≤ J i v * 1 :=
          mul_le_mul_of_nonneg_left hle (hJ.nonneg i v)
      _ = J i v := mul_one _
  have := abs_add_le (∑ v, J i v * (if v = i then 0 else spin σ v)) (h i)
  linarith

/-! ### Splitting the configurations by the spin at one site -/

omit [Fintype V] [DecidableEq V] in
lemma singlesite_sum_split (S : Finset (V → Bool)) (i : V) (f : (V → Bool) → ℝ) :
    ∑ σ ∈ S, f σ = ∑ σ ∈ S.filter (fun σ => σ i = true), f σ +
      ∑ σ ∈ S.filter (fun σ => σ i = false), f σ := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun σ => σ i = true)]
  simp only [Bool.not_eq_true]

lemma singlesite_update_mem_pinnedTo {U : Finset V} {τ : V → Bool} {i : V} (hi : i ∉ U)
    (σ : V → Bool) (b : Bool) :
    Function.update σ i b ∈ pinnedTo U τ ↔ σ ∈ pinnedTo U τ := by
  simp only [pinnedTo, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hσ v hv
    have hvi : v ≠ i := fun e => hi (e ▸ hv)
    have := hσ v hv
    rwa [Function.update_of_ne hvi] at this
  · intro hσ v hv
    have hvi : v ≠ i := fun e => hi (e ▸ hv)
    rw [Function.update_of_ne hvi]
    exact hσ v hv

lemma singlesite_half_nonempty {U : Finset V} {τ : V → Bool} {i : V} (hi : i ∉ U) (b : Bool) :
    ((pinnedTo U τ).filter (fun σ => σ i = b)).Nonempty := by
  refine ⟨Function.update τ i b, Finset.mem_filter.mpr ⟨?_, Function.update_self i b τ⟩⟩
  rw [singlesite_update_mem_pinnedTo hi]
  simp [pinnedTo]

/-- At a site that is not pinned, flipping the spin at `i` from `+1` to `-1` is a bijection
between the two halves of the pinned configurations. -/
lemma singlesite_sum_false_eq {U : Finset V} {τ : V → Bool} {i : V} (hi : i ∉ U)
    (f : (V → Bool) → ℝ) :
    ∑ σ ∈ (pinnedTo U τ).filter (fun σ => σ i = false), f σ =
      ∑ σ ∈ (pinnedTo U τ).filter (fun σ => σ i = true), f (Function.update σ i false) := by
  symm
  apply Finset.sum_nbij' (fun σ => Function.update σ i false)
    (fun σ => Function.update σ i true)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨(singlesite_update_mem_pinnedTo hi σ false).2 hσ.1, Function.update_self i false σ⟩
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨(singlesite_update_mem_pinnedTo hi σ true).2 hσ.1, Function.update_self i true σ⟩
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [Function.update_idem, Function.update_eq_self_iff]
    exact hσ.2.symm
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [Function.update_idem, Function.update_eq_self_iff]
    exact hσ.2.symm
  · intro σ _
    rfl

/-! ### The mean spin at a site that is not pinned -/

theorem abs_mean_spin_le_proof {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (i : V) (hi : i ∉ U) :
    |meanOn J h (pinnedTo U τ) (fun σ => spin σ i)| ≤ Real.tanh (∑ j, J i j + |h i|) := by
  have hS : (pinnedTo U τ).Nonempty := ⟨τ, by simp [pinnedTo]⟩
  have hZ := singlesite_partition_pos J h hS
  have hc : ∑ σ ∈ pinnedTo U τ, spin σ i * weight J h σ =
      ∑ σ ∈ (pinnedTo U τ).filter (fun σ => σ i = true),
        Real.tanh (singlesite_localField J h σ i) *
          (weight J h σ + weight J h (Function.update σ i false)) := by
    rw [singlesite_sum_split _ i, singlesite_sum_false_eq hi, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ hσ
    have hσi : σ i = true := (Finset.mem_filter.mp hσ).2
    have hw := singlesite_weight_flip hJ.symm h hσi
    have ht := singlesite_tanh_mul (singlesite_localField J h σ i)
    have hs1 : spin σ i = 1 := by simp [spin, hσi]
    have hs2 : spin (Function.update σ i false) i = -1 := by simp [spin]
    rw [hs1, hs2, hw]
    linear_combination (-weight J h (Function.update σ i false)) * ht
  have hZ' : partitionOn J h (pinnedTo U τ) =
      ∑ σ ∈ (pinnedTo U τ).filter (fun σ => σ i = true),
        (weight J h σ + weight J h (Function.update σ i false)) := by
    unfold partitionOn
    rw [singlesite_sum_split _ i, singlesite_sum_false_eq hi, ← Finset.sum_add_distrib]
  unfold meanOn
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, hc]
  rw [hZ', Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  have hpos : 0 < weight J h σ + weight J h (Function.update σ i false) := by
    have := singlesite_weight_pos J h σ
    have := singlesite_weight_pos J h (Function.update σ i false)
    linarith
  rw [abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_right
    (singlesite_abs_tanh_le (singlesite_abs_localField_le hJ h σ i)) hpos.le

/-! ### The mean as a function of the field at a site that is not pinned -/

/-- The weighted sum of `G` over the allowed configurations with spin `b` at `i`, with the field
at `i` set to zero. -/
noncomputable def singlesite_half (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) (i : V)
    (b : Bool) (G : (V → Bool) → ℝ) : ℝ :=
  ∑ σ ∈ S.filter (fun σ => σ i = b), G σ * weight J (Function.update h i 0) σ

lemma singlesite_sum_field (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) (i : V)
    (t : ℝ) (G : (V → Bool) → ℝ) :
    ∑ σ ∈ S, G σ * weight J (Function.update h i t) σ =
      Real.exp t * singlesite_half J h S i true G +
        Real.exp (-t) * singlesite_half J h S i false G := by
  have hw : ∀ σ, weight J (Function.update h i t) σ =
      weight J (Function.update h i 0) σ * Real.exp (t * spin σ i) := by
    intro σ
    have := singlesite_weight_update_field J (Function.update h i 0) i t σ
    simpa using this
  unfold singlesite_half
  rw [singlesite_sum_split S i, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro σ hσ
    rw [hw, show spin σ i = 1 by simp [spin, (Finset.mem_filter.mp hσ).2], mul_one]
    ring
  · apply Finset.sum_congr rfl
    intro σ hσ
    rw [hw, show spin σ i = -1 by simp [spin, (Finset.mem_filter.mp hσ).2], mul_neg_one]
    ring

lemma singlesite_mean_field (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) (i : V)
    (t : ℝ) (G : (V → Bool) → ℝ) :
    meanOn J (Function.update h i t) S G =
      (Real.exp t * singlesite_half J h S i true G +
          Real.exp (-t) * singlesite_half J h S i false G) /
        (Real.exp t * singlesite_half J h S i true (fun _ => 1) +
          Real.exp (-t) * singlesite_half J h S i false (fun _ => 1)) := by
  have hden := singlesite_sum_field J h S i t (fun _ => 1)
  simp only [one_mul] at hden
  unfold meanOn partitionOn
  rw [singlesite_sum_field J h S i t G, hden]

lemma singlesite_pinOn_singleton (S : Finset (V → Bool)) (i : V) (b : Bool) :
    pinOn S {i} b = S.filter (fun σ => σ i = b) := by
  unfold pinOn
  apply Finset.filter_congr
  intro σ _
  simp

/-- The means pinned at `i` do not depend on the field at `i`. -/
lemma singlesite_mean_filter (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) (i : V)
    (b : Bool) (F : (V → Bool) → ℝ) :
    meanOn J h (S.filter (fun σ => σ i = b)) F =
      singlesite_half J h S i b F / singlesite_half J h S i b (fun _ => 1) := by
  have hw : ∀ σ ∈ S.filter (fun σ => σ i = b), weight J h σ =
      weight J (Function.update h i 0) σ * Real.exp (h i * (if b then 1 else -1)) := by
    intro σ hσ
    have := singlesite_weight_update_field J (Function.update h i 0) i (h i) σ
    simp only [Function.update_idem, Function.update_eq_self, Function.update_self,
      sub_zero] at this
    rw [this, show spin σ i = (if b then 1 else -1) by
      simp [spin, (Finset.mem_filter.mp hσ).2]]
  have hE := Real.exp_pos (h i * (if b then 1 else -1))
  have hnum : ∑ σ ∈ S.filter (fun σ => σ i = b), F σ * weight J h σ =
      singlesite_half J h S i b F * Real.exp (h i * (if b then 1 else -1)) := by
    unfold singlesite_half
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [hw σ hσ]
    ring
  have hden : partitionOn J h (S.filter (fun σ => σ i = b)) =
      singlesite_half J h S i b (fun _ => 1) * Real.exp (h i * (if b then 1 else -1)) := by
    unfold singlesite_half partitionOn
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [hw σ hσ]
    ring
  unfold meanOn
  rw [hnum, hden, mul_div_mul_right _ _ hE.ne']

lemma singlesite_half_mul_spin (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) (i : V)
    (b : Bool) (G : (V → Bool) → ℝ) :
    singlesite_half J h S i b (fun σ => G σ * spin σ i) =
      (if b then 1 else -1) * singlesite_half J h S i b G := by
  unfold singlesite_half
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  beta_reduce
  rw [show spin σ i = (if b then 1 else -1) by simp [spin, (Finset.mem_filter.mp hσ).2]]
  ring

lemma singlesite_half_spin (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) (i : V)
    (b : Bool) :
    singlesite_half J h S i b (fun σ => spin σ i) =
      (if b then 1 else -1) * singlesite_half J h S i b (fun _ => 1) := by
  rw [← singlesite_half_mul_spin]
  simp

lemma singlesite_half_pos {U : Finset V} {τ : V → Bool} {i : V} (hi : i ∉ U)
    (J : V → V → ℝ) (h : V → ℝ) (b : Bool) :
    0 < singlesite_half J h (pinnedTo U τ) i b (fun _ => 1) := by
  unfold singlesite_half
  simp only [one_mul]
  exact Finset.sum_pos (fun σ _ => singlesite_weight_pos J _ σ) (singlesite_half_nonempty hi b)

/-- The two halves at zero field at `i` have comparable weights:
`e^{-2K} Z₋ ≤ Z₊ ≤ e^{2K} Z₋` with `K = ∑_j J_ij`. -/
lemma singlesite_half_ratio {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ) {U : Finset V}
    {τ : V → Bool} {i : V} (hi : i ∉ U) :
    Real.exp (-(2 * ∑ j, J i j)) * singlesite_half J h (pinnedTo U τ) i false (fun _ => 1) ≤
        singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) ∧
      singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) ≤
        Real.exp (2 * ∑ j, J i j) * singlesite_half J h (pinnedTo U τ) i false (fun _ => 1) := by
  have hpair : ∀ σ ∈ (pinnedTo U τ).filter (fun σ => σ i = true),
      Real.exp (-(2 * ∑ j, J i j)) *
          weight J (Function.update h i 0) (Function.update σ i false) ≤
        weight J (Function.update h i 0) σ ∧
      weight J (Function.update h i 0) σ ≤
        Real.exp (2 * ∑ j, J i j) *
          weight J (Function.update h i 0) (Function.update σ i false) := by
    intro σ hσ
    have hσi : σ i = true := (Finset.mem_filter.mp hσ).2
    have hw := singlesite_weight_flip hJ.symm (Function.update h i 0) hσi
    have hb := singlesite_abs_localField_le hJ (Function.update h i 0) σ i
    simp only [Function.update_self, abs_zero, add_zero] at hb
    have hpos := singlesite_weight_pos J (Function.update h i 0) (Function.update σ i false)
    rw [hw]
    constructor
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).1]))
        hpos.le
    · rw [mul_comm (Real.exp (2 * ∑ j, J i j))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2]))
        hpos.le
  have hZm : singlesite_half J h (pinnedTo U τ) i false (fun _ => 1) =
      ∑ σ ∈ (pinnedTo U τ).filter (fun σ => σ i = true),
        weight J (Function.update h i 0) (Function.update σ i false) := by
    unfold singlesite_half
    rw [singlesite_sum_false_eq hi]
    simp only [one_mul]
  have hZp : singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) =
      ∑ σ ∈ (pinnedTo U τ).filter (fun σ => σ i = true), weight J (Function.update h i 0) σ := by
    unfold singlesite_half
    simp only [one_mul]
  generalize ∑ j, J i j = K at hpair ⊢
  rw [hZm, hZp, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun σ hσ => (hpair σ hσ).1,
    Finset.sum_le_sum fun σ hσ => (hpair σ hσ).2⟩

lemma singlesite_tanh_ratio {Zp Zm : ℝ} (hp : 0 < Zp) (hm : 0 < Zm) (t : ℝ) :
    Real.tanh (Real.log (Zp / Zm) / 2 + t) =
      (Real.exp t * Zp - Real.exp (-t) * Zm) / (Real.exp t * Zp + Real.exp (-t) * Zm) := by
  have heu : Real.exp (Real.log (Zp / Zm) / 2) * Real.exp (Real.log (Zp / Zm) / 2) =
      Zp / Zm := by
    rw [← Real.exp_add, add_halves, Real.exp_log (div_pos hp hm)]
  have hE := Real.exp_pos (Real.log (Zp / Zm) / 2)
  have het := Real.exp_pos t
  rw [Real.tanh_eq, Real.exp_add, neg_add, Real.exp_add, Real.exp_neg (Real.log (Zp / Zm) / 2),
    Real.exp_neg t]
  generalize Real.exp (Real.log (Zp / Zm) / 2) = E at heu hE ⊢
  generalize Real.exp t = et at het ⊢
  have hZp : Zp = E * E * Zm := by rw [heu]; field_simp
  subst hZp
  field_simp

lemma singlesite_alg_mean {Zp Zm P M e f : ℝ} (hZp : 0 < Zp) (hZm : 0 < Zm) (he : 0 < e)
    (hf : 0 < f) :
    (e * P + f * M) / (e * Zp + f * Zm) =
      (P / Zp + M / Zm) / 2 + (P / Zp - M / Zm) / 2 * ((e * Zp - f * Zm) / (e * Zp + f * Zm)) := by
  have hQ : 0 < e * Zp + f * Zm := by positivity
  field_simp
  ring

lemma singlesite_alg_cov {Zp Zm P M e f : ℝ} (hZp : 0 < Zp) (hZm : 0 < Zm) (he : 0 < e)
    (hf : 0 < f) :
    (e * P + f * -M) / (e * Zp + f * Zm) -
        (e * P + f * M) / (e * Zp + f * Zm) * ((e * Zp + f * -Zm) / (e * Zp + f * Zm)) =
      (P / Zp - M / Zm) / 2 * (1 - ((e * Zp - f * Zm) / (e * Zp + f * Zm)) ^ 2) := by
  have hQ : 0 < e * Zp + f * Zm := by positivity
  field_simp
  ring

theorem field_derivative_proof {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (i : V) (hi : i ∉ U) (F : (V → Bool) → ℝ) :
    ∃ u A : ℝ, |u| ≤ ∑ j, J i j ∧ ∀ t : ℝ,
      meanOn J (Function.update h i t) (pinnedTo U τ) F =
          A + osc J h (pinnedTo U τ) F {i} / 2 * Real.tanh (u + t) ∧
      HasDerivAt (fun t' => meanOn J (Function.update h i t') (pinnedTo U τ) F)
        (osc J h (pinnedTo U τ) F {i} / 2 * (1 / Real.cosh (u + t)) ^ 2) t ∧
      covOn J (Function.update h i t) (pinnedTo U τ) F (fun σ => spin σ i) =
        osc J h (pinnedTo U τ) F {i} / 2 * (1 / Real.cosh (u + t)) ^ 2 := by
  have hZp := singlesite_half_pos (τ := τ) hi J h true
  have hZm := singlesite_half_pos (τ := τ) hi J h false
  have hosc : osc J h (pinnedTo U τ) F {i} =
      singlesite_half J h (pinnedTo U τ) i true F /
          singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) -
        singlesite_half J h (pinnedTo U τ) i false F /
          singlesite_half J h (pinnedTo U τ) i false (fun _ => 1) := by
    unfold osc
    rw [singlesite_pinOn_singleton, singlesite_pinOn_singleton, singlesite_mean_filter,
      singlesite_mean_filter]
  obtain ⟨hlow, hup⟩ := singlesite_half_ratio hJ h (τ := τ) hi
  have hrpos := div_pos hZp hZm
  refine ⟨Real.log (singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) /
      singlesite_half J h (pinnedTo U τ) i false (fun _ => 1)) / 2,
    (singlesite_half J h (pinnedTo U τ) i true F /
          singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) +
        singlesite_half J h (pinnedTo U τ) i false F /
          singlesite_half J h (pinnedTo U τ) i false (fun _ => 1)) / 2, ?_, ?_⟩
  · have h1 : Real.log (singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) /
        singlesite_half J h (pinnedTo U τ) i false (fun _ => 1)) ≤ 2 * ∑ j, J i j := by
      rw [Real.log_le_iff_le_exp hrpos, div_le_iff₀ hZm]
      exact hup
    have h2 : -(2 * ∑ j, J i j) ≤ Real.log (singlesite_half J h (pinnedTo U τ) i true
        (fun _ => 1) / singlesite_half J h (pinnedTo U τ) i false (fun _ => 1)) := by
      rw [Real.le_log_iff_exp_le hrpos, le_div_iff₀ hZm]
      exact hlow
    rw [abs_le]
    constructor <;> linarith
  have hF : ∀ t', meanOn J (Function.update h i t') (pinnedTo U τ) F =
      (singlesite_half J h (pinnedTo U τ) i true F /
            singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) +
          singlesite_half J h (pinnedTo U τ) i false F /
            singlesite_half J h (pinnedTo U τ) i false (fun _ => 1)) / 2 +
        osc J h (pinnedTo U τ) F {i} / 2 *
          Real.tanh (Real.log (singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) /
            singlesite_half J h (pinnedTo U τ) i false (fun _ => 1)) / 2 + t') := by
    intro t'
    rw [singlesite_mean_field, hosc, singlesite_tanh_ratio hZp hZm t']
    exact singlesite_alg_mean hZp hZm (Real.exp_pos t') (Real.exp_pos (-t'))
  intro t
  refine ⟨hF t, ?_, ?_⟩
  · rw [show (fun t' => meanOn J (Function.update h i t') (pinnedTo U τ) F) = _ from funext hF]
    have h1 : HasDerivAt (fun t' : ℝ => Real.log (singlesite_half J h (pinnedTo U τ) i true
        (fun _ => 1) / singlesite_half J h (pinnedTo U τ) i false (fun _ => 1)) / 2 + t') 1 t :=
      (hasDerivAt_id' t).const_add _
    have h2 := (((singlesite_hasDerivAt_tanh _).comp t h1).const_mul
      (osc J h (pinnedTo U τ) F {i} / 2)).const_add
      ((singlesite_half J h (pinnedTo U τ) i true F /
            singlesite_half J h (pinnedTo U τ) i true (fun _ => 1) +
          singlesite_half J h (pinnedTo U τ) i false F /
            singlesite_half J h (pinnedTo U τ) i false (fun _ => 1)) / 2)
    refine h2.congr_deriv ?_
    ring
  · unfold covOn
    rw [singlesite_mean_field, singlesite_mean_field, singlesite_mean_field,
      singlesite_half_mul_spin, singlesite_half_mul_spin, singlesite_half_spin,
      singlesite_half_spin, hosc, ← singlesite_one_sub_tanh_sq, singlesite_tanh_ratio hZp hZm t]
    simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
    exact singlesite_alg_cov hZp hZm (Real.exp_pos t) (Real.exp_pos (-t))

end RandomFieldIsing
