-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Integral identities and inequalities for the disorder and the spin measure

* For a law `ν` on `ℝ` symmetric under `x ↦ -x`, the product `∏_{v∈T}(1 + s_v tanh(ε g_v))`
  has mean one under the product law of the `g_v`.
* Cauchy–Schwarz for exponential densities: `(∫ e^{a+b})² ≤ ∫ e^{a} ∫ e^{a+2b}`.
* Symmetrization: `∫ log(1 + m tanh(εx)) dν = ½ ∫ log(1 - m² tanh²(εx)) dν` for `|m| < 1`.
* A bound on `𝔼[m₀ mₓ]` when `m = t + δ` with uncorrelated `t₀, tₓ` and small errors `δ`.
* For an even density `η` of mass one on `ℝ³`, `∫ η(y) |y + z|² dy = |z|² + ∫ |y|² η(y) dy`.
-/

@[expose] public section

namespace RandomFieldIsing

open Finset MeasureTheory Filter Real

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Elementary facts -/

/-- The hyperbolic tangent is continuous. -/
theorem probability_continuous_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext fun x => by rw [Real.tanh_eq_sinh_div_cosh]
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- The map `x ↦ tanh (ε x)` is measurable. -/
theorem probability_measurable_tanh_mul (ε : ℝ) : Measurable fun x : ℝ => Real.tanh (ε * x) :=
  probability_continuous_tanh.measurable.comp (measurable_const.mul measurable_id)

/-- `|k tanh y| ≤ |k|`. -/
theorem probability_abs_mul_tanh_le (k y : ℝ) : |k * Real.tanh y| ≤ |k| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg k) (Real.abs_tanh_lt_one y).le

/-- If `∀ t, 0 ≤ t² X - 2 t I + Y`, then `I² ≤ X Y`. -/
theorem probability_sq_le_of_quadratic {X I Y : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * X - 2 * t * I + Y) : I ^ 2 ≤ X * Y := by
  have hd := discrim_le_zero (a := X) (b := -2 * I) (c := Y) fun t => by
    have := h t
    nlinarith
  simp only [discrim] at hd
  nlinarith

/-! ## Laws on the line that are symmetric under negation -/

/-- For a law invariant under `x ↦ -x`, composing with negation does not change an integral. -/
theorem probability_integral_comp_neg {ν : Measure ℝ} (hsymm : ν.map (fun x => -x) = ν)
    (f : ℝ → ℝ) : ∫ x, f (-x) ∂ν = ∫ x, f x ∂ν := by
  have he : MeasurableEmbedding (fun x : ℝ => -x) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  calc ∫ x, f (-x) ∂ν = ∫ x, f x ∂(ν.map fun x => -x) := (he.integral_map f).symm
    _ = ∫ x, f x ∂ν := by rw [hsymm]

/-- `x ↦ tanh (ε x)` is integrable for a finite measure. -/
theorem probability_integrable_tanh (ν : Measure ℝ) [IsFiniteMeasure ν] (ε : ℝ) :
    Integrable (fun x => Real.tanh (ε * x)) ν := by
  refine Integrable.of_bound (probability_measurable_tanh_mul ε).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact (Real.abs_tanh_lt_one _).le

/-- For a symmetric law, `∫ tanh(ε x) dν = 0`. -/
theorem probability_integral_tanh_eq_zero {ν : Measure ℝ} (hsymm : ν.map (fun x => -x) = ν)
    (ε : ℝ) : ∫ x, Real.tanh (ε * x) ∂ν = 0 := by
  have h := probability_integral_comp_neg hsymm (fun x => Real.tanh (ε * x))
  simp only [mul_neg, Real.tanh_neg, integral_neg] at h
  linarith

/-! ## The disorder mean of the tanh product -/

/-- For a law symmetric under `x ↦ -x`, the product `∏_{v∈T}(1 + s_v tanh(ε g_v))` has mean one
under the product law of the `g_v` (no exponential moment is needed). -/
theorem disorder_mean_one_proof (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (ε : ℝ) (T : Finset V) (s : V → ℝ) :
    ∫ g, ∏ v ∈ T, (1 + s v * Real.tanh (ε * g v)) ∂(Measure.pi fun _ : V => ν) = 1 := by
  have hfun : (fun g : V → ℝ => ∏ v ∈ T, (1 + s v * Real.tanh (ε * g v))) =
      fun g => ∏ v, (if v ∈ T then 1 + s v * Real.tanh (ε * g v) else 1) :=
    funext fun g => (Fintype.prod_ite_mem T _).symm
  have hpi := integral_fintype_prod_eq_prod
    (fun (v : V) (x : ℝ) => if v ∈ T then 1 + s v * Real.tanh (ε * x) else 1)
    (μ := fun _ : V => ν)
  rw [hfun, hpi]
  refine Finset.prod_eq_one fun v _ => ?_
  by_cases hv : v ∈ T
  · simp only [hv, ite_true]
    rw [integral_add (integrable_const 1) ((probability_integrable_tanh ν ε).const_mul (s v)),
      integral_const_mul, probability_integral_tanh_eq_zero hsymm]
    simp
  · simp [hv]

/-! ## Cauchy–Schwarz for exponential densities -/

/-- Cauchy–Schwarz for exponential densities: `(∫ e^{a+b})² ≤ ∫ e^{a} ∫ e^{a+2b}`. -/
theorem eq_22_cauchy_schwarz_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (h1 : Integrable (fun ω => Real.exp (a ω)) μ)
    (h2 : Integrable (fun ω => Real.exp (a ω + 2 * b ω)) μ) :
    (∫ ω, Real.exp (a ω + b ω) ∂μ) ^ 2 ≤
      (∫ ω, Real.exp (a ω) ∂μ) * ∫ ω, Real.exp (a ω + 2 * b ω) ∂μ := by
  have hpt : ∀ (t : ℝ) (ω : Ω), t ^ 2 * Real.exp (a ω) - 2 * t * Real.exp (a ω + b ω) +
      Real.exp (a ω + 2 * b ω) = Real.exp (a ω) * (t - Real.exp (b ω)) ^ 2 := by
    intro t ω
    have e1 : Real.exp (a ω + b ω) = Real.exp (a ω) * Real.exp (b ω) := Real.exp_add _ _
    have e2 : Real.exp (a ω + 2 * b ω) = Real.exp (a ω) * Real.exp (b ω) ^ 2 := by
      rw [Real.exp_add, two_mul, Real.exp_add, sq]
    rw [e1, e2]
    ring
  have hab : Integrable (fun ω => Real.exp (a ω + b ω)) μ := by
    refine Integrable.mono' ((h1.add h2).div_const 2)
      (Real.measurable_exp.comp (ha.add hb)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnn : 0 ≤ Real.exp (a ω) * (1 - Real.exp (b ω)) ^ 2 := by positivity
    have h := hpt 1 ω
    show Real.exp (a ω + b ω) ≤ (Real.exp (a ω) + Real.exp (a ω + 2 * b ω)) / 2
    linarith
  refine probability_sq_le_of_quadratic fun t => ?_
  have hnn : 0 ≤ ∫ ω, (t ^ 2 * Real.exp (a ω) - 2 * t * Real.exp (a ω + b ω) +
      Real.exp (a ω + 2 * b ω)) ∂μ :=
    integral_nonneg fun ω => by
      rw [hpt]
      positivity
  rw [integral_add _ h2, integral_sub (h1.const_mul _) (hab.const_mul _), integral_const_mul,
    integral_const_mul] at hnn
  · exact hnn
  · exact (h1.const_mul _).sub (hab.const_mul _)

/-! ## Symmetrization of the logarithm -/

/-- `x ↦ log(1 + k tanh(ε x))` is integrable for `|k| < 1` and a finite measure. -/
theorem probability_integrable_log_tanh (ν : Measure ℝ) [IsFiniteMeasure ν] {k : ℝ}
    (hk : |k| < 1) (ε : ℝ) : Integrable (fun x => Real.log (1 + k * Real.tanh (ε * x))) ν := by
  have hmeas : Measurable fun x => Real.log (1 + k * Real.tanh (ε * x)) :=
    Real.measurable_log.comp (measurable_const.add
      (measurable_const.mul (probability_measurable_tanh_mul ε)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (|Real.log (1 - |k|)| + |Real.log (1 + |k|)|) (Eventually.of_forall fun x => ?_)
  have hb := abs_le.1 (probability_abs_mul_tanh_le k (ε * x))
  rw [Real.norm_eq_abs]
  refine (abs_le_max_abs_abs (Real.log_le_log (by linarith) (by linarith))
    (Real.log_le_log (by linarith) (by linarith))).trans
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Symmetrizing over `± g`: `𝔼 log(1 + m tanh(εg)) = ½ 𝔼 log(1 - m² tanh²(εg))` for
`|m| < 1` and a law symmetric under `x ↦ -x`. -/
theorem thm_5_6_symmetrize_proof (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) {m : ℝ} (hm : |m| < 1) (ε : ℝ) :
    ∫ x, Real.log (1 + m * Real.tanh (ε * x)) ∂ν =
      1 / 2 * ∫ x, Real.log (1 - m ^ 2 * Real.tanh (ε * x) ^ 2) ∂ν := by
  have hfi := probability_integrable_log_tanh ν hm ε
  have hgi : Integrable (fun x => Real.log (1 - m * Real.tanh (ε * x))) ν := by
    have h := probability_integrable_log_tanh ν (k := -m) (by rwa [abs_neg]) ε
    have hfun : (fun x => Real.log (1 - m * Real.tanh (ε * x))) =
        fun x => Real.log (1 + -m * Real.tanh (ε * x)) :=
      funext fun x => by
        congr 1
        ring
    rw [hfun]
    exact h
  have hfg : ∫ x, Real.log (1 - m * Real.tanh (ε * x)) ∂ν =
      ∫ x, Real.log (1 + m * Real.tanh (ε * x)) ∂ν := by
    rw [← probability_integral_comp_neg hsymm (fun x => Real.log (1 + m * Real.tanh (ε * x)))]
    congr 1
    funext x
    rw [mul_neg, Real.tanh_neg, mul_neg, ← sub_eq_add_neg]
  have hpt : ∀ x, Real.log (1 - m ^ 2 * Real.tanh (ε * x) ^ 2) =
      Real.log (1 + m * Real.tanh (ε * x)) + Real.log (1 - m * Real.tanh (ε * x)) := by
    intro x
    have hb := abs_le.1 (probability_abs_mul_tanh_le m (ε * x))
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1
    ring
  simp_rw [hpt]
  rw [integral_add hfi hgi, hfg]
  ring

/-! ## The disconnected two-point bound -/

/-- A product of two square-integrable functions is integrable. -/
theorem probability_integrable_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine Integrable.mono' ((hf.integrable_sq.add hg.integrable_sq).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  show |f ω| * |g ω| ≤ (f ω ^ 2 + g ω ^ 2) / 2
  nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]

/-- Cauchy–Schwarz: `(∫ f g)² ≤ ∫ f² ∫ g²` for square-integrable `f, g`. -/
theorem probability_sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
  have hfg := probability_integrable_mul hf hg
  refine probability_sq_le_of_quadratic fun t => ?_
  have hnn : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hfun : (fun ω => (t * f ω - g ω) ^ 2) =
      fun ω => t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2 :=
    funext fun ω => by ring
  rw [hfun, integral_add _ hg.integrable_sq,
    integral_sub (hf.integrable_sq.const_mul _) (hfg.const_mul _), integral_const_mul,
    integral_const_mul] at hnn
  · exact hnn
  · exact (hf.integrable_sq.const_mul _).sub (hfg.const_mul _)

/-- `𝔼 δ² ≤ K 𝔼|δ|` when `|δ| ≤ K`, for `δ = m - t`, `K = C √A`. -/
theorem probability_integral_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m t : Ω → ℝ} {A C β : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hm : MemLp m 2 P) (ht : MemLp t 2 P) (hd : ∀ ω, |m ω - t ω| ≤ C * Real.sqrt A)
    (he : ∫ ω, |m ω - t ω| ∂P ≤ C * Real.sqrt A * β) :
    ∫ ω, (m ω - t ω) ^ 2 ∂P ≤ C ^ 2 * A * β := by
  have hδ : MemLp (fun ω => m ω - t ω) 2 P := hm.sub ht
  have hK : 0 ≤ C * Real.sqrt A := mul_nonneg hC (Real.sqrt_nonneg A)
  have habs : Integrable (fun ω => |m ω - t ω|) P := (MemLp.integrable one_le_two hδ).abs
  calc ∫ ω, (m ω - t ω) ^ 2 ∂P ≤ ∫ ω, C * Real.sqrt A * |m ω - t ω| ∂P := by
        refine integral_mono hδ.integrable_sq (habs.const_mul _) fun ω => ?_
        have h0 := abs_nonneg (m ω - t ω)
        have h1 := hd ω
        show (m ω - t ω) ^ 2 ≤ C * Real.sqrt A * |m ω - t ω|
        rw [← sq_abs]
        nlinarith
    _ = C * Real.sqrt A * ∫ ω, |m ω - t ω| ∂P := integral_const_mul _ _
    _ ≤ C * Real.sqrt A * (C * Real.sqrt A * β) := mul_le_mul_of_nonneg_left he hK
    _ = C ^ 2 * (Real.sqrt A * Real.sqrt A) * β := by ring
    _ = C ^ 2 * A * β := by rw [Real.mul_self_sqrt hA]

/-- With `𝔼[t₀ tₓ] = 0`, `𝔼 t² ≤ C A`, `|δ| ≤ C √A` and `𝔼|δ| ≤ C √A β` for `δ = m - t`
(`0 ≤ β ≤ 1`, `C ≥ 1`), the product mean satisfies `𝔼[m₀ mₓ] ≤ 3 C² A √β`. -/
theorem lemma_5_2_disc_bound_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m₀ mₓ t₀ tₓ : Ω → ℝ} {A C β : ℝ} (hA : 0 ≤ A) (hC : 1 ≤ C)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm₀ : MemLp m₀ 2 P) (hmₓ : MemLp mₓ 2 P) (ht₀ : MemLp t₀ 2 P) (htₓ : MemLp tₓ 2 P)
    (hind : ∫ ω, t₀ ω * tₓ ω ∂P = 0)
    (hvar₀ : ∫ ω, t₀ ω ^ 2 ∂P ≤ C * A) (hvarₓ : ∫ ω, tₓ ω ^ 2 ∂P ≤ C * A)
    (hd₀ : ∀ ω, |m₀ ω - t₀ ω| ≤ C * Real.sqrt A) (hdₓ : ∀ ω, |mₓ ω - tₓ ω| ≤ C * Real.sqrt A)
    (he₀ : ∫ ω, |m₀ ω - t₀ ω| ∂P ≤ C * Real.sqrt A * β)
    (heₓ : ∫ ω, |mₓ ω - tₓ ω| ∂P ≤ C * Real.sqrt A * β) :
    ∫ ω, m₀ ω * mₓ ω ∂P ≤ 3 * C ^ 2 * A * Real.sqrt β := by
  have hC0 : 0 ≤ C := by linarith
  have hδ₀ : MemLp (fun ω => m₀ ω - t₀ ω) 2 P := hm₀.sub ht₀
  have hδₓ : MemLp (fun ω => mₓ ω - tₓ ω) 2 P := hmₓ.sub htₓ
  have hsq₀ := probability_integral_sq_sub_le hA hC0 hm₀ ht₀ hd₀ he₀
  have hsqₓ := probability_integral_sq_sub_le hA hC0 hmₓ htₓ hdₓ heₓ
  have hX₀ : 0 ≤ ∫ ω, t₀ ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hXₓ : 0 ≤ ∫ ω, tₓ ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hY₀ : 0 ≤ ∫ ω, (m₀ ω - t₀ ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hYₓ : 0 ≤ ∫ ω, (mₓ ω - tₓ ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  -- write `β = s²` with `0 ≤ s ≤ 1`
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = β := ⟨Real.sqrt β, Real.sqrt_nonneg _,
    Real.sq_sqrt hβ0⟩
  rw [Real.sqrt_sq hs0]
  have hs1 : s ≤ 1 := by nlinarith
  have hK : 0 ≤ C ^ 2 * A * s := by positivity
  have hC34 : 0 ≤ C ^ 3 * (C - 1) * (A * s) ^ 2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hC0 3) (sub_nonneg.2 hC)) (sq_nonneg _)
  -- the two mixed terms
  have hmix₁ : ∫ ω, t₀ ω * (mₓ ω - tₓ ω) ∂P ≤ C ^ 2 * A * s := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hK)
    calc (∫ ω, t₀ ω * (mₓ ω - tₓ ω) ∂P) ^ 2
        ≤ (∫ ω, t₀ ω ^ 2 ∂P) * ∫ ω, (mₓ ω - tₓ ω) ^ 2 ∂P :=
          probability_sq_integral_mul_le ht₀ hδₓ
      _ ≤ (C * A) * (C ^ 2 * A * s ^ 2) := mul_le_mul hvar₀ hsqₓ hYₓ (by positivity)
      _ ≤ (C ^ 2 * A * s) ^ 2 := by nlinarith
  have hmix₂ : ∫ ω, (m₀ ω - t₀ ω) * tₓ ω ∂P ≤ C ^ 2 * A * s := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hK)
    calc (∫ ω, (m₀ ω - t₀ ω) * tₓ ω ∂P) ^ 2
        ≤ (∫ ω, (m₀ ω - t₀ ω) ^ 2 ∂P) * ∫ ω, tₓ ω ^ 2 ∂P :=
          probability_sq_integral_mul_le hδ₀ htₓ
      _ ≤ (C ^ 2 * A * s ^ 2) * (C * A) := mul_le_mul hsq₀ hvarₓ hXₓ (by positivity)
      _ ≤ (C ^ 2 * A * s) ^ 2 := by nlinarith
  -- the error term
  have herr : ∫ ω, (m₀ ω - t₀ ω) * (mₓ ω - tₓ ω) ∂P ≤ C ^ 2 * A * s := by
    have hss : C ^ 2 * A * s ^ 2 ≤ C ^ 2 * A * s := by
      have : 0 ≤ C ^ 2 * A := by positivity
      nlinarith
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hK)
    calc (∫ ω, (m₀ ω - t₀ ω) * (mₓ ω - tₓ ω) ∂P) ^ 2
        ≤ (∫ ω, (m₀ ω - t₀ ω) ^ 2 ∂P) * ∫ ω, (mₓ ω - tₓ ω) ^ 2 ∂P :=
          probability_sq_integral_mul_le hδ₀ hδₓ
      _ ≤ (C ^ 2 * A * s ^ 2) * (C ^ 2 * A * s ^ 2) :=
          mul_le_mul hsq₀ hsqₓ hYₓ (by positivity)
      _ ≤ (C ^ 2 * A * s) * (C ^ 2 * A * s) :=
          mul_le_mul hss hss (by positivity) hK
      _ = (C ^ 2 * A * s) ^ 2 := by ring
  -- expand `m = t + δ`
  have hsplit : ∫ ω, m₀ ω * mₓ ω ∂P = ∫ ω, t₀ ω * tₓ ω ∂P + ∫ ω, t₀ ω * (mₓ ω - tₓ ω) ∂P +
      ∫ ω, (m₀ ω - t₀ ω) * tₓ ω ∂P + ∫ ω, (m₀ ω - t₀ ω) * (mₓ ω - tₓ ω) ∂P := by
    have i1 := probability_integrable_mul ht₀ htₓ
    have i2 := probability_integrable_mul ht₀ hδₓ
    have i3 := probability_integrable_mul hδ₀ htₓ
    have i4 := probability_integrable_mul hδ₀ hδₓ
    have hfun : (fun ω => m₀ ω * mₓ ω) = fun ω => t₀ ω * tₓ ω + t₀ ω * (mₓ ω - tₓ ω) +
        (m₀ ω - t₀ ω) * tₓ ω + (m₀ ω - t₀ ω) * (mₓ ω - tₓ ω) :=
      funext fun ω => by ring
    rw [hfun, integral_add _ i4, integral_add _ i3, integral_add i1 i2]
    · exact i1.add i2
    · exact (i1.add i2).add i3
  rw [hsplit, hind]
  linarith

/-! ## The second moment of a smeared point -/

/-- For an even function `η` of mass one on `ℝ³`,
`∫ η(y) |y + z|² dy = |z|² + σ_η²` with `σ_η² = ∫ |y|² η(y) dy`. -/
theorem thm_5_4_smear_second_moment_proof (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (heven : ∀ y, η (-y) = η y) (hint : Integrable η) (hmass : ∫ y, η y = 1)
    (h2 : Integrable fun y => ‖y‖ ^ 2 * η y) (z : EuclideanSpace ℝ (Fin 3)) :
    ∫ y, η y * ‖y + z‖ ^ 2 = ‖z‖ ^ 2 + ∫ y, ‖y‖ ^ 2 * η y := by
  have hcross_int : Integrable (fun y => η y * inner ℝ y z) := by
    refine Integrable.mono' ((hint.norm.add h2.norm).mul_const ‖z‖)
      (hint.aestronglyMeasurable.mul
        (continuous_id.inner continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    have hip : |inner ℝ y z| ≤ ‖y‖ * ‖z‖ := abs_real_inner_le_norm y z
    have hny : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have ha : 0 ≤ |η y| := abs_nonneg _
    have hnz : 0 ≤ ‖z‖ := norm_nonneg _
    have hny0 : 0 ≤ ‖y‖ := norm_nonneg _
    show ‖η y * inner ℝ y z‖ ≤ (‖η y‖ + ‖‖y‖ ^ 2 * η y‖) * ‖z‖
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖y‖ ^ 2)]
    have k1 := mul_le_mul_of_nonneg_left hip ha
    have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hny ha) hnz
    nlinarith
  have hcross_zero : ∫ y, η y * inner ℝ y z = 0 := by
    have h := integral_neg_eq_self (fun y => η y * inner ℝ y z)
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    simp only [heven, inner_neg_left, mul_neg, integral_neg] at h
    linarith
  have hfun : (fun y => η y * ‖y + z‖ ^ 2) =
      fun y => ‖y‖ ^ 2 * η y + 2 * (η y * inner ℝ y z) + ‖z‖ ^ 2 * η y :=
    funext fun y => by
      rw [norm_add_sq_real]
      ring
  rw [hfun, integral_add _ (hint.const_mul _), integral_add h2 (hcross_int.const_mul 2),
    integral_const_mul, integral_const_mul, hcross_zero, hmass]
  · ring
  · exact h2.add (hcross_int.const_mul 2)

end RandomFieldIsing
