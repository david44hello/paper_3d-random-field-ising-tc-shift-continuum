-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Multilinear.Products

/-!
# The limit law of sums over disjoint blocks

Let `B a R`, for `a` in a finite set, be disjoint finite sets of sites whose numbers of sites grow like `w a / r(R)²`.  Let
`U R` be centred functions of the field that tend to the field itself in the second mean.  Then the sums
`r(R) ∑_{i ∈ B a R} U R (g i)` converge jointly in law to independent centred normal variables of variances `w a`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace RandomFieldIsing

/-- `(1 + x)^n → exp c` if `n → ∞` and `n x → c`. -/
theorem tendsto_one_add_pow_exp {ι : Type*} {l : Filter ι} {n : ι → ℕ} {x : ι → ℂ} {c : ℂ}
    (hn : Tendsto n l atTop) (hx : Tendsto (fun i => (n i : ℂ) * x i) l (𝓝 c)) :
    Tendsto (fun i => (1 + x i) ^ n i) l (𝓝 (Complex.exp c)) := by
  have hninv : Tendsto (fun i => ((n i : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hpos : ∀ᶠ i in l, 1 ≤ n i := hn.eventually_ge_atTop 1
  have hx0 : Tendsto x l (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0 |>.comp hninv).mul hx
    simp only [Complex.ofReal_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hpos] with i hi
    have hne : (n i : ℂ) ≠ 0 := by exact_mod_cast (by omega : n i ≠ 0)
    simp only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [inv_mul_cancel_left₀ hne]
  have hnorm : Tendsto (fun i => ‖x i‖) l (𝓝 0) := by simpa using hx0.norm
  have hsmall : ∀ᶠ i in l, ‖x i‖ < 1 / 2 := hnorm.eventually_lt_const (by norm_num)
  have herr : Tendsto (fun i => (n i : ℂ) * (Complex.log (1 + x i) - x i)) l (𝓝 0) := by
    have hbound : Tendsto (fun i => ‖(n i : ℂ) * x i‖ * ‖x i‖) l (𝓝 0) := by simpa using hx.norm.mul hnorm
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hsmall] with i hi
    have h1 := Complex.norm_log_one_add_sub_self_le (z := x i) (by linarith)
    have h2 : (1 - ‖x i‖)⁻¹ ≤ 2 := by
      rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
    have h3 : 0 ≤ ‖x i‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hlog : Tendsto (fun i => (n i : ℂ) * Complex.log (1 + x i)) l (𝓝 c) := by
    have h := hx.add herr
    rw [add_zero] at h
    exact h.congr fun i => by ring
  refine ((Complex.continuous_exp.tendsto c).comp hlog).congr' ?_
  filter_upwards [hsmall] with i hi
  have hne : 1 + x i ≠ 0 := fun h => by
    have h1 : x i = -1 := by linear_combination h
    rw [h1, norm_neg, norm_one] at hi
    norm_num at hi
  rw [Function.comp_apply, Complex.exp_nat_mul, Complex.exp_log hne]

/-- The characteristic function of a sum of functions of different fields. -/
theorem charFun_sum_fields (ν : Measure ℝ) [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Measurable f) (B : Finset Site)
    (r t : ℝ) :
    charFun ((fieldLaw ν).map fun g : Site → ℝ => r * ∑ i ∈ B, f (g i)) t = charFun (ν.map f) (r * t) ^ B.card := by
  have hbound : ∀ x : ℝ, ‖Complex.exp (((r * t : ℝ) : ℂ) * (f x : ℂ) * Complex.I)‖ ≤ 1 := fun x => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hint : Integrable (fun x : ℝ => Complex.exp (((r * t : ℝ) : ℂ) * (f x : ℂ) * Complex.I)) ν :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall hbound)
  have hmeas : Measurable fun g : Site → ℝ => r * ∑ i ∈ B, f (g i) := by fun_prop
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop), charFun_apply_real,
    integral_map hf.aemeasurable (by fun_prop)]
  have h := (integral_prod_fields ν B fun _ _ => hint).2
  rw [Finset.prod_const] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Sums over disjoint blocks are independent. -/
theorem iIndepFun_blocks {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) {B : ι → Finset Site} (hB : ∀ a b, a ≠ b → Disjoint (B a) (B b)) (r : ℝ) :
    iIndepFun (fun (a : ι) (g : Site → ℝ) => r * ∑ i ∈ B a, f (g i)) (fieldLaw ν) := by
  classical
  have hmeas : ∀ a, Measurable fun g : Site → ℝ => r * ∑ i ∈ B a, f (g i) := fun a => by fun_prop
  have hall : Measurable fun g : Site → ℝ => WithLp.toLp 2 fun a => r * ∑ i ∈ B a, f (g i) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr hmeas)
  rw [iIndepFun_iff_charFun_pi fun a => (hmeas a).aemeasurable]
  intro t
  have hbound : ∀ (s : ℝ) (x : ℝ), ‖Complex.exp ((s : ℂ) * (f x : ℂ) * Complex.I)‖ ≤ 1 := fun s x => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hint : ∀ s : ℝ, Integrable (fun x : ℝ => Complex.exp ((s : ℂ) * (f x : ℂ) * Complex.I)) ν := fun s =>
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (hbound s))
  -- the block of a site gives its frequency
  set I : Finset Site := Finset.univ.biUnion B with hI
  set u : Site → ℝ := fun i => ∑ a, if i ∈ B a then r * t a else 0 with hu
  have hub : ∀ a, ∀ i ∈ B a, u i = r * t a := fun a i hi => by
    rw [hu]
    simp only
    rw [Finset.sum_eq_single a, if_pos hi]
    · intro b _ hba
      exact if_neg fun hib => Finset.disjoint_left.mp (hB b a hba) hib hi
    · exact fun h => absurd (Finset.mem_univ a) h
  have hsplit : ∀ φ : Site → ℂ, ∏ i ∈ I, φ i = ∏ a, ∏ i ∈ B a, φ i := fun φ =>
    Finset.prod_biUnion fun a _ b _ hab => hB a b hab
  have hright : ∀ a, charFun ((fieldLaw ν).map fun g : Site → ℝ => r * ∑ i ∈ B a, f (g i)) (t a)
      = ∏ i ∈ B a, ∫ x, Complex.exp ((u i : ℂ) * (f x : ℂ) * Complex.I) ∂ν := fun a => by
    rw [charFun_sum_fields ν hf, charFun_apply_real, integral_map (by fun_prop) (by fun_prop), ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [hub a i hi]
  simp_rw [hright]
  rw [← hsplit fun i => ∫ x, Complex.exp ((u i : ℂ) * (f x : ℂ) * Complex.I) ∂ν,
    ← (integral_prod_fields ν I fun i _ => hint (u i)).2, charFun_apply,
    integral_map (hall : Measurable fun g : Site → ℝ => WithLp.toLp 2 fun a => r * ∑ i ∈ B a, f (g i)).aemeasurable
      (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  rw [hsplit, ← Finset.prod_congr rfl fun a _ => Complex.exp_sum (B a) fun i => (u i : ℂ) * (f (g i) : ℂ) * Complex.I,
    ← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [hub a i hi]; push_cast; ring

variable {ι : Type*} {l : Filter ι}

/-- The central limit theorem for the fields of growing sets of sites. -/
theorem tendsto_sum_fields [l.IsCountablyGenerated] {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∫ x, x ∂ν = 0)
    (h1 : ∫ x, x ^ 2 ∂ν = 1) {B : ι → Finset Site} {r : ι → ℝ} {w : NNReal}
    (hcard : Tendsto (fun R => (B R).card) l atTop) (hw : Tendsto (fun R => ((B R).card : ℝ) * r R ^ 2) l (𝓝 w)) :
    TendstoInDistribution (fun R (g : Site → ℝ) => r R * ∑ i ∈ B R, g i) l id (fun _ => fieldLaw ν)
      (gaussianReal 0 w) := by
  have hmeas : ∀ R, Measurable fun g : Site → ℝ => r R * ∑ i ∈ B R, g i := fun R => by fun_prop
  refine ⟨fun R => (hmeas R).aemeasurable, aemeasurable_id, ?_⟩
  refine tendsto_of_seq_tendsto fun x hx => ?_
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  have hcard' := hcard.comp hx
  have hw' := hw.comp hx
  -- the scale tends to zero
  have hr2 : Tendsto (fun k => r (x k) ^ 2) atTop (𝓝 0) := by
    have hninv : Tendsto (fun k => (((B (x k)).card : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hcard')
    have h := hninv.mul hw'
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hcard'.eventually_ge_atTop 1] with k hk
    have hne : (((B (x k)).card : ℝ)) ≠ 0 := by
      simp only [Function.comp_apply] at hk
      exact_mod_cast (by omega : (B (x k)).card ≠ 0)
    simp only [Function.comp_apply]
    rw [inv_mul_cancel_left₀ hne]
  have hr : Tendsto (fun k => r (x k) * t) atTop (𝓝 0) := by
    have h : Tendsto (fun k => |r (x k)|) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hr2
      rw [Real.sqrt_zero] at this
      exact this.congr fun k => Real.sqrt_sq_eq_abs _
    simpa using ((tendsto_zero_iff_abs_tendsto_zero _).mpr h).mul_const t
  -- the expansion of the characteristic function at zero
  have htaylor : (fun k => charFun ν (r (x k) * t) - (1 - ((r (x k) * t : ℝ) : ℂ) ^ 2 / 2))
      =o[atTop] fun k => ((r (x k) * t : ℝ)) ^ 2 := by
    have h := taylor_charFun_two (P := ν) (X := id) aemeasurable_id (by simpa using h0) (by simpa using h1)
    rw [Measure.map_id] at h
    exact h.comp_tendsto hr
  set e : ℕ → ℂ := fun k => charFun ν (r (x k) * t) - (1 - ((r (x k) * t : ℝ) : ℂ) ^ 2 / 2) with he
  have hprod : Tendsto (fun k => (((B (x k)).card : ℝ)) * (r (x k) * t) ^ 2) atTop (𝓝 (w * t ^ 2)) :=
    (hw'.mul_const (t ^ 2)).congr fun k => by simp only [Function.comp_apply]; ring
  have herr : Tendsto (fun k => (((B (x k)).card : ℕ) : ℂ) * e k) atTop (𝓝 0) := by
    have h1 : (fun k => (((B (x k)).card : ℕ) : ℂ) * e k)
        =o[atTop] fun k => (((B (x k)).card : ℝ)) * (r (x k) * t) ^ 2 := by
      refine Asymptotics.IsBigO.mul_isLittleO ?_ htaylor
      exact Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k => by simp)
    exact (Asymptotics.isLittleO_one_iff ℝ).mp (h1.trans_isBigO (hprod.isBigO_one ℝ))
  have hmain := tendsto_one_add_pow_exp (n := fun k => (B (x k)).card)
    (x := fun k => -((r (x k) * t : ℝ) : ℂ) ^ 2 / 2 + e k) (c := -(w * t ^ 2 : ℝ) / 2) hcard' (by
      have h2 : Tendsto (fun k => -(((((B (x k)).card : ℝ)) * (r (x k) * t) ^ 2 : ℝ) : ℂ) / 2) atTop
          (𝓝 (-((w * t ^ 2 : ℝ) : ℂ) / 2)) :=
        ((Complex.continuous_ofReal.tendsto _).comp hprod).neg.div_const 2
      have h3 := h2.add herr
      rw [add_zero] at h3
      refine h3.congr fun k => ?_
      push_cast
      ring)
  have hlim : charFun (gaussianReal 0 w) t = Complex.exp (-(w * t ^ 2 : ℝ) / 2) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  change Tendsto (fun k => charFun ((fieldLaw ν).map fun g : Site → ℝ => r (x k) * ∑ i ∈ B (x k), g i) t) atTop
    (𝓝 (charFun ((gaussianReal 0 w).map id) t))
  rw [Measure.map_id, hlim]
  refine hmain.congr fun k => ?_
  rw [charFun_sum_fields ν measurable_id' (B (x k)) (r (x k)) t, Measure.map_id']
  congr 1
  rw [he]
  ring

/-- The same for centred functions of the fields that tend to the field in the second mean. -/
theorem tendsto_sum_functions [l.IsCountablyGenerated] {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∫ x, x ∂ν = 0)
    (h1 : ∫ x, x ^ 2 ∂ν = 1) (h2 : Integrable (fun x => x ^ 2) ν) {B : ι → Finset Site} {r : ι → ℝ} {w : NNReal}
    (hcard : Tendsto (fun R => (B R).card) l atTop) (hw : Tendsto (fun R => ((B R).card : ℝ) * r R ^ 2) l (𝓝 w))
    {U : ι → ℝ → ℝ} (hU : ∀ R, IsCentred ν (U R)) (hUlim : Tendsto (fun R => ∫ x, (U R x - x) ^ 2 ∂ν) l (𝓝 0)) :
    TendstoInDistribution (fun R (g : Site → ℝ) => r R * ∑ i ∈ B R, U R (g i)) l id (fun _ => fieldLaw ν)
      (gaussianReal 0 w) := by
  have hUm : ∀ R, Measurable (U R) := fun R => (hU R).measurable
  have hmeas : ∀ R, Measurable fun g : Site → ℝ => r R * ∑ i ∈ B R, U R (g i) := fun R => by fun_prop
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (tendsto_sum_fields h0 h1 hcard hw) ?_
    fun R => (hmeas R).aemeasurable
  have hid : IsCentred ν id := ⟨measurable_id, h0, h2⟩
  have hdiff : ∀ R, IsCentred ν fun x => U R x - x := fun R => by
    refine ⟨by fun_prop, ?_, ?_⟩
    · have hx : Integrable (fun x : ℝ => x) ν := hid.integrable
      rw [integral_sub (hU R).integrable hx, (hU R).mean, h0, sub_zero]
    · have hm1 : MemLp (U R) 2 ν :=
        (memLp_two_iff_integrable_sq (hU R).measurable.aestronglyMeasurable).mpr (hU R).square
      have hm2 : MemLp (id : ℝ → ℝ) 2 ν := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr h2
      exact (memLp_two_iff_integrable_sq (by fun_prop)).mp (hm1.sub hm2)
  -- the second moment of the difference
  have hsq : ∀ R, ∫ g : Site → ℝ, (r R * ∑ i ∈ B R, (U R (g i) - g i)) ^ 2 ∂fieldLaw ν
      = ((B R).card : ℝ) * r R ^ 2 * ∫ x, (U R x - x) ^ 2 ∂ν ∧
      Integrable (fun g : Site → ℝ => (r R * ∑ i ∈ B R, (U R (g i) - g i)) ^ 2) (fieldLaw ν) := fun R => by
    classical
    have hc := integral_multilinear_sq (hdiff R) ((B R).image fun i => ({i} : Finset Site)) fun _ => r R
    have heq : ∀ g : Site → ℝ, multilinear ((B R).image fun i => ({i} : Finset Site)) (fun _ => r R)
        (fun i => U R (g i) - g i) = r R * ∑ i ∈ B R, (U R (g i) - g i) := fun g => by
      rw [multilinear, Finset.sum_image fun i _ j _ h => Finset.singleton_injective h, Finset.mul_sum]
      simp
    simp_rw [heq] at hc
    refine ⟨hc.2.trans ?_, hc.1⟩
    rw [Finset.sum_image fun i _ j _ h => Finset.singleton_injective h]
    simp
    ring
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
  have hlim : Tendsto (fun R => ENNReal.ofReal (√(((B R).card : ℝ) * r R ^ 2 * ∫ x, (U R x - x) ^ 2 ∂ν))) l (𝓝 0) := by
    have h := hw.mul hUlim
    rw [mul_zero] at h
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at h3
    simpa using ENNReal.tendsto_ofReal h3
  refine hlim.congr fun R => ?_
  rw [← (hsq R).1]
  have hfun : (((fun R (g : Site → ℝ) => r R * ∑ i ∈ B R, U R (g i)) - fun R (g : Site → ℝ) => r R * ∑ i ∈ B R, g i) R
      - 0 : (Site → ℝ) → ℝ) = fun g => r R * ∑ i ∈ B R, (U R (g i) - g i) := by
    funext g
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    rw [Finset.sum_sub_distrib, mul_sub]
  have hdm : Measurable fun g : Site → ℝ => r R * ∑ i ∈ B R, (U R (g i) - g i) := by fun_prop
  rw [hfun, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hdm.aestronglyMeasurable]
  have hnn : 0 ≤ ∫ g : Site → ℝ, (r R * ∑ i ∈ B R, (U R (g i) - g i)) ^ 2 ∂fieldLaw ν :=
    integral_nonneg fun g => sq_nonneg _
  have hlin : ∫⁻ g : Site → ℝ, ‖r R * ∑ i ∈ B R, (U R (g i) - g i)‖ₑ ^ (2 : ENNReal).toReal ∂fieldLaw ν
      = ENNReal.ofReal (∫ g : Site → ℝ, (r R * ∑ i ∈ B R, (U R (g i) - g i)) ^ 2 ∂fieldLaw ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hsq R).2 (Eventually.of_forall fun g => sq_nonneg _)]
    refine lintegral_congr fun g => ?_
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlin, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
  norm_num

/-- **The joint limit law of the block sums.** -/
theorem tendsto_blocks [l.IsCountablyGenerated] {α : Type*} [Fintype α] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h0 : ∫ x, x ∂ν = 0) (h1 : ∫ x, x ^ 2 ∂ν = 1) (h2 : Integrable (fun x => x ^ 2) ν) {B : α → ι → Finset Site}
    (hB : ∀ R a b, a ≠ b → Disjoint (B a R) (B b R)) {r : ι → ℝ} {w : α → NNReal}
    (hcard : ∀ a, Tendsto (fun R => (B a R).card) l atTop)
    (hw : ∀ a, Tendsto (fun R => ((B a R).card : ℝ) * r R ^ 2) l (𝓝 (w a)))
    {U : ι → ℝ → ℝ} (hU : ∀ R, IsCentred ν (U R)) (hUlim : Tendsto (fun R => ∫ x, (U R x - x) ^ 2 ∂ν) l (𝓝 0))
    {Φ : (α → ℝ) → ℝ} (hΦ : Continuous Φ) {M : ℝ} (hM : ∀ y, |Φ y| ≤ M) :
    Tendsto (fun R => ∫ g : Site → ℝ, Φ (fun a => r R * ∑ i ∈ B a R, U R (g i)) ∂fieldLaw ν) l
      (𝓝 (∫ y, Φ y ∂Measure.pi fun a => gaussianReal 0 (w a))) := by
  have hUm : ∀ R, Measurable (U R) := fun R => (hU R).measurable
  have hmeas : ∀ R a, Measurable fun g : Site → ℝ => r R * ∑ i ∈ B a R, U R (g i) := fun R a => by fun_prop
  set P : ι → α → ProbabilityMeasure ℝ := fun R a =>
    ⟨(fieldLaw ν).map fun g => r R * ∑ i ∈ B a R, U R (g i), inferInstance⟩ with hP
  set G : α → ProbabilityMeasure ℝ := fun a => ⟨gaussianReal 0 (w a), inferInstance⟩ with hG
  have hone : Tendsto P l (𝓝 G) := tendsto_pi_nhds.mpr fun a => by
    have h := (tendsto_sum_functions h0 h1 h2 (hcard a) (hw a) hU hUlim).tendsto
    simpa only [Measure.map_id] using h
  have hpi := (ProbabilityMeasure.continuous_pi.tendsto G).comp hone
  let Ψ : BoundedContinuousFunction (α → ℝ) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup Φ hΦ M hM
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpi) Ψ
  refine h.congr fun R => ?_
  have hlaw : ((ProbabilityMeasure.pi (P R) : ProbabilityMeasure (α → ℝ)) : Measure (α → ℝ))
      = (fieldLaw ν).map fun g a => r R * ∑ i ∈ B a R, U R (g i) := by
    rw [ProbabilityMeasure.toMeasure_pi]
    exact ((iIndepFun_iff_map_fun_eq_pi_map fun a => (hmeas R a).aemeasurable).mp
      (iIndepFun_blocks ν (hUm R) (hB R) (r R))).symm
  simp only [Function.comp_apply]
  rw [hlaw, integral_map (measurable_pi_iff.mpr (hmeas R)).aemeasurable Ψ.continuous.aestronglyMeasurable]
  rfl

end RandomFieldIsing
