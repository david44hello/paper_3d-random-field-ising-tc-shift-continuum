-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt

/-!
# Real-analysis deductions

Elementary real-variable facts used by the random-field Ising argument: the two-spin table and
its log cross ratio, a Lipschitz bound for the log odds `log((1+ρ)/(1-ρ))` away from `ρ = 1`,
a first-exit comparison argument, the second-order bound for `-log(1-x) - x`, a power integral,
the sub-Gaussian bound from a second-derivative bound, the limit of a correlation-length ratio,
and the lower bound for a variance from a squared inequality.
-/

@[expose] public section

namespace RandomFieldIsing

open Filter Topology Real

/-! ## The two-spin table -/

/-- `tanh J (e^J + e^{-J}) = e^J - e^{-J}`. -/
theorem realanalysis_tanh_mul (J : ℝ) :
    Real.tanh J * (Real.exp J + Real.exp (-J)) = Real.exp J - Real.exp (-J) := by
  have h1 := Real.exp_pos J
  have h2 := Real.exp_pos (-J)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp

/-- For the two-spin table `p(x,y) = exp(Jxy + vx + wy)`: the log cross ratio is `4J`, the
correlation at zero fields is `tanh J`, and `tanh J ≤ ρ < 1` gives
`4J ≤ 2 log((1+ρ)/(1-ρ))`. -/
theorem lemma_3_2_ghost_table_proof (J v w : ℝ) :
    Real.log (Real.exp (J + v + w) * Real.exp (J - v - w) /
        (Real.exp (-J + v - w) * Real.exp (-J - v + w))) = 4 * J ∧
      (Real.exp J + Real.exp J - Real.exp (-J) - Real.exp (-J)) /
          (Real.exp J + Real.exp J + Real.exp (-J) + Real.exp (-J)) = Real.tanh J ∧
      ∀ ρ : ℝ, 0 ≤ J → Real.tanh J ≤ ρ → ρ < 1 →
        4 * J ≤ 2 * Real.log ((1 + ρ) / (1 - ρ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.log_exp]
    ring
  · have h1 := Real.exp_pos J
    have h2 := Real.exp_pos (-J)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
    ring
  · intro ρ _ hρ hρ1
    have key : Real.exp J - Real.exp (-J) ≤ ρ * (Real.exp J + Real.exp (-J)) := by
      rw [← realanalysis_tanh_mul J]
      exact mul_le_mul_of_nonneg_right hρ (by positivity)
    have h1ρ : 0 < 1 - ρ := by linarith
    have hprod : Real.exp J * Real.exp (-J) = 1 := by
      rw [← Real.exp_add]
      simp
    have hsq : Real.exp (2 * J) = Real.exp J * Real.exp J := by
      rw [← Real.exp_add]
      ring_nf
    have hexp : Real.exp (2 * J) ≤ (1 + ρ) / (1 - ρ) := by
      rw [le_div_iff₀ h1ρ, hsq]
      nlinarith [mul_le_mul_of_nonneg_left key (Real.exp_pos J).le]
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    linarith

/-! ## Log odds away from one -/

/-- If `0 ≤ ρ₀ ≤ 1 - η` and `0 ≤ ρ_s - ρ₀ ≤ η/2`, the log odds change by at most
`(4/η)(ρ_s - ρ₀)`. -/
theorem eq_19_log_odds_change_proof {η : ℝ} (hη0 : 0 < η) :
    ∃ C > 0, ∀ ρ₀ ρs : ℝ, 0 ≤ ρ₀ → ρ₀ ≤ 1 - η → ρ₀ ≤ ρs → ρs - ρ₀ ≤ η / 2 →
      |Real.log ((1 + ρs) / (1 - ρs)) - Real.log ((1 + ρ₀) / (1 - ρ₀))| ≤ C * (ρs - ρ₀) := by
  refine ⟨4 / η, by positivity, ?_⟩
  intro ρ₀ ρs h0 h1 h2 h3
  have hs1 : η / 2 ≤ 1 - ρs := by linarith
  have hs1' : 0 < 1 - ρs := by linarith
  have h01 : 0 < 1 - ρ₀ := by linarith
  have hp0 : 1 ≤ 1 + ρ₀ := by linarith
  have hps : 0 < 1 + ρs := by linarith
  have hD : 0 ≤ ρs - ρ₀ := by linarith
  have hs1ne := hs1'.ne'
  have h01ne := h01.ne'
  have hp0ne : 1 + ρ₀ ≠ 0 := by linarith
  have hden : η / 2 ≤ (1 - ρs) * (1 + ρ₀) := by
    nlinarith [mul_le_mul_of_nonneg_left hp0 hs1'.le]
  have hdenpos : 0 < (1 - ρs) * (1 + ρ₀) := by linarith
  set X := (1 + ρs) / (1 - ρs) / ((1 + ρ₀) / (1 - ρ₀)) with hX
  have hXeq : X = 1 + 2 * (ρs - ρ₀) / ((1 - ρs) * (1 + ρ₀)) := by
    rw [hX]
    field_simp
    ring
  have hdiff : Real.log ((1 + ρs) / (1 - ρs)) - Real.log ((1 + ρ₀) / (1 - ρ₀)) = Real.log X := by
    rw [hX, Real.log_div (div_pos hps hs1').ne' (div_pos (by linarith) h01).ne']
  have hfrac_le : 2 * (ρs - ρ₀) / ((1 - ρs) * (1 + ρ₀)) ≤ 4 / η * (ρs - ρ₀) := by
    rw [div_le_iff₀ hdenpos]
    calc 2 * (ρs - ρ₀) = 4 / η * (ρs - ρ₀) * (η / 2) := by
          field_simp
          ring
      _ ≤ 4 / η * (ρs - ρ₀) * ((1 - ρs) * (1 + ρ₀)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hfrac_nonneg : 0 ≤ 2 * (ρs - ρ₀) / ((1 - ρs) * (1 + ρ₀)) :=
    div_nonneg (by linarith) hdenpos.le
  have hX1 : 1 ≤ X := by rw [hXeq]; linarith
  rw [hdiff, abs_of_nonneg (Real.log_nonneg hX1)]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < X by linarith)
  linarith

/-! ## A first-exit argument -/

/-- If `f(0) = 0`, the right derivative of `f` is at most `K` wherever `f ≤ B`, and `K S < B`,
then `f(s) ≤ K s` on `[0, S]`. -/
theorem first_exit_proof {f f' : ℝ → ℝ} {S B K : ℝ} (hK : 0 ≤ K) (hKS : K * S < B)
    (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Ico 0 S, HasDerivWithinAt f (f' s) (Set.Ici s) s)
    (hbound : ∀ s ∈ Set.Ico 0 S, f s ≤ B → f' s ≤ K) :
    ∀ s ∈ Set.Icc 0 S, f s ≤ K * s := by
  intro s hs
  have hS : 0 ≤ S := hs.1.trans hs.2
  have hS1 : 0 < 1 + S := by linarith
  have hε₀pos : 0 < (B - K * S) / (1 + S) := div_pos (by linarith) hS1
  have key : ∀ ε ∈ Set.Ioo (0 : ℝ) ((B - K * S) / (1 + S)), f s ≤ K * s + ε * (1 + s) := by
    rintro ε ⟨hε0, hε1⟩
    have hεS : ε * (1 + S) < B - K * S := by
      rwa [lt_div_iff₀ hS1] at hε1
    have hB : ∀ x, HasDerivAt (fun x => K * x + ε * (1 + x)) (K + ε) x := by
      intro x
      have := ((hasDerivAt_id x).const_mul K).fun_add
        (((hasDerivAt_id x).const_add 1).const_mul ε)
      simpa using this
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := S)
      (B := fun x => K * x + ε * (1 + x)) (B' := fun _ => K + ε) hcont hderiv ?_ hB ?_ hs
    · simp only [hf0]
      nlinarith
    · intro x hx hfx
      have hfB : f x ≤ B := by
        rw [hfx]
        nlinarith [hx.1, hx.2.le]
      have := hbound x hx hfB
      linarith
  have ht : Tendsto (fun ε => K * s + ε * (1 + s)) (𝓝[>] 0) (𝓝 (K * s + 0 * (1 + s))) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (1 + s)).const_add (K * s)
  rw [zero_mul, add_zero] at ht
  exact ge_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀pos) key)

/-! ## The second-order bound for `-log(1-x) - x` -/

/-- For `0 ≤ x ≤ a < 1`, `0 ≤ -log(1-x) - x ≤ x²/(1-a)`. -/
theorem eq_44_log_taylor_proof {a : ℝ} (ha1 : a < 1) :
    ∃ C : ℝ, ∀ x ∈ Set.Icc 0 a, 0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ C * x ^ 2 := by
  refine ⟨1 / (1 - a), ?_⟩
  rintro x ⟨hx0, hxa⟩
  have h1x : 0 < 1 - x := by linarith
  have h1a : 0 < 1 - a := by linarith
  constructor
  · have := Real.log_le_sub_one_of_pos h1x
    linarith
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at h
    have h1xne := h1x.ne'
    have hid : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by
      field_simp
      ring
    have h2 : x ^ 2 / (1 - x) ≤ 1 / (1 - a) * x ^ 2 :=
      calc x ^ 2 / (1 - x) ≤ x ^ 2 / (1 - a) :=
            div_le_div_of_nonneg_left (sq_nonneg x) h1a (by linarith)
        _ = 1 / (1 - a) * x ^ 2 := by ring
    linarith

/-! ## A power integral -/

/-- `(q/2) ∫₀¹ s^{2Δ/(3-2Δ)} ds = (3-2Δ)/6 · q` for `Δ < 3/2`. -/
theorem thm_5_6_amplitude_integral_proof {Δ q : ℝ} (hΔ : Δ < 3 / 2) :
    q / 2 * ∫ s in (0 : ℝ)..1, s ^ (2 * Δ / (3 - 2 * Δ)) = (3 - 2 * Δ) / 6 * q := by
  have h3 : 0 < 3 - 2 * Δ := by linarith
  have h3ne := h3.ne'
  have he : -1 < 2 * Δ / (3 - 2 * Δ) := by
    rw [lt_div_iff₀ h3]
    linarith
  rw [integral_rpow (Or.inl he)]
  have he1 : 2 * Δ / (3 - 2 * Δ) + 1 = 3 / (3 - 2 * Δ) := by
    field_simp
    ring
  rw [he1, Real.one_rpow, Real.zero_rpow (div_pos (by norm_num) h3).ne']
  field_simp
  ring

/-! ## The sub-Gaussian bound -/

/-- `ψ(0) = ψ'(0) = 0` and `ψ'' ≤ C` give `ψ(u) ≤ C u²/2`. -/
theorem lemma_5_3_subgaussian_proof {ψ ψ' ψ'' : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ u, HasDerivAt ψ (ψ' u) u) (h2 : ∀ u, HasDerivAt ψ' (ψ'' u) u)
    (hbd : ∀ u, ψ'' u ≤ C) (h0 : ψ 0 = 0) (h0' : ψ' 0 = 0) :
    ∀ u, ψ u ≤ C / 2 * u ^ 2 := by
  have hk : Monotone (fun u => C * u - ψ' u) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun u => C - ψ'' u)
    · intro u
      simpa using ((hasDerivAt_id u).const_mul C).fun_sub (h2 u)
    · intro u
      simp only [Pi.zero_apply]
      linarith [hbd u]
  have hk0 : C * 0 - ψ' 0 = 0 := by rw [h0']; ring
  have hg : ∀ u, HasDerivAt (fun u => C / 2 * u ^ 2 - ψ u) (C * u - ψ' u) u := by
    intro u
    have := ((hasDerivAt_pow 2 u).const_mul (C / 2)).fun_sub (h1 u)
    convert this using 1
    simp only [Nat.cast_ofNat]
    ring
  intro u
  rcases le_total 0 u with hu | hu
  · have hmono : MonotoneOn (fun u => C / 2 * u ^ 2 - ψ u) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun u => C * u - ψ' u)
      · exact fun x _ => (hg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg x).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have := hk (le_of_lt hx)
        simp only at this ⊢
        linarith
    have := hmono (Set.mem_Ici.mpr le_rfl) (show u ∈ Set.Ici (0 : ℝ) from hu) hu
    simp only [h0] at this
    nlinarith
  · have hanti : AntitoneOn (fun u => C / 2 * u ^ 2 - ψ u) (Set.Iic 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) (f' := fun u => C * u - ψ' u)
      · exact fun x _ => (hg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg x).hasDerivWithinAt
      · intro x hx
        rw [interior_Iic] at hx
        have := hk (le_of_lt hx)
        simp only at this ⊢
        linarith
    have := hanti (show u ∈ Set.Iic (0 : ℝ) from hu) (Set.mem_Iic.mpr le_rfl) hu
    simp only [h0] at this
    nlinarith

/-! ## The correlation-length ratio -/

/-- If `ε² χ_R → A_χ > 0` and `ε² M_R / R² → A_M > 0`, then
`(M_R/(6 χ_R))^{1/2}/R → (A_M/(6 A_χ))^{1/2} > 0`. -/
theorem eq_33_correlation_length_proof {χ M ε : ℝ → ℝ} {Aχ AM : ℝ} (hAχ : 0 < Aχ)
    (hAM : 0 < AM)
    (hχ : Tendsto (fun R => ε R ^ 2 * χ R) atTop (𝓝 Aχ))
    (hM : Tendsto (fun R => ε R ^ 2 / R ^ 2 * M R) atTop (𝓝 AM)) :
    Tendsto (fun R => Real.sqrt (M R / (6 * χ R)) / R) atTop
        (𝓝 (Real.sqrt (AM / (6 * Aχ)))) ∧
      0 < Real.sqrt (AM / (6 * Aχ)) := by
  refine ⟨?_, Real.sqrt_pos.mpr (by positivity)⟩
  have hlim : Tendsto (fun R => Real.sqrt ((ε R ^ 2 / R ^ 2 * M R) / (6 * (ε R ^ 2 * χ R))))
      atTop (𝓝 (Real.sqrt (AM / (6 * Aχ)))) :=
    (hM.div (hχ.const_mul 6) (by positivity)).sqrt
  refine hlim.congr' ?_
  have hpos : ∀ᶠ R in atTop, 0 < ε R ^ 2 * χ R := hχ.eventually (lt_mem_nhds hAχ)
  filter_upwards [hpos, eventually_gt_atTop 0] with R hR hR0
  have hε : ε R ≠ 0 := by
    rintro h
    simp [h] at hR
  have hχ0 : χ R ≠ 0 := by
    rintro h
    simp [h] at hR
  have hR0' := hR0.ne'
  have hsq : Real.sqrt (M R / (6 * χ R)) / R = Real.sqrt (M R / (6 * χ R) / R ^ 2) := by
    rw [Real.sqrt_div' _ (sq_nonneg R), Real.sqrt_sq hR0.le]
  rw [hsq]
  congr 1
  field_simp

/-! ## A variance lower bound -/

/-- From `c ε n √A 𝔼C ≤ C √(n Var)`, `c₀ ≤ ε² χ ≤ ε² C₂ n A` and `c₃ ≤ 𝔼C`, the variance is at
least `(c c₃)² c₀ / (C² C₂)`. -/
theorem lemma_2_3_variance_lower_proof {ε n A χ ECov Var c C c₀ C₂ c₃ : ℝ} (hε : 0 < ε)
    (hn : 0 < n) (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) (hVar : 0 ≤ Var)
    (hmain : c * ε * n * Real.sqrt A * ECov ≤ C * Real.sqrt (n * Var))
    (hχ : c₀ ≤ ε ^ 2 * χ) (hC₂ : 0 < C₂) (hχup : χ ≤ C₂ * n * A)
    (hc₃ : 0 < c₃) (hcov : c₃ ≤ ECov) :
    (c * c₃) ^ 2 * c₀ / (C ^ 2 * C₂) ≤ Var := by
  have hE : 0 < ECov := hc₃.trans_le hcov
  have hL : 0 ≤ c * ε * n * Real.sqrt A * ECov := by positivity
  have hsq := pow_le_pow_left₀ hL hmain 2
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hsqV : Real.sqrt (n * Var) ^ 2 = n * Var := Real.sq_sqrt (by positivity)
  have hexp1 : (c * ε * n * Real.sqrt A * ECov) ^ 2 =
      n * (c ^ 2 * ε ^ 2 * n * A * ECov ^ 2) := by
    rw [show (c * ε * n * Real.sqrt A * ECov) ^ 2 =
        c ^ 2 * ε ^ 2 * n ^ 2 * Real.sqrt A ^ 2 * ECov ^ 2 by ring, hsqA]
    ring
  have hexp2 : (C * Real.sqrt (n * Var)) ^ 2 = n * (C ^ 2 * Var) := by
    rw [mul_pow, hsqV]
    ring
  rw [hexp1, hexp2] at hsq
  have h1 : c ^ 2 * ε ^ 2 * n * A * ECov ^ 2 ≤ C ^ 2 * Var := le_of_mul_le_mul_left hsq hn
  have h2 : c₀ ≤ C₂ * (ε ^ 2 * n * A) :=
    calc c₀ ≤ ε ^ 2 * χ := hχ
      _ ≤ ε ^ 2 * (C₂ * n * A) := mul_le_mul_of_nonneg_left hχup (sq_nonneg ε)
      _ = C₂ * (ε ^ 2 * n * A) := by ring
  have h3 : c₃ ^ 2 ≤ ECov ^ 2 := pow_le_pow_left₀ hc₃.le hcov 2
  rw [div_le_iff₀ (by positivity)]
  calc (c * c₃) ^ 2 * c₀ ≤ (c * c₃) ^ 2 * (C₂ * (ε ^ 2 * n * A)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = c ^ 2 * c₃ ^ 2 * (C₂ * (ε ^ 2 * n * A)) := by ring
    _ ≤ c ^ 2 * ECov ^ 2 * (C₂ * (ε ^ 2 * n * A)) := by gcongr
    _ = C₂ * (c ^ 2 * ε ^ 2 * n * A * ECov ^ 2) := by ring
    _ ≤ C₂ * (C ^ 2 * Var) := mul_le_mul_of_nonneg_left h1 hC₂.le
    _ = Var * (C ^ 2 * C₂) := by ring

end RandomFieldIsing
