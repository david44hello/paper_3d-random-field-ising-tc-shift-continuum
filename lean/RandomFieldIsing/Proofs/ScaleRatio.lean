-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inversion of the crossover scale

The calibration need not be monotone. For every fixed mesh ratio `k > 1`,
regular variation makes it eventually decreasing along geometric grids,
while monotonicity of the normalizer controls the cost between grid points.
The mesh ratio can then be chosen arbitrarily close to one.
-/

public section
namespace RandomFieldIsing
open Real Filter
open scoped Topology

private noncomputable def calibration (s : ℝ → ℝ) (x : ℝ) := x ^ ((3 : ℝ) / 2) / s x

private theorem calibration_pos {s : ℝ → ℝ} (hp : ∀ x, 1 ≤ x → 0 < s x)
    {x : ℝ} (hx : 1 ≤ x) : 0 < calibration s x :=
  div_pos (rpow_pos_of_pos (by linarith) _) (hp x hx)

private theorem calibration_ratio {s : ℝ → ℝ} {Δ : ℝ}
    (_hp : ∀ x, 1 ≤ x → 0 < s x)
    (hrv : ∀ a : ℝ, 0 < a → Tendsto (fun x => s (a * x) / s x) atTop (𝓝 (a ^ (3 - Δ))))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => calibration s (a * x) / calibration s x) atTop
      (𝓝 (a ^ (Δ - 3 / 2))) := by
  have heq : Δ - 3 / 2 = 3 / 2 - (3 - Δ) := by ring
  rw [heq, rpow_sub ha]
  refine (tendsto_const_nhds.div (hrv a ha) (rpow_pos_of_pos ha _).ne').congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  unfold calibration
  rw [mul_rpow ha.le hx0.le]
  have hpow := rpow_pos_of_pos hx0 (3 / 2 : ℝ)
  rw [div_div_div_comm, mul_div_cancel_right₀ _ hpow.ne']
  rfl

private theorem calibration_mesh {s : ℝ → ℝ} {Δ k : ℝ} (hΔ : Δ < 3 / 2)
    (hp : ∀ x, 1 ≤ x → 0 < s x) (hm : MonotoneOn s (Set.Ici 1))
    (hrv : ∀ a : ℝ, 0 < a → Tendsto (fun x => s (a * x) / s x) atTop (𝓝 (a ^ (3 - Δ))))
    (hk : 1 < k) :
    ∀ᶠ x in atTop, ∀ y : ℝ, x ≤ y →
      calibration s y ≤ k ^ ((3 : ℝ) / 2) * calibration s x := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hstep : ∀ᶠ t in atTop, calibration s (k * t) ≤ calibration s t := by
    have ht := (calibration_ratio hp hrv hk0).eventually
      (gt_mem_nhds (rpow_lt_one_of_one_lt_of_neg hk (sub_neg.mpr hΔ)))
    filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with t hratio h1
    exact ((div_lt_one (calibration_pos hp h1)).mp hratio).le
  obtain ⟨X, hX⟩ := eventually_atTop.1 hstep
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℝ)] with x hxX hx y hxy
  have hx0 : 0 < x := by linarith
  have hg (n : ℕ) : x ≤ k ^ n * x := le_mul_of_one_le_left hx0.le (one_le_pow₀ hk.le)
  have hgrid (n : ℕ) : calibration s (k ^ n * x) ≤ calibration s x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hX _ (hxX.trans (hg n))).trans ih
  obtain ⟨n, hnl, hnu⟩ := exists_nat_pow_near ((one_le_div hx0).2 hxy) hk
  have hyl := (le_div_iff₀ hx0).mp hnl
  have hyu := (div_lt_iff₀ hx0).mp hnu
  rw [pow_succ', mul_assoc] at hyu
  have h1 := hx.trans (hg n)
  calc
    calibration s y ≤ (k * (k ^ n * x)) ^ ((3 : ℝ) / 2) / s (k ^ n * x) :=
      div_le_div₀ (by positivity) (rpow_le_rpow (hx0.le.trans hxy) hyu.le (by norm_num))
        (hp _ h1) (hm h1 (hx.trans hxy) hyl)
    _ = k ^ ((3 : ℝ) / 2) * calibration s (k ^ n * x) := by
      rw [mul_rpow hk0.le (hx0.le.trans (hg n)), mul_div_assoc]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (hgrid n) (rpow_nonneg hk0.le _)

/-- For an arbitrarily small multiplicative margin, a sufficiently fine geometric
mesh ensures that the calibration can increase by at most that margin. -/
private theorem fine_mesh {a b : ℝ} (hab : a < b) :
    ∃ k : ℝ, 1 < k ∧ k ^ ((3 : ℝ) / 2) * a < b := by
  have hc : Continuous (fun k : ℝ => k ^ ((3 : ℝ) / 2) * a) :=
    (continuous_id'.rpow_const (fun _ => Or.inr (by norm_num))).mul continuous_const
  have ht : Tendsto (fun k : ℝ => k ^ ((3 : ℝ) / 2) * a) (𝓝[>] 1) (𝓝 a) := by
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have he : ∀ᶠ k in 𝓝[>] (1 : ℝ), 1 < k := self_mem_nhdsWithin
  exact (he.and (ht.eventually (gt_mem_nhds hab))).exists

theorem eq_27_scale_ratio_proof {s Rof : ℝ → ℝ} {Δ : ℝ} (hΔ2 : Δ < 3 / 4)
    (hs_pos : ∀ R, 1 ≤ R → 0 < s R) (hs_mono : MonotoneOn s (Set.Ici 1))
    (hrv : ∀ a : ℝ, 0 < a → Tendsto (fun R => s (a * R) / s R) atTop (𝓝 (a ^ (3 - Δ))))
    (hR_lim : Tendsto Rof (𝓝[>] 0) atTop)
    (hR_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ Rof ε ∧ ε = Rof ε ^ ((3 : ℝ) / 2) / s (Rof ε))
    (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun ε => Rof (lam * ε) / Rof ε) (𝓝[>] 0) (𝓝 (lam ^ (-2 / (3 - 2 * Δ)))) ∧
      Tendsto (fun ε => (Rof (lam * ε) ^ 3 / s (Rof (lam * ε))) / (Rof ε ^ 3 / s (Rof ε)))
        (𝓝[>] 0) (𝓝 (lam ^ (-2 * Δ / (3 - 2 * Δ)))) := by
  have hlam0 : Tendsto (fun ε : ℝ => lam * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hid.const_mul lam
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hlam hε
  have hboth : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ Rof ε ∧ 1 ≤ Rof (lam * ε) ∧
      calibration s (Rof (lam * ε)) = lam * calibration s (Rof ε) := by
    filter_upwards [hR_eq, hlam0.eventually hR_eq] with ε h h'
    exact ⟨h.1, h'.1, h'.2.symm.trans (congrArg (lam * ·) h.2)⟩
  let z : ℝ := lam ^ (-2 / (3 - 2 * Δ))
  have hz : 0 < z := rpow_pos_of_pos hlam _
  have hD : Δ < 3 / 2 := by linarith
  have hzpow : z ^ (Δ - 3 / 2) = lam := by
    have he : -2 / (3 - 2 * Δ) * (Δ - 3 / 2) = 1 := by
      have : 0 < 3 - 2 * Δ := by linarith
      field_simp
      ring
    unfold z
    rw [← rpow_mul hlam.le, he, rpow_one]
  have hscale : Tendsto (fun ε => Rof (lam * ε) / Rof ε) (𝓝[>] 0) (𝓝 z) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      by_cases ha0 : 0 < a
      · have halt : lam < a ^ (Δ - 3 / 2) := hzpow ▸
          rpow_lt_rpow_of_neg ha0 ha (sub_neg.mpr hD)
        obtain ⟨k, hk, hklt⟩ := fine_mesh halt
        have hlim := ((calibration_ratio hs_pos hrv ha0).comp hR_lim).eventually
          (lt_mem_nhds hklt)
        have hmesh := (hR_lim.comp hlam0).eventually
          (calibration_mesh hD hs_pos hs_mono hrv hk)
        filter_upwards [hboth, hlim, hmesh] with ε h hlt hm
        rw [lt_div_iff₀ (zero_lt_one.trans_le h.1)]
        by_contra! hle
        have hbad := hm (a * Rof ε) hle
        simp only [Function.comp_apply] at hbad hlt
        rw [h.2.2, ← mul_assoc] at hbad
        exact (not_lt_of_ge hbad) ((lt_div_iff₀ (calibration_pos hs_pos h.1)).mp hlt)
      · filter_upwards [hboth] with ε h
        exact lt_of_le_of_lt (le_of_not_gt ha0)
          (div_pos (zero_lt_one.trans_le h.2.1) (zero_lt_one.trans_le h.1))
    · intro a ha
      have ha0 := hz.trans ha
      have halt : a ^ (Δ - 3 / 2) < lam :=
        (rpow_lt_rpow_of_neg hz ha (sub_neg.mpr hD)).trans_eq hzpow
      obtain ⟨k, hk, hklt⟩ := fine_mesh halt
      have hlim := (((calibration_ratio hs_pos hrv ha0).comp hR_lim).const_mul
        (k ^ ((3 : ℝ) / 2))).eventually (gt_mem_nhds hklt)
      have hmesh := (hR_lim.const_mul_atTop ha0).eventually
        (calibration_mesh hD hs_pos hs_mono hrv hk)
      filter_upwards [hboth, hlim, hmesh] with ε h hlt hm
      rw [div_lt_iff₀ (zero_lt_one.trans_le h.1)]
      by_contra! hle
      have hbad := hm (Rof (lam * ε)) hle
      rw [h.2.2] at hbad
      change k ^ ((3 : ℝ) / 2) * (calibration s (a * Rof ε) / calibration s (Rof ε)) < lam at hlt
      rw [← mul_div_assoc, div_lt_iff₀ (calibration_pos hs_pos h.1)] at hlt
      exact (not_lt_of_ge hbad) hlt
  refine ⟨hscale, ?_⟩
  have heq : lam * z ^ ((3 : ℝ) / 2) = lam ^ (-2 * Δ / (3 - 2 * Δ)) := by
    have : 0 < 3 - 2 * Δ := by linarith
    unfold z
    rw [← rpow_mul hlam.le]
    nth_rw 1 [← Real.rpow_one lam]
    rw [← rpow_add hlam]
    congr 1
    field_simp
    ring
  rw [← heq]
  refine ((hscale.rpow_const (p := (3 : ℝ) / 2) (Or.inl hz.ne')).const_mul lam).congr' ?_
  have hb (x : ℝ) (hx : 1 ≤ x) :
      x ^ 3 / s x = calibration s x * x ^ ((3 : ℝ) / 2) := by
    unfold calibration
    rw [div_mul_eq_mul_div, ← rpow_add (zero_lt_one.trans_le hx)]
    norm_num
  filter_upwards [hboth] with ε h
  rw [hb _ h.2.1, hb _ h.1, h.2.2, Real.div_rpow (zero_le_one.trans h.2.1) (zero_le_one.trans h.1)]
  have hpos := calibration_pos hs_pos h.1
  field_simp



end RandomFieldIsing
