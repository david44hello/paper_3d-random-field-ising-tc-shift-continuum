-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import RandomFieldIsing.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The choice of scales: elementary real-analysis estimates

* The coefficient `L² A_L / √χ_L` tends to zero when `χ_L ≥ c L³ A_L` and `A_L ≤ C L^{-p}`,
  `p > 1`.
* With `L = K R` and `d = R K^{-γ}`, power-law scale bounds give
  `(d/L)(χ_R/χ_d)√(χ_L/χ_R) ≤ C' K^{-(p-1)/2 + γ(2-p)}`.
* For `1 < p < 3/2` the exponents can be chosen negative.
* Summing the squares of a pair function bounded by `C A_{1 ∨ |x|_∞}` over the cube `Q_d`
  gives `C' d³ A_d²` when `2p < 3` (product of one-dimensional sums, Bernoulli's inequality).
* `R³ (b_R²/R³)² → 0` when `b_R² ≤ C R^p` with `p < 3/2`.
-/

@[expose] public section

namespace RandomFieldIsing

open Finset Filter Topology Real

/-! ## The coefficient tends to zero -/

/-- The coefficient `L² A_L / √χ_L = O(√(L A_L))` tends to zero, given `χ_L ≥ c L³ A_L` and
`A_L ≤ C L^{-p}` with `p > 1`. -/
theorem coefficient_tendsto_zero_proof {A χ : ℕ → ℝ} {c C p : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hA : ∀ L : ℕ, 1 ≤ L → 0 < A L) (hχ : ∀ L : ℕ, 1 ≤ L → c * (L : ℝ) ^ 3 * A L ≤ χ L)
    (hAup : ∀ L : ℕ, 1 ≤ L → A L ≤ C * (L : ℝ) ^ (-p)) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ 2 * A L / Real.sqrt (χ L)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun L : ℕ => Real.sqrt (C / c * (L : ℝ) ^ (-(p - 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => (L : ℝ) ^ (-(p - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have h2 := (h1.const_mul (C / c)).sqrt
    simpa using h2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have := hA L hL
    positivity
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hAL := hA L hL
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hχpos : 0 < χ L := lt_of_lt_of_le (by positivity) (hχ L hL)
    have hnum : 0 ≤ (L : ℝ) ^ 2 * A L := by positivity
    rw [← Real.sqrt_sq hnum, ← Real.sqrt_div' _ hχpos.le]
    apply Real.sqrt_le_sqrt
    calc ((L : ℝ) ^ 2 * A L) ^ 2 / χ L ≤ ((L : ℝ) ^ 2 * A L) ^ 2 / (c * (L : ℝ) ^ 3 * A L) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hχ L hL)
      _ = (L : ℝ) * A L / c := by field_simp
      _ ≤ (L : ℝ) * (C * (L : ℝ) ^ (-p)) / c := by gcongr; exact hAup L hL
      _ = C / c * (L : ℝ) ^ (-(p - 1)) := by
          rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add hL0, Real.rpow_one]
          ring

/-! ## The first term of the scale bound -/

/-- The algebraic core of the first-term bound, with `R = d k` (`k = K^γ`). -/
theorem scales_first_term_aux {A χ : ℝ → ℝ} {c c₂ C₂ p : ℝ} (hc : 0 < c) (hc₂ : 0 < c₂)
    (hC₂ : 0 < C₂) (hA : ∀ r, 1 ≤ r → 0 < A r)
    (hratio : ∀ d L, 1 ≤ d → d ≤ L → c * (L / d) ^ p ≤ A d / A L)
    (hχ : ∀ r, 1 ≤ r → c₂ * r ^ 3 * A r ≤ χ r ∧ χ r ≤ C₂ * r ^ 3 * A r)
    {K k d R : ℝ} (hK : 1 ≤ K) (hk : 1 ≤ k) (hd : 1 ≤ d) (hR : R = d * k) :
    χ R / χ d ≤ C₂ / (c₂ * c) * k ^ (3 - p) ∧
      χ (K * R) / χ R ≤ C₂ / (c₂ * c) * K ^ (3 - p) := by
  have hk0 : 0 < k := by linarith
  have hK0 : 0 < K := by linarith
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith
  have hdR : d ≤ R := by rw [hR]; nlinarith
  have hRL : R ≤ K * R := by nlinarith
  have hL1 : 1 ≤ K * R := le_trans hR1 hRL
  have hAd := hA d hd
  have hAR := hA R hR1
  have hAL := hA (K * R) hL1
  have r1 : c * k ^ p * A R ≤ A d := by
    have := hratio d R hd hdR
    rwa [show R / d = k by rw [hR]; field_simp, le_div_iff₀ hAR] at this
  have r2 : c * K ^ p * A (K * R) ≤ A R := by
    have := hratio R (K * R) hR1 hRL
    rwa [show K * R / R = K by field_simp, le_div_iff₀ hAL] at this
  obtain ⟨χd_lo, -⟩ := hχ d hd
  obtain ⟨χR_lo, χR_hi⟩ := hχ R hR1
  obtain ⟨-, χL_hi⟩ := hχ (K * R) hL1
  have hχd : 0 < χ d := lt_of_lt_of_le (by positivity) χd_lo
  have hχR : 0 < χ R := lt_of_lt_of_le (by positivity) χR_lo
  have hk3 : k ^ (3 - p) * k ^ p = k ^ 3 := by
    rw [← Real.rpow_add hk0, sub_add_cancel, Real.rpow_ofNat]
  have hK3 : K ^ (3 - p) * K ^ p = K ^ 3 := by
    rw [← Real.rpow_add hK0, sub_add_cancel, Real.rpow_ofNat]
  have hkp : 0 < k ^ (3 - p) := Real.rpow_pos_of_pos hk0 _
  have hKp : 0 < K ^ (3 - p) := Real.rpow_pos_of_pos hK0 _
  constructor
  · rw [div_le_iff₀ hχd]
    calc χ R ≤ C₂ * R ^ 3 * A R := χR_hi
      _ = C₂ / (c₂ * c) * k ^ (3 - p) * (c₂ * d ^ 3 * (c * k ^ p * A R)) := by
          rw [hR]
          field_simp
          rw [← hk3]
          ring
      _ ≤ C₂ / (c₂ * c) * k ^ (3 - p) * (c₂ * d ^ 3 * A d) := by gcongr
      _ ≤ C₂ / (c₂ * c) * k ^ (3 - p) * χ d := by gcongr
  · rw [div_le_iff₀ hχR]
    calc χ (K * R) ≤ C₂ * (K * R) ^ 3 * A (K * R) := χL_hi
      _ = C₂ / (c₂ * c) * K ^ (3 - p) * (c₂ * R ^ 3 * (c * K ^ p * A (K * R))) := by
          field_simp
          rw [← hK3]
      _ ≤ C₂ / (c₂ * c) * K ^ (3 - p) * (c₂ * R ^ 3 * A R) := by gcongr
      _ ≤ C₂ / (c₂ * c) * K ^ (3 - p) * χ R := by gcongr

/-- With `L = KR` and `d = R K^{-γ}`, the scale bounds `c (L/d)^p ≤ A_d / A_L` (`1 ≤ d ≤ L`)
and `χ_r ≍ r³ A_r` give `(d/L)(χ_R/χ_d)√(χ_L/χ_R) ≤ C' K^{-(p-1)/2 + γ(2-p)}`. -/
theorem eq_14_first_term_proof {A χ : ℝ → ℝ} {c c₂ C₂ p γ : ℝ} (hc : 0 < c) (hc₂ : 0 < c₂)
    (hC₂ : 0 < C₂) (hγ : 0 < γ) (hA : ∀ r, 1 ≤ r → 0 < A r)
    (hratio : ∀ d L, 1 ≤ d → d ≤ L → c * (L / d) ^ p ≤ A d / A L)
    (hχ : ∀ r, 1 ≤ r → c₂ * r ^ 3 * A r ≤ χ r ∧ χ r ≤ C₂ * r ^ 3 * A r) :
    ∃ C' > 0, ∀ K R : ℝ, 1 ≤ K → 1 ≤ R * K ^ (-γ) →
      (R * K ^ (-γ)) / (K * R) * (χ R / χ (R * K ^ (-γ))) * Real.sqrt (χ (K * R) / χ R) ≤
        C' * K ^ (-(p - 1) / 2 + γ * (2 - p)) := by
  have hMpos : 0 < C₂ / (c₂ * c) := by positivity
  refine ⟨C₂ / (c₂ * c) * Real.sqrt (C₂ / (c₂ * c)), by positivity, ?_⟩
  intro K R hK hd
  have hK0 : 0 < K := by linarith
  have hk1 : 1 ≤ K ^ γ := Real.one_le_rpow hK hγ.le
  have hk0 : 0 < K ^ γ := by linarith
  have hneg : K ^ (-γ) = (K ^ γ)⁻¹ := Real.rpow_neg hK0.le γ
  have hR : R = R * K ^ (-γ) * K ^ γ := by
    rw [hneg, mul_assoc, inv_mul_cancel₀ hk0.ne', mul_one]
  obtain ⟨b1, b2⟩ := scales_first_term_aux hc hc₂ hC₂ hA hratio hχ hK hk1 hd hR
  have hR0 : 0 < R := by
    have : 0 < R * K ^ (-γ) * K ^ γ := by positivity
    rwa [← hR] at this
  -- the three factors
  have f1 : R * K ^ (-γ) / (K * R) = K⁻¹ * (K ^ γ)⁻¹ := by
    rw [hneg]; field_simp
  have f3 : Real.sqrt (χ (K * R) / χ R) ≤
      Real.sqrt (C₂ / (c₂ * c)) * K ^ ((3 - p) / 2) := by
    calc Real.sqrt (χ (K * R) / χ R) ≤ Real.sqrt (C₂ / (c₂ * c) * K ^ (3 - p)) :=
          Real.sqrt_le_sqrt b2
      _ = Real.sqrt (C₂ / (c₂ * c)) * K ^ ((3 - p) / 2) := by
          rw [Real.sqrt_mul hMpos.le, Real.sqrt_eq_rpow (K ^ (3 - p)), ← Real.rpow_mul hK0.le]
          ring_nf
  have hexp : K ^ (-(p - 1) / 2 + γ * (2 - p)) =
      K⁻¹ * K ^ ((3 - p) / 2) * ((K ^ γ)⁻¹ * (K ^ γ) ^ (3 - p)) := by
    rw [← Real.rpow_mul hK0.le, ← Real.rpow_neg hK0.le, ← Real.rpow_neg_one K,
      ← Real.rpow_add hK0, ← Real.rpow_add hK0, ← Real.rpow_add hK0]
    congr 1
    ring
  rw [f1, hexp]
  have hR1 : 1 ≤ R := by
    calc (1 : ℝ) ≤ R * K ^ (-γ) * K ^ γ := one_le_mul_of_one_le_of_one_le hd hk1
      _ = R := hR.symm
  have hχR0 : 0 < χ R := by
    have := hA R hR1
    exact lt_of_lt_of_le (by positivity) (hχ R hR1).1
  have hχd0 : 0 < χ (R * K ^ (-γ)) := by
    have := hA _ hd
    have : 0 < R * K ^ (-γ) := by linarith
    exact lt_of_lt_of_le (by positivity) (hχ _ hd).1
  have hχ0 : 0 ≤ χ R / χ (R * K ^ (-γ)) := div_nonneg hχR0.le hχd0.le
  calc K⁻¹ * (K ^ γ)⁻¹ * (χ R / χ (R * K ^ (-γ))) * Real.sqrt (χ (K * R) / χ R)
      ≤ K⁻¹ * (K ^ γ)⁻¹ * (C₂ / (c₂ * c) * (K ^ γ) ^ (3 - p)) *
          (Real.sqrt (C₂ / (c₂ * c)) * K ^ ((3 - p) / 2)) := by
        gcongr
    _ = C₂ / (c₂ * c) * Real.sqrt (C₂ / (c₂ * c)) *
          (K⁻¹ * K ^ ((3 - p) / 2) * ((K ^ γ)⁻¹ * (K ^ γ) ^ (3 - p))) := by ring

/-! ## The choice of the exponents -/

/-- For `1 < p < 3/2` one can choose `γ > 0` making `-(p-1)/2 + γ(2-p)` negative and then `J`
with `γ J > 2(1 + γ)`; both powers of `K` then tend to zero. -/
theorem eq_14_choice_proof {p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2) :
    ∃ γ > 0, ∃ J : ℕ, -(p - 1) / 2 + γ * (2 - p) < 0 ∧ 2 * (1 + γ) < γ * J ∧
      Tendsto (fun K : ℝ => K ^ (-(p - 1) / 2 + γ * (2 - p)) + K ^ (2 * (1 + γ) - γ * J))
        atTop (𝓝 0) := by
  have h2p : 0 < 2 - p := by linarith
  have hγ : 0 < (p - 1) / (4 * (2 - p)) := div_pos (by linarith) (by linarith)
  have hγ2 : (p - 1) / (4 * (2 - p)) * (2 - p) = (p - 1) / 4 := by
    field_simp
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * (1 + (p - 1) / (4 * (2 - p))) / ((p - 1) / (4 * (2 - p))))
  have hJ' : 2 * (1 + (p - 1) / (4 * (2 - p))) < (p - 1) / (4 * (2 - p)) * J := by
    rw [div_lt_iff₀ hγ] at hJ
    linarith
  have he1 : -(p - 1) / 2 + (p - 1) / (4 * (2 - p)) * (2 - p) < 0 := by
    rw [hγ2]
    linarith
  refine ⟨(p - 1) / (4 * (2 - p)), hγ, J, he1, hJ', ?_⟩
  have t1 := tendsto_rpow_neg_atTop (neg_pos.mpr he1)
  have t2 := tendsto_rpow_neg_atTop (neg_pos.mpr (sub_neg.mpr hJ'))
  simp only [neg_neg] at t1 t2
  simpa using t1.add t2

/-! ## Sum of squares of the pair function over a cube -/

/-- Bernoulli step: for `0 < a ≤ 1` and `n ≥ 0`, `n^a + a (n+1)^(a-1) ≤ (n+1)^a`. -/
theorem scales_bernoulli_step {a n : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hn : 0 ≤ n) :
    n ^ a + a * (n + 1) ^ (a - 1) ≤ (n + 1) ^ a := by
  have hn1 : 0 < n + 1 := by linarith
  have hs : -1 ≤ -1 / (n + 1) := by
    rw [neg_div, neg_le_neg_iff, div_le_one hn1]
    linarith
  have hb := rpow_one_add_le_one_add_mul_self hs ha0.le ha1
  have e1 : 1 + -1 / (n + 1) = n / (n + 1) := by
    field_simp
    ring
  rw [e1, Real.div_rpow hn hn1.le] at hb
  have hpow : 0 < (n + 1) ^ a := Real.rpow_pos_of_pos hn1 a
  rw [div_le_iff₀ hpow] at hb
  rw [Real.rpow_sub_one hn1.ne']
  have e2 : (1 + a * (-1 / (n + 1))) * (n + 1) ^ a = (n + 1) ^ a - a * ((n + 1) ^ a / (n + 1)) := by
    field_simp
    ring
  linarith

/-- The one-dimensional sum `∑_{|j| ≤ d} max(1,|j|)^{-q} ≤ 1 + 2 d^{1-q}/(1-q)` for
`0 ≤ q < 1`. -/
theorem scales_sum_1d {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ) :
    ∑ j ∈ Finset.Icc (-(d : ℤ)) d, ((max 1 j.natAbs : ℕ) : ℝ) ^ (-q) ≤
      1 + 2 * ((d : ℝ) ^ (1 - q) / (1 - q)) := by
  have ha : 0 < 1 - q := by linarith
  induction d with
  | zero =>
    simp [Real.zero_rpow ha.ne']
  | succ n ih =>
    have hsplit : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hn1 : (-((n : ℤ) + 1)) ∉ insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n) := by
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn2 : ((n : ℤ) + 1) ∉ Finset.Icc (-(n : ℤ)) n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hn1, Finset.sum_insert hn2]
    have e1 : max 1 (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    have e2 : max 1 ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [e1, e2]
    have hb := scales_bernoulli_step ha (by linarith) (Nat.cast_nonneg (α := ℝ) n)
    rw [show 1 - q - 1 = -q by ring] at hb
    have key : (n : ℝ) ^ (1 - q) / (1 - q) + ((n : ℝ) + 1) ^ (-q) ≤
        ((n : ℝ) + 1) ^ (1 - q) / (1 - q) := by
      rw [div_add' _ _ _ ha.ne', div_le_div_iff_of_pos_right ha]
      linarith
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

/-- The three-dimensional sum of `max(1,|x|_∞)^{-3q}` over the cube is at most the cube of the
one-dimensional sum of `max(1,|j|)^{-q}`. -/
theorem scales_sum_3d {q : ℝ} (hq0 : 0 ≤ q) (d : ℕ) :
    ∑ x ∈ cube d, ((max 1 (supNorm x) : ℕ) : ℝ) ^ (-(3 * q)) ≤
      (∑ j ∈ Finset.Icc (-(d : ℤ)) d, ((max 1 j.natAbs : ℕ) : ℝ) ^ (-q)) ^ 3 := by
  have hprod : (∑ j ∈ Finset.Icc (-(d : ℤ)) d, ((max 1 j.natAbs : ℕ) : ℝ) ^ (-q)) ^ 3 =
      ∑ x ∈ cube d, ∏ i, ((max 1 (x i).natAbs : ℕ) : ℝ) ^ (-q) := by
    rw [cube, Finset.sum_pow']
  rw [hprod]
  apply Finset.sum_le_sum
  intro x _
  have hm1 : (1 : ℝ) ≤ ((max 1 (supNorm x) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hpow : ((max 1 (supNorm x) : ℕ) : ℝ) ^ (-(3 * q)) =
      ∏ _i : Fin 3, ((max 1 (supNorm x) : ℕ) : ℝ) ^ (-q) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  rw [hpow]
  apply Finset.prod_le_prod₀
  · intro i _
    positivity
  · intro i _
    apply Real.rpow_le_rpow_of_nonpos
    · exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (x i).natAbs)
    · have : (x i).natAbs ≤ supNorm x := by
        unfold supNorm
        exact Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
      exact_mod_cast max_le_max (le_refl 1) this
    · linarith

/-- A site of the cube `Q_d` has maximum norm at most `d`. -/
theorem scales_supNorm_le {d : ℕ} {x : Fin 3 → ℤ} (hx : x ∈ cube d) : supNorm x ≤ d := by
  unfold supNorm
  apply Finset.sup_le
  intro i _
  have := (Fintype.mem_piFinset.mp hx) i
  rw [Finset.mem_Icc] at this
  omega

/-- The pair bound `G(x) ≤ C A_{1 ∨ |x|_∞}` and the scale bound `A_d / A_L ≤ C (L/d)^p`
(`1 ≤ d ≤ L`) with `0 ≤ p` and `2p < 3` give `∑_{x ∈ Q_d} G(x)² ≤ C' d³ A_d²`. -/
theorem eq_2_sum_squares_proof {G : (Fin 3 → ℤ) → ℝ} {A : ℕ → ℝ} {C p : ℝ} (hp0 : 0 ≤ p)
    (hp : 2 * p < 3) (hA : ∀ n : ℕ, 1 ≤ n → 0 < A n) (hG0 : ∀ x, 0 ≤ G x)
    (hG : ∀ x, G x ≤ C * A (max 1 (supNorm x)))
    (hratio : ∀ d L : ℕ, 1 ≤ d → d ≤ L → A d / A L ≤ C * ((L : ℝ) / d) ^ p) :
    ∃ C' : ℝ, ∀ d : ℕ, 1 ≤ d → ∑ x ∈ cube d, G x ^ 2 ≤ C' * (d : ℝ) ^ 3 * A d ^ 2 := by
  set q : ℝ := 2 * p / 3 with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hqdef]; linarith
  have ha : 0 < 1 - q := by linarith
  have h3q : 3 * q = 2 * p := by rw [hqdef]; ring
  have hC : 0 ≤ C := by
    have h1 := hG0 0
    have h2 := hG 0
    have h3 := hA (max 1 (supNorm 0)) (le_max_left _ _)
    nlinarith
  refine ⟨C ^ 4 * (1 + 2 / (1 - q)) ^ 3, ?_⟩
  intro d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hAd := hA d hd
  -- pointwise bound
  have hpt : ∀ x ∈ cube d, G x ^ 2 ≤
      C ^ 4 * A d ^ 2 * (d : ℝ) ^ (2 * p) * ((max 1 (supNorm x) : ℕ) : ℝ) ^ (-(3 * q)) := by
    intro x hx
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = max 1 (supNorm x) := ⟨_, rfl⟩
    rw [← hm]
    have hGx0 := hG x
    rw [← hm] at hGx0
    have hm1 : 1 ≤ m := hm ▸ le_max_left _ _
    have hmd : m ≤ d := hm ▸ max_le hd (scales_supNorm_le hx)
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hAm := hA _ hm1
    have hr := hratio _ _ hm1 hmd
    rw [div_le_iff₀ hAd] at hr
    have hGx : G x ≤ C ^ 2 * ((d : ℝ) / (m : ℝ)) ^ p * A d := by
      calc G x ≤ C * A m := hGx0
        _ ≤ C * (C * ((d : ℝ) / (m : ℝ)) ^ p * A d) := by gcongr
        _ = C ^ 2 * ((d : ℝ) / (m : ℝ)) ^ p * A d := by ring
    have hsq := pow_le_pow_left₀ (hG0 x) hGx 2
    have hpow2 : (((d : ℝ) / (m : ℝ)) ^ p) ^ 2 = (d : ℝ) ^ (2 * p) * (m : ℝ) ^ (-(3 * q)) := by
      rw [← Real.rpow_natCast (((d : ℝ) / (m : ℝ)) ^ p) 2, ← Real.rpow_mul (by positivity),
        Real.div_rpow hd0.le hm0.le, h3q, Real.rpow_neg hm0.le, Nat.cast_ofNat, mul_comm p 2,
        div_eq_mul_inv]
    calc G x ^ 2 ≤ (C ^ 2 * ((d : ℝ) / (m : ℝ)) ^ p * A d) ^ 2 := hsq
      _ = C ^ 4 * A d ^ 2 * (((d : ℝ) / (m : ℝ)) ^ p) ^ 2 := by ring
      _ = C ^ 4 * A d ^ 2 * (d : ℝ) ^ (2 * p) * (m : ℝ) ^ (-(3 * q)) := by
          rw [hpow2]
          ring
  have h1d := scales_sum_1d hq0 hq1 d
  have h3d := scales_sum_3d hq0 d
  have hS0 : 0 ≤ ∑ j ∈ Finset.Icc (-(d : ℤ)) d, ((max 1 j.natAbs : ℕ) : ℝ) ^ (-q) :=
    Finset.sum_nonneg fun j _ => by positivity
  have hda : 1 ≤ (d : ℝ) ^ (1 - q) := Real.one_le_rpow hd1 ha.le
  have hS : ∑ j ∈ Finset.Icc (-(d : ℤ)) d, ((max 1 j.natAbs : ℕ) : ℝ) ^ (-q) ≤
      (1 + 2 / (1 - q)) * (d : ℝ) ^ (1 - q) := by
    have : 1 + 2 * ((d : ℝ) ^ (1 - q) / (1 - q)) ≤ (1 + 2 / (1 - q)) * (d : ℝ) ^ (1 - q) := by
      rw [add_mul, one_mul, mul_div_assoc', div_mul_eq_mul_div]
      linarith
    linarith
  have hS3 := pow_le_pow_left₀ hS0 hS 3
  have hdpow : (d : ℝ) ^ (2 * p) * ((d : ℝ) ^ (1 - q)) ^ 3 = (d : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((d : ℝ) ^ (1 - q)), ← Real.rpow_mul hd0.le, ← Real.rpow_add hd0,
      ← Real.rpow_natCast]
    congr 1
    push_cast
    rw [← h3q]
    ring
  calc ∑ x ∈ cube d, G x ^ 2
      ≤ ∑ x ∈ cube d, C ^ 4 * A d ^ 2 * (d : ℝ) ^ (2 * p) *
          ((max 1 (supNorm x) : ℕ) : ℝ) ^ (-(3 * q)) := Finset.sum_le_sum hpt
    _ = C ^ 4 * A d ^ 2 * (d : ℝ) ^ (2 * p) *
          ∑ x ∈ cube d, ((max 1 (supNorm x) : ℕ) : ℝ) ^ (-(3 * q)) := by
        rw [Finset.mul_sum]
    _ ≤ C ^ 4 * A d ^ 2 * (d : ℝ) ^ (2 * p) *
          ((1 + 2 / (1 - q)) * (d : ℝ) ^ (1 - q)) ^ 3 := by
        gcongr
        exact h3d.trans hS3
    _ = C ^ 4 * (1 + 2 / (1 - q)) ^ 3 * ((d : ℝ) ^ (2 * p) * ((d : ℝ) ^ (1 - q)) ^ 3) *
          A d ^ 2 := by ring
    _ = C ^ 4 * (1 + 2 / (1 - q)) ^ 3 * (d : ℝ) ^ 3 * A d ^ 2 := by rw [hdpow]

/-! ## The fourth power of the field strength is negligible -/

/-- `b_R² ≤ C R^p` with `p < 3/2` gives `R³ (b_R²/R³)² = b_R⁴ / R³ → 0`. -/
theorem eps_fourth_negligible_proof {b : ℝ → ℝ} {C p : ℝ} (hp : p < 3 / 2)
    (hb : ∀ᶠ R in atTop, b R ^ 2 ≤ C * R ^ p) :
    Tendsto (fun R => R ^ 3 * (b R ^ 2 / R ^ 3) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => C ^ 2 * R ^ (-(3 - 2 * p))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 3 - 2 * p)).const_mul (C ^ 2)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 0] with R hR
    positivity
  · filter_upwards [hb, eventually_gt_atTop 0] with R hbR hR
    have h0 : 0 ≤ b R ^ 2 := sq_nonneg _
    have hR3 : 0 < R ^ 3 := by positivity
    have e1 : R ^ 3 * (b R ^ 2 / R ^ 3) ^ 2 = (b R ^ 2) ^ 2 / R ^ 3 := by
      field_simp
    have e3 : R ^ (-(3 - 2 * p)) = R ^ p * R ^ p / R ^ 3 := by
      rw [show -(3 - 2 * p) = p + p - (3 : ℕ) by push_cast; ring, Real.rpow_sub hR,
        Real.rpow_add hR, Real.rpow_natCast]
    rw [e1, e3]
    have : (b R ^ 2) ^ 2 ≤ (C * R ^ p) ^ 2 := pow_le_pow_left₀ h0 hbR 2
    calc (b R ^ 2) ^ 2 / R ^ 3 ≤ (C * R ^ p) ^ 2 / R ^ 3 := by gcongr
      _ = C ^ 2 * (R ^ p * R ^ p / R ^ 3) := by ring

end RandomFieldIsing
