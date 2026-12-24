-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Kernel.Moment
public import RandomFieldIsing.Weak.Sums
public import RandomFieldIsing.Multilinear.Criterion

/-!
# The scaled pair correlation

With `b_R = R³ / s_R` the scaled pair correlation `b_R² G(x - y)` is at most a constant times
`1 + ((|x - y| + 1) / R)^(-q)` for some `q < 3 / 2`.  So its powers have bounded averages over the window up to a power
`p > 2`.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace RandomFieldIsing

/-- The scale `b_R` for the coupling `β`. -/
noncomputable def bOf (β R : ℝ) : ℝ := bScale (blockScale (stateCorr β)) R

theorem bOf_nonneg (β : ℝ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ bOf β R := div_nonneg (by positivity) (Real.sqrt_nonneg _)

variable {β : ℝ}

/-- `b_R² A_R` is bounded. -/
theorem exists_bOf_sq_mul_avg_le (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → bOf β R ^ 2 * avg β ⌊R⌋₊ ≤ C := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hpair hratio
  obtain ⟨c, hc, hscale⟩ := hA.exists_le_blockScale_sq hβ
  refine ⟨1 / c, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hL : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hav := avg_pos hβ hL
  have h1 := hscale R hR
  have hs : 0 < blockScale (stateCorr β) R ^ 2 := lt_of_lt_of_le (by positivity) h1
  rw [bOf, bScale, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ hs hc]
  calc (R ^ 3) ^ 2 * avg β ⌊R⌋₊ * c = c * (R ^ 6 * avg β ⌊R⌋₊) := by ring
    _ ≤ _ := by rw [one_mul]; exact h1

/-- The bound for the scaled pair correlation. -/
theorem exists_pairKernel_le (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    ∃ q C : ℝ, 0 < q ∧ q < 3 / 2 ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x y : Site,
      pairKernel β (bOf β R) x y ≤ C * (1 + ((‖x - y‖ + 1) / R) ^ (-q)) := by
  obtain ⟨ε, K, hA⟩ := exists_avgBounds hβ hpair hratio
  obtain ⟨ξ, C₁, hξ, hξ2, hC₁, hgrow⟩ := exists_strict_growth hβ hratio
  obtain ⟨C₂, hC₂, hb⟩ := exists_bOf_sq_mul_avg_le hβ hpair hratio
  have hK := hA.K_pos hβ
  have hK1 := hA.one_le
  set q : ℝ := 3 / 2 - ξ with hq
  have hq0 : 0 < q := by linarith
  refine ⟨q, K * (C₁ * 2 ^ q + K) * C₂, hq0, by linarith, by positivity, fun R hR x y => ?_⟩
  have hR0 : 0 < R := by linarith
  set l := ⌊R⌋₊ with hl
  have hl1 : 1 ≤ l := Nat.le_floor (by simpa using hR)
  have hlR : (l : ℝ) ≤ R := Nat.floor_le hR0.le
  have hAl := avg_pos hβ hl1
  -- the distance is a natural number
  obtain ⟨n, hn1, hG, hxn⟩ : ∃ n : ℕ, 1 ≤ n ∧ stateCorr β 2 ![x, y] ≤ K * avg β n ∧ ‖x - y‖ + 1 ≤ 2 * n := by
    rw [pair_eq_sub hβ]
    rcases eq_or_ne y x with h | h
    · refine ⟨1, le_rfl, ?_, by rw [h]; norm_num⟩
      have h1 : (1 : ℝ) ≤ avg β 1 := by
        have h2 := one_le_chi hβ 1
        rw [chi_eq β le_rfl] at h2
        simpa using h2
      have h3 : stateCorr β 2 ![0, y - x] ≤ 1 := (le_abs_self _).trans (abs_stateCorr_le_one hβ _)
      nlinarith
    · obtain ⟨n, hn⟩ := exists_nat_dist y x
      have hpos : 0 < dist y x := dist_pos.mpr h
      have hn0 : 1 ≤ n := by
        rw [hn] at hpos
        exact_mod_cast hpos
      rw [dist_eq_norm] at hn
      refine ⟨n, hn0, hA.pair_le _ n hn0 hn, ?_⟩
      rw [norm_sub_rev, hn]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      linarith
  have ht0 : 0 < (‖x - y‖ + 1) / R := by positivity
  have hw0 : 0 ≤ ((‖x - y‖ + 1) / R) ^ (-q) := Real.rpow_nonneg ht0.le _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  -- the average at the distance against the one at `R`
  have havg : avg β n ≤ (C₁ * 2 ^ q + K) * (1 + ((‖x - y‖ + 1) / R) ^ (-q)) * avg β l := by
    rcases le_total n l with h | h
    · refine (hgrow n l hn1 h).trans (mul_le_mul_of_nonneg_right ?_ hAl.le)
      have h1 : (l : ℝ) / n ≤ 2 * ((‖x - y‖ + 1) / R)⁻¹ := by
        rw [inv_div, mul_div_assoc', div_le_div_iff₀ hn0 (by positivity)]
        calc (l : ℝ) * (‖x - y‖ + 1) ≤ R * (2 * n) := mul_le_mul hlR hxn (by positivity) hR0.le
          _ = 2 * R * n := by ring
      have h2 : ((l : ℝ) / n) ^ q ≤ 2 ^ q * ((‖x - y‖ + 1) / R) ^ (-q) := by
        refine (Real.rpow_le_rpow (by positivity) h1 hq0.le).trans (le_of_eq ?_)
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
      have h3 : 0 ≤ C₁ * 2 ^ q := by positivity
      calc C₁ * ((l : ℝ) / n) ^ q ≤ C₁ * (2 ^ q * ((‖x - y‖ + 1) / R) ^ (-q)) := by gcongr
        _ ≤ (C₁ * 2 ^ q + K) * (1 + ((‖x - y‖ + 1) / R) ^ (-q)) := by nlinarith [mul_nonneg hK.le hw0]
    · refine (hA.avg_le hβ hl1 h).trans (mul_le_mul_of_nonneg_right ?_ hAl.le)
      have h3 : 0 ≤ C₁ * 2 ^ q := by positivity
      nlinarith [mul_nonneg h3 hw0, mul_nonneg hK.le hw0]
  calc pairKernel β (bOf β R) x y ≤ bOf β R ^ 2 * (K * ((C₁ * 2 ^ q + K) * (1 + ((‖x - y‖ + 1) / R) ^ (-q))
        * avg β l)) :=
        mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left havg hK.le)) (sq_nonneg _)
    _ = K * (C₁ * 2 ^ q + K) * (1 + ((‖x - y‖ + 1) / R) ^ (-q)) * (bOf β R ^ 2 * avg β l) := by ring
    _ ≤ K * (C₁ * 2 ^ q + K) * (1 + ((‖x - y‖ + 1) / R) ^ (-q)) * C₂ :=
        mul_le_mul_of_nonneg_left (hb R hR) (by positivity)
    _ = _ := by ring

/-! ### Averages of powers -/

/-- The average of `((|x - c| + 1) / R)^(-s)` over the window, for `2 ≤ s < 3`. -/
theorem exists_average_rpow_le (L : ℕ) {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Site,
      (∑ c ∈ window L R, (1 + ((‖x - c‖ + 1) / R) ^ (-s))) * (R ^ 3)⁻¹ ≤ C := by
  classical
  have hs0 : 0 < 3 - s := by linarith
  refine ⟨2 * (2 * L + 1) ^ 3 + (1 + 26 / (3 - s)), by positivity, fun R hR x => ?_⟩
  have hR0 : 0 < R := by linarith
  have hR3 : 0 < R ^ 3 := by positivity
  set l := ⌊R⌋₊ with hl
  have hl1 : 1 ≤ l := Nat.le_floor (by simpa using hR)
  have hlR : (l : ℝ) ≤ R := Nat.floor_le hR0.le
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  -- the near sites
  have hnear : ∑ c ∈ closedCube x l, (‖x - c‖ + 1) ^ (-s) ≤ (1 + 26 / (3 - s)) * R ^ (3 - s) := by
    have hsplit : ∑ c ∈ closedCube x l, (‖x - c‖ + 1) ^ (-s)
        = ∑ c ∈ closedCube x l \ closedCube x 0, (‖x - c‖ + 1) ^ (-s) + ∑ c ∈ closedCube x 0, (‖x - c‖ + 1) ^ (-s) :=
      (Finset.sum_sdiff (closedCube_mono x (Nat.zero_le l))).symm
    have hzero : ∑ c ∈ closedCube x 0, (‖x - c‖ + 1) ^ (-s) ≤ 1 := by
      have h1 : (closedCube x 0).card = 1 := by rw [card_closedCube]; norm_num
      calc ∑ c ∈ closedCube x 0, (‖x - c‖ + 1) ^ (-s) ≤ ∑ _c ∈ closedCube x 0, (1 : ℝ) :=
            Finset.sum_le_sum fun c _ => Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (x - c)])
              (by linarith)
        _ = 1 := by rw [Finset.sum_const, h1, one_smul]
    have hshell : ∀ j ∈ Finset.Ioc 0 l, ∑ c ∈ sphere x j, (‖x - c‖ + 1) ^ (-s) ≤ 26 * (j : ℝ) ^ ((3 - s) - 1) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ioc.mp hj).1
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
      calc ∑ c ∈ sphere x j, (‖x - c‖ + 1) ^ (-s) ≤ ∑ _c ∈ sphere x j, (j : ℝ) ^ (-s) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have h1 : ‖x - c‖ = j := by rw [norm_sub_rev, ← dist_eq_norm]; exact mem_sphere.mp hc
            rw [h1]
            exact Real.rpow_le_rpow_of_nonpos hj0 (by linarith) (by linarith)
        _ = (sphere x j).card * (j : ℝ) ^ (-s) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 26 * (j : ℝ) ^ 2 * (j : ℝ) ^ (-s) := mul_le_mul_of_nonneg_right (card_sphere_le x hj1) (by positivity)
        _ = 26 * (j : ℝ) ^ ((3 - s) - 1) := by
            rw [mul_assoc, ← Real.rpow_natCast (j : ℝ) 2, ← Real.rpow_add hj0]
            congr 2
            push_cast
            ring
    have hfar : ∑ c ∈ closedCube x l \ closedCube x 0, (‖x - c‖ + 1) ^ (-s) ≤ 26 / (3 - s) * R ^ (3 - s) := by
      rw [sum_shells x 0 l fun c => (‖x - c‖ + 1) ^ (-s)]
      refine (Finset.sum_le_sum hshell).trans ?_
      rw [← Finset.mul_sum]
      have h1 := sum_rpow_sub_one_le hs0 (by linarith : 3 - s ≤ 1) l
      have h2 : Finset.Ioc 0 l = Finset.Icc 1 l := by ext j; simp [Nat.succ_le_iff]
      rw [h2]
      have h3 : (l : ℝ) ^ (3 - s) ≤ R ^ (3 - s) := Real.rpow_le_rpow hl0.le hlR hs0.le
      calc 26 * ∑ j ∈ Finset.Icc 1 l, (j : ℝ) ^ ((3 - s) - 1) ≤ 26 * (R ^ (3 - s) / (3 - s)) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
            exact div_le_div_of_nonneg_right h3 hs0.le
        _ = _ := by ring
    have hone : 1 ≤ R ^ (3 - s) := Real.one_le_rpow hR hs0.le
    rw [hsplit]
    calc _ ≤ 26 / (3 - s) * R ^ (3 - s) + 1 := add_le_add hfar hzero
      _ ≤ _ := by linarith
  -- all sites
  have hterm : ∀ c ∈ window L R, 1 + ((‖x - c‖ + 1) / R) ^ (-s)
      ≤ 2 + if c ∈ closedCube x l then R ^ s * (‖x - c‖ + 1) ^ (-s) else 0 := by
    intro c _
    have hc0 : 0 < ‖x - c‖ + 1 := by positivity
    split_ifs with h
    · have h1 : ((‖x - c‖ + 1) / R) ^ (-s) = R ^ s * (‖x - c‖ + 1) ^ (-s) := by
        rw [Real.div_rpow hc0.le hR0.le, Real.rpow_neg hR0.le, div_inv_eq_mul, mul_comm]
      rw [h1]
      linarith
    · have h1 : (l : ℝ) + 1 ≤ ‖x - c‖ + 1 := by
        rw [mem_closedCube, not_le, dist_eq_norm, norm_sub_rev] at h
        linarith
      have h2 : 1 ≤ (‖x - c‖ + 1) / R := by
        rw [one_le_div hR0]
        exact (Nat.lt_floor_add_one R).le.trans h1
      have h3 := Real.rpow_le_one_of_one_le_of_nonpos h2 (show -s ≤ 0 by linarith)
      linarith
  have hsum : ∑ c ∈ window L R, (1 + ((‖x - c‖ + 1) / R) ^ (-s))
      ≤ 2 * (window L R).card + R ^ s * ∑ c ∈ closedCube x l, (‖x - c‖ + 1) ^ (-s) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm ((window L R).card : ℝ) 2,
      ← Finset.sum_filter, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => (Finset.mem_filter.mp hc).2)
      fun c _ _ => by positivity)
  have hcard : ((window L R).card : ℝ) ≤ (2 * L + 1) ^ 3 * R ^ 3 := by
    rw [← mul_pow]
    exact card_window_le L hR
  have hpow : R ^ s * R ^ (3 - s) = R ^ 3 := by
    rw [← Real.rpow_add hR0, show s + (3 - s) = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [← div_eq_mul_inv, div_le_iff₀ hR3]
  calc _ ≤ _ := hsum
    _ ≤ 2 * ((2 * L + 1) ^ 3 * R ^ 3) + R ^ s * ((1 + 26 / (3 - s)) * R ^ (3 - s)) :=
        add_le_add (mul_le_mul_of_nonneg_left hcard (by norm_num)) (mul_le_mul_of_nonneg_left hnear (by positivity))
    _ = 2 * ((2 * L + 1) ^ 3 * R ^ 3) + (1 + 26 / (3 - s)) * (R ^ s * R ^ (3 - s)) := by ring
    _ = _ := by rw [hpow]; ring

/-- **The averages of the first and the `p`-th power of the scaled pair correlation are bounded, for some `p > 2`.** -/
theorem exists_average_pairKernel_le (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    ∃ p : ℝ, 2 < p ∧ ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Site,
      (∑ c ∈ window L R, pairKernel β (bOf β R) x c ^ p) * (R ^ 3)⁻¹ ≤ C ∧
      (∑ c ∈ window L R, pairKernel β (bOf β R) x c) * (R ^ 3)⁻¹ ≤ C := by
  obtain ⟨q, C₀, hq0, hq, hC₀, hker⟩ := exists_pairKernel_le hβ hpair hratio
  set p : ℝ := 1 + 3 / (2 * q) with hp
  have hp2 : 2 < p := by
    have h1 : 1 < 3 / (2 * q) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hpq : p * q = q + 3 / 2 := by
    rw [hp]
    field_simp
  set s : ℝ := max 2 (p * q) with hs
  have hs3 : s < 3 := max_lt (by norm_num) (by linarith)
  refine ⟨p, hp2, fun L => ?_⟩
  obtain ⟨C, hC, hav⟩ := exists_average_rpow_le L (le_max_left 2 (p * q)) hs3
  have hp0 : 0 < p := by linarith
  -- a power with a smaller exponent
  have hpow : ∀ {t e : ℝ}, 0 < t → 0 ≤ e → e ≤ s → t ^ (-e) ≤ 1 + t ^ (-s) := fun {t e} ht he hes => by
    have h0 : 0 ≤ t ^ (-s) := Real.rpow_nonneg ht.le _
    rcases le_total 1 t with h | h
    · have := Real.rpow_le_one_of_one_le_of_nonpos h (show -e ≤ 0 by linarith)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_ge ht h (show -s ≤ -e by linarith)
      linarith
  have hqs : q ≤ s := le_trans (by linarith) (le_max_left 2 (p * q))
  refine ⟨max (C₀ ^ p * (2 ^ p * 2) * C) (C₀ * 2 * C), by positivity, fun R hR x => ⟨?_, ?_⟩⟩
  · have hR0 : 0 < R := by linarith
    have hterm : ∀ c ∈ window L R, pairKernel β (bOf β R) x c ^ p
        ≤ C₀ ^ p * (2 ^ p * 2) * (1 + ((‖x - c‖ + 1) / R) ^ (-s)) := fun c _ => by
      set t := (‖x - c‖ + 1) / R with ht
      have ht0 : 0 < t := by positivity
      have h1 := Real.rpow_le_rpow (pairKernel_nonneg hβ _ x c) (hker R hR x c) hp0.le
      have hw : 0 ≤ t ^ (-q) := Real.rpow_nonneg ht0.le _
      rw [Real.mul_rpow hC₀.le (by positivity)] at h1
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- `(1 + w)^p ≤ 2^p (1 + w^p)`
      have h2 : (1 + t ^ (-q)) ^ p ≤ 2 ^ p * (1 + t ^ (-(p * q))) := by
        have h3 : (1 + t ^ (-q)) ≤ 2 * max 1 (t ^ (-q)) := by
          have := le_max_left 1 (t ^ (-q))
          have := le_max_right 1 (t ^ (-q))
          linarith
        have h4 : (max 1 (t ^ (-q))) ^ p ≤ 1 + t ^ (-(p * q)) := by
          have h5 : (t ^ (-q)) ^ p = t ^ (-(p * q)) := by
            rw [← Real.rpow_mul ht0.le]
            congr 1
            ring
          rcases max_cases 1 (t ^ (-q)) with ⟨h6, _⟩ | ⟨h6, _⟩
          · rw [h6, Real.one_rpow]
            have : 0 ≤ t ^ (-(p * q)) := Real.rpow_nonneg ht0.le _
            linarith
          · rw [h6, h5]
            linarith
        calc (1 + t ^ (-q)) ^ p ≤ (2 * max 1 (t ^ (-q))) ^ p := Real.rpow_le_rpow (by positivity) h3 hp0.le
          _ = 2 ^ p * (max 1 (t ^ (-q))) ^ p := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      have h7 := hpow ht0 (show 0 ≤ p * q by positivity) (le_max_right 2 (p * q))
      have h8 : 0 ≤ t ^ (-s) := Real.rpow_nonneg ht0.le _
      calc (1 + t ^ (-q)) ^ p ≤ 2 ^ p * (1 + t ^ (-(p * q))) := h2
        _ ≤ 2 ^ p * (2 * (1 + t ^ (-s))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    calc _ ≤ (∑ c ∈ window L R, C₀ ^ p * (2 ^ p * 2) * (1 + ((‖x - c‖ + 1) / R) ^ (-s))) * (R ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = C₀ ^ p * (2 ^ p * 2) * ((∑ c ∈ window L R, (1 + ((‖x - c‖ + 1) / R) ^ (-s))) * (R ^ 3)⁻¹) := by
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ C₀ ^ p * (2 ^ p * 2) * C := mul_le_mul_of_nonneg_left (hav R hR x) (by positivity)
      _ ≤ _ := le_max_left _ _
  · have hR0 : 0 < R := by linarith
    have hterm : ∀ c ∈ window L R, pairKernel β (bOf β R) x c ≤ C₀ * 2 * (1 + ((‖x - c‖ + 1) / R) ^ (-s)) :=
      fun c _ => by
      have ht0 : 0 < (‖x - c‖ + 1) / R := by positivity
      have h1 := hpow ht0 hq0.le hqs
      have h8 : 0 ≤ ((‖x - c‖ + 1) / R) ^ (-s) := Real.rpow_nonneg ht0.le _
      refine (hker R hR x c).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    calc _ ≤ (∑ c ∈ window L R, C₀ * 2 * (1 + ((‖x - c‖ + 1) / R) ^ (-s))) * (R ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = C₀ * 2 * ((∑ c ∈ window L R, (1 + ((‖x - c‖ + 1) / R) ^ (-s))) * (R ^ 3)⁻¹) := by
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ C₀ * 2 * C := mul_le_mul_of_nonneg_left (hav R hR x) (by positivity)
      _ ≤ _ := le_max_right _ _

end RandomFieldIsing
