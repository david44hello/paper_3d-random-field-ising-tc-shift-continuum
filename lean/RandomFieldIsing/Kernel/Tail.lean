-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Multilinear.StepLimit

/-!
# Kernels with a uniformly small tail

A kernel has the bounds `KernelBounds` if its sums over the sets of `n` sites grow at most like an exponential moment of
order `t^(4/3)`, and the sums of its `p`-th powers, `p > 2`, at most like `n^((p - 2) n / 2)`.  Then the sets with many sites
contribute little to its mean square, uniformly in the scale (`tail_of_bounds`).  The choice is `t = n^(3/4)` and
`κ² ≤ M κ + M^(2 - p) κ^p` with `M = n^(5 n / 8)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace RandomFieldIsing

/-- The bounds for the sums of a kernel and of its `p`-th power over the sets with `n` sites. -/
structure KernelBounds (L : ℕ) (p C : ℝ) (κ : ℝ → Finset Site → ℝ) : Prop where
  nonneg : ∀ R : ℝ, 1 ≤ R → ∀ S, 0 ≤ κ R S
  first : ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, 1 ≤ t → ∀ n : ℕ,
    (∑ S ∈ (window L R).powersetCard n, κ R S) * ((R ^ 3)⁻¹) ^ n * t ^ n ≤ C * Real.exp (C * t ^ (4 / 3 : ℝ))
  power : ∀ R : ℝ, 1 ≤ R → ∀ n : ℕ,
    (∑ S ∈ (window L R).powersetCard n, κ R S ^ p) * ((R ^ 3)⁻¹) ^ n ≤ C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2)

/-- A square is at most `M κ + M^(2 - p) κ^p`. -/
theorem sq_le_mul_add_rpow {p M t : ℝ} (hp : 2 < p) (hM : 0 < M) (ht : 0 ≤ t) :
    t ^ 2 ≤ M * t + M ^ (2 - p) * t ^ p := by
  rcases le_or_gt t M with h | h
  · have h1 : 0 ≤ M ^ (2 - p) * t ^ p := by positivity
    nlinarith
  · have ht0 : 0 < t := hM.trans h
    have h1 : t ^ p = t ^ 2 * t ^ (p - 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]
      congr 1
      push_cast
      ring
    have h2 : 1 ≤ M ^ (2 - p) * t ^ (p - 2) := by
      rw [show 2 - p = -(p - 2) by ring, Real.rpow_neg hM.le, inv_mul_eq_div, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hM.le h.le (by linarith)
    rw [h1]
    nlinarith [mul_nonneg hM.le ht, mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

/-- The mean square over the sets with `n` sites. -/
theorem sum_sq_le_of_bounds {L : ℕ} {p C : ℝ} (hp : 2 < p) (hC : 1 ≤ C) {κ : ℝ → Finset Site → ℝ}
    (h : KernelBounds L p C κ) {R : ℝ} (hR : 1 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    (∑ S ∈ (window L R).powersetCard n, κ R S ^ 2) * ((R ^ 3)⁻¹) ^ n
      ≤ C * (Real.exp C * (n : ℝ) ^ (-(1 / 8 : ℝ))) ^ n + C * (C * (n : ℝ) ^ (-((p - 2) / 8))) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC0 : 0 < C := by linarith
  have hR0 : 0 < R := by linarith
  have hw : 0 ≤ ((R ^ 3)⁻¹) ^ n := by positivity
  set M : ℝ := (n : ℝ) ^ (5 * n / 8 : ℝ) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hn0 _
  set t : ℝ := (n : ℝ) ^ (3 / 4 : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hn1 (by norm_num)
  have ht0 : 0 < t := by linarith
  have ht4 : t ^ (4 / 3 : ℝ) = n := by
    rw [ht, ← Real.rpow_mul hn0.le]
    norm_num
  have h1 := h.first R hR t ht1 n
  rw [ht4] at h1
  have h2 := h.power R hR n
  have hsplit : (∑ S ∈ (window L R).powersetCard n, κ R S ^ 2) * ((R ^ 3)⁻¹) ^ n
      ≤ M * ((∑ S ∈ (window L R).powersetCard n, κ R S) * ((R ^ 3)⁻¹) ^ n)
        + M ^ (2 - p) * ((∑ S ∈ (window L R).powersetCard n, κ R S ^ p) * ((R ^ 3)⁻¹) ^ n) := by
    rw [← mul_assoc, ← mul_assoc, ← add_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun S _ =>
      sq_le_mul_add_rpow hp hM0 (h.nonneg R hR S)) hw
  refine hsplit.trans (add_le_add ?_ ?_)
  · -- the first powers
    have h3 : (∑ S ∈ (window L R).powersetCard n, κ R S) * ((R ^ 3)⁻¹) ^ n ≤ C * Real.exp (C * n) / t ^ n := by
      rw [le_div_iff₀ (by positivity)]
      exact h1
    have h4 : M / t ^ n = ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ n := by
      rw [hM, ht, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) n, ← Real.rpow_mul hn0.le, ← Real.rpow_sub hn0,
        ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 8 : ℝ))) n, ← Real.rpow_mul hn0.le]
      congr 1
      ring
    calc M * ((∑ S ∈ (window L R).powersetCard n, κ R S) * ((R ^ 3)⁻¹) ^ n)
        ≤ M * (C * Real.exp (C * n) / t ^ n) := mul_le_mul_of_nonneg_left h3 hM0.le
      _ = C * (Real.exp (C * n) * (M / t ^ n)) := by ring
      _ = C * (Real.exp C * (n : ℝ) ^ (-(1 / 8 : ℝ))) ^ n := by
          rw [h4, mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) C]
  · -- the powers of order `p`
    have h4 : M ^ (2 - p) * (n : ℝ) ^ ((p - 2) * n / 2) = ((n : ℝ) ^ (-((p - 2) / 8))) ^ n := by
      rw [hM, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0, ← Real.rpow_natCast ((n : ℝ) ^ (-((p - 2) / 8))) n,
        ← Real.rpow_mul hn0.le]
      congr 1
      ring
    calc M ^ (2 - p) * ((∑ S ∈ (window L R).powersetCard n, κ R S ^ p) * ((R ^ 3)⁻¹) ^ n)
        ≤ M ^ (2 - p) * (C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * (C ^ n * (M ^ (2 - p) * (n : ℝ) ^ ((p - 2) * n / 2))) := by rw [pow_succ]; ring
      _ = C * (C * (n : ℝ) ^ (-((p - 2) / 8))) ^ n := by rw [h4, mul_pow]

/-- `(D n^(-c))^n ≤ 2^(-n)` for large `n`. -/
theorem eventually_pow_le_half {D c : ℝ} (hD : 0 ≤ D) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (D * (n : ℝ) ^ (-c)) ^ n ≤ (1 / 2 : ℝ) ^ n := by
  have h1 : Tendsto (fun n : ℕ => D * (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
    have h2 := ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul D
    rw [mul_zero] at h2
    exact h2
  filter_upwards [h1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  exact pow_le_pow_left₀ (by positivity) hn n

/-- **The tail is uniformly small.** -/
theorem tail_of_bounds {L : ℕ} {p C : ℝ} (hp : 2 < p) (hC : 1 ≤ C) {κ : ℝ → Finset Site → ℝ}
    (h : KernelBounds L p C κ) {δ : ℝ} (hδ : 0 < δ) : ∃ J : ℕ, ∀ᶠ R : ℝ in atTop,
      ∑ S ∈ (window L R).powerset.filter (fun S => ¬ S.card < J), κ R S ^ 2 * ((R ^ 3)⁻¹) ^ S.card ≤ δ := by
  classical
  have hC0 : 0 < C := by linarith
  have hgeom : Tendsto (fun J : ℕ => 2 * C * ((1 / 2 : ℝ) ^ J / (1 - 1 / 2))) atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).div_const
      (1 - 1 / 2)).const_mul (2 * C)
    simpa using h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_pow_le_half (D := Real.exp C) (Real.exp_pos C).le (show (0 : ℝ) < 1 / 8 by norm_num)).and
      (eventually_pow_le_half (D := C) (c := (p - 2) / 8) hC0.le (by linarith)))
  obtain ⟨J, hJδ, hJ1, hJN⟩ := ((hgeom.eventually_le_const hδ).and ((eventually_ge_atTop 1).and
    (eventually_ge_atTop N₀))).exists
  have hJ : ∀ n : ℕ, J ≤ n → (Real.exp C * (n : ℝ) ^ (-(1 / 8 : ℝ))) ^ n ≤ (1 / 2 : ℝ) ^ n ∧
      (C * (n : ℝ) ^ (-((p - 2) / 8))) ^ n ≤ (1 / 2 : ℝ) ^ n := fun n hn => hN₀ n (hJN.trans hn)
  refine ⟨J, (eventually_ge_atTop 1).mono fun R hR => ?_⟩
  set N := (window L R).card with hN
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (window L R).powerset.filter fun S => ¬ S.card < J)
    (t := Finset.Ico J (N + 1)) (g := Finset.card) (fun S hS => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS
      have h3 := Finset.card_le_card (Finset.mem_powerset.mp h1)
      rw [Finset.mem_Ico]
      omega) (fun S => κ R S ^ 2 * ((R ^ 3)⁻¹) ^ S.card)
  rw [← hfib]
  have hterm : ∀ n ∈ Finset.Ico J (N + 1), ∑ S ∈ ((window L R).powerset.filter fun S => ¬ S.card < J).filter
      (fun S => S.card = n), κ R S ^ 2 * ((R ^ 3)⁻¹) ^ S.card ≤ 2 * C * (1 / 2 : ℝ) ^ n := by
    intro n hn
    have hnJ := (Finset.mem_Ico.mp hn).1
    have hset : ((window L R).powerset.filter fun S => ¬ S.card < J).filter (fun S => S.card = n)
        = (window L R).powersetCard n := by
      ext S
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, by omega⟩, h.2⟩
    have hrw : ∑ S ∈ (window L R).powersetCard n, κ R S ^ 2 * ((R ^ 3)⁻¹) ^ S.card
        = (∑ S ∈ (window L R).powersetCard n, κ R S ^ 2) * ((R ^ 3)⁻¹) ^ n := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hset, hrw]
    refine (sum_sq_le_of_bounds hp hC h hR (hJ1.trans hnJ)).trans ?_
    obtain ⟨h1, h2⟩ := hJ n hnJ
    calc _ ≤ C * (1 / 2 : ℝ) ^ n + C * (1 / 2 : ℝ) ^ n :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hC0.le) (mul_le_mul_of_nonneg_left h2 hC0.le)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hJδ
  exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)

/-- The sums of the `p`-th powers are bounded for every number of sites. -/
theorem power_of_bounds {L : ℕ} {p C : ℝ} {κ : ℝ → Finset Site → ℝ} (h : KernelBounds L p C κ) (j : ℕ) :
    ∃ C' : ℝ, ∀ᶠ R : ℝ in atTop, ∑ S ∈ (window L R).powersetCard j, |κ R S| ^ p * ((R ^ 3)⁻¹) ^ j ≤ C' := by
  refine ⟨C ^ (j + 1) * (j : ℝ) ^ ((p - 2) * j / 2), (eventually_ge_atTop 1).mono fun R hR => ?_⟩
  rw [← Finset.sum_mul]
  refine le_trans (le_of_eq ?_) (h.power R hR j)
  congr 1
  exact Finset.sum_congr rfl fun S _ => by rw [abs_of_nonneg (h.nonneg R hR S)]

/-! ### Rules for the bounds -/

theorem KernelBounds.mono {L : ℕ} {p C C' : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') {κ : ℝ → Finset Site → ℝ}
    (h : KernelBounds L p C κ) : KernelBounds L p C' κ := by
  refine ⟨h.nonneg, fun R hR t ht n => (h.first R hR t ht n).trans ?_, fun R hR n => (h.power R hR n).trans ?_⟩
  · have ht0 : 0 ≤ t ^ (4 / 3 : ℝ) := by positivity
    exact mul_le_mul hCC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC ht0)) (Real.exp_pos _).le (hC.trans hCC)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hCC _) (by positivity)

/-- A kernel below a combination of two kernels. -/
theorem KernelBounds.of_le {L : ℕ} {p C c : ℝ} (hp : 2 < p) (hC : 1 ≤ C) (hc : 1 ≤ c) {κ κ₁ κ₂ : ℝ → Finset Site → ℝ}
    (h₁ : KernelBounds L p C κ₁) (h₂ : KernelBounds L p C κ₂) (h0 : ∀ R : ℝ, 1 ≤ R → ∀ S, 0 ≤ κ R S)
    (hle : ∀ R : ℝ, 1 ≤ R → ∀ S, κ R S ≤ c * κ₁ R S + κ₂ R S) :
    KernelBounds L p (2 ^ p * c ^ p * C) κ := by
  have hp1 : 1 ≤ p := by linarith
  have hC0 : 0 < C := by linarith
  have hc0 : 0 < c := by linarith
  have hcp : c ≤ c ^ p := by
    calc c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
      _ ≤ c ^ p := Real.rpow_le_rpow_of_exponent_le hc hp1
  have hcp1 : 1 ≤ c ^ p := hc.trans hcp
  have h2p : 2 ≤ (2 : ℝ) ^ p := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
  set D : ℝ := 2 ^ p * c ^ p with hD
  have hD2 : 2 * c ^ p ≤ D := mul_le_mul_of_nonneg_right h2p (by positivity)
  have hD1 : 1 ≤ D := by linarith
  have hCD : C ≤ D * C := le_mul_of_one_le_left hC0.le hD1
  refine ⟨h0, fun R hR t ht n => ?_, fun R hR n => ?_⟩
  · have hR0 : 0 < R := by linarith
    have hw : 0 ≤ ((R ^ 3)⁻¹) ^ n * t ^ n := by positivity
    have h3 : (∑ S ∈ (window L R).powersetCard n, κ R S) * ((R ^ 3)⁻¹) ^ n * t ^ n
        ≤ c * ((∑ S ∈ (window L R).powersetCard n, κ₁ R S) * ((R ^ 3)⁻¹) ^ n * t ^ n)
          + (∑ S ∈ (window L R).powersetCard n, κ₂ R S) * ((R ^ 3)⁻¹) ^ n * t ^ n := by
      have h4 := Finset.sum_le_sum fun S (_ : S ∈ (window L R).powersetCard n) => hle R hR S
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
      nlinarith [mul_le_mul_of_nonneg_right h4 hw]
    have h5 := h₁.first R hR t ht n
    have h6 := h₂.first R hR t ht n
    have ht0 : 0 ≤ t ^ (4 / 3 : ℝ) := by positivity
    have h7 : Real.exp (C * t ^ (4 / 3 : ℝ)) ≤ Real.exp (D * C * t ^ (4 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCD ht0)
    calc _ ≤ c * (C * Real.exp (C * t ^ (4 / 3 : ℝ))) + C * Real.exp (C * t ^ (4 / 3 : ℝ)) :=
          h3.trans (add_le_add (mul_le_mul_of_nonneg_left h5 hc0.le) h6)
      _ = (c + 1) * (C * Real.exp (C * t ^ (4 / 3 : ℝ))) := by ring
      _ ≤ D * (C * Real.exp (D * C * t ^ (4 / 3 : ℝ))) := by
          refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h7 hC0.le) (by positivity) (by linarith)
      _ = _ := by ring
  · have hR0 : 0 < R := by linarith
    have hw : 0 ≤ ((R ^ 3)⁻¹) ^ n := by positivity
    have hpow : ∀ S, κ R S ^ p ≤ 2 ^ (p - 1) * (c ^ p * κ₁ R S ^ p + κ₂ R S ^ p) := fun S => by
      have h3 := h₁.nonneg R hR S
      have h4 := h₂.nonneg R hR S
      refine (Real.rpow_le_rpow (h0 R hR S) (hle R hR S) (by linarith)).trans ?_
      have h5 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin 2))
        (f := ![c * κ₁ R S, κ₂ R S]) hp1 fun i _ => by fin_cases i <;> [exact mul_nonneg hc0.le h3; exact h4]
      rw [← Real.mul_rpow hc0.le h3]
      simpa using h5
    have h3 : (∑ S ∈ (window L R).powersetCard n, κ R S ^ p) * ((R ^ 3)⁻¹) ^ n
        ≤ 2 ^ (p - 1) * (c ^ p * ((∑ S ∈ (window L R).powersetCard n, κ₁ R S ^ p) * ((R ^ 3)⁻¹) ^ n)
          + (∑ S ∈ (window L R).powersetCard n, κ₂ R S ^ p) * ((R ^ 3)⁻¹) ^ n) := by
      have h4 := Finset.sum_le_sum fun S (_ : S ∈ (window L R).powersetCard n) => hpow S
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h4
      refine (mul_le_mul_of_nonneg_right h4 hw).trans (le_of_eq (by ring))
    have h5 := h₁.power R hR n
    have h6 := h₂.power R hR n
    have hq : 0 ≤ (n : ℝ) ^ ((p - 2) * n / 2) := by positivity
    have h2p1 : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
      nth_rewrite 2 [← Real.rpow_one 2]
      rw [← Real.rpow_add (by norm_num), sub_add_cancel]
    calc _ ≤ 2 ^ (p - 1) * (c ^ p * (C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2))
            + C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2)) := by
          refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h5 (by positivity)) h6)
            (by positivity))
      _ = 2 ^ (p - 1) * (c ^ p + 1) * (C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2)) := by ring
      _ ≤ 2 ^ (p - 1) * (2 * c ^ p) * (C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ = D * (C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2)) := by rw [hD, ← h2p1]; ring
      _ ≤ D ^ (n + 1) * (C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc D = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ (n + 1) := pow_le_pow_right₀ hD1 (by omega)
      _ = _ := by rw [mul_pow D C]; ring

end RandomFieldIsing
