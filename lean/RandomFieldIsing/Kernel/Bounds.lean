-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Kernel.SetSums
public import RandomFieldIsing.Kernel.PairBound
public import RandomFieldIsing.Kernel.ExpMoment
public import RandomFieldIsing.Kernel.Tail

/-!
# The bounds for the zero-field kernels with marked points

The kernels `markKernel` with no, one or two marked points have the bounds `KernelBounds`, uniformly in the marked points as
long as the scaled correlation of the two marked points is bounded.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace RandomFieldIsing

/-- **One marked point**, paired with a site by a function `g` whose averages are bounded. -/
theorem KernelBounds.mark {L : ℕ} {p C D : ℝ} (hp : 2 < p) (hC : 1 ≤ C) (hD : 1 ≤ D) {κ : ℝ → Finset Site → ℝ}
    (h : KernelBounds L p C κ) {g : ℝ → Site → ℝ} (hg : ∀ R x, 0 ≤ g R x)
    (hgp : ∀ R : ℝ, 1 ≤ R → (∑ x ∈ window L R, g R x ^ p) * (R ^ 3)⁻¹ ≤ D)
    (hg1 : ∀ R : ℝ, 1 ≤ R → (∑ x ∈ window L R, g R x) * (R ^ 3)⁻¹ ≤ D) :
    KernelBounds L p (2 ^ p * D * C) fun R S => ∑ x ∈ S, g R x * κ R (S.erase x) := by
  have hp1 : 1 ≤ p := by linarith
  have hC0 : 0 < C := by linarith
  have hD0 : 0 < D := by linarith
  have h2p : 2 ≤ (2 : ℝ) ^ p := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
  set E : ℝ := 2 ^ p * D * C with hE
  have hDC : D * C ≤ E := by
    rw [hE, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hE1 : 1 ≤ E := by nlinarith
  have hC1E : C + 1 ≤ E := by
    have h3 : C ≤ D * C := le_mul_of_one_le_left hC0.le hD
    have h4 : 2 * (D * C) ≤ E := by
      rw [hE, mul_assoc]
      exact mul_le_mul_of_nonneg_right h2p (by positivity)
    linarith
  have h0 : ∀ R : ℝ, 1 ≤ R → ∀ S : Finset Site, 0 ≤ ∑ x ∈ S, g R x * κ R (S.erase x) := fun R hR S =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hg R x) (h.nonneg R hR _)
  -- all sums for `n = 0` vanish
  have hempty : ∀ R : ℝ, ∑ x ∈ (∅ : Finset Site), g R x * κ R ((∅ : Finset Site).erase x) = 0 := fun R => Finset.sum_empty
  refine ⟨h0, fun R hR t ht n => ?_, fun R hR n => ?_⟩
  · have hR0 : 0 < R := by linarith
    have ht0 : 0 < t := by linarith
    have hE0 : 0 < E := by linarith
    rcases n with _ | n
    · rw [Finset.powersetCard_zero, Finset.sum_singleton, hempty, zero_mul, zero_mul]
      positivity
    have hstep := sum_rpow_mark (k := κ R) (k₁ := fun S => ∑ x ∈ S, g R x * κ R (S.erase x)) (g := g R)
      (h.nonneg R hR) (h0 R hR) (hg R) (fun S => le_rfl) le_rfl (window L R) n
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul] at hstep
    have h1 := h.first R hR t ht n
    have h2 := hg1 R hR
    have hk0 : 0 ≤ ∑ S ∈ (window L R).powersetCard n, κ R S := Finset.sum_nonneg fun S _ => h.nonneg R hR S
    have hg0 : 0 ≤ ∑ x ∈ window L R, g R x := Finset.sum_nonneg fun x _ => hg R x
    have ht43 : t ≤ t ^ (4 / 3 : ℝ) := by
      calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    have hexp : t * Real.exp (C * t ^ (4 / 3 : ℝ)) ≤ Real.exp (E * t ^ (4 / 3 : ℝ)) := by
      have h3 : t ≤ Real.exp (t ^ (4 / 3 : ℝ)) := by linarith [Real.add_one_le_exp (t ^ (4 / 3 : ℝ))]
      calc t * Real.exp (C * t ^ (4 / 3 : ℝ)) ≤ Real.exp (t ^ (4 / 3 : ℝ)) * Real.exp (C * t ^ (4 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = Real.exp ((C + 1) * t ^ (4 / 3 : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC1E (by positivity))
    calc _ ≤ ((∑ x ∈ window L R, g R x) * ∑ S ∈ (window L R).powersetCard n, κ R S) * ((R ^ 3)⁻¹) ^ (n + 1) * t ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep (by positivity)) (by positivity)
      _ = ((∑ x ∈ window L R, g R x) * (R ^ 3)⁻¹) * t
          * ((∑ S ∈ (window L R).powersetCard n, κ R S) * ((R ^ 3)⁻¹) ^ n * t ^ n) := by ring
      _ ≤ D * t * (C * Real.exp (C * t ^ (4 / 3 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 ht0.le) h1 (by positivity) (by positivity)
      _ = D * C * (t * Real.exp (C * t ^ (4 / 3 : ℝ))) := by ring
      _ ≤ E * Real.exp (E * t ^ (4 / 3 : ℝ)) := mul_le_mul hDC hexp (by positivity) hE0.le
  · have hR0 : 0 < R := by linarith
    have hE0 : 0 < E := by linarith
    rcases n with _ | n
    · rw [Finset.powersetCard_zero, Finset.sum_singleton, hempty, Real.zero_rpow (by linarith), zero_mul]
      positivity
    have hstep := sum_rpow_mark (k := κ R) (k₁ := fun S => ∑ x ∈ S, g R x * κ R (S.erase x)) (g := g R)
      (h.nonneg R hR) (h0 R hR) (hg R) (fun S => le_rfl) hp1 (window L R) n
    have h1 := h.power R hR n
    have h2 := hgp R hR
    have hk0 : 0 ≤ ∑ S ∈ (window L R).powersetCard n, κ R S ^ p :=
      Finset.sum_nonneg fun S _ => Real.rpow_nonneg (h.nonneg R hR S) _
    -- the factor `(n + 1)^(p - 1)`
    have hfac : ((n : ℝ) + 1) ^ (p - 1) ≤ ((2 : ℝ) ^ p) ^ (n + 1) := by
      have h3 : (n : ℝ) + 1 ≤ 2 ^ (n + 1) := by
        have := Nat.lt_two_pow_self (n := n + 1)
        have h4 : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast this.le
        push_cast at h4
        exact h4
      calc ((n : ℝ) + 1) ^ (p - 1) ≤ ((2 : ℝ) ^ (n + 1)) ^ (p - 1) := Real.rpow_le_rpow (by positivity) h3 (by linarith)
        _ ≤ ((2 : ℝ) ^ (n + 1)) ^ p := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
        _ = _ := by
            rw [← Real.rpow_natCast 2 (n + 1), ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_natCast]
    have hgrow : (n : ℝ) ^ ((p - 2) * n / 2) ≤ ((n + 1 : ℕ) : ℝ) ^ ((p - 2) * (n + 1 : ℕ) / 2) := by
      push_cast
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc (n : ℝ) ^ ((p - 2) * n / 2) ≤ ((n : ℝ) + 1) ^ ((p - 2) * n / 2) :=
            Real.rpow_le_rpow hn0 (by linarith) (by have : 0 < p - 2 := by linarith
                                                    positivity)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    have hq : 0 ≤ (n : ℝ) ^ ((p - 2) * n / 2) := by positivity
    calc _ ≤ ((n : ℝ) + 1) ^ (p - 1) * ((∑ x ∈ window L R, g R x ^ p) * ∑ S ∈ (window L R).powersetCard n, κ R S ^ p)
            * ((R ^ 3)⁻¹) ^ (n + 1) := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = ((n : ℝ) + 1) ^ (p - 1) * (((∑ x ∈ window L R, g R x ^ p) * (R ^ 3)⁻¹)
          * ((∑ S ∈ (window L R).powersetCard n, κ R S ^ p) * ((R ^ 3)⁻¹) ^ n)) := by ring
      _ ≤ ((2 : ℝ) ^ p) ^ (n + 1) * (D * (C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2))) := by
          refine mul_le_mul hfac (mul_le_mul h2 h1 (by positivity) hD0.le) ?_ (by positivity)
          exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hg R x) _) (by positivity))
            (by positivity)
      _ ≤ E ^ (n + 1 + 1) * ((n + 1 : ℕ) : ℝ) ^ ((p - 2) * (n + 1 : ℕ) / 2) := by
          have h5 : ((2 : ℝ) ^ p) ^ (n + 1) * D * C ^ (n + 1) ≤ E ^ (n + 1 + 1) := by
            calc ((2 : ℝ) ^ p) ^ (n + 1) * D * C ^ (n + 1) ≤ ((2 : ℝ) ^ p) ^ (n + 1) * D ^ (n + 1) * C ^ (n + 1) := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
                  calc D = D ^ 1 := (pow_one D).symm
                    _ ≤ D ^ (n + 1) := pow_le_pow_right₀ hD (by omega)
              _ = E ^ (n + 1) := by rw [hE, mul_pow, mul_pow]
              _ ≤ E ^ (n + 1 + 1) := pow_le_pow_right₀ hE1 (by omega)
          calc _ = ((2 : ℝ) ^ p) ^ (n + 1) * D * C ^ (n + 1) * (n : ℝ) ^ ((p - 2) * n / 2) := by ring
            _ ≤ _ := mul_le_mul h5 hgrow hq (by positivity)

section Zero

variable {β e K : ℝ}

/-- The sum of the kernel without marked points is an exponential moment. -/
theorem exists_first_bound (hA : CriticalBounds β e K) (L : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (u : Fin 2 → Site) (R : ℝ), 1 ≤ R →
    ∀ t : ℝ, 1 ≤ t → ∀ n : ℕ,
      (∑ S ∈ (window L R).powersetCard n, markKernel β (bOf β R) u ∅ S) * ((R ^ 3)⁻¹) ^ n * t ^ n
        ≤ Real.exp (C * t ^ (4 / 3 : ℝ)) := by
  classical
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨C, hC, hexp⟩ := exists_exp_moment_le hA L
  refine ⟨C, hC, fun u R hR t ht n => le_trans ?_ (hexp R hR t ht)⟩
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  set s := blockScale (stateCorr β) R with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set h : ℝ := t / s with hh
  have hh0 : 0 ≤ h := div_nonneg ht0.le hs0
  set Q := window L R with hQ
  set μ : Measure (Site → Bool) := (fieldState β (fun _ => 0) : Measure (Site → Bool)) with hμ
  have hspin : ∀ i, Continuous fun σ : Site → Bool => spin (σ i) := continuous_spin_apply
  set k : Finset Site → ℝ := fun S => ∫ σ, ∏ i ∈ S, spin (σ i) ∂μ with hk
  have hk0 : ∀ S, 0 ≤ k S := fun S => (listMean_nonneg_and_le hβ hplus (id : Site → Site) S).1
  have hterm : ∀ S ∈ Q.powersetCard n, markKernel β (bOf β R) u ∅ S * ((R ^ 3)⁻¹) ^ n * t ^ n = h ^ S.card * k S := by
    intro S hS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    rw [markKernel_eq, Finset.card_empty, zero_add, hcard]
    simp only [Finset.prod_empty, one_mul]
    have h1 : bOf β R ^ n * ((R ^ 3)⁻¹) ^ n * t ^ n = h ^ n := by
      rw [← mul_pow, ← mul_pow, bOf, bScale, ← hs]
      congr 1
      rw [hh]
      field_simp
    rw [← h1]
    ring
  have hint : ∀ F : (Site → Bool) → ℝ, Continuous F → Integrable F μ := fun F hF => integrable_of_continuous hF _
  -- the exponential of one spin
  have hexp1 : ∀ a : Bool, Real.exp (h * spin a) = spin a * Real.sinh h + Real.cosh h := fun a => by
    cases a
    · simp only [spin, Bool.false_eq_true, if_false]
      rw [mul_neg_one, ← Real.cosh_sub_sinh]
      ring
    · simp only [spin, if_true]
      rw [mul_one, ← Real.cosh_add_sinh]
      ring
  have hsinh : h ≤ Real.sinh h := Real.self_le_sinh_iff.mpr hh0
  calc (∑ S ∈ Q.powersetCard n, markKernel β (bOf β R) u ∅ S) * ((R ^ 3)⁻¹) ^ n * t ^ n
      = ∑ S ∈ Q.powersetCard n, h ^ S.card * k S := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl hterm
    _ ≤ ∑ S ∈ Q.powerset, h ^ S.card * k S :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1)
          fun S _ _ => mul_nonneg (pow_nonneg hh0 _) (hk0 S)
    _ ≤ ∑ S ∈ Q.powerset, Real.sinh h ^ S.card * Real.cosh h ^ (Q \ S).card * k S := by
        refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (hk0 S)
        calc h ^ S.card ≤ Real.sinh h ^ S.card := pow_le_pow_left₀ hh0 hsinh _
          _ ≤ _ := le_mul_of_one_le_right (pow_nonneg (hh0.trans hsinh) _) (one_le_pow₀ (Real.one_le_cosh h))
    _ = ∫ σ, ∑ S ∈ Q.powerset, (∏ i ∈ S, spin (σ i) * Real.sinh h) * ∏ _i ∈ Q \ S, Real.cosh h ∂μ := by
        have hc : ∀ S : Finset Site, Continuous fun σ : Site → Bool =>
            (∏ i ∈ S, spin (σ i) * Real.sinh h) * ∏ _i ∈ Q \ S, Real.cosh h := fun S =>
          (continuous_finset_prod _ fun i _ => (hspin i).mul continuous_const).mul continuous_const
        rw [integral_finsetSum _ fun S _ => hint _ (hc S)]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
        rw [integral_mul_const, integral_mul_const]
        ring
    _ = ∫ σ, Real.exp (h * ∑ i ∈ Q, spin (σ i)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
        simp only
        rw [← Finset.prod_add, Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_congr rfl fun i _ => (hexp1 (σ i)).symm

/-- The sum of the `p`-th powers of the kernel without marked points. -/
theorem power_bound (hA : CriticalBounds β e K) {L : ℕ} {p D : ℝ} (hp : 2 < p) (hD : 1 ≤ D) {R : ℝ} (hR : 1 ≤ R)
    (hav : ∀ x : Site, (∑ c ∈ window L R, pairKernel β (bOf β R) x c ^ p) * (R ^ 3)⁻¹ ≤ D) (u : Fin 2 → Site) (n : ℕ) :
    (∑ S ∈ (window L R).powersetCard n, markKernel β (bOf β R) u ∅ S ^ p) * ((R ^ 3)⁻¹) ^ n
      ≤ ((2 * L + 1) ^ 3 * D) ^ n * (n : ℝ) ^ ((p - 2) * n / 2) := by
  classical
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  have hR0 : 0 < R := by linarith
  have hR3 : 0 < R ^ 3 := by positivity
  have hb := bOf_nonneg β hR0.le
  have hk0 := markKernel_nonneg hβ hplus hb u ∅
  set A : ℝ := (2 * L + 1) ^ 3 * D with hAdef
  have hA3 : (1 : ℝ) ≤ (2 * L + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
  have hA1 : 1 ≤ A := by nlinarith
  have hpair : (∑ a ∈ window L R, ∑ c ∈ window L R, pairKernel β (bOf β R) a c ^ p) * ((R ^ 3)⁻¹) ^ 2 ≤ A := by
    calc (∑ a ∈ window L R, ∑ c ∈ window L R, pairKernel β (bOf β R) a c ^ p) * ((R ^ 3)⁻¹) ^ 2
        = (∑ a ∈ window L R, (∑ c ∈ window L R, pairKernel β (bOf β R) a c ^ p) * (R ^ 3)⁻¹) * (R ^ 3)⁻¹ := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ (∑ _a ∈ window L R, D) * (R ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ => hav a) (by positivity)
      _ = ((window L R).card * (R ^ 3)⁻¹) * D := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * L + 1) ^ 3 * D := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          rw [← div_eq_mul_inv, div_le_iff₀ hR3, ← mul_pow]
          exact card_window_le L hR
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [Finset.powersetCard_zero, Finset.sum_singleton, markKernel_empty]
      simp
    rcases n with _ | n
    · have h1 : ∑ S ∈ (window L R).powersetCard (0 + 1), markKernel β (bOf β R) u ∅ S ^ p = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hcard := (Finset.mem_powersetCard.mp hS).2
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
        have h2 := markKernel_site_le hβ hplus hb u {a} a (Finset.mem_singleton_self a)
        rw [Finset.erase_singleton, Finset.sum_empty] at h2
        rw [le_antisymm h2 (hk0 _), Real.zero_rpow (by linarith)]
      rw [h1, zero_mul]
      positivity
    have hstep := sum_rpow_step (k := markKernel β (bOf β R) u ∅) (G := pairKernel β (bOf β R)) hk0
      (pairKernel_nonneg hβ _) (fun S a ha => markKernel_site_le hβ hplus hb u S a ha) (by linarith : (1 : ℝ) ≤ p)
      (window L R) n
    have hih := ih n (by omega)
    set T : ℕ → ℝ := fun n => ∑ S ∈ (window L R).powersetCard n, markKernel β (bOf β R) u ∅ S ^ p with hT
    set G2 : ℝ := ∑ a ∈ window L R, ∑ c ∈ window L R, pairKernel β (bOf β R) a c ^ p with hG2
    have hT0 : 0 ≤ T n := Finset.sum_nonneg fun S _ => Real.rpow_nonneg (hk0 S) _
    have hG0 : 0 ≤ G2 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
      Real.rpow_nonneg (pairKernel_nonneg hβ _ a c) _
    change T (n + 1 + 1) * ((R ^ 3)⁻¹) ^ (n + 1 + 1) ≤ _
    change ((n : ℝ) + 2) * T (n + 2) ≤ ((n : ℝ) + 1) ^ (p - 1) * (G2 * T n) at hstep
    change T n * ((R ^ 3)⁻¹) ^ n ≤ _ at hih
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have h1 : ((n : ℝ) + 2) * (T (n + 2) * ((R ^ 3)⁻¹) ^ (n + 2))
        ≤ ((n : ℝ) + 2) * (((n : ℝ) + 2) ^ (p - 2) * (A * (A ^ n * (n : ℝ) ^ ((p - 2) * n / 2)))) := by
      calc ((n : ℝ) + 2) * (T (n + 2) * ((R ^ 3)⁻¹) ^ (n + 2))
          = (((n : ℝ) + 2) * T (n + 2)) * ((R ^ 3)⁻¹) ^ (n + 2) := by ring
        _ ≤ (((n : ℝ) + 1) ^ (p - 1) * (G2 * T n)) * ((R ^ 3)⁻¹) ^ (n + 2) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = ((n : ℝ) + 1) ^ (p - 1) * ((G2 * ((R ^ 3)⁻¹) ^ 2) * (T n * ((R ^ 3)⁻¹) ^ n)) := by ring
        _ ≤ ((n : ℝ) + 2) ^ (p - 1) * (A * (A ^ n * (n : ℝ) ^ ((p - 2) * n / 2))) := by
            refine mul_le_mul (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
              (mul_le_mul hpair hih (by positivity) (by linarith)) (by positivity) (by positivity)
        _ = _ := by
            rw [← mul_assoc ((n : ℝ) + 2)]
            congr 1
            nth_rewrite 2 [← Real.rpow_one ((n : ℝ) + 2)]
            rw [← Real.rpow_add hn2]
            congr 1
            ring
    have h2 := le_of_mul_le_mul_left h1 hn2
    refine h2.trans ?_
    have hgrow : (n : ℝ) ^ ((p - 2) * n / 2) ≤ ((n : ℝ) + 2) ^ ((p - 2) * n / 2) :=
      Real.rpow_le_rpow hn0 (by linarith) (by have : 0 < p - 2 := by linarith
                                              positivity)
    have hexp : ((n : ℝ) + 2) ^ (p - 2) * ((n : ℝ) + 2) ^ ((p - 2) * n / 2)
        = ((n + 1 + 1 : ℕ) : ℝ) ^ ((p - 2) * ((n + 1 + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add hn2]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      congr 1
      ring
    calc ((n : ℝ) + 2) ^ (p - 2) * (A * (A ^ n * (n : ℝ) ^ ((p - 2) * n / 2)))
        ≤ ((n : ℝ) + 2) ^ (p - 2) * (A * (A ^ n * ((n : ℝ) + 2) ^ ((p - 2) * n / 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrow ?_) ?_) ?_ <;>
            positivity
      _ = A ^ (n + 1) * (((n : ℝ) + 2) ^ (p - 2) * ((n : ℝ) + 2) ^ ((p - 2) * n / 2)) := by ring
      _ = A ^ (n + 1) * ((n + 1 + 1 : ℕ) : ℝ) ^ ((p - 2) * ((n + 1 + 1 : ℕ) : ℝ) / 2) := by rw [hexp]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 (by omega)) (by positivity)

end Zero

/-- **The bounds for all kernels.** -/
theorem exists_kernelBounds {β e K : ℝ} (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) :
    ∃ p : ℝ, 2 < p ∧ ∀ (L : ℕ) (u : ℝ → Fin 2 → Site) (C₀ : ℝ),
      (∀ R : ℝ, 1 ≤ R → pairKernel β (bOf β R) (u R 0) (u R 1) ≤ C₀) →
        ∀ A : Finset (Fin 2), ∃ C : ℝ, 1 ≤ C ∧ KernelBounds L p C fun R S => markKernel β (bOf β R) (u R) A S := by
  classical
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨p, hp, hav⟩ := exists_average_pairKernel_le hβ hpair hratio
  refine ⟨p, hp, fun L u C₀ hC₀ => ?_⟩
  obtain ⟨D₀, hD₀, hav⟩ := hav L
  obtain ⟨C₁, hC₁, hfirst⟩ := exists_first_bound hA L
  set D : ℝ := max 1 D₀ with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hb : ∀ R : ℝ, 1 ≤ R → 0 ≤ bOf β R := fun R hR => bOf_nonneg β (by linarith)
  have hA3 : (1 : ℝ) ≤ (2 * L + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
  have hnn : ∀ A : Finset (Fin 2), ∀ R : ℝ, 1 ≤ R → ∀ S, 0 ≤ markKernel β (bOf β R) (u R) A S := fun A R hR S =>
    markKernel_nonneg hβ hplus (hb R hR) (u R) A S
  -- no marked point
  have hzero : ∃ C : ℝ, 1 ≤ C ∧ KernelBounds L p C fun R S => markKernel β (bOf β R) (u R) ∅ S := by
    set C : ℝ := (2 * L + 1) ^ 3 * D + C₁ with hC
    have hC1 : 1 ≤ C := by nlinarith
    refine ⟨C, hC1, hnn ∅, fun R hR t ht n => ?_, fun R hR n => ?_⟩
    · have ht0 : 0 ≤ t ^ (4 / 3 : ℝ) := by have : 0 < t := by linarith
                                           positivity
      have hle : C₁ ≤ C := by nlinarith
      calc _ ≤ Real.exp (C₁ * t ^ (4 / 3 : ℝ)) := hfirst (u R) R hR t ht n
        _ ≤ Real.exp (C * t ^ (4 / 3 : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle ht0)
        _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hC1
    · refine (power_bound hA hp hD1 hR (fun x => ((hav R hR x).1).trans (le_max_right _ _)) (u R) n).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ((2 * L + 1) ^ 3 * D) ^ n ≤ C ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ ≤ C ^ (n + 1) := pow_le_pow_right₀ hC1 (by omega)
  obtain ⟨C₂, hC₂, h₂⟩ := hzero
  -- one marked point
  have hone : ∀ a : Fin 2, ∃ C : ℝ, 1 ≤ C ∧ KernelBounds L p C fun R S => markKernel β (bOf β R) (u R) {a} S := by
    intro a
    have hm := h₂.mark hp hC₂ hD1 (g := fun R x => pairKernel β (bOf β R) (u R a) x) (fun R x => pairKernel_nonneg hβ _ _ _)
      (fun R hR => ((hav R hR (u R a)).1).trans (le_max_right _ _)) fun R hR => ((hav R hR (u R a)).2).trans (le_max_right _ _)
    have hE : 1 ≤ 2 ^ p * D * C₂ := by
      have h3 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
      have h4 : 1 ≤ 2 ^ p * D := by nlinarith
      nlinarith
    have h5 := KernelBounds.of_le hp hE le_rfl (h₂.mono (by linarith) (by
      have h3 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
      have h4 : 1 ≤ 2 ^ p * D := by nlinarith
      nlinarith)) hm (hnn {a}) fun R hR S => by
        have h6 := markKernel_mark_le hβ hplus (hb R hR) (u R) {a} S a (Finset.mem_singleton_self a)
        rw [Finset.erase_singleton, Finset.sum_empty, zero_add] at h6
        have h7 := hnn ∅ R hR S
        linarith
    exact ⟨_, by
      rw [Real.one_rpow, mul_one]
      have h3 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith, h5⟩
  -- two marked points
  have htwo : ∃ C : ℝ, 1 ≤ C ∧ KernelBounds L p C fun R S => markKernel β (bOf β R) (u R) Finset.univ S := by
    obtain ⟨C₃, hC₃, h₃⟩ := hone 1
    have hm := h₃.mark hp hC₃ hD1 (g := fun R x => pairKernel β (bOf β R) (u R 0) x) (fun R x => pairKernel_nonneg hβ _ _ _)
      (fun R hR => ((hav R hR (u R 0)).1).trans (le_max_right _ _)) fun R hR => ((hav R hR (u R 0)).2).trans (le_max_right _ _)
    set E : ℝ := 2 ^ p * D * C₃ + C₂ with hE
    have h3 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
    have h4 : 1 ≤ 2 ^ p * D := by nlinarith
    have h4' : 0 ≤ 2 ^ p * D * C₃ := by positivity
    have hE1 : 1 ≤ E := by linarith
    have hc1 : 1 ≤ max 1 C₀ := le_max_left _ _
    have h5 := KernelBounds.of_le hp hE1 hc1 (h₂.mono (by linarith) (by linarith : C₂ ≤ E))
      (hm.mono h4' (by linarith : 2 ^ p * D * C₃ ≤ E)) (hnn Finset.univ) fun R hR S => by
        have h6 := markKernel_mark_le hβ hplus (hb R hR) (u R) Finset.univ S 0 (Finset.mem_univ 0)
        have h7 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        rw [h7, Finset.sum_singleton, Finset.erase_singleton] at h6
        have h8 := hnn ∅ R hR S
        exact h6.trans (add_le_add (mul_le_mul_of_nonneg_right ((hC₀ R hR).trans (le_max_right _ _)) h8) le_rfl)
    refine ⟨_, ?_, h5⟩
    have h9 : 1 ≤ (max 1 C₀) ^ p := Real.one_le_rpow hc1 (by linarith)
    have h10 : 1 ≤ 2 ^ p * (max 1 C₀) ^ p := by nlinarith
    nlinarith
  intro A
  have hcases : A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = Finset.univ := by revert A; decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact ⟨C₂, hC₂, h₂⟩
  · exact hone 0
  · exact hone 1
  · exact htwo

end RandomFieldIsing
