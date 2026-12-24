-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.Reveal

/-!
# Removing the external field from a cross ratio

Lemma 3.2 of the paper, first part: the cross ratio of the partition functions with the boundary fields `± h₁ ± h₂` is
largest without an external field.
-/

@[expose] public section

namespace RandomFieldIsing

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The couplings of the model with two further sites: `h₁` couples to the site `true`, `h₂` to the site `false`. -/
private def ghostCoupling (J : V → V → ℝ) (h₁ h₂ : V → ℝ) : V ⊕ Bool → V ⊕ Bool → ℝ
  | .inl u, .inl v => J u v
  | .inl u, .inr b => bif b then h₁ u else h₂ u
  | .inr b, .inl v => bif b then h₁ v else h₂ v
  | .inr _, .inr _ => 0

/-- The field of the model with two further sites. -/
private def ghostField (g : V → ℝ) (a c : ℝ) : V ⊕ Bool → ℝ
  | .inl v => g v
  | .inr b => bif b then a else c

/-- A configuration of the larger model. -/
private def ghostEquiv (V : Type) : (V → Bool) × Bool × Bool ≃ (V ⊕ Bool → Bool) where
  toFun p := Sum.elim p.1 fun b => bif b then p.2.1 else p.2.2
  invFun ω := (fun v => ω (.inl v), ω (.inr true), ω (.inr false))
  left_inv _ := rfl
  right_inv ω := by
    funext w
    rcases w with v | (_ | _) <;> rfl

private theorem ghost_interaction (J : V → V → ℝ) (g h₁ h₂ : V → ℝ) (a c : ℝ) (σ : V → Bool) (s t : Bool) :
    interaction (ghostCoupling J h₁ h₂) (ghostField g a c) (ghostEquiv V (σ, s, t))
      = (a * spin s + c * spin t)
        + interaction J (fun v => g v + (spin s * h₁ v + spin t * h₂ v)) σ := by
  have e1 : ∀ v, ghostEquiv V (σ, s, t) (.inl v) = σ v := fun _ => rfl
  have e2 : ghostEquiv V (σ, s, t) (.inr true) = s := rfl
  have e3 : ghostEquiv V (σ, s, t) (.inr false) = t := rfl
  simp only [interaction, Fintype.sum_sum_type, Fintype.sum_bool, e1, e2, e3, ghostCoupling, ghostField,
    cond_true, cond_false, zero_mul, add_zero, Finset.sum_add_distrib, add_mul]
  have h1 : ∀ (h : V → ℝ) (r : ℝ), ∑ v, h v * (spin (σ v) * r) = ∑ v, r * h v * spin (σ v) :=
    fun h r => Finset.sum_congr rfl fun v _ => by ring
  have h2 : ∀ (h : V → ℝ) (r : ℝ), ∑ v, h v * (r * spin (σ v)) = ∑ v, r * h v * spin (σ v) :=
    fun h r => Finset.sum_congr rfl fun v _ => by ring
  rw [h1, h1, h2, h2]
  ring

private theorem ghost_sum (J : V → V → ℝ) (g h₁ h₂ : V → ℝ) (a c : ℝ) (F : Bool → Bool → ℝ) :
    ∑ ω, weight (ghostCoupling J h₁ h₂) (ghostField g a c) ω * F (ω (.inr true)) (ω (.inr false))
      = ∑ s : Bool, ∑ t : Bool, Real.exp (a * spin s + c * spin t)
          * partitionFn J (fun v => g v + (spin s * h₁ v + spin t * h₂ v)) * F s t := by
  rw [← Equiv.sum_comp (ghostEquiv V), Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [partitionFn, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [weight, ghost_interaction, Real.exp_add]
  rfl

/-- The covariance of the two further spins, when the four weights are `p, q, q, p`. -/
private theorem ghost_mean (J : V → V → ℝ) (g h₁ h₂ : V → ℝ) (a c p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h11 : Real.exp (a + c) * partitionFn J (fun v => g v + (h₁ v + h₂ v)) = p)
    (h10 : Real.exp (a - c) * partitionFn J (fun v => g v + (h₁ v - h₂ v)) = q)
    (h01 : Real.exp (-(a - c)) * partitionFn J (fun v => g v - (h₁ v - h₂ v)) = q)
    (h00 : Real.exp (-(a + c)) * partitionFn J (fun v => g v - (h₁ v + h₂ v)) = p) :
    gibbsMean (ghostCoupling J h₁ h₂) (ghostField g a c) (fun ω => spin (ω (.inr true)) * spin (ω (.inr false)))
        = (p - q) / (p + q) ∧
      spinMean (ghostCoupling J h₁ h₂) (ghostField g a c) (.inr true) = 0 := by
  have key : ∀ F : Bool → Bool → ℝ,
      ∑ ω, weight (ghostCoupling J h₁ h₂) (ghostField g a c) ω * F (ω (.inr true)) (ω (.inr false))
        = p * F true true + q * F true false + (q * F false true + p * F false false) := by
    intro F
    have e11 : (fun v => g v + (1 * h₁ v + 1 * h₂ v)) = fun v => g v + (h₁ v + h₂ v) := funext fun v => by ring
    have e10 : (fun v => g v + (1 * h₁ v + -1 * h₂ v)) = fun v => g v + (h₁ v - h₂ v) := funext fun v => by ring
    have e01 : (fun v => g v + (-1 * h₁ v + 1 * h₂ v)) = fun v => g v - (h₁ v - h₂ v) := funext fun v => by ring
    have e00 : (fun v => g v + (-1 * h₁ v + -1 * h₂ v)) = fun v => g v - (h₁ v + h₂ v) := funext fun v => by ring
    rw [ghost_sum, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [spin, if_true, Bool.false_eq_true, if_false]
    rw [e11, e10, e01, e00, show a * 1 + c * 1 = a + c by ring, show a * 1 + c * -1 = a - c by ring,
      show a * -1 + c * 1 = -(a - c) by ring, show a * -1 + c * -1 = -(a + c) by ring, h11, h10, h01, h00]
  have hZ : partitionFn (ghostCoupling J h₁ h₂) (ghostField g a c) = 2 * (p + q) := by
    have h := key fun _ _ => 1
    simp only [mul_one] at h
    rw [partitionFn, h]
    ring
  refine ⟨?_, ?_⟩
  · rw [gibbsMean, key fun s t => spin s * spin t, hZ]
    simp only [spin, if_true, Bool.false_eq_true, if_false]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  · rw [spinMean, gibbsMean, key fun s _ => spin s]
    simp only [spin, if_true, Bool.false_eq_true, if_false]
    rw [show p * 1 + q * 1 + (q * -1 + p * -1) = 0 by ring, zero_div]

theorem partitionFn_neg (J : V → V → ℝ) (g : V → ℝ) : partitionFn J (fun v => -g v) = partitionFn J g := by
  have hflip : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by funext v; simp
  unfold partitionFn
  rw [← Equiv.sum_comp hflip.toPerm]
  exact Finset.sum_congr rfl fun σ _ => weight_flip J g σ

/-- The cross ratio in the external field `g` is at most the one without external field. -/
theorem partitionFn_cross_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0)
    (hJ0 : ∀ u v, 0 ≤ J u v) (g h₁ h₂ : V → ℝ) (h₁0 : ∀ v, 0 ≤ h₁ v) (h₂0 : ∀ v, 0 ≤ h₂ v) :
    partitionFn J (fun v => g v + (h₁ v + h₂ v)) * partitionFn J (fun v => g v - (h₁ v + h₂ v))
        * partitionFn J (fun v => h₁ v - h₂ v) ^ 2
      ≤ partitionFn J (fun v => h₁ v + h₂ v) ^ 2
        * (partitionFn J (fun v => g v + (h₁ v - h₂ v)) * partitionFn J (fun v => g v - (h₁ v - h₂ v))) := by
  have hK : ∀ u v, ghostCoupling J h₁ h₂ u v = ghostCoupling J h₁ h₂ v u := by
    rintro (u | b) (v | b') <;> simp only [ghostCoupling]
    exact hJ u v
  have hK' : ∀ u, ghostCoupling J h₁ h₂ u u = 0 := by
    rintro (u | b) <;> simp only [ghostCoupling]
    exact hJ' u
  have hK0 : ∀ u v, 0 ≤ ghostCoupling J h₁ h₂ u v := by
    rintro (u | (_ | _)) (v | (_ | _)) <;> simp only [ghostCoupling, cond_true, cond_false, le_refl, hJ0, h₁0, h₂0]
  have hA := partitionFn_pos J fun v => g v + (h₁ v + h₂ v)
  have hD := partitionFn_pos J fun v => g v - (h₁ v + h₂ v)
  have hB := partitionFn_pos J fun v => g v + (h₁ v - h₂ v)
  have hC := partitionFn_pos J fun v => g v - (h₁ v - h₂ v)
  have hP := partitionFn_pos J fun v => h₁ v + h₂ v
  have hQ := partitionFn_pos J fun v => h₁ v - h₂ v
  -- two positive numbers are balanced by a factor and its inverse
  have hbal : ∀ x y : ℝ, 0 < x → 0 < y → ∃ r : ℝ, Real.exp (-r) * y = Real.exp r * x ∧
      (Real.exp r * x) ^ 2 = x * y := fun x y hx hy => by
    refine ⟨Real.log (y / x) / 2, ?_⟩
    have h1 : Real.exp (Real.log (y / x) / 2) * Real.exp (Real.log (y / x) / 2) = y / x := by
      rw [← Real.exp_add, add_halves, Real.exp_log (div_pos hy hx)]
    have h2 := Real.exp_pos (Real.log (y / x) / 2)
    rw [Real.exp_neg]
    generalize Real.exp (Real.log (y / x) / 2) = w at *
    have h3 : w * w * x = y := by rw [h1]; field_simp
    refine ⟨?_, by rw [← h3]; ring⟩
    rw [← h3]
    field_simp
  obtain ⟨r, hr1, hr2⟩ := hbal _ _ hA hD
  obtain ⟨t, ht1, ht2⟩ := hbal _ _ hB hC
  obtain ⟨m1, m2⟩ := ghost_mean J g h₁ h₂ ((r + t) / 2) ((r - t) / 2) _ _
    (mul_pos (Real.exp_pos r) hA) (mul_pos (Real.exp_pos t) hB)
    (by rw [show (r + t) / 2 + (r - t) / 2 = r by ring]) (by rw [show (r + t) / 2 - (r - t) / 2 = t by ring])
    (by rw [show (r + t) / 2 - (r - t) / 2 = t by ring, ht1]) (by rw [show (r + t) / 2 + (r - t) / 2 = r by ring, hr1])
  obtain ⟨m3, -⟩ := ghost_mean J (fun _ => 0) h₁ h₂ 0 0 _ _ hP hQ
    (by simp only [add_zero, zero_add, Real.exp_zero, one_mul]) (by simp only [sub_zero, zero_add, Real.exp_zero, one_mul])
    (by simp only [sub_zero, neg_zero, zero_sub, Real.exp_zero, one_mul]; exact partitionFn_neg J fun v => h₁ v - h₂ v)
    (by simp only [add_zero, neg_zero, zero_sub, Real.exp_zero, one_mul]; exact partitionFn_neg J fun v => h₁ v + h₂ v)
  have h0 : ghostField (fun _ : V => (0 : ℝ)) 0 0 = fun _ => 0 := by
    funext w
    rcases w with v | (_ | _) <;> rfl
  have h := spin_cov_le (ghostCoupling J h₁ h₂) hK hK' hK0 (ghostField g ((r + t) / 2) ((r - t) / 2)) (.inr true)
    (.inr false)
  rw [h0] at m3
  rw [m1, m2, m3, zero_mul, sub_zero] at h
  have hp := mul_pos (Real.exp_pos r) hA
  have hq := mul_pos (Real.exp_pos t) hB
  rw [← hr2, ← ht2]
  generalize Real.exp r * partitionFn J (fun v => g v + (h₁ v + h₂ v)) = p at *
  generalize Real.exp t * partitionFn J (fun v => g v + (h₁ v - h₂ v)) = q at *
  generalize partitionFn J (fun v => h₁ v + h₂ v) = P at *
  generalize partitionFn J (fun v => h₁ v - h₂ v) = Q at *
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have h4 : p * Q ≤ P * q := by nlinarith
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h4 2

end RandomFieldIsing
