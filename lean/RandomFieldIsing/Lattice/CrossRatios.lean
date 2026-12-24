-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# From constant assignments to all assignments

A positive function `p(i, j)` of two spin configurations that satisfies the lattice condition of
Fortuin, Kasteleyn and Ginibre.  If the cross ratio of the four constant assignments is at most
`exp B`, then `p(i, j)` differs from the product of its marginals by at most the factor `exp (2 B)`,
and the same holds for the probabilities of any two events.
-/

@[expose] public section

open Finset

namespace RandomFieldIsing

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A positive joint weight with the lattice condition. -/
structure IsJointWeight (p : (I → Bool) → (J → Bool) → ℝ) : Prop where
  pos : ∀ i j, 0 < p i j
  super : ∀ i i' j j', p i j * p i' j' ≤ p (i ⊓ i') (j ⊓ j') * p (i ⊔ i') (j ⊔ j')

variable {p : (I → Bool) → (J → Bool) → ℝ}

/-- For ordered pairs the cross ratio is at least one. -/
theorem cross_mul_le (h : IsJointWeight p) {i i' : I → Bool} {j j' : J → Bool} (hi : i ≤ i')
    (hj : j ≤ j') : p i j' * p i' j ≤ p i j * p i' j' := by
  simpa only [inf_eq_left.mpr hi, inf_eq_right.mpr hj,
    sup_eq_right.mpr hi, sup_eq_left.mpr hj] using h.super i i' j' j

private noncomputable def logCross (p : (I → Bool) → (J → Bool) → ℝ)
    (i i' : I → Bool) (j j' : J → Bool) : ℝ :=
  Real.log (p i j) + Real.log (p i' j') -
    Real.log (p i j') - Real.log (p i' j)

private theorem logCross_le_iff (h : IsJointWeight p) {K : ℝ}
    (i i' : I → Bool) (j j' : J → Bool) :
    logCross p i i' j j' ≤ K ↔
      p i j * p i' j' ≤ Real.exp K * (p i j' * p i' j) := by
  rw [← Real.log_le_log_iff
    (mul_pos (h.pos i j) (h.pos i' j'))
    (mul_pos (Real.exp_pos K) (mul_pos (h.pos i j') (h.pos i' j)))]
  rw [Real.log_mul (ne_of_gt (h.pos i j)) (ne_of_gt (h.pos i' j')),
    Real.log_mul (ne_of_gt (Real.exp_pos K))
      (ne_of_gt (mul_pos (h.pos i j') (h.pos i' j))),
    Real.log_exp,
    Real.log_mul (ne_of_gt (h.pos i j')) (ne_of_gt (h.pos i' j))]
  unfold logCross
  constructor <;> intro hlog <;> linarith

private theorem logCross_nonneg (h : IsJointWeight p)
    {i i' : I → Bool} {j j' : J → Bool} (hi : i ≤ i') (hj : j ≤ j') :
    0 ≤ logCross p i i' j j' := by
  have hlog :=
    (Real.log_le_log_iff
      (mul_pos (h.pos i j') (h.pos i' j))
      (mul_pos (h.pos i j) (h.pos i' j'))).mpr (cross_mul_le h hi hj)
  rw [Real.log_mul (ne_of_gt (h.pos i j')) (ne_of_gt (h.pos i' j)),
    Real.log_mul (ne_of_gt (h.pos i j)) (ne_of_gt (h.pos i' j'))] at hlog
  unfold logCross
  linarith only [hlog]

/-- For ordered pairs the cross ratio is at most the one of the constant assignments. -/
theorem ordered_cross_le (h : IsJointWeight p) {B : ℝ}
    (hB : p ⊤ ⊤ * p ⊥ ⊥ ≤ Real.exp B * (p ⊤ ⊥ * p ⊥ ⊤)) {i i' : I → Bool} {j j' : J → Bool}
    (hi : i ≤ i') (hj : j ≤ j') : p i j * p i' j' ≤ Real.exp B * (p i j' * p i' j) := by
  have htotal : logCross p ⊥ ⊤ ⊥ ⊤ ≤ B := by
    apply (logCross_le_iff h ⊥ ⊤ ⊥ ⊤).mpr
    simpa only [mul_comm] using hB
  have hleft := logCross_nonneg h
    (bot_le : (⊥ : I → Bool) ≤ i)
    (bot_le : (⊥ : J → Bool) ≤ ⊤)
  have hright := logCross_nonneg h
    (le_top : i' ≤ (⊤ : I → Bool))
    (bot_le : (⊥ : J → Bool) ≤ ⊤)
  have hbottom := logCross_nonneg h hi
    (bot_le : (⊥ : J → Bool) ≤ j)
  have htop := logCross_nonneg h hi
    (le_top : j' ≤ (⊤ : J → Bool))
  apply (logCross_le_iff h i i' j j').mp
  dsimp only [logCross] at htotal hleft hright hbottom htop ⊢
  linarith only [htotal, hleft, hright, hbottom, htop]

/-- The cross ratio of any two pairs. -/
theorem cross_le (h : IsJointWeight p) {B : ℝ}
    (hB : p ⊤ ⊤ * p ⊥ ⊥ ≤ Real.exp B * (p ⊤ ⊥ * p ⊥ ⊤)) (i i' : I → Bool) (j j' : J → Bool) :
    p i j * p i' j' ≤ Real.exp (2 * B) * (p i j' * p i' j) := by
  have hupper (a : I → Bool) (b : J → Bool) :
      logCross p a ⊤ b ⊤ ≤ B := by
    apply (logCross_le_iff h a ⊤ b ⊤).mpr
    exact ordered_cross_le h hB le_top le_top
  have h1 := hupper i j
  have h2 := hupper i' j'
  have h3 := logCross_nonneg h
    (le_top : i ≤ (⊤ : I → Bool))
    (le_top : j' ≤ (⊤ : J → Bool))
  have h4 := logCross_nonneg h
    (le_top : i' ≤ (⊤ : I → Bool))
    (le_top : j ≤ (⊤ : J → Bool))
  apply (logCross_le_iff h i i' j j').mp
  dsimp only [logCross] at h1 h2 h3 h4 ⊢
  linarith only [h1, h2, h3, h4]

private theorem sum_cross_bound {α β : Type*}
    (q : α → β → ℝ) (C : ℝ)
    (H : ∀ a a' b b', q a b * q a' b' ≤ C * (q a b' * q a' b))
    (S U : Finset α) (T V : Finset β) :
    (∑ a ∈ S, ∑ b ∈ T, q a b) * (∑ a' ∈ U, ∑ b' ∈ V, q a' b') ≤
      C * ((∑ a ∈ S, ∑ b' ∈ V, q a b') *
        (∑ a' ∈ U, ∑ b ∈ T, q a' b)) := by
  classical
  have hswap :
      (∑ a ∈ S, ∑ b ∈ T, ∑ a' ∈ U, ∑ b' ∈ V, q a b' * q a' b) =
        (∑ a ∈ S, ∑ b' ∈ V, q a b') *
          (∑ a' ∈ U, ∑ b ∈ T, q a' b) := by
    calc
      (∑ a ∈ S, ∑ b ∈ T, ∑ a' ∈ U, ∑ b' ∈ V, q a b' * q a' b) =
          ∑ a ∈ S, ∑ a' ∈ U, ∑ b ∈ T, ∑ b' ∈ V,
            q a b' * q a' b := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = ∑ a ∈ S, ∑ a' ∈ U, ∑ b' ∈ V, ∑ b ∈ T,
          q a b' * q a' b := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro a' ha'
        rw [Finset.sum_comm]
      _ = ∑ a ∈ S, ∑ b' ∈ V, ∑ a' ∈ U, ∑ b ∈ T,
          q a b' * q a' b := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = (∑ a ∈ S, ∑ b' ∈ V, q a b') *
          (∑ a' ∈ U, ∑ b ∈ T, q a' b) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ a ∈ S, ∑ b ∈ T, q a b) * (∑ a' ∈ U, ∑ b' ∈ V, q a' b') =
        ∑ a ∈ S, ∑ b ∈ T, ∑ a' ∈ U, ∑ b' ∈ V,
          q a b * q a' b' := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, ∑ a' ∈ U, ∑ b' ∈ V,
        C * (q a b' * q a' b) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      apply Finset.sum_le_sum
      intro a' ha'
      apply Finset.sum_le_sum
      intro b' hb'
      exact H a a' b b'
    _ = C * ((∑ a ∈ S, ∑ b' ∈ V, q a b') *
        (∑ a' ∈ U, ∑ b ∈ T, q a' b)) := by
      simp_rw [← Finset.mul_sum]
      rw [hswap]

/-- **All events.**  The joint weight of two events against the product of the marginal weights. -/
theorem event_bounds (h : IsJointWeight p) {B : ℝ}
    (hB : p ⊤ ⊤ * p ⊥ ⊥ ≤ Real.exp B * (p ⊤ ⊥ * p ⊥ ⊤)) (E : Finset (I → Bool))
    (F : Finset (J → Bool)) :
    (∑ i ∈ E, ∑ j ∈ F, p i j) * (∑ i, ∑ j, p i j)
        ≤ Real.exp (2 * B) * ((∑ i ∈ E, ∑ j, p i j) * ∑ i, ∑ j ∈ F, p i j) ∧
      Real.exp (-(2 * B)) * ((∑ i ∈ E, ∑ j, p i j) * ∑ i, ∑ j ∈ F, p i j)
        ≤ (∑ i ∈ E, ∑ j ∈ F, p i j) * ∑ i, ∑ j, p i j := by
  classical
  constructor
  · exact sum_cross_bound p (Real.exp (2 * B)) (cross_le h hB)
      E Finset.univ F Finset.univ
  · have hrev :
        ((∑ i ∈ E, ∑ j, p i j) * ∑ i, ∑ j ∈ F, p i j) ≤
          Real.exp (2 * B) *
            ((∑ i ∈ E, ∑ j ∈ F, p i j) * ∑ i, ∑ j, p i j) :=
      sum_cross_bound p (Real.exp (2 * B)) (cross_le h hB)
        E Finset.univ Finset.univ F
    calc
      Real.exp (-(2 * B)) *
          ((∑ i ∈ E, ∑ j, p i j) * ∑ i, ∑ j ∈ F, p i j) ≤
          Real.exp (-(2 * B)) *
            (Real.exp (2 * B) *
              ((∑ i ∈ E, ∑ j ∈ F, p i j) * ∑ i, ∑ j, p i j)) :=
        mul_le_mul_of_nonneg_left hrev (le_of_lt (Real.exp_pos _))
      _ = (∑ i ∈ E, ∑ j ∈ F, p i j) * ∑ i, ∑ j, p i j := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end RandomFieldIsing
