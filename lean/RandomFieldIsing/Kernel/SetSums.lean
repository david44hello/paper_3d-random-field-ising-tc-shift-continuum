-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Sums over finite sets of functions with the pairing inequality

Let `k` be a nonnegative function of finite sets with `k S ≤ ∑_{b ∈ S, b ≠ a} G a b * k (S \ {a, b})` for every `a ∈ S`.
Then the sums `T n` of `k(S)^p` over the sets `S` of `n` elements of `Λ` satisfy
`T (n + 2) ≤ (n + 1)^(p - 1) / (n + 2) * (∑_{a, b} G(a, b)^p) * T n`.
Functions with one or two marked points in addition to `S` are reduced to `k` in the same way.
-/

@[expose] public section

open Finset

namespace RandomFieldIsing

variable {α : Type*} [DecidableEq α]

/-- The pairs of a set `S` of `n + 1` elements and a member `a` correspond to the pairs of `a` and `S \ {a}`. -/
theorem sum_powersetCard_erase_le (Λ : Finset α) (n : ℕ) {F : α → Finset α → ℝ} (hF : ∀ a S, 0 ≤ F a S) :
    ∑ S ∈ Λ.powersetCard (n + 1), ∑ a ∈ S, F a (S.erase a) ≤ ∑ a ∈ Λ, ∑ S ∈ Λ.powersetCard n, F a S := by
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine (Finset.sum_image (f := fun q : α × Finset α => F q.1 q.2)
    (g := fun p : (_ : Finset α) × α => (p.2, p.1.erase p.2)) (s := (Λ.powersetCard (n + 1)).sigma fun S => S) ?_).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hF _ _)
  · rintro ⟨S, a⟩ hp ⟨S', a'⟩ hp' h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hp hp'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h1 : S = S' := by rw [← Finset.insert_erase hp.2, h, Finset.insert_erase hp'.2]
    subst h1
    rfl
  · intro q hq
    obtain ⟨⟨S, a⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_sigma] at hp
    obtain ⟨hS, ha⟩ := hp
    simp only at hS ha
    obtain ⟨hSΛ, hcard⟩ := Finset.mem_powersetCard.mp hS
    rw [Finset.mem_product]
    exact ⟨hSΛ ha, Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset _ _).trans hSΛ, by rw [Finset.card_erase_of_mem ha, hcard]; omega⟩⟩

/-- The `p`-th power of a sum of products. -/
theorem rpow_sum_mul_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) {p : ℝ}
    (hp : 1 ≤ p) : (∑ i ∈ s, f i * g i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, f i ^ p * g i ^ p := by
  refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hp fun i _ => mul_nonneg (hf i) (hg i)).trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun i _ => Real.mul_rpow (hf i) (hg i)

variable {k : Finset α → ℝ} {G : α → α → ℝ} {p : ℝ}

/-- **Two elements less.** -/
theorem sum_rpow_step (hk : ∀ S, 0 ≤ k S) (hG : ∀ a b, 0 ≤ G a b)
    (hstep : ∀ S, ∀ a ∈ S, k S ≤ ∑ b ∈ S.erase a, G a b * k ((S.erase a).erase b)) (hp : 1 ≤ p) (Λ : Finset α)
    (n : ℕ) :
    ((n : ℝ) + 2) * ∑ S ∈ Λ.powersetCard (n + 2), k S ^ p
      ≤ ((n : ℝ) + 1) ^ (p - 1) * ((∑ a ∈ Λ, ∑ b ∈ Λ, G a b ^ p) * ∑ S ∈ Λ.powersetCard n, k S ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hc0 : 0 ≤ ((n : ℝ) + 1) ^ (p - 1) := by positivity
  -- one set
  have hone : ∀ S ∈ Λ.powersetCard (n + 2), ((n : ℝ) + 2) * k S ^ p
      ≤ ((n : ℝ) + 1) ^ (p - 1) * ∑ a ∈ S, ∑ b ∈ S.erase a, G a b ^ p * k ((S.erase a).erase b) ^ p := by
    intro S hS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have h1 : ∀ a ∈ S, k S ^ p
        ≤ ((n : ℝ) + 1) ^ (p - 1) * ∑ b ∈ S.erase a, G a b ^ p * k ((S.erase a).erase b) ^ p := fun a ha => by
      refine (Real.rpow_le_rpow (hk S) (hstep S a ha) hp0).trans ?_
      have h2 := rpow_sum_mul_le (S.erase a) (f := fun b => G a b) (g := fun b => k ((S.erase a).erase b))
        (fun b => hG a b) (fun b => hk _) hp
      rw [Finset.card_erase_of_mem ha, hcard] at h2
      push_cast at h2
      exact h2
    have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum] at h3
    push_cast at h3
    exact h3
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have hnn : ∀ (a : α) (S : Finset α), 0 ≤ ∑ b ∈ S, G a b ^ p * k (S.erase b) ^ p := fun a S =>
    Finset.sum_nonneg fun b _ => mul_nonneg (Real.rpow_nonneg (hG a b) _) (Real.rpow_nonneg (hk _) _)
  refine (sum_powersetCard_erase_le Λ (n + 1) (F := fun a S => ∑ b ∈ S, G a b ^ p * k (S.erase b) ^ p) hnn).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (sum_powersetCard_erase_le Λ n (F := fun b S => G a b ^ p * k S ^ p) fun b S =>
    mul_nonneg (Real.rpow_nonneg (hG a b) _) (Real.rpow_nonneg (hk _) _)).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm

/-- One marked point: it is paired with an element of `S`. -/
theorem sum_rpow_mark {k₁ : Finset α → ℝ} {g : α → ℝ} (hk : ∀ S, 0 ≤ k S) (hk₁ : ∀ S, 0 ≤ k₁ S) (hg : ∀ b, 0 ≤ g b)
    (hstep : ∀ S, k₁ S ≤ ∑ b ∈ S, g b * k (S.erase b)) (hp : 1 ≤ p) (Λ : Finset α) (n : ℕ) :
    ∑ S ∈ Λ.powersetCard (n + 1), k₁ S ^ p
      ≤ ((n : ℝ) + 1) ^ (p - 1) * ((∑ b ∈ Λ, g b ^ p) * ∑ S ∈ Λ.powersetCard n, k S ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hc0 : 0 ≤ ((n : ℝ) + 1) ^ (p - 1) := by positivity
  have hone : ∀ S ∈ Λ.powersetCard (n + 1), k₁ S ^ p
      ≤ ((n : ℝ) + 1) ^ (p - 1) * ∑ b ∈ S, g b ^ p * k (S.erase b) ^ p := by
    intro S hS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    refine (Real.rpow_le_rpow (hk₁ S) (hstep S) hp0).trans ?_
    have h2 := rpow_sum_mul_le S (f := g) (g := fun b => k (S.erase b)) hg (fun b => hk _) hp
    rw [hcard] at h2
    push_cast at h2
    exact h2
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  refine (sum_powersetCard_erase_le Λ n (F := fun b S => g b ^ p * k S ^ p) fun b S =>
    mul_nonneg (Real.rpow_nonneg (hg b) _) (Real.rpow_nonneg (hk _) _)).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm

/-- `(x + y)^p ≤ 2^(p - 1) (x^p + y^p)`. -/
theorem add_rpow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    (x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin 2)) (f := ![x, y]) hp
    fun i _ => by fin_cases i <;> [exact hx; exact hy]
  simpa using h

end RandomFieldIsing
