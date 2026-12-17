-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cross ratios of positive tables and monotone likelihood ratios of Ising marginals

* For a positive table `p(a,b)` on two finite bounded orders with monotone likelihood ratios,
  every absolute log cross ratio, and every absolute log ratio of the conditional probabilities
  `p(a ∣ b) / p(a ∣ b')`, is at most twice the corner contrast
  `log(p(⊤,⊤) p(⊥,⊥) / (p(⊤,⊥) p(⊥,⊤)))`.
* On a finite ferromagnetic graph the Gibbs weight is log-supermodular on the distributive
  lattice of spin configurations. By the four functions theorem, the partition sums with
  prescribed spins on two sets `U` and `W` (and pins on `P`) have monotone likelihood ratios.
-/

@[expose] public section

namespace RandomFieldIsing

open Finset

/-! ## Cross ratios of a positive table -/

section Table

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [BoundedOrder α] [BoundedOrder β]

omit [PartialOrder α] [PartialOrder β] [BoundedOrder α] [BoundedOrder β] in
/-- The logarithm of a cross ratio of a positive table, as an alternating sum of logarithms. -/
lemma crossratios_log_cross (p : α → β → ℝ) (hp : ∀ a b, 0 < p a b) (a a' : α) (b b' : β) :
    Real.log (p a b * p a' b' / (p a b' * p a' b)) =
      Real.log (p a b) + Real.log (p a' b') - Real.log (p a b') - Real.log (p a' b) := by
  have h1 := hp a b
  have h2 := hp a' b'
  have h3 := hp a b'
  have h4 := hp a' b
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne',
    Real.log_mul h3.ne' h4.ne']
  ring

omit [BoundedOrder α] [BoundedOrder β] in
/-- Monotone likelihood ratios in logarithmic form. -/
lemma crossratios_log_mlr (p : α → β → ℝ) (hp : ∀ a b, 0 < p a b)
    (hmlr : ∀ a a' b b', a' ≤ a → b' ≤ b → p a b' * p a' b ≤ p a b * p a' b')
    (a a' : α) (b b' : β) (ha : a' ≤ a) (hb : b' ≤ b) :
    Real.log (p a b') + Real.log (p a' b) ≤ Real.log (p a b) + Real.log (p a' b') := by
  rw [← Real.log_mul (hp a b').ne' (hp a' b).ne', ← Real.log_mul (hp a b).ne' (hp a' b').ne']
  exact Real.log_le_log (mul_pos (hp a b') (hp a' b)) (hmlr a a' b b' ha hb)

/-- The log cross ratio of the rectangle `[⊥, x] × [⊥, y]` lies between `0` and the corner
contrast: the rest of `[⊥, ⊤] × [⊥, ⊤]` is filled by three rectangles with nonnegative log
cross ratios. -/
lemma crossratios_corner_bounds (p : α → β → ℝ) (hp : ∀ a b, 0 < p a b)
    (hmlr : ∀ a a' b b', a' ≤ a → b' ≤ b → p a b' * p a' b ≤ p a b * p a' b') (x : α) (y : β) :
    0 ≤ Real.log (p x y) - Real.log (p ⊥ y) - Real.log (p x ⊥) + Real.log (p ⊥ ⊥) ∧
      Real.log (p x y) - Real.log (p ⊥ y) - Real.log (p x ⊥) + Real.log (p ⊥ ⊥) ≤
        Real.log (p ⊤ ⊤) + Real.log (p ⊥ ⊥) - Real.log (p ⊤ ⊥) - Real.log (p ⊥ ⊤) := by
  have g := crossratios_log_mlr p hp hmlr x ⊥ y ⊥ bot_le bot_le
  have r1 := crossratios_log_mlr p hp hmlr ⊤ x ⊤ y le_top le_top
  have r2 := crossratios_log_mlr p hp hmlr x ⊥ ⊤ y bot_le le_top
  have r3 := crossratios_log_mlr p hp hmlr ⊤ x y ⊥ le_top bot_le
  constructor <;> linarith

/-- Every absolute log cross ratio is at most twice the corner contrast. -/
lemma crossratios_abs_cross_le (p : α → β → ℝ) (hp : ∀ a b, 0 < p a b)
    (hmlr : ∀ a a' b b', a' ≤ a → b' ≤ b → p a b' * p a' b ≤ p a b * p a' b')
    (a a' : α) (b b' : β) :
    |Real.log (p a b * p a' b' / (p a b' * p a' b))| ≤
      2 * Real.log (p ⊤ ⊤ * p ⊥ ⊥ / (p ⊤ ⊥ * p ⊥ ⊤)) := by
  rw [crossratios_log_cross p hp, crossratios_log_cross p hp]
  have g1 := crossratios_corner_bounds p hp hmlr a b
  have g2 := crossratios_corner_bounds p hp hmlr a' b'
  have g3 := crossratios_corner_bounds p hp hmlr a b'
  have g4 := crossratios_corner_bounds p hp hmlr a' b
  rw [abs_le]
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2]

variable [Fintype α]

/-- The conditional probabilities change by at most the factor `exp(2K)`, `K` the corner
contrast: `p(a,b) ∑ₓ p(x,b') ≤ exp(2K) p(a,b') ∑ₓ p(x,b)`. -/
lemma crossratios_cond_le (p : α → β → ℝ) (hp : ∀ a b, 0 < p a b)
    (hmlr : ∀ a a' b b', a' ≤ a → b' ≤ b → p a b' * p a' b ≤ p a b * p a' b')
    (a : α) (b b' : β) :
    p a b * ∑ x, p x b' ≤
      Real.exp (2 * Real.log (p ⊤ ⊤ * p ⊥ ⊥ / (p ⊤ ⊥ * p ⊥ ⊤))) * (p a b' * ∑ x, p x b) := by
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hc := (abs_le.mp (crossratios_abs_cross_le p hp hmlr a x b b')).2
  have hden : 0 < p a b' * p x b := mul_pos (hp a b') (hp x b)
  rw [Real.log_le_iff_le_exp (div_pos (mul_pos (hp a b) (hp x b')) hden),
    div_le_iff₀ hden] at hc
  exact hc

/-- The logarithmic form of `crossratios_cond_le`. -/
lemma crossratios_log_cond_le (p : α → β → ℝ) (hp : ∀ a b, 0 < p a b)
    (hmlr : ∀ a a' b b', a' ≤ a → b' ≤ b → p a b' * p a' b ≤ p a b * p a' b')
    (a : α) (b b' : β) :
    Real.log (p a b * ∑ x, p x b') ≤
      2 * Real.log (p ⊤ ⊤ * p ⊥ ⊥ / (p ⊤ ⊥ * p ⊥ ⊤)) + Real.log (p a b' * ∑ x, p x b) := by
  have hZ : 0 < ∑ x, p x b := Finset.sum_pos (fun x _ => hp x b) Finset.univ_nonempty
  have hZ' : 0 < ∑ x, p x b' := Finset.sum_pos (fun x _ => hp x b') Finset.univ_nonempty
  have key := Real.log_le_log (mul_pos (hp a b) hZ') (crossratios_cond_le p hp hmlr a b b')
  rwa [Real.log_mul (Real.exp_pos _).ne' (mul_pos (hp a b') hZ).ne', Real.log_exp] at key

end Table

/-- For a positive table on two finite bounded orders with monotone likelihood ratios, every
absolute log cross ratio, and every absolute log ratio of the conditional probabilities
`p(a ∣ b) / p(a ∣ b')`, is at most twice the corner contrast. -/
theorem lemma_3_2_table_bridge_proof {α β : Type*} [Fintype α] [Fintype β] [PartialOrder α]
    [PartialOrder β] [BoundedOrder α] [BoundedOrder β] (p : α → β → ℝ) (hp : ∀ a b, 0 < p a b)
    (hmlr : ∀ a a' b b', a' ≤ a → b' ≤ b → p a b' * p a' b ≤ p a b * p a' b') :
    (∀ a a' b b', |Real.log (p a b * p a' b' / (p a b' * p a' b))| ≤
        2 * Real.log (p ⊤ ⊤ * p ⊥ ⊥ / (p ⊤ ⊥ * p ⊥ ⊤))) ∧
      ∀ a b b', |Real.log ((p a b / ∑ x, p x b) / (p a b' / ∑ x, p x b'))| ≤
        2 * Real.log (p ⊤ ⊤ * p ⊥ ⊥ / (p ⊤ ⊥ * p ⊥ ⊤)) := by
  refine ⟨crossratios_abs_cross_le p hp hmlr, fun a b b' => ?_⟩
  have hZ : 0 < ∑ x, p x b := Finset.sum_pos (fun x _ => hp x b) Finset.univ_nonempty
  have hZ' : 0 < ∑ x, p x b' := Finset.sum_pos (fun x _ => hp x b') Finset.univ_nonempty
  have up := crossratios_log_cond_le p hp hmlr a b b'
  have down := crossratios_log_cond_le p hp hmlr a b' b
  rw [div_div_div_eq, Real.log_div (mul_pos (hp a b) hZ').ne' (mul_pos hZ (hp a b')).ne',
    mul_comm (∑ x, p x b) (p a b')]
  rw [abs_le]
  constructor <;> linarith

/-! ## Log-supermodularity of the ferromagnetic Gibbs weight -/

section Ising

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two-by-two rearrangement inequality for values `±1`, on Booleans. -/
lemma crossratios_bool_pair (x x' y y' : Bool) :
    (if x then (1 : ℝ) else -1) * (if y then 1 else -1) +
        (if x' then (1 : ℝ) else -1) * (if y' then 1 else -1) ≤
      (if (x && x') then (1 : ℝ) else -1) * (if (y && y') then 1 else -1) +
        (if (x || x') then (1 : ℝ) else -1) * (if (y || y') then 1 else -1) := by
  cases x <;> cases x' <;> cases y <;> cases y' <;> norm_num

/-- The values `±1` of Booleans are modular. -/
lemma crossratios_bool_sum (x x' : Bool) :
    (if x then (1 : ℝ) else -1) + (if x' then (1 : ℝ) else -1) =
      (if (x && x') then (1 : ℝ) else -1) + (if (x || x') then (1 : ℝ) else -1) := by
  cases x <;> cases x' <;> norm_num

omit [Fintype V] [DecidableEq V] in
/-- A two-by-two rearrangement inequality for spins: replacing two configurations by their
meet and join does not decrease `σ_u σ_v + σ'_u σ'_v`. -/
lemma crossratios_spin_pair (σ σ' : V → Bool) (u v : V) :
    spin σ u * spin σ v + spin σ' u * spin σ' v ≤
      spin (σ ⊓ σ') u * spin (σ ⊓ σ') v + spin (σ ⊔ σ') u * spin (σ ⊔ σ') v :=
  crossratios_bool_pair (σ u) (σ' u) (σ v) (σ' v)

omit [Fintype V] [DecidableEq V] in
/-- The single spins are modular: `σ_v + σ'_v = (σ ⊓ σ')_v + (σ ⊔ σ')_v`. -/
lemma crossratios_spin_sum (σ σ' : V → Bool) (v : V) :
    spin σ v + spin σ' v = spin (σ ⊓ σ') v + spin (σ ⊔ σ') v :=
  crossratios_bool_sum (σ v) (σ' v)

omit [DecidableEq V] in
/-- With nonnegative couplings the energy is supermodular. -/
lemma crossratios_energy_supermod {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (σ σ' : V → Bool) :
    energy J h σ + energy J h σ' ≤ energy J h (σ ⊓ σ') + energy J h (σ ⊔ σ') := by
  have hpair : ∑ u, ∑ v, J u v * spin σ u * spin σ v + ∑ u, ∑ v, J u v * spin σ' u * spin σ' v ≤
      ∑ u, ∑ v, J u v * spin (σ ⊓ σ') u * spin (σ ⊓ σ') v +
        ∑ u, ∑ v, J u v * spin (σ ⊔ σ') u * spin (σ ⊔ σ') v := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have := mul_le_mul_of_nonneg_left (crossratios_spin_pair σ σ' u v) (hJ u v)
    linarith
  have hfield : ∑ v, h v * spin σ v + ∑ v, h v * spin σ' v =
      ∑ v, h v * spin (σ ⊓ σ') v + ∑ v, h v * spin (σ ⊔ σ') v := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    linear_combination h v * crossratios_spin_sum σ σ' v
  unfold energy
  linarith

omit [DecidableEq V] in
/-- With nonnegative couplings the Gibbs weight is log-supermodular. -/
lemma crossratios_weight_supermod {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (σ σ' : V → Bool) :
    weight J h σ * weight J h σ' ≤ weight J h (σ ⊓ σ') * weight J h (σ ⊔ σ') := by
  unfold weight
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (crossratios_energy_supermod hJ h σ σ')

/-- The Gibbs weight restricted to a set of configurations, extended by `0`. -/
noncomputable def crossratios_restrict (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (σ : V → Bool) : ℝ :=
  if σ ∈ S then weight J h σ else 0

omit [DecidableEq V] in
lemma crossratios_restrict_nonneg (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) :
    0 ≤ crossratios_restrict J h S := fun σ => by
  unfold crossratios_restrict
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma crossratios_sum_restrict (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) :
    ∑ σ, crossratios_restrict J h S σ = partitionOn J h S := by
  simp only [crossratios_restrict, Finset.sum_ite_mem_eq, partitionOn]

/-- The four functions theorem for the ferromagnetic weight: if the meets of `A₁ × A₂` lie in
`B₂` and the joins in `B₁`, then `Z(A₁) Z(A₂) ≤ Z(B₁) Z(B₂)`. -/
lemma crossratios_partition_le {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (A₁ A₂ B₁ B₂ : Finset (V → Bool)) (hsup : ∀ σ ∈ A₁, ∀ σ' ∈ A₂, σ ⊔ σ' ∈ B₁)
    (hinf : ∀ σ ∈ A₁, ∀ σ' ∈ A₂, σ ⊓ σ' ∈ B₂) :
    partitionOn J h A₁ * partitionOn J h A₂ ≤ partitionOn J h B₁ * partitionOn J h B₂ := by
  have key := four_functions_theorem_univ (crossratios_restrict J h A₁)
    (crossratios_restrict J h A₂) (crossratios_restrict J h B₂) (crossratios_restrict J h B₁)
    (crossratios_restrict_nonneg J h A₁) (crossratios_restrict_nonneg J h A₂)
    (crossratios_restrict_nonneg J h B₂) (crossratios_restrict_nonneg J h B₁) ?_
  · simpa only [crossratios_sum_restrict, mul_comm (partitionOn J h B₂)] using key
  intro σ σ'
  by_cases h₁ : σ ∈ A₁
  · by_cases h₂ : σ' ∈ A₂
    · simp only [crossratios_restrict, h₁, h₂, hinf σ h₁ σ' h₂, hsup σ h₁ σ' h₂, ite_true]
      exact crossratios_weight_supermod hJ h σ σ'
    · simp only [crossratios_restrict, h₂, ite_false, mul_zero]
      exact mul_nonneg (crossratios_restrict_nonneg J h B₂ _)
        (crossratios_restrict_nonneg J h B₁ _)
  · simp only [crossratios_restrict, h₁, ite_false, zero_mul]
    exact mul_nonneg (crossratios_restrict_nonneg J h B₂ _) (crossratios_restrict_nonneg J h B₁ _)

/-- Membership in the configurations with pins `τ` on `P`, spins `c` on `U` and `d` on `W`. -/
lemma crossratios_mem_iff (P U W : Finset V) (τ c d σ : V → Bool) :
    σ ∈ (pinnedTo P τ).filter (fun σ => (∀ v ∈ U, σ v = c v) ∧ ∀ v ∈ W, σ v = d v) ↔
      (∀ v ∈ P, σ v = τ v) ∧ (∀ v ∈ U, σ v = c v) ∧ ∀ v ∈ W, σ v = d v := by
  simp [pinnedTo]

end Ising

/-- On a finite ferromagnetic graph with fields and pins on `P`, the joint weights `p(a,b)` of
the assignments `a` on `U` and `b` on `W` have monotone likelihood ratios:
`p(a,b') p(a',b) ≤ p(a,b) p(a',b')` when `a ≥ a'` on `U` and `b ≥ b'` on `W`. -/
theorem lemma_3_2_monotone_odds_proof {V : Type*} [Fintype V] [DecidableEq V]
    {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ) (P : Finset V)
    (τ : V → Bool) (U W : Finset V) (a a' b b' : V → Bool) (ha : ∀ v ∈ U, a' v ≤ a v)
    (hb : ∀ v ∈ W, b' v ≤ b v) :
    partitionOn J h ((pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a v) ∧ ∀ v ∈ W, σ v = b' v) *
        partitionOn J h
          ((pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a' v) ∧ ∀ v ∈ W, σ v = b v) ≤
      partitionOn J h ((pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a v) ∧ ∀ v ∈ W, σ v = b v) *
        partitionOn J h
          ((pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a' v) ∧ ∀ v ∈ W, σ v = b' v) := by
  apply crossratios_partition_le hJ.nonneg h
  · intro σ hσ σ' hσ'
    rw [crossratios_mem_iff] at hσ hσ' ⊢
    obtain ⟨hP, hU, hW⟩ := hσ
    obtain ⟨hP', hU', hW'⟩ := hσ'
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ <;> rw [Pi.sup_apply]
    · rw [hP v hv, hP' v hv, sup_idem]
    · rw [hU v hv, hU' v hv, sup_eq_left.mpr (ha v hv)]
    · rw [hW v hv, hW' v hv, sup_eq_right.mpr (hb v hv)]
  · intro σ hσ σ' hσ'
    rw [crossratios_mem_iff] at hσ hσ' ⊢
    obtain ⟨hP, hU, hW⟩ := hσ
    obtain ⟨hP', hU', hW'⟩ := hσ'
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ <;> rw [Pi.inf_apply]
    · rw [hP v hv, hP' v hv, inf_idem]
    · rw [hU v hv, hU' v hv, inf_eq_right.mpr (ha v hv)]
    · rw [hW v hv, hW' v hv, inf_eq_left.mpr (hb v hv)]

end RandomFieldIsing
