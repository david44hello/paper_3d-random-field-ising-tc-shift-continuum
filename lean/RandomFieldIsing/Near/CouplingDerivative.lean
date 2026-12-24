-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.Finite

/-!
# Derivatives in the inverse temperature on a finite set

The couplings are `t A` and the fields `h₀ + t n`, so the exponent of the weight is linear in `t`.
-/

@[expose] public section

namespace RandomFieldIsing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exponent is linear in `t`. -/
private theorem weight_coupling (A : V → V → ℝ) (h₀ n : V → ℝ) (t : ℝ) (σ : V → Bool) :
    weight (fun u v => t * A u v) (fun v => h₀ v + t * n v) σ
      = Real.exp (∑ v, h₀ v * spin (σ v) + t * interaction A n σ) := by
  rw [weight]
  congr 1
  simp only [interaction, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∀ u v : V, 1 / 2 * (t * A u v * (spin (σ u) * spin (σ v)))
      = t * (1 / 2 * (A u v * (spin (σ u) * spin (σ v)))) := fun u v => by ring
  have h2 : ∀ v : V, t * n v * spin (σ v) = t * (n v * spin (σ v)) := fun v => by ring
  simp only [h1, h2]
  ring

private theorem hasDerivAt_sum_weight (A : V → V → ℝ) (h₀ n : V → ℝ) (F : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ∑ σ, weight (fun u v => t * A u v) (fun v => h₀ v + t * n v) σ * F σ)
      (∑ σ, weight (fun u v => t * A u v) (fun v => h₀ v + t * n v) σ * (F σ * interaction A n σ)) t := by
  simp only [weight_coupling]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  have h1 := (((hasDerivAt_id' t).mul_const (interaction A n σ)).const_add
    (∑ v, h₀ v * spin (σ v))).exp.mul_const (F σ)
  rw [one_mul] at h1
  exact h1.congr_deriv (by ring)

/-- The mean of a product with the exponent. -/
private theorem gibbsMean_mul_interaction (J A : V → V → ℝ) (g n : V → ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => F σ * interaction A n σ)
      = (1 / 2) * ∑ u, ∑ v, A u v * gibbsMean J g (fun σ => F σ * (spin (σ u) * spin (σ v)))
        + ∑ v, n v * gibbsMean J g fun σ => F σ * spin (σ v) := by
  have h1 : ∀ σ : V → Bool, weight J g σ * (F σ * interaction A n σ)
      = (1 / 2) * ∑ u, ∑ v, A u v * (weight J g σ * (F σ * (spin (σ u) * spin (σ v))))
        + ∑ v, n v * (weight J g σ * (F σ * spin (σ v))) := fun σ => by
    simp only [interaction, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    · exact Finset.sum_congr rfl fun v _ => by ring
  simp only [gibbsMean, h1, Finset.sum_add_distrib, ← Finset.mul_sum, add_div]
  congr 1
  · rw [mul_div_assoc, Finset.sum_comm, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, mul_div_assoc]
  · rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, mul_div_assoc]

/-- The derivative of a mean is the covariance with the exponent. -/
theorem hasDerivAt_gibbsMean_coupling (A : V → V → ℝ) (h₀ n : V → ℝ) (F : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun t => gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) F)
      ((1 / 2) * ∑ u, ∑ v, A u v
          * (gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) (fun σ => F σ * (spin (σ u) * spin (σ v)))
            - gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) F
              * gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) fun σ => spin (σ u) * spin (σ v))
        + ∑ v, n v * (gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) (fun σ => F σ * spin (σ v))
            - gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) F
              * gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) fun σ => spin (σ v))) t := by
  set J : V → V → ℝ := fun u v => t * A u v
  set g : V → ℝ := fun v => h₀ v + t * n v
  have hZ : ∑ σ, weight J g σ * (1 : ℝ) = partitionFn J g := by simp only [mul_one]; rfl
  have hZ0 := (partitionFn_pos J g).ne'
  have h1 := (hasDerivAt_sum_weight A h₀ n F t).div (hasDerivAt_sum_weight A h₀ n (fun _ => 1) t)
    (by change ∑ σ, weight J g σ * (1 : ℝ) ≠ 0; rw [hZ]; exact hZ0)
  have h2 : (fun t => gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) F)
      = (fun t => ∑ σ, weight (fun u v => t * A u v) (fun v => h₀ v + t * n v) σ * F σ)
        / fun t => ∑ σ, weight (fun u v => t * A u v) (fun v => h₀ v + t * n v) σ * (1 : ℝ) := by
    funext t
    simp only [Pi.div_apply, gibbsMean, partitionFn, mul_one]
  rw [h2]
  refine h1.congr_deriv ?_
  change ((∑ σ, weight J g σ * (F σ * interaction A n σ)) * (∑ σ, weight J g σ * (1 : ℝ))
      - (∑ σ, weight J g σ * F σ) * ∑ σ, weight J g σ * (1 * interaction A n σ))
      / (∑ σ, weight J g σ * (1 : ℝ)) ^ 2 = _
  rw [hZ]
  have h3 : ((∑ σ, weight J g σ * (F σ * interaction A n σ)) * partitionFn J g
      - (∑ σ, weight J g σ * F σ) * ∑ σ, weight J g σ * (1 * interaction A n σ)) / partitionFn J g ^ 2
      = gibbsMean J g (fun σ => F σ * interaction A n σ)
        - gibbsMean J g F * gibbsMean J g fun σ => 1 * interaction A n σ := by
    simp only [gibbsMean]
    field_simp
  rw [h3, gibbsMean_mul_interaction, gibbsMean_mul_interaction]
  simp only [one_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.mul_sum]
  have h4 : ∀ u v : V, gibbsMean J g F * (1 / 2 * (A u v * gibbsMean J g fun σ => spin (σ u) * spin (σ v)))
      = 1 / 2 * (A u v * (gibbsMean J g F * gibbsMean J g fun σ => spin (σ u) * spin (σ v))) := fun u v => by ring
  have h5 : ∀ v : V, gibbsMean J g F * (n v * gibbsMean J g fun σ => spin (σ v))
      = n v * (gibbsMean J g F * gibbsMean J g fun σ => spin (σ v)) := fun v => by ring
  simp only [h4, h5]
  ring

/-- The derivative of the logarithm of the partition function is the mean of the exponent. -/
theorem hasDerivAt_log_partitionFn (A : V → V → ℝ) (h₀ n : V → ℝ) (t : ℝ) :
    HasDerivAt (fun t => Real.log (partitionFn (fun u v => t * A u v) fun v => h₀ v + t * n v))
      ((1 / 2) * ∑ u, ∑ v, A u v
          * gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) (fun σ => spin (σ u) * spin (σ v))
        + ∑ v, n v * gibbsMean (fun u v => t * A u v) (fun v => h₀ v + t * n v) fun σ => spin (σ v)) t := by
  set J : V → V → ℝ := fun u v => t * A u v
  set g : V → ℝ := fun v => h₀ v + t * n v
  have h1 := hasDerivAt_sum_weight A h₀ n (fun _ => 1) t
  have h2 : (fun t => ∑ σ, weight (fun u v => t * A u v) (fun v => h₀ v + t * n v) σ * (1 : ℝ))
      = fun t => partitionFn (fun u v => t * A u v) fun v => h₀ v + t * n v := by
    funext t
    simp only [partitionFn, mul_one]
  rw [h2] at h1
  refine (h1.log (partitionFn_pos J g).ne').congr_deriv ?_
  have h3 := gibbsMean_mul_interaction J A g n fun _ => 1
  simp only [one_mul] at h3
  rw [← h3]
  simp only [gibbsMean, one_mul]
  rfl

end RandomFieldIsing
