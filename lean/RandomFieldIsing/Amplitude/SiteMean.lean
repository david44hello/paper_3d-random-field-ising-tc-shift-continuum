-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.Quotient
public import RandomFieldIsing.Weak.SmallMean
public import RandomFieldIsing.Weak.Mean

/-!
# The mean of one spin in infinite volume as a function of the field

`siteMean β k x` is the mean of the spin at `x` in the infinite-volume state in the field `k`.  It is a bounded measurable
function of the field, its dependence on the field at `j` is Lipschitz with the zero-field pair function as the constant,
and in a symmetric random field with amplitudes `a` its mean is zero and its mean square at most `∑ (|a j| G(x, j))²`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The mean of the spin at `x` in the infinite-volume state in the field `k`. -/
noncomputable def siteMean (β : ℝ) (k : Site → ℝ) (x : Site) : ℝ :=
  ∫ σ, spin (σ x) ∂(fieldState β k : Measure (Site → Bool))

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

theorem tendsto_siteMean (k : Site → ℝ) (x : Site) :
    Tendsto (fun n => boxMean β (cube n) k x) atTop (𝓝 (siteMean β k x)) :=
  tendsto_boxExpect_cube hβ hplus k (continuous_spin_apply x)

theorem abs_siteMean_le_one (k : Site → ℝ) (x : Site) : |siteMean β k x| ≤ 1 :=
  le_of_tendsto' (tendsto_siteMean hβ hplus k x).abs fun n => abs_boxMean_le_one β (cube n) k x

/-- At a site without field the mean stays away from one. -/
theorem abs_siteMean_le_tanh {k : Site → ℝ} {x : Site} (hk : k x = 0) : |siteMean β k x| ≤ Real.tanh (6 * β) := by
  obtain ⟨N, hN⟩ := exists_cube_superset {x}
  exact le_of_tendsto (tendsto_siteMean hβ hplus k x).abs ((eventually_ge_atTop N).mono fun n hn =>
    abs_boxMean_le_tanh hβ (hN n hn (Finset.mem_singleton_self x)) hk)

theorem measurable_siteMean (x : Site) : Measurable fun k : Site → ℝ => siteMean β k x :=
  measurable_of_tendsto_metrizable (fun n => (continuous_boxExpect β (cube n) fun σ => spin (σ x)).measurable)
    (tendsto_pi_nhds.mpr fun k => tendsto_siteMean hβ hplus k x)

theorem measurable_siteMean_mixed (m a : Site → ℝ) (x : Site) :
    Measurable fun g : Site → ℝ => siteMean β (mixedField m a g) x :=
  (measurable_siteMean hβ hplus x).comp (continuous_mixedField m a).measurable

/-- The dependence on the field at one site. -/
theorem abs_siteMean_update_sub_le (k : Site → ℝ) (x j : Site) (t : ℝ) :
    |siteMean β (Function.update k j t) x - siteMean β k x| ≤ |t - k j| * stateCorr β 2 ![x, j] :=
  le_of_tendsto' ((tendsto_siteMean hβ hplus (Function.update k j t) x).sub (tendsto_siteMean hβ hplus k x)).abs
    fun n => abs_boxMean_update_sub_le hβ (cube n) k x j t

/-- The mean in infinite volume and in the free cube of radius `r` about the site. -/
theorem abs_siteMean_sub_boxMean_le (k : Site → ℝ) (x : Site) (r : ℕ) :
    |siteMean β k x - boxMean β (openCube x r) k x| ≤ 2 * plusMean β r := by
  obtain ⟨N, hN⟩ := exists_cube_superset (openCube x r)
  exact le_of_tendsto ((tendsto_siteMean hβ hplus k x).sub tendsto_const_nhds).abs
    ((eventually_ge_atTop N).mono fun n hn => abs_boxMean_sub_boxMean_le dingSongSunComparison hβ r (hN n hn)
      Finset.Subset.rfl k k fun y _ => rfl)

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem integrable_siteMean_mixed (m a : Site → ℝ) (x : Site) :
    Integrable (fun g : Site → ℝ => siteMean β (mixedField m a g) x) (fieldLaw ν) :=
  Integrable.of_bound (measurable_siteMean_mixed hβ hplus m a x).aestronglyMeasurable 1
    (Eventually.of_forall fun g => abs_siteMean_le_one hβ hplus _ x)

theorem integrable_siteMean_sq (m a : Site → ℝ) (x : Site) :
    Integrable (fun g : Site → ℝ => siteMean β (mixedField m a g) x ^ 2) (fieldLaw ν) :=
  Integrable.of_bound ((measurable_siteMean_mixed hβ hplus m a x).pow_const 2).aestronglyMeasurable 1
    (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_siteMean_le_one hβ hplus _ x))

/-- In a symmetric random field the mean over the fields is zero. -/
theorem integral_siteMean_eq_zero (hsymm : ν.map (fun x => -x) = ν) (a : Site → ℝ) (x : Site) :
    ∫ g, siteMean β (mixedField 0 a g) x ∂fieldLaw ν = 0 := by
  obtain ⟨-, -, -, h⟩ := integrable_and_tendsto_of_cubes ν
    (f := fun n g => boxMean β (cube n) (mixedField 0 a g) x) (f₀ := fun g => siteMean β (mixedField 0 a g) x)
    (fun n => (continuous_boxExpect β (cube n) _).comp (continuous_mixedField 0 a)) (M := 1)
    (fun n g => abs_boxMean_le_one β (cube n) _ x) fun g => tendsto_siteMean hβ hplus _ x
  obtain ⟨N, hN⟩ := exists_cube_superset {x}
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_))
  exact (integral_boxMean_eq_zero ν hsymm (cube n) a (hN n hn (Finset.mem_singleton_self x))).symm

/-- **The mean square** in a symmetric random field whose amplitudes vanish outside `Q`. -/
theorem integral_siteMean_sq_le (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) (a : Site → ℝ) (Q : Finset Site) (ha : ∀ j, j ∉ Q → a j = 0) (x : Site) :
    ∫ g, siteMean β (mixedField 0 a g) x ^ 2 ∂fieldLaw ν ≤ ∑ j ∈ Q, (|a j| * stateCorr β 2 ![x, j]) ^ 2 := by
  classical
  obtain ⟨-, -, -, h⟩ := integrable_and_tendsto_of_cubes ν
    (f := fun n g => boxMean β (cube n) (mixedField 0 a g) x ^ 2) (f₀ := fun g => siteMean β (mixedField 0 a g) x ^ 2)
    (fun n => ((continuous_boxExpect β (cube n) _).comp (continuous_mixedField 0 a)).pow 2) (M := 1)
    (fun n g => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_boxMean_le_one β (cube n) _ x))
    fun g => (tendsto_siteMean hβ hplus _ x).pow 2
  obtain ⟨N, hN⟩ := exists_cube_superset (insert x Q)
  refine le_of_tendsto h ((eventually_ge_atTop N).mono fun n hn => ?_)
  refine (integral_sq_boxMean_le hβ ν hsymm hint hvar (cube n) a (hN n hn (Finset.mem_insert_self x Q))).trans (le_of_eq ?_)
  refine (Finset.sum_subset ((Finset.subset_insert x Q).trans (hN n hn)) fun j _ hj => ?_).symm
  rw [ha j hj, abs_zero, zero_mul]
  norm_num

end State

/-- The field with strength `ε` on `Q` and zero outside. -/
theorem cutField_eq_mixedField (Q : Finset Site) (ε : ℝ) (g : Site → ℝ) :
    cutField Q (fun x => ε * g x) = mixedField 0 (fun x => if x ∈ Q then ε else 0) g := by
  funext x
  simp only [cutField, mixedField, Pi.zero_apply, zero_add]
  split_ifs <;> simp

end RandomFieldIsing
