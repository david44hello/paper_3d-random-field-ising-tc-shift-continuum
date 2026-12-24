-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Definitions

/-!
# Further definitions, used in proofs only
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace RandomFieldIsing

/-- The mean of the spin at `x`. -/
noncomputable def spinMean {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  gibbsMean J g (fun σ => spin (σ x))

/-- `y_h = 3 - Δ`. -/
noncomputable def yh (Δ : ℝ) : ℝ := 3 - Δ

/-- The decay that is used for test functions. -/
noncomputable def decay (x : Space) : ℝ := (1 + ‖x‖) ^ (-(4 : ℝ))

/-- The decay is positive. -/
theorem decay_pos (x : Space) : 0 < decay x := Real.rpow_pos_of_pos (by positivity) _

/-- The decay is summable over the lattice of mesh `1 / R`, for `R ≥ 1`. -/
theorem summable_decay {R : ℝ} (hR : 1 ≤ R) : Summable fun z : Site => decay (scaled R z) := by
  let L := Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
  have hmem (z : Site) : scaled 1 z ∈ L := by
    refine (Module.Basis.mem_span_iff_repr_mem ℤ _ _).mpr fun i => ⟨z i, by simp [scaled]⟩
  have hinj : Function.Injective fun z : Site => (⟨scaled 1 z, hmem z⟩ : L) := fun u v h => by
    funext i
    simpa [scaled] using congrArg (fun x : L => (x : Space) i) h
  have h := ZLattice.summable_norm_rpow L (-4) (by rw [ZLattice.rank ℝ L]; norm_num)
  refine ((h.comp_injective hinj).mul_left (R ^ 4)).of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : Site)).compl_mem_cofinite] with z hz
  have hpos : 0 < ‖scaled 1 z‖ := norm_pos_iff.mpr fun h0 =>
    hz (hinj (Subtype.ext (h0.trans (by ext; simp [scaled]))))
  have hs : scaled R z = R⁻¹ • scaled 1 z := by ext; simp [scaled, div_eq_inv_mul]
  rw [Real.norm_of_nonneg (decay_pos _).le, decay, hs, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left zero_le_one)
    (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hpos.le, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), inv_inv]
  norm_cast

/-- A Schwartz function times a spin is bounded by a fixed seminorm times `decay`. -/
theorem norm_schwartz_mul_spin_le (f : 𝓢(Space, ℝ)) (x : Space) (b : Bool) :
    ‖f x * spin b‖ ≤ 2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f
      * decay x := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0)) (k := 4) (n := 0)
    le_rfl le_rfl f x
  have hspin : ‖f x * spin b‖ = |f x| := by cases b <;> simp [spin]
  have hdecay : decay x = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [decay, Real.rpow_neg (by positivity)]
    norm_cast
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rwa [hspin, hdecay, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]

end RandomFieldIsing
