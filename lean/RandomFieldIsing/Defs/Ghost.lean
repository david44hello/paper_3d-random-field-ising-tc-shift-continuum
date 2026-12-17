-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Joint weights of two sets of spins

For two sets `U`, `W` of sites, `pairWeight J h P τ U W a b` is the total weight of the
configurations that agree with `a` on `U`, with `b` on `W`, and with the pins `τ` on `P`.
`cornerContrast` is the log cross ratio of the constant assignments (all plus or all minus on
`U` and on `W`). `ghostCorrelation J U W` is the correlation of the two constant-assignment
signs at zero field and without pins: the correlation of two ghost spins attached to `U` and to
`W` at infinite strength.
-/

@[expose] public section

namespace RandomFieldIsing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The total weight of the configurations equal to `a` on `U`, to `b` on `W` and to `τ` on `P`. -/
noncomputable def pairWeight (J : V → V → ℝ) (h : V → ℝ) (P : Finset V) (τ : V → Bool)
    (U W : Finset V) (a b : V → Bool) : ℝ :=
  partitionOn J h ((pinnedTo P τ).filter fun σ => (∀ v ∈ U, σ v = a v) ∧ ∀ v ∈ W, σ v = b v)

/-- The log cross ratio of the constant assignments on `U` and `W`. -/
noncomputable def cornerContrast (J : V → V → ℝ) (h : V → ℝ) (P : Finset V) (τ : V → Bool)
    (U W : Finset V) : ℝ :=
  Real.log (pairWeight J h P τ U W (fun _ => true) (fun _ => true) *
      pairWeight J h P τ U W (fun _ => false) (fun _ => false) /
    (pairWeight J h P τ U W (fun _ => true) (fun _ => false) *
      pairWeight J h P τ U W (fun _ => false) (fun _ => true)))

/-- The zero-field correlation, without pins, of the constant-assignment signs on `U` and `W`. -/
noncomputable def ghostCorrelation (J : V → V → ℝ) (U W : Finset V) : ℝ :=
  (pairWeight J (fun _ => 0) ∅ (fun _ => true) U W (fun _ => true) (fun _ => true) +
      pairWeight J (fun _ => 0) ∅ (fun _ => true) U W (fun _ => false) (fun _ => false) -
      pairWeight J (fun _ => 0) ∅ (fun _ => true) U W (fun _ => true) (fun _ => false) -
      pairWeight J (fun _ => 0) ∅ (fun _ => true) U W (fun _ => false) (fun _ => true)) /
    (pairWeight J (fun _ => 0) ∅ (fun _ => true) U W (fun _ => true) (fun _ => true) +
      pairWeight J (fun _ => 0) ∅ (fun _ => true) U W (fun _ => false) (fun _ => false) +
      pairWeight J (fun _ => 0) ∅ (fun _ => true) U W (fun _ => true) (fun _ => false) +
      pairWeight J (fun _ => 0) ∅ (fun _ => true) U W (fun _ => false) (fun _ => true))

end RandomFieldIsing
