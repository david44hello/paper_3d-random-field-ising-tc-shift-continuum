-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Group.Int

/-!
# Lattice cubes of `ℤ³`

`cube d` is the closed cube `Q_d = {x ∈ ℤ³ : |x|_∞ ≤ d}` and `supNorm x = |x|_∞`.
-/

@[expose] public section

namespace RandomFieldIsing

/-- The maximum norm `|x|_∞` of a site of `ℤ³`. -/
def supNorm (x : Fin 3 → ℤ) : ℕ := Finset.univ.sup fun i => (x i).natAbs

/-- The closed lattice cube `Q_d` of radius `d` about the origin, in maximum norm. -/
def cube (d : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(d : ℤ)) d

end RandomFieldIsing
