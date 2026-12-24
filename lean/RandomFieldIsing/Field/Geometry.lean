-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.Reveal
public import RandomFieldIsing.Lattice.Auxiliary

/-!
# Spheres, layers and centres of cubes in `ℤ³`
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The sites outside `I` that have a neighbour in `I`. -/
def outerLayer (I : Finset Site) : Finset Site := (I.biUnion neighbours) \ I

/-- The points `x + L k` with `k ∈ {-8, …, 8}³` at distance `8 L` from `x`. -/
noncomputable def centres (x : Site) (L : ℕ) : Finset Site :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-8 : ℤ) 8).image fun k i => x i + L * k i).filter
    fun z => dist z x = 8 * L

/-- A field with fixed part `m` and random part `a g`. -/
def mixedField (m a g : Site → ℝ) (x : Site) : ℝ := m x + a x * g x

end RandomFieldIsing
