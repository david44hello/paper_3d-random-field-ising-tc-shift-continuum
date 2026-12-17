-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Monotone.Basic

/-!
# The Ising model with site-dependent fields on a finite set of sites

A spin configuration on the finite set `V` is `σ : V → Bool`; `true` is the spin `+1` and
`false` the spin `-1`. The pointwise order on `V → Bool` is the usual order of spin
configurations, so an *increasing* observable is a `Monotone` function `(V → Bool) → ℝ`.

The model has couplings `J : V → V → ℝ` (ferromagnetic: `J u v = J v u ≥ 0`) and fields
`h : V → ℝ`. Its weight is `exp (½ ∑_{u,v} J u v σ_u σ_v + ∑_v h_v σ_v)`. The nearest-neighbour
model on a box of `ℤ³` at inverse temperature `β` is the case `J u v = β` for neighbours and
`0` otherwise.

All means are taken over a finite set `S` of allowed configurations. Taking `S` to be the
configurations with prescribed spins on a set `U` models *pins* (boundary conditions); `S = univ`
is the free measure.
-/

@[expose] public section

namespace RandomFieldIsing

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The spin `±1` of the configuration `σ` at the site `v`. -/
def spin (σ : V → Bool) (v : V) : ℝ := if σ v then 1 else -1

/-- The exponent of the Gibbs weight, `½ ∑_{u,v} J u v σ_u σ_v + ∑_v h_v σ_v`. -/
noncomputable def energy (J : V → V → ℝ) (h : V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u, ∑ v, J u v * spin σ u * spin σ v + ∑ v, h v * spin σ v

/-- The Gibbs weight `exp (energy J h σ)` of a configuration. -/
noncomputable def weight (J : V → V → ℝ) (h : V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (energy J h σ)

/-- The partition sum over the allowed configurations `S`. -/
noncomputable def partitionOn (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool)) : ℝ :=
  ∑ σ ∈ S, weight J h σ

/-- The Gibbs mean of the observable `F` over the allowed configurations `S`. -/
noncomputable def meanOn (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ ∈ S, F σ * weight J h σ) / partitionOn J h S

/-- The Gibbs covariance of `F` and `G` over the allowed configurations `S`. -/
noncomputable def covOn (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (F G : (V → Bool) → ℝ) : ℝ :=
  meanOn J h S (fun σ => F σ * G σ) - meanOn J h S F * meanOn J h S G

/-- The allowed configurations of `S` whose spins on the set `B` all equal `b`. -/
def pinOn (S : Finset (V → Bool)) (B : Finset V) (b : Bool) : Finset (V → Bool) :=
  S.filter (fun σ => ∀ v ∈ B, σ v = b)

/-- The configurations with the prescribed spins `τ` on the set `U` (a pinned set). -/
def pinnedTo (U : Finset V) (τ : V → Bool) : Finset (V → Bool) :=
  Finset.univ.filter (fun σ => ∀ v ∈ U, σ v = τ v)

/-- The oscillation `D(F, B) = μ(F ∣ B+) - μ(F ∣ B-)`: the difference of the means of `F` when
all spins of `B` are pinned to `+1` and to `-1`, inside the allowed configurations `S`. -/
noncomputable def osc (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (F : (V → Bool) → ℝ) (B : Finset V) : ℝ :=
  meanOn J h (pinOn S B true) F - meanOn J h (pinOn S B false) F

/-- Ferromagnetic couplings: symmetric and nonnegative. -/
structure Ferro (J : V → V → ℝ) : Prop where
  symm : ∀ u v, J u v = J v u
  nonneg : ∀ u v, 0 ≤ J u v

end RandomFieldIsing
