-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Any random magnetic field lowers the 3D Ising critical temperature: the compared statements

The definitions come first, with the same text as in `RandomFieldIsing/Definitions.lean`.  The theorems follow with
open proofs, in the order of the paper.  The library `RandomFieldIsing` proves them under the same names.  Mathlib is
the only import.

The model is the nearest-neighbour Ising model on `ℤ³` with independent random fields `h x` of a common law.

* **Theorem 1.1** and its consequence: for every law that is not a point mass, near the critical coupling `β_c` of the
  model without a field, the mean influence of the boundary decays exponentially, and for almost all fields there is
  exactly one Gibbs measure in infinite volume.
* **Theorem 1.2:** the same for small `ε > 0` and `0 ≤ β - β_c ≤ c ε²` in the field `ε g`, with symmetric `g x` of variance
  one.
* **Theorem 1.3,** the decay of the disconnected correlations (Lemma 5.2 (2)) and the exponent of the crossover scale:
  the critical model in the field `ε g` on both sides of the scale `R(ε)`, which is a solution of `ε = b_R / R^(3/2)`.
* **Theorem 1.4** and Proposition 4.1: the joint limit in law of the disorder and of the random law of the spin field.
* **Theorem 1.5** and the correlation lengths: limits that are the same for all these laws of `g x`.

The hypotheses `ZeroFieldMoments`, `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`, `ConditionalOdds`,
`UniformSaturation` and `OscillationBound` are printed results of T. C. Huang, Hexagon 2612.02399v1, on the critical
model, without a field or in a given field.  None of them is about random fields.  Each theorem names the ones that it
uses.  No step of the paper itself is a hypothesis.  The short lemmas between the definitions are there because a
definition needs them, and they are proved in this file.

Conventions of Lean: `limUnder` has an arbitrary value if there is no limit. A sum or an integral that does not
converge is `0`, and so are `x / 0` and `log 0`. Theorem 1.3, `disconnected_decay` and Theorem 1.5 say that the
functions of the fields under their integrals are integrable, and Theorem 1.5 that its sums over the sites converge.
The influence is a bounded continuous function of the fields, and the sum in `s_R` converges for `R ≥ 1`. The
conditional means in `pinnedRange` and `meanGiven` are quotients by the probability of the condition.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped SchwartzMap

namespace RandomFieldIsing

/-! ### Finite Ising models -/

/-- The value `±1` of a Boolean spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

section Finite

variable {V : Type*} [Fintype V]

/-- The exponent of the Gibbs weight.  For a symmetric `J` with zero diagonal, half of the
double sum over ordered pairs counts every unordered pair of vertices once. -/
noncomputable def interaction (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) + ∑ u, g u * spin (σ u)

/-- The unnormalized Gibbs weight of a configuration. -/
noncomputable def weight (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (interaction J g σ)

variable [DecidableEq V]

/-- The partition function. -/
noncomputable def partitionFn (J : V → V → ℝ) (g : V → ℝ) : ℝ := ∑ σ : V → Bool, weight J g σ

omit [DecidableEq V] in
theorem weight_pos (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : 0 < weight J g σ :=
  Real.exp_pos _

theorem partitionFn_pos (J : V → V → ℝ) (g : V → ℝ) : 0 < partitionFn J g :=
  Finset.sum_pos (fun σ _ => weight_pos J g σ) Finset.univ_nonempty

/-- The Gibbs expectation of an observable. -/
noncomputable def gibbsMean (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, weight J g σ * F σ) / partitionFn J g

end Finite

/-! ### The cubic lattice -/

/-- The sites of the cubic lattice. -/
abbrev Site := Fin 3 → ℤ

/-- Nearest neighbours: the absolute coordinate differences add up to one. -/
def Adjacent (u v : Site) : Prop := ∑ i, |u i - v i| = 1

instance (u v : Site) : Decidable (Adjacent u v) := inferInstanceAs (Decidable (_ = _))

/-- The nearest-neighbour coupling of strength `β`. -/
def coupling (β : ℝ) (u v : Site) : ℝ := if Adjacent u v then β else 0

/-- The nearest neighbours of a site. -/
def neighbours (v : Site) : Finset Site :=
  (Fintype.piFinset fun i => Finset.Icc (v i - 1) (v i + 1)).filter (Adjacent v)

/-- The sites at maximum distance less than `r` from `x`. -/
def openCube (x : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun i => Finset.Ioo (x i - r) (x i + r)

/-- The sites of maximum norm at most `n`. -/
def cube (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The field that spins with values `τ` outside `Λ` exert on a site of `Λ`. -/
def boundaryField (β : ℝ) (Λ : Finset Site) (τ : Site → ℝ) (v : Site) : ℝ :=
  β * ∑ u ∈ neighbours v \ Λ, τ u

/-- A configuration on `Λ`, continued by plus spins. -/
def extend (Λ : Finset Site) (σ : Λ → Bool) (x : Site) : Bool :=
  if h : x ∈ Λ then σ ⟨x, h⟩ else true

/-- The Gibbs expectation in the finite box `Λ` under the external field `g`.  The box has a free
boundary.  A boundary condition `τ` enters through the field `boundaryField β Λ τ`. -/
noncomputable def boxExpect (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) : ℝ :=
  gibbsMean (fun u v : Λ => coupling β u v) (fun u : Λ => g u) (fun σ => F (extend Λ σ))

/-- The mean of the spin at `x` in the finite free box `Λ` under the external field `g`.  For `x`
outside `Λ` the value is `1`.  Spins outside `Λ` do not act on the box. -/
noncomputable def boxMean (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (x : Site) : ℝ :=
  boxExpect β Λ g (fun σ => spin (σ x))

/-- The mean of the central spin at zero field when all spins at maximum distance `r` are plus. -/
noncomputable def plusMean (β : ℝ) (r : ℕ) : ℝ :=
  boxMean β (openCube 0 r) (boundaryField β (openCube 0 r) fun _ => 1) 0

/-- The critical coupling: the infimum of the couplings `β ≥ 0` at which the mean of the central
spin with plus boundary stays away from zero as the box grows.  If there is no such coupling, Lean gives
the value `0`.  `AverageRatioBound` for the critical model excludes this. -/
noncomputable def criticalCoupling : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ c > 0, ∀ r, c ≤ plusMean β r}

/-- The correlation of the spins at the sites `z 0, …, z (k - 1)` in infinite volume at zero field,
as the limit over growing free cubes.  Sites may repeat. -/
noncomputable def stateCorr (β : ℝ) (k : ℕ) (z : Fin k → Site) : ℝ :=
  limUnder atTop fun n => boxExpect β (cube n) 0 fun σ => ∏ i, spin (σ (z i))

/-- The average `A_r = r⁻³ ∑_{|x| ≤ r} G(x)` of the pair function, for `r ≥ 1`. -/
noncomputable def cubeAverage (corr : (k : ℕ) → (Fin k → Site) → ℝ) (r : ℕ) : ℝ :=
  (∑ x ∈ cube r, corr 2 ![0, x]) / (r : ℝ) ^ 3

/-- The zero-field correlations of the critical model. -/
noncomputable def criticalCorr : (k : ℕ) → (Fin k → Site) → ℝ := stateCorr criticalCoupling

/-- The probabilities `weight σ / partition function` add up to one. -/
theorem isProbabilityMeasure_boxSum (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    IsProbabilityMeasure (∑ σ : Λ → Bool,
      ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) σ
        / partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => g u) •
      Measure.dirac (extend Λ σ)) := by
  refine ⟨?_⟩
  have hZ := partitionFn_pos (fun u v : Λ => coupling β u v) fun u : Λ => g u
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => div_nonneg (weight_pos _ _ σ).le hZ.le,
    ← Finset.sum_div]
  change ENNReal.ofReal (partitionFn _ _ / partitionFn _ _) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- The Gibbs law of the free box `Λ` in the external field `g`: the configuration `σ` of the box
has probability `weight σ / partition function`.  The spins outside the box are set to plus and do
not act on it. -/
noncomputable def boxLaw (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) :
    ProbabilityMeasure (Site → Bool) :=
  ⟨∑ σ : Λ → Bool,
      ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) σ
        / partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => g u) •
      Measure.dirac (extend Λ σ),
    isProbabilityMeasure_boxSum β Λ g⟩

/-! ### The random field -/

/-- For a probability measure `ν`: the law of independent fields `g x`, one for each site `x`, each with
the law `ν`. -/
noncomputable def fieldLaw (ν : Measure ℝ) : Measure (Site → ℝ) := Measure.infinitePi fun _ => ν

/-- The influence of the boundary `∂Q_r = {x : |x| = r}`, `r ≥ 1`, on the central spin in the external
field `g`: the mean of the spin at `0` when all spins of `∂Q_r` are plus, minus its mean when all of
them are minus.  The spins of `∂Q_r` act on `|x| < r` through `boundaryField`. -/
noncomputable def influence (β : ℝ) (g : Site → ℝ) (r : ℕ) : ℝ :=
  boxMean β (openCube 0 r) (fun x => g x + boundaryField β (openCube 0 r) (fun _ => 1) x) 0
    - boxMean β (openCube 0 r) (fun x => g x + boundaryField β (openCube 0 r) (fun _ => -1) x) 0

/-- The configuration that is `σ` on `Λ` and `η` outside. -/
def patch (Λ : Finset Site) (σ : Λ → Bool) (η : Site → Bool) (x : Site) : Bool :=
  if h : x ∈ Λ then σ ⟨x, h⟩ else η x

/-- The mean of `F` in the finite box `Λ` in the external field `g`, when the spins outside `Λ` are
fixed to `η`. -/
noncomputable def kernelMean (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (F : (Site → Bool) → ℝ)
    (η : Site → Bool) : ℝ :=
  gibbsMean (fun u v : Λ => coupling β u v)
    (fun u : Λ => g u + boundaryField β Λ (fun y => spin (η y)) u) fun σ => F (patch Λ σ η)

/-- An infinite-volume Gibbs measure in the external field `g`: for every finite box `Λ` the law
inside `Λ`, given the spins outside, is the finite Gibbs law with these spins as boundary (the
equations of Dobrushin, Lanford and Ruelle). -/
def IsGibbsMeasure (β : ℝ) (g : Site → ℝ) (μ : ProbabilityMeasure (Site → Bool)) : Prop :=
  ∀ (Λ : Finset Site) (F : (Site → Bool) → ℝ), Measurable F → (∃ M, ∀ σ, |F σ| ≤ M) →
    ∫ η, kernelMean β Λ g F η ∂(μ : Measure (Site → Bool)) = ∫ σ, F σ ∂(μ : Measure (Site → Bool))

/-! ### The scale of the critical model -/

/-- Euclidean space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The point `z / R`. -/
noncomputable def scaled (R : ℝ) (z : Site) : Space := WithLp.toLp 2 fun i => (z i : ℝ) / R

/-- The profile `g(x) = exp (-|x|²)` of (1.1). -/
noncomputable def gauss (x : Space) : ℝ := Real.exp (-‖x‖ ^ 2)

/-- The scale `s_R` of (1.1): the square root of the sum of `g(z / R) g(z' / R)` times the pair
correlation of `z` and `z'`.  For `R ≥ 1` and the zero-field correlations, where every spin has mean
zero, the sum converges and is the variance of `∑ g(z / R) σ_z`. -/
noncomputable def blockScale (corr : (k : ℕ) → (Fin k → Site) → ℝ) (R : ℝ) : ℝ :=
  √(∑' z : Site × Site, gauss (scaled R z.1) * gauss (scaled R z.2) * corr 2 ![z.1, z.2])

/-- The joint moment of `X_R(f 0), …, X_R(f (k - 1))`, where
`X_R(f) = s_R⁻¹ ∑ f(z / R) σ_z` as in (1.1).  It is used for large `R` and Schwartz functions `f i`, where
the sum converges. -/
noncomputable def latticeMoment (corr : (k : ℕ) → (Fin k → Site) → ℝ) (R : ℝ) {k : ℕ}
    (f : Fin k → Space → ℝ) : ℝ :=
  (blockScale corr R)⁻¹ ^ k * ∑' z : Fin k → Site, (∏ i, f i (scaled R (z i))) * corr k z

/-- The scale `s_R` of (1.1) for the critical model, for `R ≥ 1`. -/
noncomputable def criticalScale : ℝ → ℝ := blockScale criticalCorr

/-- `b_R = R³ / s_R`. -/
noncomputable def bScale (s : ℝ → ℝ) (R : ℝ) : ℝ := R ^ 3 / s R

/-! ### The infinite-volume state, cubes and block spins -/

/-- The infinite-volume state in the external field `g`: the limit of the laws of free cubes, if this
limit exists.  At the critical coupling it is the only Gibbs measure in the field `g`, by the first clause
of Theorem 1.3. -/
noncomputable def fieldState (β : ℝ) (g : Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  limUnder atTop fun n => boxLaw β (cube n) g

/-- The sites at maximum distance at most `r` from `z`. -/
def closedCube (z : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun i => Finset.Icc (z i - r) (z i + r)

/-- The sites at maximum distance exactly `r` from `x`. -/
noncomputable def sphere (x : Site) (r : ℕ) : Finset Site := (closedCube x r).filter fun y => dist y x = r

/-- The difference `D(F, B) = E[F | B+] - E[F | B-]` of the means of `F` given that all spins of `B`
are plus and that all are minus.  For an increasing function `F` in the ferromagnetic model it is
the range of the conditional mean of `F` over the assignments of `B`. -/
noncomputable def pinnedRange (μ : Measure (Site → Bool)) (F : (Site → Bool) → ℝ)
    (B : Finset Site) : ℝ :=
  (∫ σ in {σ | ∀ x ∈ B, σ x = true}, F σ ∂μ) / μ.real {σ | ∀ x ∈ B, σ x = true}
    - (∫ σ in {σ | ∀ x ∈ B, σ x = false}, F σ ∂μ) / μ.real {σ | ∀ x ∈ B, σ x = false}

/-- The mean of `F` given that the spins of the finite set `S` have the values `τ`. -/
noncomputable def meanGiven (μ : Measure (Site → Bool)) (S : Finset Site) (τ : Site → Bool)
    (F : (Site → Bool) → ℝ) : ℝ :=
  (∫ σ in {σ | ∀ x ∈ S, σ x = τ x}, F σ ∂μ) / μ.real {σ | ∀ x ∈ S, σ x = τ x}

/-- The indicator of the event that all spins of `B` are plus. -/
noncomputable def allPlus (B : Finset Site) (σ : Site → Bool) : ℝ :=
  Set.indicator {σ : Site → Bool | ∀ x ∈ B, σ x = true} (fun _ => 1) σ

/-- The normalized block spin `Z_B = (|B| √a)⁻¹ ∑_{x ∈ B} σ_x`. -/
noncomputable def blockSpin (B : Finset Site) (a : ℝ) (σ : Site → Bool) : ℝ :=
  (∑ x ∈ B, spin (σ x)) / (B.card * √a)

/-! ### Printed results on the critical model -/

/-- T. C. Huang, Hexagon 2612.02399v1, Theorem 1.1, the parts used here, for given correlations
`corr` and spin dimension `Δ`: all joint moments of `X_R` on Schwartz functions converge as
`R → ∞`, and the two-point function of the limit is `c |x - y|^(-2 Δ)` with `c > 0` and
`1 / 2 < Δ < 3 / 4`. -/
structure ZeroFieldMoments (corr : (k : ℕ) → (Fin k → Site) → ℝ) (Δ : ℝ) : Prop where
  lower : 1 / 2 < Δ
  upper : Δ < 3 / 4
  moments : ∀ (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)),
    ∃ L : ℝ, Tendsto (fun R => latticeMoment corr R fun i => ⇑(f i)) atTop (𝓝 L)
  pair : ∃ c : ℝ, 0 < c ∧ ∀ f g : 𝓢(Space, ℝ),
    Tendsto (fun R => latticeMoment corr R ![⇑f, ⇑g]) atTop
      (𝓝 (c * ∫ x : Space × Space, f x.1 * g x.2 * ‖x.1 - x.2‖ ^ (-(2 * Δ))))

/-- T. C. Huang, Hexagon 2612.02399v1, (4.20): `G(x)` is comparable to `A_r` at `|x| = r ≥ 1`,
in the maximum norm. -/
def PairAverageBound (corr : (k : ℕ) → (Fin k → Site) → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ (x : Site) (r : ℕ), 1 ≤ r → ‖x‖ = r →
    c * cubeAverage corr r ≤ corr 2 ![0, x] ∧ corr 2 ![0, x] ≤ C * cubeAverage corr r

/-- T. C. Huang, Hexagon 2612.02399v1, (7.12): for `1 ≤ r ≤ L` the ratio `A_r / A_L` lies between
constant multiples of `(L / r)^(1 + ε)` and `(L / r)^(3 / 2 - ξ)`, for some `ε, ξ > 0`. -/
def AverageRatioBound (corr : (k : ℕ) → (Fin k → Site) → ℝ) : Prop :=
  ∃ ε ξ c C : ℝ, 0 < ε ∧ 0 < ξ ∧ 0 < c ∧ ∀ r L : ℕ, 1 ≤ r → r ≤ L →
    c * ((L : ℝ) / r) ^ (1 + ε) ≤ cubeAverage corr r / cubeAverage corr L ∧
      cubeAverage corr r / cubeAverage corr L ≤ C * ((L : ℝ) / r) ^ (3 / 2 - ξ)

/-- T. C. Huang, Hexagon 2612.02399v1, Theorem 14.4, the upper bound, for given correlations `corr`
and plus means `plus`: the mean of a central spin with plus boundary at distance `r ≥ 1` is at most
a constant times the square root of `A_r`. -/
def PlusBoundaryBound (corr : (k : ℕ) → (Fin k → Site) → ℝ) (plus : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → plus r ≤ C * √(cubeAverage corr r)

/-- The probability that the spins in `S` have the values `τ`. -/
noncomputable def assignmentMass (μ : Measure (Site → Bool)) (S : Finset Site)
    (τ : Site → Bool) : ℝ :=
  μ.real {σ | ∀ x ∈ S, σ x = τ x}

/-- The logarithm of `p(b, e) / (p_B(b) p_D(e))` for the assignments `b`, `e` that `τ` gives on the
disjoint sets `B`, `D`. -/
noncomputable def logOdds (μ : Measure (Site → Bool)) (B D : Finset Site) (τ : Site → Bool) : ℝ :=
  Real.log (assignmentMass μ (B ∪ D) τ / (assignmentMass μ B τ * assignmentMass μ D τ))

/-- T. C. Huang, Hexagon 2612.02399v1, Corollary 14.7 with (14.19), for finite free subgraphs `Λ` of
the lattice with an arbitrary real field `g`, and averages `avg r` for `A_r`.  These are bounds for the
absolute value of `logOdds`, for disjoint `B`, `D` in `Λ` and `u, v, L ≥ 1`:

* `B` in a cube of radius `u` about `x`, `D` at distance at least `L > K u` from `x`, with the bound
  `C √(A_L / A_u)`,
* `B` and `D` in cubes of radii `u`, `v` whose centres have distance `L > K u, K v`, with the bound
  `C A_L / √(A_u A_v)`,
* `B` of diameter at most `C₁ L` at distance at least `c₁ L` from `D`, with the bound `C`.

A pinned site is covered as well: it is a site outside `Λ` whose spin acts on its neighbours through
the field `g`. -/
structure ConditionalOdds (β : ℝ) (avg : ℕ → ℝ) : Prop where
  exterior : ∃ K C : ℝ, ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
    B ⊆ Λ → D ⊆ Λ → Disjoint B D → ∀ (x : Site) (u L : ℕ), 1 ≤ u → K * u < L →
    (∀ b ∈ B, dist b x ≤ u) → (∀ d ∈ D, (L : ℝ) ≤ dist d x) →
      |logOdds (boxLaw β Λ g) B D τ| ≤ C * √(avg L / avg u)
  two_cubes : ∃ K C : ℝ, ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
    B ⊆ Λ → D ⊆ Λ → Disjoint B D → ∀ (x y : Site) (u v L : ℕ), 1 ≤ u → 1 ≤ v →
    K * u < L → K * v < L → dist x y = L →
    (∀ b ∈ B, dist b x ≤ u) → (∀ d ∈ D, dist d y ≤ v) →
      |logOdds (boxLaw β Λ g) B D τ| ≤ C * avg L / √(avg u * avg v)
  bounded_ratio : ∀ c₁ C₁ : ℝ, 0 < c₁ → 0 < C₁ → ∃ C : ℝ,
    ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
    B ⊆ Λ → D ⊆ Λ → Disjoint B D → ∀ L : ℕ, 1 ≤ L →
    (∀ b ∈ B, ∀ b' ∈ B, dist b b' ≤ C₁ * L) → (∀ b ∈ B, ∀ d ∈ D, c₁ * L ≤ dist b d) →
      |logOdds (boxLaw β Λ g) B D τ| ≤ C

/-- T. C. Huang, Hexagon 2612.02399v1, Theorem 15.2, (15.4), for the plus sign, a cube `A = Q_s` and the layer
`B = ∂Q_R`, with averages `avg r` for `A_r` and the normalized block spin `U` of `Q_s`: for every sufficiently large
integer `H` there are `C` and `ω > 0` such that for `s ≥ 1`, `H s ≤ R ≤ 2 H s` and `t ≥ 1` the density of the event
that all spins of `Q_s` are plus and the density `exp (t U) / E exp (t U)` have conditional means, given any assignment `τ` of
`∂Q_R`, that differ at most by `C t^(-ω)`.  The law is the infinite-volume state without a field. -/
def UniformSaturation (β : ℝ) (avg : ℕ → ℝ) : Prop :=
  ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ C ω : ℝ, 0 < ω ∧ ∀ s R : ℕ, 1 ≤ s → H * s ≤ R → R ≤ 2 * (H * s) →
    ∀ t : ℝ, 1 ≤ t → ∀ τ : Site → Bool,
      |meanGiven (fieldState β fun _ => 0) (sphere 0 R) τ (allPlus (closedCube 0 s))
            / ∫ σ, allPlus (closedCube 0 s) σ ∂(fieldState β fun _ => 0 : Measure (Site → Bool))
          - meanGiven (fieldState β fun _ => 0) (sphere 0 R) τ
              (fun σ => Real.exp (t * blockSpin (closedCube 0 s) (avg s) σ))
            / ∫ σ, Real.exp (t * blockSpin (closedCube 0 s) (avg s) σ)
                ∂(fieldState β fun _ => 0 : Measure (Site → Bool))| ≤ C * t ^ (-ω)

/-- T. C. Huang, Hexagon 2612.02399v1, (15.9), with averages `avg r` for `A_r`: there is an integer
`H ≥ 2` such that for every `δ > 0` there is a finite `M` with
`D_g(F, B) ≤ δ D_g(F, H B) + M Cov_g(F, Z_B)` for all cubes `B` of radius `d ≥ 1`, all fields `g` of
finite support that vanish on the cube `H B`, and all increasing functions `F` of finitely many
spins outside `H B`. -/
def OscillationBound (β : ℝ) (avg : ℕ → ℝ) : Prop :=
  ∃ H : ℕ, 2 ≤ H ∧ ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ (z : Site) (d : ℕ), 1 ≤ d →
    ∀ g : Site → ℝ, g.support.Finite → (∀ x ∈ closedCube z (H * d), g x = 0) →
    ∀ F : (Site → Bool) → ℝ, Monotone F →
      (∃ T : Finset Site, DependsOn F T ∧ Disjoint T (closedCube z (H * d))) →
      pinnedRange (fieldState β g) F (closedCube z d)
        ≤ δ * pinnedRange (fieldState β g) F (closedCube z (H * d))
          + M * ProbabilityTheory.covariance F (blockSpin (closedCube z d) (avg d))
              (fieldState β g : Measure (Site → Bool))

/-! ### The critical model in a weak random field -/

/-- The disorder strength that belongs to the crossover scale `R ≥ 1` (before Theorem 1.3):
`ε = b_R / R^(3/2)`, where `b_R = R³ / s_R` and `s_R` is the scale (1.1) of Huang. -/
noncomputable def crossoverStrength (R : ℝ) : ℝ := bScale criticalScale R / R ^ (3 / 2 : ℝ)

/-- The infinite-volume critical state in the external field `ε g`. -/
noncomputable def disorderedState (ε : ℝ) (g : Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  fieldState criticalCoupling fun x => ε * g x

/-- The square of the Euclidean norm of a site. -/
def euclidSq (x : Site) : ℝ := ∑ i, (x i : ℝ) ^ 2

/-- The connected kernel `E Cov(σ_0, σ_x)`: the mean over the fields `ε g` of the covariance of two spins in the
infinite-volume critical state. -/
noncomputable def connectedKernel (ν : Measure ℝ) (ε : ℝ) (x : Site) : ℝ :=
  ∫ g, covariance (fun σ => spin (σ 0)) (fun σ => spin (σ x)) (disorderedState ε g : Measure (Site → Bool)) ∂fieldLaw ν

/-- The disconnected kernel `E[⟨σ_0⟩ ⟨σ_x⟩]`: the mean over the fields `ε g` of the product of the means of two spins in
the infinite-volume critical state. -/
noncomputable def disconnectedKernel (ν : Measure ℝ) (ε : ℝ) (x : Site) : ℝ :=
  ∫ g, (∫ σ, spin (σ 0) ∂(disorderedState ε g : Measure (Site → Bool)))
    * ∫ σ, spin (σ x) ∂(disorderedState ε g : Measure (Site → Bool)) ∂fieldLaw ν

/-- The second-moment correlation length of a kernel on the lattice: the square root of the quotient of
`∑ |x|² κ(x)` and `6 ∑ κ(x)`, with the Euclidean norm `|x|`, if both sums converge and `∑ κ(x)` is positive. -/
noncomputable def correlationLength (κ : Site → ℝ) : ℝ := √((∑' x, euclidSq x * κ x) / (6 * ∑' x, κ x))

/-- The logarithm of the partition function of the critical model in the cube of radius `n` with free boundary, in the
field `ε g`. -/
noncomputable def logPartition (ε : ℝ) (n : ℕ) (g : Site → ℝ) : ℝ :=
  Real.log (partitionFn (fun u v : cube n => coupling criticalCoupling u v) fun u : cube n => ε * g u)

/-! ### The space `H⁻²_loc(ℝ³)` and fields that are constant on cells -/

section Fields

open scoped ContDiff InnerProductSpace Laplacian

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiff_laplacian {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (Δ φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine ContDiff.sum fun i _ => ?_
  have h : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 φ) := hφ.iteratedFDeriv_right (m := ∞) (by norm_num)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space) ℝ _).contDiff.comp h

/-- The Laplacian vanishes outside the support. -/
theorem tsupport_laplacian_subset (φ : Space → ℝ) : tsupport (Δ φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
  by_contra hcon
  refine hx ?_
  have h1 : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hcon
  have h2 := (InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds
  rw [h2]
  simp

/-- The smooth functions on `ℝ³` with support in the closed ball of radius `n`. -/
def testSubmodule (n : ℕ) : Submodule ℝ (Space → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Metric.closedBall 0 n}
  add_mem' := fun hφ hψ => ⟨hφ.1.add hψ.1, (tsupport_add _ _).trans (union_subset hφ.2 hψ.2)⟩
  zero_mem' := ⟨contDiff_const, by simp [tsupport]⟩
  smul_mem' := fun c φ hφ => ⟨contDiff_const.smul hφ.1, (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2⟩

/-- The space of these functions, without the topology of pointwise convergence. -/
def TestFn (n : ℕ) : Type := testSubmodule n

namespace TestFn

variable {n : ℕ}

instance : AddCommGroup (TestFn n) := inferInstanceAs (AddCommGroup (testSubmodule n))

instance : Module ℝ (TestFn n) := inferInstanceAs (Module ℝ (testSubmodule n))

/-- The function itself. -/
def fn (φ : TestFn n) : Space → ℝ := Subtype.val (p := fun φ => φ ∈ testSubmodule n) φ

instance : CoeFun (TestFn n) fun _ => Space → ℝ := ⟨fn⟩

@[simp] theorem add_apply (φ ψ : TestFn n) (x : Space) : (φ + ψ) x = φ x + ψ x := rfl

@[simp] theorem smul_apply (c : ℝ) (φ : TestFn n) (x : Space) : (c • φ) x = c * φ x := rfl

theorem contDiff (φ : TestFn n) : ContDiff ℝ ∞ φ := φ.2.1

theorem support_subset (φ : TestFn n) : tsupport φ ⊆ Metric.closedBall 0 n := φ.2.2

theorem hasCompactSupport (φ : TestFn n) : HasCompactSupport φ :=
  (isCompact_closedBall (0 : Space) n).of_isClosed_subset (isClosed_tsupport _) φ.support_subset

theorem memLp (φ : TestFn n) : MemLp φ 2 (volume : Measure Space) :=
  φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

theorem memLp_laplacian (φ : TestFn n) : MemLp (Δ (φ : Space → ℝ)) 2 (volume : Measure Space) :=
  (contDiff_laplacian φ.contDiff).continuous.memLp_of_hasCompactSupport
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset _))

theorem laplacian_add (φ ψ : TestFn n) : Δ ((φ + ψ : TestFn n) : Space → ℝ) = Δ (φ : Space → ℝ) + Δ (ψ : Space → ℝ) := by
  funext x
  exact (φ.contDiff.contDiffAt.of_le (by norm_num)).laplacian_add (ψ.contDiff.contDiffAt.of_le (by norm_num))

theorem laplacian_smul (c : ℝ) (φ : TestFn n) : Δ ((c • φ : TestFn n) : Space → ℝ) = c • Δ (φ : Space → ℝ) := by
  funext x
  exact InnerProductSpace.laplacian_smul c (φ.contDiff.contDiffAt.of_le (by norm_num))

/-- The pair `(φ, Δ φ)` in `L² × L²`. -/
noncomputable def pair (n : ℕ) :
    TestFn n →ₗ[ℝ] WithLp 2 (Lp ℝ 2 (volume : Measure Space) × Lp ℝ 2 (volume : Measure Space)) where
  toFun φ := WithLp.toLp 2 (φ.memLp.toLp _, φ.memLp_laplacian.toLp _)
  map_add' φ ψ := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, ← MemLp.toLp_add, ← MemLp.toLp_add]
    congr 2
    exact MemLp.toLp_congr _ _ (by rw [laplacian_add])
  map_smul' c φ := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul]
    congr 2
    exact MemLp.toLp_congr _ _ (by rw [laplacian_smul])

/-- The norm `(‖φ‖² + ‖Δ φ‖²)^(1/2)` of `L²`.  Lean has it as a seminorm: that only `φ = 0` has norm `0` is not needed. -/
noncomputable instance : SeminormedAddCommGroup (TestFn n) := SeminormedAddCommGroup.induced _ _ (pair n)

noncomputable instance : NormedSpace ℝ (TestFn n) := NormedSpace.induced ℝ _ _ (pair n)

/-- The norm of a test function as an integral. -/
theorem norm_sq (φ : TestFn n) : ‖φ‖ ^ 2 = (∫ x, φ x ^ 2) + ∫ x, Δ (φ : Space → ℝ) x ^ 2 := by
  have h : ∀ {f : Space → ℝ} (hf : MemLp f 2 (volume : Measure Space)), ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 := fun {f} hf => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx => ?_)
    simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  change ‖pair n φ‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg₂ _ (h φ.memLp) (h φ.memLp_laplacian)

/-- The same function, for the next larger ball. -/
def enlarge (φ : TestFn n) : TestFn (n + 1) :=
  ⟨φ, φ.contDiff, φ.support_subset.trans (Metric.closedBall_subset_closedBall (by push_cast; linarith))⟩

@[simp] theorem enlarge_apply (φ : TestFn n) (x : Space) : φ.enlarge x = φ x := rfl

end TestFn

/-- The space `H⁻²_loc(ℝ³)`: a sequence of linear functionals `T n` on the smooth functions with support in the ball of radius
`n`, bounded for the norm `(‖φ‖² + ‖Δ φ‖²)^(1/2)`, which is equivalent to the norm of `H²`.  Each of them extends the one
before.  So `T` is a linear functional on all smooth functions of compact support, and its value at `φ` is `T n φ` for every
ball that contains the support of `φ`. -/
def LocalDual : Type := {T : (n : ℕ) → StrongDual ℝ (TestFn n) // ∀ n (φ : TestFn n), T (n + 1) φ.enlarge = T n φ}

namespace LocalDual

/-- The value of the functional at a smooth function with support in the ball of radius `n`. -/
def eval (T : LocalDual) (n : ℕ) (φ : TestFn n) : ℝ := T.1 n φ

/-- Convergence in `LocalDual` is convergence of the functionals in norm on each ball. -/
instance : TopologicalSpace LocalDual := inferInstanceAs (TopologicalSpace (Subtype _))

instance : MeasurableSpace LocalDual := borel LocalDual

instance : BorelSpace LocalDual := ⟨rfl⟩

end LocalDual

/-- For `R > 0`: the site `i` whose cell `R⁻¹ (i + [0, 1)³)` contains the point `x`. -/
noncomputable def siteOf (R : ℝ) (x : Space) : Site := fun k => ⌊R * x k⌋

/-- On a ball a function of `siteOf R x` is square integrable, because it has finitely many values there. -/
theorem memLp_cell (R : ℝ) (a : Site → ℝ) (n : ℕ) :
    MemLp ((Metric.closedBall (0 : Space) n).indicator fun x => a (siteOf R x)) 2 (volume : Measure Space) := by
  have hsite : Measurable (siteOf R) := measurable_pi_iff.mpr fun k =>
    Int.measurable_floor.comp ((EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.measurable.const_mul R)
  have hrange : ∀ x ∈ Metric.closedBall (0 : Space) n,
      siteOf R x ∈ Icc (fun _ => ⌊-(|R| * n)⌋ : Site) fun _ => ⌊|R| * n⌋ := fun x hx => by
    have h : ∀ k, |R * x k| ≤ |R| * n := fun k => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le x k).trans (mem_closedBall_zero_iff.mp hx)) (abs_nonneg R)
    exact ⟨fun k => Int.floor_le_floor (abs_le.mp (h k)).1, fun k => Int.floor_le_floor (abs_le.mp (h k)).2⟩
  obtain ⟨C, hC⟩ := ((finite_Icc (fun _ => ⌊-(|R| * n)⌋ : Site) fun _ => ⌊|R| * n⌋).image fun i => |a i|).bddAbove
  haveI : IsFiniteMeasure ((volume : Measure Space).restrict (Metric.closedBall 0 (n : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  refine (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
    (MemLp.of_bound ((measurable_of_countable a).comp hsite).aestronglyMeasurable C ?_)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  exact hC ⟨_, hrange x hx, rfl⟩

/-- The product of `a ⌊R x⌋` and a test function is integrable, and its integral is at most a constant times the norm of the
test function.  The constant depends on `R`, `a` and `n`. -/
theorem cell_bound (R : ℝ) (a : Site → ℝ) {n : ℕ} (φ : TestFn n) : Integrable (fun x => a (siteOf R x) * φ x) ∧
    ‖∫ x, a (siteOf R x) * φ x‖ ≤ ‖(memLp_cell R a n).toLp _‖ * ‖φ‖ := by
  have heq : (fun x => a (siteOf R x) * φ x)
      = fun x => (Metric.closedBall (0 : Space) n).indicator (fun x => a (siteOf R x)) x * φ x := by
    funext x
    by_cases hx : x ∈ Metric.closedBall (0 : Space) n
    · rw [indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (φ.support_subset h), mul_zero, mul_zero]
  rw [heq]
  refine ⟨(memLp_cell R a n).integrable_mul φ.memLp, ?_⟩
  have h : ∫ x, (Metric.closedBall (0 : Space) n).indicator (fun x => a (siteOf R x)) x * φ x
      = inner ℝ ((memLp_cell R a n).toLp _) (φ.memLp.toLp _) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_cell R a n).coeFn_toLp, φ.memLp.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  rw [h]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ (TestFn.pair n φ)) (norm_nonneg _))

/-- For `R > 0`: the function with the value `a i` on the cell `R⁻¹ (i + [0, 1)³)` of the site `i`, as an element of
`H⁻²_loc`.  Its value at `φ` is `∫ a ⌊R x⌋ φ x dx`. -/
noncomputable def cellField (R : ℝ) (a : Site → ℝ) : LocalDual :=
  ⟨fun n => LinearMap.mkContinuousOfExistsBound
    { toFun := fun φ : TestFn n => ∫ x, a (siteOf R x) * φ x
      map_add' := fun φ ψ => by
        rw [← integral_add (cell_bound R a φ).1 (cell_bound R a ψ).1]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _) }
    ⟨_, fun φ => (cell_bound R a φ).2⟩,
    fun n φ => rfl⟩

/-- The field `W_R` of the disorder, for `R > 0`: the function with the value `R^(3/2) g_i` on the
cell `R⁻¹ (i + [0, 1)³)`. -/
noncomputable def disorderField (R : ℝ) (g : Site → ℝ) : LocalDual := cellField R fun i => R ^ (3 / 2 : ℝ) * g i

/-- The field `X_R` of the spins, for `R > 0`: the function with the value `b_R σ_i` on the
cell `R⁻¹ (i + [0, 1)³)`. -/
noncomputable def spinField (R : ℝ) (σ : Site → Bool) : LocalDual :=
  cellField R fun i => bScale criticalScale R * spin (σ i)

/-- The random law of `X_R`: the law of the field of the spins in the infinite-volume critical state in the field `ε g`. -/
noncomputable def spinFieldLaw (R ε : ℝ) (g : Site → ℝ) : ProbabilityMeasure LocalDual :=
  (disorderedState ε g).map (spinField R)

end Fields

open scoped BoundedContinuousFunction

/-! ### Theorem 1.1: any random field lowers the critical temperature -/

/-- **Theorem 1.1.** Let the fields be independent with a common law `ν` that is not a point mass. No moment, no
symmetry and no smallness is assumed. They may be multiplied by a function `lam` of the inverse temperature `β` that is
continuous and positive at `β_c`, for example `lam β = β`. There are `δ, c, C > 0` such that for `|β - β_c| < δ`

* the mean over the fields of the influence of `∂Q_r` on the central spin is at most `C exp (-c r)` for all real
  `r ≥ 1`, with `Q_r = Q_⌊r⌋`,
* for almost all fields there is exactly one infinite-volume Gibbs measure.

The influence is a bounded continuous function of the fields, so the integral is its mean. -/
theorem theorem_1_1 (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1)
    (lam : ℝ → ℝ) (hlam : ContinuousAt lam criticalCoupling) (hpos : 0 < lam criticalCoupling) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ β : ℝ, |β - criticalCoupling| < δ →
      (∀ r : ℝ, 1 ≤ r →
        ∫ g, influence β (fun x => lam β * g x) ⌊r⌋₊ ∂fieldLaw ν ≤ C * Real.exp (-c * r)) ∧
      ∀ᵐ g ∂fieldLaw ν, ∃! μ, IsGibbsMeasure β (fun x => lam β * g x) μ := by sorry

/-- **Any random field lowers the critical temperature** (Section 1 and the end of Section 2.4). For every law `ν` that
is not a point mass there is a `δ > 0` such that

* for every `0 ≤ β < β_c + δ`, for almost all fields, there is exactly one infinite-volume Gibbs measure,
* for every `β > β_c` the model without a field has at least two.

So for `β_c < β < β_c + δ` the phases that coexist without a field do not coexist in the random field. The fields may be
multiplied by a function `lam` of `β` as in Theorem 1.1. In the second clause (7.12) is used only to know that
`0 < β_c`, so that the set in the definition of `criticalCoupling` is not empty. -/
theorem random_field_lowers_critical_temperature (hratio : AverageRatioBound criticalCorr)
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ a : ℝ, ν {a} < 1)
    (lam : ℝ → ℝ) (hlam : ContinuousAt lam criticalCoupling) (hpos : 0 < lam criticalCoupling) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ β : ℝ, 0 ≤ β → β < criticalCoupling + δ →
        ∀ᵐ g ∂fieldLaw ν, ∃! μ, IsGibbsMeasure β (fun x => lam β * g x) μ) ∧
      ∀ β : ℝ, criticalCoupling < β → ∃ μ μ' : ProbabilityMeasure (Site → Bool),
        IsGibbsMeasure β (fun _ => 0) μ ∧ IsGibbsMeasure β (fun _ => 0) μ' ∧ μ ≠ μ' := by sorry

/-! ### Theorem 1.2: a window of order `ε²` without order -/

/-- **Theorem 1.2.** Let the fields be `ε g x` with independent `g x` of a common symmetric law `ν` of variance one.
There are `c, ε₀ > 0` such that for `0 < ε < ε₀`

* there are `c', C' > 0`, which may depend on `ε`, such that for all `β` with `0 ≤ β - β_c ≤ c ε²` the mean over the
  fields of the influence of `∂Q_r` on the central spin is at most `C' exp (-c' r)` for all real `r ≥ 1`, with
  `Q_r = Q_⌊r⌋`,
* for every `0 ≤ β ≤ β_c + c ε²`, for almost all fields, there is exactly one infinite-volume Gibbs measure. -/
theorem theorem_1_2 (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hsat : UniformSaturation criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ β : ℝ, 0 ≤ β - criticalCoupling → β - criticalCoupling ≤ c * ε ^ 2 →
        ∀ r : ℝ, 1 ≤ r → ∫ g, influence β (fun x => ε * g x) ⌊r⌋₊ ∂fieldLaw ν ≤ C' * Real.exp (-c' * r)) ∧
      ∀ β : ℝ, 0 ≤ β → β ≤ criticalCoupling + c * ε ^ 2 →
        ∀ᵐ g ∂fieldLaw ν, ∃! μ, IsGibbsMeasure β (fun x => ε * g x) μ := by sorry

/-! ### Theorem 1.3: the critical crossover -/

/-- **Theorem 1.3.** Let `β = β_c` and let the fields be `ε g x` with independent `g x` of a common symmetric law `ν` of
variance one. Let `R ≥ 1` be a crossover scale of `ε`, that is, a solution of `ε = b_R / R^(3/2)`. Write
`A_R = R⁻³ ∑_{|x| ≤ R} G(x)` with `⌊R⌋` for `R`, where `G` is the pair function of the critical model without a field.

1. For every `ε` and all fields, `disorderedState ε g` is the only infinite-volume Gibbs measure at `β_c` in the field
   `ε g`.
2. There are `c, C > 0` such that `c ≤ ε² χ_R ≤ C` with `χ_R = ∑_{|x| ≤ ⌊R⌋} G(x)`, for every `R ≥ 1` and
   `ε = b_R / R^(3/2)`.
3. Every small `ε > 0` has a crossover scale.
4. There are `c, C, ε₀ > 0` such that for `0 < ε < ε₀` and every crossover scale `R` of `ε`: for real `r ≥ C R` the mean
   over the fields of `D(σ_0, ∂Q_r)` is at most `C √(A_R) exp (-c r / R)`, and for every site `x` with `|x| ≥ C R` the
   mean of the covariance of `σ_0` and `σ_x` is at most `C A_R exp (-c |x| / R)`. Here `Q_r = Q_⌊r⌋`.
5. For every small `a > 0` there are `c, ε₀ > 0` such that for `0 < ε < ε₀` and every crossover scale `R` of `ε`, with
   `d = ⌊a R⌋` and the normalized block spin `Z` of the cube `Q_d`: the mean over the fields of the variance of `Z` is
   at least `c`, and the variance over the fields of the mean of `Z` is at least `c`.

The integrands in the fourth part are integrable, so the integrals are the means. In the fifth part the mean of `Z` is
square integrable over the fields, so its variance is the usual one. -/
theorem theorem_1_3 (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    (∀ (ε : ℝ) (g : Site → ℝ) (μ : ProbabilityMeasure (Site → Bool)),
      IsGibbsMeasure criticalCoupling (fun x => ε * g x) μ ↔ μ = disorderedState ε g) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      c ≤ crossoverStrength R ^ 2 * ∑ x ∈ cube ⌊R⌋₊, criticalCorr 2 ![0, x] ∧
      crossoverStrength R ^ 2 * ∑ x ∈ cube ⌊R⌋₊, criticalCorr 2 ![0, x] ≤ C) ∧
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ R : ℝ, 1 ≤ R ∧ ε = crossoverStrength R) ∧
    (∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε R : ℝ, 0 < ε → ε < ε₀ → 1 ≤ R →
      ε = crossoverStrength R →
      (∀ r : ℝ, C * R ≤ r →
        Integrable (fun g => pinnedRange (disorderedState ε g) (fun σ => spin (σ 0)) (sphere 0 ⌊r⌋₊))
          (fieldLaw ν) ∧
        ∫ g, pinnedRange (disorderedState ε g) (fun σ => spin (σ 0)) (sphere 0 ⌊r⌋₊) ∂fieldLaw ν
          ≤ C * √(cubeAverage criticalCorr ⌊R⌋₊) * Real.exp (-c * (r / R))) ∧
      ∀ x : Site, C * R ≤ dist x 0 →
        Integrable (fun g => covariance (fun σ => spin (σ 0)) (fun σ => spin (σ x))
          (disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν) ∧
        ∫ g, covariance (fun σ => spin (σ 0)) (fun σ => spin (σ x))
            (disorderedState ε g : Measure (Site → Bool)) ∂fieldLaw ν
          ≤ C * cubeAverage criticalCorr ⌊R⌋₊ * Real.exp (-c * (dist x 0 / R))) ∧
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε R : ℝ,
      0 < ε → ε < ε₀ → 1 ≤ R → ε = crossoverStrength R →
      c ≤ ∫ g, variance (blockSpin (cube ⌊a * R⌋₊) (cubeAverage criticalCorr ⌊a * R⌋₊))
          (disorderedState ε g : Measure (Site → Bool)) ∂fieldLaw ν ∧
      MemLp (fun g => ∫ σ, blockSpin (cube ⌊a * R⌋₊) (cubeAverage criticalCorr ⌊a * R⌋₊) σ
          ∂(disorderedState ε g : Measure (Site → Bool))) 2 (fieldLaw ν) ∧
      c ≤ variance (fun g => ∫ σ, blockSpin (cube ⌊a * R⌋₊) (cubeAverage criticalCorr ⌊a * R⌋₊) σ
          ∂(disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν) := by sorry

/-- **Lemma 5.2 (2), the decay of the disconnected correlations.** Let the fields be `ε g x` with independent `g x` of a
common symmetric law `ν` of variance one, in the critical model, with `ε = b_R / R^(3/2)`. There are `c, C > 0` such
that for all large `R` and every site `x` the mean over the fields of `⟨σ_0⟩ ⟨σ_x⟩` is not negative and at most
`C A_R exp (-c |x| / R)`, with `⌊R⌋` for `R` in `A_R`. The product `⟨σ_0⟩ ⟨σ_x⟩` is an integrable function of the
fields. -/
theorem disconnected_decay (hpair : PairAverageBound criticalCorr) (hratio : AverageRatioBound criticalCorr)
    (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ x : Site,
      Integrable (fun g => (∫ σ, spin (σ 0) ∂(disorderedState (crossoverStrength R) g : Measure (Site → Bool)))
        * ∫ σ, spin (σ x) ∂(disorderedState (crossoverStrength R) g : Measure (Site → Bool))) (fieldLaw ν) ∧
      0 ≤ disconnectedKernel ν (crossoverStrength R) x ∧
      disconnectedKernel ν (crossoverStrength R) x
        ≤ C * cubeAverage criticalCorr ⌊R⌋₊ * Real.exp (-c * (dist x 0 / R)) := by sorry

/-- **The exponent of the crossover scale.** For every small `ε > 0` there is `R ≥ 1` with `ε = b_R / R^(3/2)`. For
every choice `R ε` of such scales `log (R ε) / log (1 / ε) → 2 / (3 - 2 Δ)` as `ε → 0`, and
`R (λ ε) / R ε → λ^(-2 / (3 - 2 Δ))` for every fixed `λ > 0`. -/
theorem crossover_scale_exponent {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ R : ℝ, 1 ≤ R ∧ crossoverStrength R = ε) ∧
      ∀ R : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0, 1 ≤ R ε ∧ crossoverStrength (R ε) = ε) →
        Tendsto (fun ε => Real.log (R ε) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (2 / (3 - 2 * Δ))) ∧
          ∀ lam : ℝ, 0 < lam → Tendsto (fun ε => R (lam * ε) / R ε) (𝓝[>] 0) (𝓝 (lam ^ (-2 / (3 - 2 * Δ)))) := by sorry

/-! ### Theorem 1.4: the continuum limit -/

/-- **Proposition 4.1**, for finitely many strengths with the same disorder. There are a law `W` on `H⁻²_loc(ℝ³)`, the
law of white noise, a law `P` and for every real `t` a measurable map `Q t` from `H⁻²_loc(ℝ³)` to its probability
measures, all of them the same for all symmetric laws `ν` of variance one, with the following property. Let `β = β_c`,
let the fields `g x` be independent with the law `ν`, let `k` be a natural number and let `ε j R`, `j < k`, be strengths
with `ε j R R^(3/2) / b_R → t j ≥ 0` as `R → ∞`. Then the field `W_R` of the disorder together with the random laws of
`X_R` in the fields `ε j R g` converges in law to `(w, Q (t 0) w, …, Q (t (k - 1)) w)`, where `w` has the law `W`: the
means of every bounded continuous function `Φ` converge. The map `Q 0` is constant, and its value `P` is the limit of
the law of `X_R` in the model without a field. The first clause says that `disorderedState ε g` is the only Gibbs
measure in the field `ε g`. Under the two integrals the functions of `w` are measurable up to a set of `W`-measure zero,
and for `R ≥ 1` the functions of the fields are measurable. -/
theorem proposition_4_1 {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling)) :
    ∃ (W P : ProbabilityMeasure LocalDual) (Q : ℝ → LocalDual → ProbabilityMeasure LocalDual),
      (∀ (ε : ℝ) (g : Site → ℝ) (μ : ProbabilityMeasure (Site → Bool)),
        IsGibbsMeasure criticalCoupling (fun x => ε * g x) μ ↔ μ = disorderedState ε g) ∧
      (∀ (n : ℕ) (φ : TestFn n), ∫ w, Complex.exp (w.eval n φ * Complex.I) ∂(W : Measure LocalDual)
        = Complex.exp (-(∫ x, φ x ^ 2 : ℝ) / 2)) ∧
      (∀ t, Measurable (Q t)) ∧ (∀ w, Q 0 w = P) ∧ Tendsto (fun R => spinFieldLaw R 0 0) atTop (𝓝 P) ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν →
        ∫ x, x ^ 2 ∂ν = 1 → ∀ (k : ℕ) (t : Fin k → ℝ), (∀ j, 0 ≤ t j) → ∀ ε : Fin k → ℝ → ℝ,
        (∀ j, Tendsto (fun R => ε j R * R ^ (3 / 2 : ℝ) / bScale criticalScale R) atTop (𝓝 (t j))) →
        ∀ Φ : (LocalDual × (Fin k → ProbabilityMeasure LocalDual)) →ᵇ ℝ,
          AEStronglyMeasurable (fun w => Φ (w, fun j => Q (t j) w)) (W : Measure LocalDual) ∧
          (∀ R, 1 ≤ R → StronglyMeasurable fun g => Φ (disorderField R g, fun j => spinFieldLaw R (ε j R) g)) ∧
          Tendsto (fun R => ∫ g, Φ (disorderField R g, fun j => spinFieldLaw R (ε j R) g) ∂fieldLaw ν) atTop
            (𝓝 (∫ w, Φ (w, fun j => Q (t j) w) ∂(W : Measure LocalDual))) := by sorry

/-- **Theorem 1.4.** Let `β = β_c`, and let `ε = ε_R` be strengths with `ε_R R^(3/2) / b_R → t ≥ 0`. Then the field
`W_R` of the disorder together with the random law of `X_R` in the field `ε_R g` converges in law, in
`H⁻²_loc(ℝ³) × 𝒫(H⁻²_loc(ℝ³))`, to `(w, Q t w)`, where `w` is white noise. The law `W` of white noise and the measurable
maps `Q t` are the same for all symmetric laws `ν` of variance one, and `Q 0` is constant: its value `P` is the limit of
the law of `X_R` in the model without a field. The first clause says that `disorderedState ε g` is the only Gibbs
measure in the field `ε g`. Under the two integrals the functions of `w` are measurable up to a set of `W`-measure zero,
and for `R ≥ 1` the functions of the fields are measurable. -/
theorem theorem_1_4 {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling)) :
    ∃ (W P : ProbabilityMeasure LocalDual) (Q : ℝ → LocalDual → ProbabilityMeasure LocalDual),
      (∀ (ε : ℝ) (g : Site → ℝ) (μ : ProbabilityMeasure (Site → Bool)),
        IsGibbsMeasure criticalCoupling (fun x => ε * g x) μ ↔ μ = disorderedState ε g) ∧
      (∀ (n : ℕ) (φ : TestFn n), ∫ w, Complex.exp (w.eval n φ * Complex.I) ∂(W : Measure LocalDual)
        = Complex.exp (-(∫ x, φ x ^ 2 : ℝ) / 2)) ∧
      (∀ t, Measurable (Q t)) ∧ (∀ w, Q 0 w = P) ∧ Tendsto (fun R => spinFieldLaw R 0 0) atTop (𝓝 P) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
        Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ ε : ℝ → ℝ,
        Tendsto (fun R => ε R * R ^ (3 / 2 : ℝ) / bScale criticalScale R) atTop (𝓝 t) →
        ∀ Φ : (LocalDual × ProbabilityMeasure LocalDual) →ᵇ ℝ,
          AEStronglyMeasurable (fun w => Φ (w, Q t w)) (W : Measure LocalDual) ∧
          (∀ R, 1 ≤ R → StronglyMeasurable fun g => Φ (disorderField R g, spinFieldLaw R (ε R) g)) ∧
          Tendsto (fun R => ∫ g, Φ (disorderField R g, spinFieldLaw R (ε R) g) ∂fieldLaw ν) atTop
            (𝓝 (∫ w, Φ (w, Q t w) ∂(W : Measure LocalDual))) := by sorry

/-! ### Theorem 1.5: universal amplitudes -/

/-- **Theorem 1.5.** There are five positive constants, the same for all symmetric laws `ν` of variance one, with the
following property. Let the fields be `ε g x` with independent `g x` of the law `ν`, in the critical model, where
`ε = b_R / R^(3/2)` and `R → ∞`. Then

* the functions of the fields in the two kernels are integrable, for every strength `ε` and every site `x`,
* the sums over `x` of both kernels and of `|x|²` times both kernels converge absolutely for large `R`, and
  `ε² ∑ E Cov(σ_0, σ_x)`, `ε² ∑ E[⟨σ_0⟩ ⟨σ_x⟩]`, `ε² R⁻² ∑ |x|² E Cov(σ_0, σ_x)` and `ε² R⁻² ∑ |x|² E[⟨σ_0⟩ ⟨σ_x⟩]` tend
  to the first four constants, with the Euclidean norm `|x|`,
* `b_R² E[⟨σ_0⟩²]` tends to the fifth constant `q`,
* the quenched pressure `p(ε)`, the limit of `|Q_n|⁻¹ E log Z` on the cubes of radius `n`, exists for all real `ε`, and
  `R³ (p(0) + E log cosh (ε g) - p(ε))` tends to `(3 - 2 Δ) / 6` times `q`. If `exp (c₀ |g|)` has a finite mean for some
  `c₀ > 0`, the same holds with `log E cosh (ε g)` for `E log cosh (ε g)`. -/
theorem theorem_1_5 {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ χc χd mc md q : ℝ, 0 < χc ∧ 0 < χd ∧ 0 < mc ∧ 0 < md ∧ 0 < q ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν → Integrable (fun x => x ^ 2) ν →
        ∫ x, x ^ 2 ∂ν = 1 →
        (∀ (ε : ℝ) (x : Site),
          Integrable (fun g => covariance (fun σ => spin (σ 0)) (fun σ => spin (σ x))
            (disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν) ∧
          Integrable (fun g => (∫ σ, spin (σ 0) ∂(disorderedState ε g : Measure (Site → Bool)))
            * ∫ σ, spin (σ x) ∂(disorderedState ε g : Measure (Site → Bool))) (fieldLaw ν)) ∧
        ((∀ᶠ R : ℝ in atTop, Summable (fun x => euclidSq x * connectedKernel ν (crossoverStrength R) x) ∧
            Summable (connectedKernel ν (crossoverStrength R)) ∧
            Summable (fun x => euclidSq x * disconnectedKernel ν (crossoverStrength R) x) ∧
            Summable (disconnectedKernel ν (crossoverStrength R))) ∧
          Tendsto (fun R : ℝ => crossoverStrength R ^ 2 * ∑' x, connectedKernel ν (crossoverStrength R) x) atTop (𝓝 χc) ∧
          Tendsto (fun R : ℝ => crossoverStrength R ^ 2 * ∑' x, disconnectedKernel ν (crossoverStrength R) x) atTop
            (𝓝 χd) ∧
          Tendsto (fun R : ℝ => crossoverStrength R ^ 2 / R ^ 2
            * ∑' x, euclidSq x * connectedKernel ν (crossoverStrength R) x) atTop (𝓝 mc) ∧
          Tendsto (fun R : ℝ => crossoverStrength R ^ 2 / R ^ 2
            * ∑' x, euclidSq x * disconnectedKernel ν (crossoverStrength R) x) atTop (𝓝 md)) ∧
        Tendsto (fun R : ℝ => bScale criticalScale R ^ 2 * disconnectedKernel ν (crossoverStrength R) 0) atTop (𝓝 q) ∧
        ∃ p : ℝ → ℝ, (∀ ε : ℝ, (∀ n, Integrable (logPartition ε n) (fieldLaw ν)) ∧
            Tendsto (fun n : ℕ => (∫ g, logPartition ε n g ∂fieldLaw ν) / (cube n).card) atTop (𝓝 (p ε))) ∧
          Tendsto (fun R : ℝ => R ^ 3 * (p 0 + ∫ x, Real.log (Real.cosh (crossoverStrength R * x)) ∂ν
            - p (crossoverStrength R))) atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) ∧
          ∀ c₀ : ℝ, 0 < c₀ → Integrable (fun x => Real.exp (c₀ * |x|)) ν →
            Tendsto (fun R : ℝ => R ^ 3 * (p 0 + Real.log (∫ x, Real.cosh (crossoverStrength R * x) ∂ν)
              - p (crossoverStrength R))) atTop (𝓝 ((3 - 2 * Δ) / 6 * q)) := by sorry

/-- **The correlation lengths.** There are two positive constants, the same for all symmetric laws `ν` of variance one,
such that the second-moment correlation lengths of the connected and of the disconnected kernel of the critical model in
the fields `ε g`, `ε = b_R / R^(3/2)`, divided by `R`, tend to them as `R → ∞`. By the definition of the lengths and the
first four limits of Theorem 1.5 they are `√(mc / (6 χc))` and `√(md / (6 χd))`. -/
theorem correlation_lengths {Δ : ℝ} (hmom : ZeroFieldMoments criticalCorr Δ) (hpair : PairAverageBound criticalCorr)
    (hratio : AverageRatioBound criticalCorr) (hplus : PlusBoundaryBound criticalCorr (plusMean criticalCoupling))
    (hodds : ConditionalOdds criticalCoupling (cubeAverage criticalCorr))
    (hosc : OscillationBound criticalCoupling (cubeAverage criticalCorr)) :
    ∃ ξc ξd : ℝ, 0 < ξc ∧ 0 < ξd ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 →
        Tendsto (fun R : ℝ => correlationLength (connectedKernel ν (crossoverStrength R)) / R) atTop (𝓝 ξc) ∧
          Tendsto (fun R : ℝ => correlationLength (disconnectedKernel ν (crossoverStrength R)) / R) atTop (𝓝 ξd) := by sorry

end RandomFieldIsing
