-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Geometry
public import RandomFieldIsing.Lattice.LocalLimit
public import RandomFieldIsing.Lattice.StateBounds
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Limits of finite Gibbs laws are infinite-volume Gibbs measures
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

private theorem existence_continuous_patch (Λ : Finset Site) (σ : Λ → Bool) :
    Continuous (fun η : Site → Bool => patch Λ σ η) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ Λ
  · simpa [patch, hx] using
      (continuous_const : Continuous (fun _ : Site → Bool => σ ⟨x, hx⟩))
  · simpa [patch, hx] using
      (continuous_apply x : Continuous (fun η : Site → Bool => η x))

private theorem existence_continuous_patch_restrict (Λ : Finset Site) (η : Site → Bool) :
    Continuous (fun ξ : Site → Bool => patch Λ (fun v => ξ v) η) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ Λ
  · simpa [patch, hx] using
      (continuous_apply x : Continuous (fun ξ : Site → Bool => ξ x))
  · simpa [patch, hx] using
      (continuous_const : Continuous (fun _ : Site → Bool => η x))

private theorem existence_patch_extend (Λ : Finset Site) (σ : Λ → Bool)
    (η : Site → Bool) :
    patch Λ (fun v => extend Λ σ v) η = patch Λ σ η := by
  funext x
  by_cases hx : x ∈ Λ
  · simp [patch, extend, hx]
  · simp [patch, hx]

private theorem existence_continuous_kernelField (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (x : Site) :
    Continuous (fun η : Site → Bool =>
      g x + boundaryField β Λ (fun y => spin (η y)) x) := by
  have hs : Continuous (fun b : Bool => spin b) := continuous_of_discreteTopology
  unfold boundaryField
  exact continuous_const.add
    (continuous_const.mul
      (continuous_finset_sum _ (fun y _ => hs.comp (continuous_apply y))))

private theorem existence_continuous_kernelWeight (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (σ : Λ → Bool) :
    Continuous (fun η : Site → Bool =>
      weight (fun u v : Λ => coupling β u v)
        (fun u : Λ => g u + boundaryField β Λ (fun y => spin (η y)) u) σ) := by
  classical
  unfold weight interaction
  apply Real.continuous_exp.comp
  exact continuous_const.add
    (continuous_finset_sum _ (fun u _ =>
      (existence_continuous_kernelField β Λ g (u : Site)).mul continuous_const))

/-- The normalized probability of an interior configuration, as a function of the exterior. -/
private noncomputable def existence_kernelProbability (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (σ : Λ → Bool) (η : Site → Bool) : ℝ :=
  weight (fun u v : Λ => coupling β u v)
      (fun u : Λ => g u + boundaryField β Λ (fun y => spin (η y)) u) σ /
    partitionFn (fun u v : Λ => coupling β u v)
      (fun u : Λ => g u + boundaryField β Λ (fun y => spin (η y)) u)

private theorem existence_kernelProbability_pos (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (σ : Λ → Bool) (η : Site → Bool) :
    0 < existence_kernelProbability β Λ g σ η := by
  unfold existence_kernelProbability
  exact div_pos (weight_pos _ _ _) (partitionFn_pos _ _)

private theorem existence_continuous_kernelProbability (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (σ : Λ → Bool) :
    Continuous (existence_kernelProbability β Λ g σ) := by
  classical
  unfold existence_kernelProbability
  refine Continuous.div (existence_continuous_kernelWeight β Λ g σ) ?_ ?_
  · unfold partitionFn
    exact continuous_finset_sum _ (fun τ _ =>
      existence_continuous_kernelWeight β Λ g τ)
  · intro η
    exact ne_of_gt (partitionFn_pos _ _)

private theorem existence_kernelProbability_sum (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (η : Site → Bool) :
    (∑ σ : Λ → Bool, existence_kernelProbability β Λ g σ η) = 1 := by
  classical
  unfold existence_kernelProbability
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (partitionFn_pos _ _))

private theorem existence_kernelProbability_le_one (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (σ : Λ → Bool) (η : Site → Bool) :
    existence_kernelProbability β Λ g σ η ≤ 1 := by
  classical
  have hle :
      existence_kernelProbability β Λ g σ η ≤
        ∑ τ : Λ → Bool, existence_kernelProbability β Λ g τ η :=
    Finset.single_le_sum
      (fun τ _ => (existence_kernelProbability_pos β Λ g τ η).le)
      (Finset.mem_univ σ)
  rw [existence_kernelProbability_sum β Λ g η] at hle
  exact hle

private theorem existence_kernelMean_eq_sum (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (F : (Site → Bool) → ℝ) (η : Site → Bool) :
    kernelMean β Λ g F η =
      ∑ σ : Λ → Bool,
        existence_kernelProbability β Λ g σ η * F (patch Λ σ η) := by
  classical
  unfold kernelMean gibbsMean existence_kernelProbability
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- The finite-volume kernel preserves continuity, without a sign condition on the coupling. -/
private theorem existence_continuous_kernelMean (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Continuous (kernelMean β Λ g F) := by
  classical
  unfold kernelMean gibbsMean
  refine Continuous.div ?_ ?_ ?_
  · exact continuous_finset_sum _ (fun σ _ =>
      (existence_continuous_kernelWeight β Λ g σ).mul
        (hF.comp (existence_continuous_patch Λ σ)))
  · unfold partitionFn
    exact continuous_finset_sum _ (fun σ _ =>
      existence_continuous_kernelWeight β Λ g σ)
  · intro η
    exact ne_of_gt (partitionFn_pos _ _)

private theorem existence_kernelMean_const (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (c : ℝ) (η : Site → Bool) :
    kernelMean β Λ g (fun _ => c) η = c := by
  unfold kernelMean
  exact gibbsMean_const _ _ c

private theorem existence_kernelMean_mono (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) {F G : (Site → Bool) → ℝ} (h : ∀ σ, F σ ≤ G σ)
    (η : Site → Bool) :
    kernelMean β Λ g F η ≤ kernelMean β Λ g G η := by
  unfold kernelMean
  exact gibbsMean_mono _ _ (fun σ => h (patch Λ σ η))

private theorem existence_abs_kernelMean_le (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} {M : ℝ}
    (hF : ∀ σ, |F σ| ≤ M) (η : Site → Bool) :
    |kernelMean β Λ g F η| ≤ M := by
  unfold kernelMean
  exact abs_gibbsMean_le _ _ _ M (fun σ => hF (patch Λ σ η))

private theorem existence_kernelMean_exists_bound (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    ∃ M, ∀ η, |kernelMean β Λ g F η| ≤ M := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  exact ⟨M, fun η => existence_abs_kernelMean_le β Λ g hM η⟩

private theorem existence_kernelMean_empty (β : ℝ) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) (η : Site → Bool) :
    kernelMean β ∅ g F η = F η := by
  have hp (σ : (∅ : Finset Site) → Bool) : patch ∅ σ η = η := by
    funext x
    simp [patch]
  unfold kernelMean
  simp only [hp]
  exact gibbsMean_const _ _ (F η)

/-- The kernel only adds the neighbours of its finite volume to a finite dependence set. -/
private theorem existence_dependsOn_kernelMean (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) {A : Finset Site} {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (A : Set Site)) :
    DependsOn (kernelMean β Λ g F)
      ((A ∪ Λ.biUnion neighbours : Finset Site) : Set Site) := by
  classical
  intro η ξ hηξ
  have hfield :
      (fun u : Λ => g u + boundaryField β Λ (fun y => spin (η y)) u) =
        (fun u : Λ => g u + boundaryField β Λ (fun y => spin (ξ y)) u) := by
    funext u
    apply congrArg (fun t : ℝ => g u + t)
    unfold boundaryField
    apply congrArg (fun t : ℝ => β * t)
    apply Finset.sum_congr rfl
    intro y hy
    apply congrArg spin
    apply hηξ
    exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr
        ⟨(u : Site), u.property, (Finset.mem_sdiff.mp hy).1⟩))
  have hobs :
      (fun σ : Λ → Bool => F (patch Λ σ η)) =
        (fun σ : Λ → Bool => F (patch Λ σ ξ)) := by
    funext σ
    apply hF
    intro x hx
    by_cases hxΛ : x ∈ Λ
    · simp [patch, hxΛ]
    · simpa [patch, hxΛ] using
        hηξ x (Finset.mem_union.mpr (Or.inl hx))
  unfold kernelMean
  rw [hfield, hobs]

private theorem existence_isLocal_kernelMean (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : IsLocal F) :
    IsLocal (kernelMean β Λ g F) := by
  obtain ⟨m, hm⟩ := hF
  exact isLocal_of_dependsOn
    (existence_dependsOn_kernelMean β Λ g (A := cube m) hm)

/-- The finite law with the prescribed configuration outside the volume. -/
private noncomputable def existence_kernelLaw (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (η : Site → Bool) : ProbabilityMeasure (Site → Bool) :=
  (boxLaw β Λ
    (fun x => g x + boundaryField β Λ (fun y => spin (η y)) x)).map
    (fun ξ : Site → Bool => patch Λ (fun v => ξ v) η)

private theorem existence_integral_kernelLaw (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (η : Site → Bool) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    (∫ σ, F σ ∂(existence_kernelLaw β Λ g η : Measure (Site → Bool))) =
      kernelMean β Λ g F η := by
  classical
  change
    (∫ σ, F σ ∂(Measure.map
      (fun ξ : Site → Bool => patch Λ (fun v => ξ v) η)
      (boxLaw β Λ
        (fun x => g x + boundaryField β Λ (fun y => spin (η y)) x) :
          Measure (Site → Bool)))) = _
  rw [integral_map
    (existence_continuous_patch_restrict Λ η).measurable.aemeasurable
    hF.aestronglyMeasurable]
  rw [← boxExpect_eq_integral]
  simp only [boxExpect, kernelMean, existence_patch_extend]

/-- Compactness supplies a weakly convergent subsequence of the finite kernel laws. -/
private theorem existence_subseq_kernelLaw (β : ℝ) (g : Site → ℝ)
    (η : Site → Bool) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Site → Bool)), StrictMono φ ∧
      Tendsto (fun n => existence_kernelLaw β (openCube 0 (φ n)) g η)
        atTop (𝓝 μ) := by
  let ν : ℕ → ProbabilityMeasure (Site → Bool) :=
    fun n => existence_kernelLaw β (openCube 0 n) g η
  obtain ⟨μ, _, φ, hφ, hlim⟩ :=
    (isCompact_univ :
      IsCompact (Set.univ : Set (ProbabilityMeasure (Site → Bool)))).isSeqCompact
        (show ∀ n, ν n ∈ (Set.univ : Set (ProbabilityMeasure (Site → Bool))) from
          fun _ => Set.mem_univ _)
  exact ⟨φ, μ, hφ, hlim⟩

/-- Weak convergence of the finite kernel laws gives convergence of continuous observables. -/
private theorem existence_tendsto_kernelMean (β : ℝ) (g : Site → ℝ)
    (η : Site → Bool) {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Site → Bool)}
    (hlim : Tendsto (fun n => existence_kernelLaw β (openCube 0 (φ n)) g η)
      atTop (𝓝 μ))
    {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Tendsto (fun n => kernelMean β (openCube 0 (φ n)) g F η) atTop
      (𝓝 (∫ σ, F σ ∂(μ : Measure (Site → Bool)))) := by
  let Fb : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
  have hint :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) Fb
  change
    Tendsto
      (fun n => ∫ σ, F σ
        ∂(existence_kernelLaw β (openCube 0 (φ n)) g η :
          Measure (Site → Bool)))
      atTop (𝓝 (∫ σ, F σ ∂(μ : Measure (Site → Bool)))) at hint
  have heq :
      (fun n => ∫ σ, F σ
        ∂(existence_kernelLaw β (openCube 0 (φ n)) g η :
          Measure (Site → Bool))) =
        (fun n => kernelMean β (openCube 0 (φ n)) g F η) := by
    funext n
    exact existence_integral_kernelLaw β (openCube 0 (φ n)) g η hF
  rw [heq] at hint
  exact hint

/-- The unnormalized tower identity needs positivity, not the FKG lattice condition. -/
private theorem existence_sum_mul_pinMean
    {V : Type*} [Fintype V] [DecidableEq V]
    (w : (V → Bool) → ℝ) (hw : ∀ σ, 0 < w σ)
    (Q : Set V) (F : (V → Bool) → ℝ) :
    (∑ σ, w σ * pinMean w Q σ F) = ∑ σ, w σ * F σ := by
  classical
  let D : (V → Bool) → ℝ := fun σ => ∑ ρ, pinWeight w Q σ ρ
  have hnonneg (σ τ : V → Bool) : 0 ≤ pinWeight w Q σ τ := by
    unfold pinWeight
    split_ifs
    · exact (hw τ).le
    · exact le_rfl
  have hDpos (σ : V → Bool) : 0 < D σ := by
    have hself : pinWeight w Q σ σ = w σ :=
      pinWeight_of_agree w (fun _ _ => rfl)
    have hle : pinWeight w Q σ σ ≤ D σ :=
      Finset.single_le_sum (fun τ _ => hnonneg σ τ) (Finset.mem_univ σ)
    rw [hself] at hle
    exact lt_of_lt_of_le (hw σ) hle
  have hsym (σ τ : V → Bool) :
      w σ * (pinWeight w Q σ τ / D σ) =
        w τ * (pinWeight w Q τ σ / D τ) := by
    by_cases h : ∀ x ∈ Q, σ x = τ x
    · have hden : D σ = D τ := by
        dsimp only [D]
        exact Finset.sum_congr rfl (fun ρ _ => pinWeight_congr w h ρ)
      rw [pinWeight_of_agree w (fun x hx => (h x hx).symm),
        pinWeight_of_agree w h, hden]
      ring
    · have hrev : ¬ ∀ x ∈ Q, τ x = σ x := by
        intro h'
        exact h (fun x hx => (h' x hx).symm)
      rw [pinWeight_of_not w hrev, pinWeight_of_not w h]
      simp
  calc
    (∑ σ, w σ * pinMean w Q σ F) =
        ∑ σ, ∑ τ, (w σ * (pinWeight w Q σ τ / D σ)) * F τ := by
      apply Finset.sum_congr rfl
      intro σ _
      change
        w σ * ((∑ τ, pinWeight w Q σ τ * F τ) / D σ) =
          ∑ τ, (w σ * (pinWeight w Q σ τ / D σ)) * F τ
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      ring
    _ = ∑ τ, ∑ σ, (w τ * (pinWeight w Q τ σ / D τ)) * F τ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      apply Finset.sum_congr rfl
      intro σ _
      rw [hsym σ τ]
    _ = ∑ τ, w τ * F τ := by
      apply Finset.sum_congr rfl
      intro τ _
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
      change (w τ * (D τ / D τ)) * F τ = w τ * F τ
      rw [div_self (ne_of_gt (hDpos τ)), mul_one]

/-- Finite Gibbs averaging satisfies the tower identity for arbitrary real couplings. -/
private theorem existence_gibbsMean_pinMean_tower
    {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g : V → ℝ) (Q : Set V)
    (F : (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => pinMean (weight J g) Q σ F) =
      gibbsMean J g F := by
  unfold gibbsMean
  rw [existence_sum_mul_pinMean (weight J g) (weight_pos J g) Q F]

/-- Split the boundary field into the spins inside and outside a larger volume. -/
private theorem existence_boundaryField_patch (β : ℝ) {Λ Δ : Finset Site}
    (hΛ : Λ ⊆ Δ) (σ : Δ → Bool) (η : Site → Bool) (x : Site) :
    boundaryField β Λ (fun y => spin (patch Δ σ η y)) x =
      boundaryField β Δ (fun y => spin (η y)) x +
        ∑ v : {v : Δ // ¬ (v : Site) ∈ Λ},
          coupling β x v * spin (σ v) := by
  classical
  have hsum :
      (∑ v : {v : Δ // ¬ (v : Site) ∈ Λ},
        coupling β x v * spin (σ v)) =
        ∑ y ∈ Δ \ Λ, coupling β x y * spin (patch Δ σ η y) := by
    refine Finset.sum_bij (fun v _ => (v : Site)) ?_ ?_ ?_ ?_
    · intro v _
      exact Finset.mem_sdiff.mpr ⟨v.val.property, v.property⟩
    · intro a _ b _ hab
      apply Subtype.ext
      apply Subtype.ext
      exact hab
    · intro y hy
      obtain ⟨hyΔ, hyΛ⟩ := Finset.mem_sdiff.mp hy
      exact ⟨⟨⟨y, hyΔ⟩, hyΛ⟩, Finset.mem_univ _, rfl⟩
    · intro v _
      simp [patch, v.val.property]
  have hsmall :
      (neighbours x \ Λ) ∩ Δ ⊆ Δ \ Λ := by
    intro y hy
    obtain ⟨hyN, hyΔ⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_sdiff.mpr ⟨hyΔ, (Finset.mem_sdiff.mp hyN).2⟩
  have hout (y : Site) (hy : y ∈ Δ \ Λ)
      (hny : y ∉ (neighbours x \ Λ) ∩ Δ) :
      coupling β x y * spin (patch Δ σ η y) = 0 := by
    obtain ⟨hyΔ, hyΛ⟩ := Finset.mem_sdiff.mp hy
    have hyn : y ∉ neighbours x := by
      intro hn
      exact hny
        (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hn, hyΛ⟩, hyΔ⟩)
    have hna : ¬ Adjacent x y := fun ha => hyn (mem_neighbours.mpr ha)
    simp [coupling, hna]
  have hsum' :
      (∑ v : {v : Δ // ¬ (v : Site) ∈ Λ},
        coupling β x v * spin (σ v)) =
        β * ∑ y ∈ (neighbours x \ Λ) ∩ Δ, spin (patch Δ σ η y) := by
    rw [hsum]
    calc
      (∑ y ∈ Δ \ Λ, coupling β x y * spin (patch Δ σ η y)) =
          ∑ y ∈ (neighbours x \ Λ) ∩ Δ,
            coupling β x y * spin (patch Δ σ η y) := by
        symm
        exact Finset.sum_subset hsmall hout
      _ = β * ∑ y ∈ (neighbours x \ Λ) ∩ Δ, spin (patch Δ σ η y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        have hyn : y ∈ neighbours x :=
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).1
        simp only [coupling, if_pos (mem_neighbours.mp hyn)]
  have hsplit :
      neighbours x \ Λ =
        (neighbours x \ Δ) ∪ ((neighbours x \ Λ) ∩ Δ) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hn, hyΛ⟩
      by_cases hyΔ : y ∈ Δ
      · exact Or.inr ⟨⟨hn, hyΛ⟩, hyΔ⟩
      · exact Or.inl ⟨hn, hyΔ⟩
    · rintro (⟨hn, hyΔ⟩ | ⟨⟨hn, hyΛ⟩, _⟩)
      · exact ⟨hn, fun hyΛ => hyΔ (hΛ hyΛ)⟩
      · exact ⟨hn, hyΛ⟩
  have hdisj :
      Disjoint (neighbours x \ Δ) ((neighbours x \ Λ) ∩ Δ) := by
    apply Finset.disjoint_left.mpr
    intro y hy₁ hy₂
    exact (Finset.mem_sdiff.mp hy₁).2 (Finset.mem_inter.mp hy₂).2
  unfold boundaryField
  rw [hsplit, Finset.sum_union hdisj, mul_add, hsum']
  congr 1
  apply congrArg (fun t : ℝ => β * t)
  apply Finset.sum_congr rfl
  intro y hy
  simp [patch, (Finset.mem_sdiff.mp hy).2]

/-- Conditioning a larger finite law outside a smaller volume gives its Gibbs kernel. -/
private theorem existence_pinMean_eq_kernelMean (β : ℝ) {Λ Δ : Finset Site}
    (hΛ : Λ ⊆ Δ) (g : Site → ℝ) (η : Site → Bool)
    (σ : Δ → Bool) (F : (Site → Bool) → ℝ) :
    pinMean
        (weight (fun u v : Δ => coupling β u v)
          (fun u : Δ => g u + boundaryField β Δ (fun y => spin (η y)) u))
        {v : Δ | ¬ (v : Site) ∈ Λ} σ (fun τ => F (patch Δ τ η)) =
      kernelMean β Λ g F (patch Δ σ η) := by
  classical
  rw [pinMean_eq_gibbsMean
    (fun u v : Δ => coupling β u v)
    (fun u v => coupling_comm β u v)
    (fun u : Δ => g u + boundaryField β Δ (fun y => spin (η y)) u)
    (fun v : Δ => (v : Site) ∈ Λ) σ (fun τ => F (patch Δ τ η))]
  unfold kernelMean
  let e : {v : Δ // (v : Site) ∈ Λ} ≃ Λ :=
    { toFun := fun v => ⟨(v : Site), v.property⟩
      invFun := fun v => ⟨⟨(v : Site), hΛ v.property⟩, v.property⟩
      left_inv := by
        intro v
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := by
        intro v
        apply Subtype.ext
        rfl }
  have hobs :
      (fun ξ : {v : Δ // (v : Site) ∈ Λ} → Bool =>
        F (patch Δ (glue (fun v : Δ => (v : Site) ∈ Λ) ξ σ) η)) =
        (fun ξ : {v : Δ // (v : Site) ∈ Λ} → Bool =>
          F (patch Λ (fun q => ξ (e.symm q)) (patch Δ σ η))) := by
    funext ξ
    apply congrArg F
    funext x
    by_cases hx : x ∈ Λ
    · have hxΔ : x ∈ Δ := hΛ hx
      simp [patch, glue, hx, hxΔ, e]
    · by_cases hxΔ : x ∈ Δ
      · simp [patch, glue, hx, hxΔ]
      · simp [patch, hx, hxΔ]
  rw [hobs]
  refine gibbsMean_relabel e
    (fun u v : {v : Δ // (v : Site) ∈ Λ} => coupling β u v)
    (fun u v : Λ => coupling β u v)
    (inducedField (fun v : Δ => (v : Site) ∈ Λ)
      (fun u v : Δ => coupling β u v)
      (fun u : Δ => g u + boundaryField β Δ (fun y => spin (η y)) u)
      (fun v => σ v))
    (fun u : Λ =>
      g u + boundaryField β Λ (fun y => spin (patch Δ σ η y)) u)
    ?_ ?_ (fun τ : Λ → Bool => F (patch Λ τ (patch Δ σ η)))
  · intro u v
    rfl
  · intro u
    change
      (g (u : Site) + boundaryField β Δ (fun y => spin (η y)) (u : Site)) +
          (∑ v : {v : Δ // ¬ (v : Site) ∈ Λ},
            coupling β (u : Site) v * spin (σ v)) =
        g (u : Site) +
          boundaryField β Λ (fun y => spin (patch Δ σ η y)) (u : Site)
    rw [existence_boundaryField_patch β hΛ σ η (u : Site)]
    ring

/-- Consistency of finite-volume Gibbs kernels holds for every real coupling. -/
private theorem existence_kernelMean_tower (β : ℝ) {Λ Δ : Finset Site}
    (hΛ : Λ ⊆ Δ) (g : Site → ℝ) (F : (Site → Bool) → ℝ)
    (η : Site → Bool) :
    kernelMean β Δ g (kernelMean β Λ g F) η =
      kernelMean β Δ g F η := by
  classical
  change
    gibbsMean (fun u v : Δ => coupling β u v)
        (fun u : Δ => g u + boundaryField β Δ (fun y => spin (η y)) u)
        (fun σ => kernelMean β Λ g F (patch Δ σ η)) =
      gibbsMean (fun u v : Δ => coupling β u v)
        (fun u : Δ => g u + boundaryField β Δ (fun y => spin (η y)) u)
        (fun σ => F (patch Δ σ η))
  have hobs :
      (fun σ : Δ → Bool => kernelMean β Λ g F (patch Δ σ η)) =
        (fun σ : Δ → Bool =>
          pinMean
            (weight (fun u v : Δ => coupling β u v)
              (fun u : Δ => g u + boundaryField β Δ (fun y => spin (η y)) u))
            {v : Δ | ¬ (v : Site) ∈ Λ} σ (fun τ => F (patch Δ τ η))) := by
    funext σ
    exact (existence_pinMean_eq_kernelMean β hΛ g η σ F).symm
  rw [hobs]
  exact existence_gibbsMean_pinMean_tower
    (fun u v : Δ => coupling β u v)
    (fun u : Δ => g u + boundaryField β Δ (fun y => spin (η y)) u)
    {v : Δ | ¬ (v : Site) ∈ Λ} (fun σ => F (patch Δ σ η))

private theorem existence_eventually_subset_openCube (Λ : Finset Site)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∀ᶠ n : ℕ in atTop, Λ ⊆ openCube 0 (φ n) := by
  have hbound (n : ℕ) : n ≤ φ n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt ih (hφ (Nat.lt_succ_self n)))
  obtain ⟨N, hN⟩ := exists_cube_superset Λ
  refine Filter.eventually_atTop.2 ⟨N + 1, ?_⟩
  intro n hn x hx
  have hxN : x ∈ cube N := hN N le_rfl hx
  apply mem_openCube.mpr
  intro i
  have hi := (mem_cube.mp hxN) i
  have hlo := (abs_le.mp hi).1
  have hhi := (abs_le.mp hi).2
  have hnφ : n ≤ φ n := hbound n
  have hlt : (N : ℤ) < (φ n : ℤ) := by omega
  change (0 : ℤ) - (φ n : ℤ) < x i ∧ x i < (0 : ℤ) + (φ n : ℤ)
  constructor <;> omega

/-- Finite consistency passes to a weak limit for local observables. -/
private theorem existence_local_DLR_of_tendsto (β : ℝ) (g : Site → ℝ)
    (η : Site → Bool) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Site → Bool))
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => existence_kernelLaw β (openCube 0 (φ n)) g η)
      atTop (𝓝 μ)) :
    ∀ (Λ : Finset Site) (F : (Site → Bool) → ℝ), IsLocal F →
      ∫ ξ, kernelMean β Λ g F ξ ∂(μ : Measure (Site → Bool)) =
        ∫ ξ, F ξ ∂(μ : Measure (Site → Bool)) := by
  intro Λ F hF
  have hleft :=
    existence_tendsto_kernelMean β g η hlim
      (existence_continuous_kernelMean β Λ g hF.continuous)
  have hright := existence_tendsto_kernelMean β g η hlim hF.continuous
  have heq :
      (fun n => kernelMean β (openCube 0 (φ n)) g (kernelMean β Λ g F) η) =ᶠ[atTop]
        (fun n => kernelMean β (openCube 0 (φ n)) g F η) := by
    filter_upwards [existence_eventually_subset_openCube Λ hφ] with n hn
    exact existence_kernelMean_tower β hn g F η
  exact tendsto_nhds_unique (hleft.congr' heq) hright

/--
Resampling a finite volume under any probability measure defines a probability law.
Its bounded measurable expectations are the integrated finite-volume kernel.
-/
private theorem existence_integrated_kernel_law (β : ℝ) (Λ : Finset Site)
    (g : Site → ℝ) (μ : ProbabilityMeasure (Site → Bool)) :
    ∃ ν : ProbabilityMeasure (Site → Bool),
      ∀ F : (Site → Bool) → ℝ, Measurable F → (∃ M, ∀ σ, |F σ| ≤ M) →
        ∫ σ, F σ ∂(ν : Measure (Site → Bool)) =
          ∫ η, kernelMean β Λ g F η ∂(μ : Measure (Site → Bool)) := by
  classical
  let J : Λ → Λ → ℝ := fun u v => coupling β u v
  let k : (Site → Bool) → Λ → ℝ := fun η u => g u + boundaryField β Λ (fun y => spin (η y)) u
  have hk : ∀ u : Λ, Continuous fun η : Site → Bool => k η u := fun u => by
    change Continuous fun η : Site → Bool => g u + boundaryField β Λ (fun y => spin (η y)) u
    unfold boundaryField
    exact continuous_const.add (continuous_const.mul
      (continuous_finsetSum _ fun y _ => continuous_spin_apply y))
  have hw : ∀ σ : Λ → Bool, Continuous fun η : Site → Bool => weight J (k η) σ := fun σ => by
    unfold weight interaction
    exact Real.continuous_exp.comp (continuous_const.add
      (continuous_finsetSum _ fun u _ => (hk u).mul continuous_const))
  let p : (Λ → Bool) → (Site → Bool) → ℝ := fun σ η => weight J (k η) σ / partitionFn J (k η)
  have hpc : ∀ σ, Continuous (p σ) := fun σ =>
    (hw σ).div (continuous_finsetSum _ fun σ' _ => hw σ') fun η => (partitionFn_pos J (k η)).ne'
  have hp0 : ∀ σ η, 0 ≤ p σ η := fun σ η => div_nonneg (weight_pos _ _ _).le (partitionFn_pos _ _).le
  have hp1 : ∀ η, ∑ σ, p σ η = 1 := fun η => by
    change ∑ σ, weight J (k η) σ / partitionFn J (k η) = 1
    rw [← Finset.sum_div]
    exact div_self (partitionFn_pos J (k η)).ne'
  have hple : ∀ σ η, p σ η ≤ 1 := fun σ η =>
    (Finset.single_le_sum (f := fun σ => p σ η) (fun σ _ => hp0 σ η) (Finset.mem_univ σ)).trans_eq (hp1 η)
  have hpm : ∀ σ, Measurable fun η => (p σ η).toNNReal := fun σ => (hpc σ).measurable.real_toNNReal
  have hpatch : ∀ σ : Λ → Bool, Measurable (patch Λ σ) := fun σ => by
    refine measurable_pi_iff.mpr fun x => ?_
    by_cases hx : x ∈ Λ
    · simp only [patch, hx, dite_true]; exact measurable_const
    · simp only [patch, hx, dite_false]; exact measurable_pi_apply x
  let ρ : (Λ → Bool) → Measure (Site → Bool) := fun σ =>
    (μ : Measure (Site → Bool)).withDensity fun η => ((p σ η).toNNReal : ENNReal)
  have hρ : ∀ σ, IsFiniteMeasure (ρ σ) := fun σ => by
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    refine (lintegral_mono (g := fun _ => (1 : ENNReal)) fun η => ?_).trans_lt (by simp)
    change ((p σ η).toNNReal : ENNReal) ≤ 1
    exact ENNReal.coe_le_one_iff.mpr (Real.toNNReal_le_one.mpr (hple σ η))
  have htotal : (∑ σ, (ρ σ).map (patch Λ σ)) Set.univ = 1 := by
    rw [Measure.finsetSum_apply]
    have h1 : ∀ σ, (ρ σ).map (patch Λ σ) Set.univ
        = ∫⁻ η, ((p σ η).toNNReal : ENNReal) ∂(μ : Measure (Site → Bool)) := fun σ => by
      rw [Measure.map_apply (hpatch σ) MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simp only [h1]
    rw [← lintegral_finsetSum _ fun σ _ => (hpm σ).coe_nnreal_ennreal]
    have h2 : ∀ η, ∑ σ, ((p σ η).toNNReal : ENNReal) = 1 := fun η => by
      rw [← ENNReal.coe_finsetSum, ← Real.toNNReal_sum_of_nonneg fun σ _ => hp0 σ η, hp1]
      simp
    simp [h2]
  refine ⟨⟨∑ σ, (ρ σ).map (patch Λ σ), ⟨htotal⟩⟩, fun F hF hbound => ?_⟩
  obtain ⟨M, hM⟩ := hbound
  have hFi : ∀ σ, Integrable F ((ρ σ).map (patch Λ σ)) := fun σ =>
    Integrable.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM)
  change ∫ σ, F σ ∂(∑ σ, (ρ σ).map (patch Λ σ)) = _
  rw [integral_finsetSum_measure fun σ _ => hFi σ]
  have hterm : ∀ σ, ∫ ξ, F ξ ∂((ρ σ).map (patch Λ σ))
      = ∫ η, p σ η * F (patch Λ σ η) ∂(μ : Measure (Site → Bool)) := fun σ => by
    rw [integral_map (hpatch σ).aemeasurable hF.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul (hpm σ)]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    change ((p σ η).toNNReal : ℝ) * F (patch Λ σ η) = _
    rw [Real.coe_toNNReal _ (hp0 σ η)]
  have hint : ∀ σ, Integrable (fun η => p σ η * F (patch Λ σ η)) (μ : Measure (Site → Bool)) := fun σ =>
    Integrable.of_bound ((hpc σ).measurable.mul (hF.comp (hpatch σ))).aestronglyMeasurable M
      (Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 σ η)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hple σ η)).trans (hM _))
  simp only [hterm]
  rw [← integral_finsetSum _ fun σ _ => hint σ]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  change ∑ σ, weight J (k η) σ / partitionFn J (k η) * F (patch Λ σ η)
    = (∑ σ, weight J (k η) σ * F (patch Λ σ η)) / partitionFn J (k η)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

/--
The remaining measure-theoretic extension: invariance on local observables implies
invariance on all bounded measurable observables.
-/
private theorem existence_isGibbsMeasure_of_local (β : ℝ) (g : Site → ℝ)
    (μ : ProbabilityMeasure (Site → Bool))
    (hμ : ∀ (Λ : Finset Site) (F : (Site → Bool) → ℝ), IsLocal F →
      ∫ η, kernelMean β Λ g F η ∂(μ : Measure (Site → Bool)) =
        ∫ σ, F σ ∂(μ : Measure (Site → Bool))) :
    IsGibbsMeasure β g μ := by
  intro Λ F hF hbound
  obtain ⟨ν, hν⟩ := existence_integrated_kernel_law β Λ g μ
  have hνμ : ν = μ := by
    apply law_ext_of_local
    intro H hH
    exact (hν H hH.continuous.measurable hH.exists_bound).trans (hμ Λ H hH)
  have hrepr := hν F hF hbound
  rw [hνμ] at hrepr
  exact hrepr.symm

/--
A weak limit along an increasing sequence of volumes is Gibbs.
Finite-volume consistency does not require a nonnegative coupling.
-/
private theorem existence_isGibbsMeasure_of_tendsto (β : ℝ) (g : Site → ℝ)
    (η : Site → Bool) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Site → Bool))
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => existence_kernelLaw β (openCube 0 (φ n)) g η)
      atTop (𝓝 μ)) :
    IsGibbsMeasure β g μ := by
  exact existence_isGibbsMeasure_of_local β g μ
    (existence_local_DLR_of_tendsto β g η φ μ hφ hlim)

/-- **Limits of finite Gibbs laws.**  For every coupling, every external field and every configuration `η`
outside, a subsequence of the finite Gibbs laws of growing cubes with the boundary condition `η` converges on
all local functions, and the limit is an infinite-volume Gibbs measure. -/
theorem exists_gibbs_limit (β : ℝ) (g : Site → ℝ) (η : Site → Bool) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Site → Bool)), StrictMono φ ∧ IsGibbsMeasure β g μ ∧
      ∀ F : (Site → Bool) → ℝ, IsLocal F →
        Tendsto (fun n => kernelMean β (openCube 0 (φ n)) g F η) atTop
          (𝓝 (∫ σ, F σ ∂(μ : Measure (Site → Bool)))) := by
  obtain ⟨φ, μ, hφ, hlim⟩ := existence_subseq_kernelLaw β g η
  refine ⟨φ, μ, hφ, ?_, ?_⟩
  · exact existence_isGibbsMeasure_of_tendsto β g η φ μ hφ hlim
  · intro F hF
    exact existence_tendsto_kernelMean β g η hlim hF.continuous

/-- For every coupling and every external field there is an infinite-volume Gibbs measure. -/
theorem exists_gibbs (β : ℝ) (g : Site → ℝ) : ∃ μ, IsGibbsMeasure β g μ := by
  obtain ⟨_, μ, _, hμ, _⟩ := exists_gibbs_limit β g fun _ => true
  exact ⟨μ, hμ⟩

end RandomFieldIsing
