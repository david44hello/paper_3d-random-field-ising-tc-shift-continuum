-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Influence

/-!
# Two Gibbs measures are equal
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The mean in a box with outside spins `η` is a mean of the free box in a changed field. -/
theorem kernelMean_eq_boxExpect (β : ℝ) {Λ : Finset Site} (g : Site → ℝ) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (Λ : Set Site)) (η : Site → Bool) :
    kernelMean β Λ g F η
      = boxExpect β Λ (fun x => g x + boundaryField β Λ (fun y => spin (η y)) x) F := by
  rw [kernelMean, boxExpect]
  congr 1
  funext σ
  refine hF fun x hx => ?_
  have hx' : x ∈ Λ := hx
  simp only [patch, extend, hx', dite_true]

/-- The mean in a box depends only on the outside spins next to the box. -/
theorem isLocal_kernelMean (β : ℝ) {Λ : Finset Site} (g : Site → ℝ) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (Λ : Set Site)) : IsLocal (kernelMean β Λ g F) := by
  refine isLocal_of_dependsOn (A := Λ.biUnion neighbours) fun η η' h => ?_
  rw [kernelMean_eq_boxExpect β g hF, kernelMean_eq_boxExpect β g hF]
  refine boxExpect_congr_field β (fun x hx => ?_) F
  unfold boundaryField
  congr 2
  refine Finset.sum_congr rfl fun y hy => ?_
  change spin (η y) = spin (η' y)
  rw [h y (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx, (Finset.mem_sdiff.mp hy).1⟩))]

private theorem abs_boundaryField_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (η : Site → Bool)
    (x : Site) : |boundaryField β Λ (fun y => spin (η y)) x| ≤ boundaryField β Λ (fun _ => 1) x := by
  unfold boundaryField
  rw [abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hβ
  exact Finset.sum_le_sum fun y _ => (abs_spin _).le

/-- The effect of the outer boundary on the spin at `x` is at most the influence around `x`. -/
theorem boxMean_width_le {β : ℝ} (hβ : 0 ≤ β) (g : Site → ℝ) {m r n : ℕ} (hr : 1 ≤ r) (hn : m + r < n)
    {x : Site} (hx : x ∈ cube m) :
    boxMean β (openCube 0 n) (fun y => g y + boundaryField β (openCube 0 n) (fun _ => 1) y) x
      - boxMean β (openCube 0 n) (fun y => g y - boundaryField β (openCube 0 n) (fun _ => 1) y) x
      ≤ influence β (fun y => g (x + y)) r := by
  have hin : ∀ y ∈ openCube 0 r, x + y ∈ openCube 0 (m + r) := fun y hy => mem_openCube.mpr fun i => by
    have h1 := abs_le.mp (mem_cube.mp hx i)
    have h2 := mem_openCube.mp hy i
    rw [Pi.zero_apply] at h2 ⊢
    rw [Pi.add_apply]
    push_cast
    constructor <;> omega
  have hsub : openCube x r ⊆ openCube 0 n := fun y hy => by
    have h1 := hin (y - x) (mem_openCube_shift.mp hy)
    rw [add_sub_cancel] at h1
    refine mem_openCube.mpr fun i => ?_
    have h2 := mem_openCube.mp h1 i
    rw [Pi.zero_apply] at h2 ⊢
    push_cast at h2
    constructor <;> omega
  have h1 := boxMean_le_plus hβ hr hsub
    fun y => g y + boundaryField β (openCube 0 n) (fun _ => 1) y
  have h2 := minus_le_boxMean hβ hr hsub
    fun y => g y - boundaryField β (openCube 0 n) (fun _ => 1) y
  have e1 : boxMean β (openCube 0 r) (fun y => g (x + y)
      + boundaryField β (openCube 0 n) (fun _ => 1) (x + y)
      + boundaryField β (openCube 0 r) (fun _ => 1) y) 0
      = boxMean β (openCube 0 r) (fun y => g (x + y) + boundaryField β (openCube 0 r) (fun _ => 1) y) 0 :=
    boxExpect_congr_field β (fun y hy => by
      rw [boundaryField_openCube β hn _ (hin y hy), add_zero]) _
  have e2 : boxMean β (openCube 0 r) (fun y => g (x + y)
      - boundaryField β (openCube 0 n) (fun _ => 1) (x + y)
      - boundaryField β (openCube 0 r) (fun _ => 1) y) 0
      = boxMean β (openCube 0 r) (fun y => g (x + y) - boundaryField β (openCube 0 r) (fun _ => 1) y) 0 :=
    boxExpect_congr_field β (fun y hy => by
      rw [boundaryField_openCube β hn _ (hin y hy), sub_zero]) _
  rw [e1] at h1
  rw [e2] at h2
  rw [influence_eq]
  linarith

/-- Two boundary conditions of a large cube give nearly the same mean of a local function. -/
theorem abs_kernelMean_sub_le {β : ℝ} (hβ : 0 ≤ β) (g : Site → ℝ) {F : (Site → Bool) → ℝ} {m : ℕ}
    (hF : DependsOn F (cube m : Set Site)) {M : ℝ} (hM : ∀ σ, |F σ| ≤ M) {r n : ℕ} (hr : 1 ≤ r)
    (hn : m + r < n) (η η' : Site → Bool) :
    |kernelMean β (openCube 0 n) g F η - kernelMean β (openCube 0 n) g F η'|
      ≤ 3 * ∑ x ∈ cube m, M * influence β (fun y => g (x + y)) r := by
  have hsub : cube m ⊆ openCube 0 n := fun y hy => mem_openCube.mpr fun i => by
    have h := abs_le.mp (mem_cube.mp hy i)
    rw [Pi.zero_apply]
    constructor <;> omega
  have hF' : DependsOn F (openCube 0 n : Set Site) := hF.mono (Finset.coe_subset.mpr hsub)
  have hdom := dominated_of_bounded hF hM
  rw [kernelMean_eq_boxExpect β g hF', kernelMean_eq_boxExpect β g hF']
  set up : ((Site → Bool) → ℝ) → ℝ := boxExpect β (openCube 0 n)
    (fun y => g y + boundaryField β (openCube 0 n) (fun _ => 1) y) with hup
  set low : ((Site → Bool) → ℝ) → ℝ := boxExpect β (openCube 0 n)
    (fun y => g y - boundaryField β (openCube 0 n) (fun _ => 1) y) with hlow
  have hbet : ∀ (G : (Site → Bool) → ℝ), Monotone G → ∀ ζ : Site → Bool,
      low G ≤ boxExpect β (openCube 0 n)
        (fun x => g x + boundaryField β (openCube 0 n) (fun y => spin (ζ y)) x) G ∧
      boxExpect β (openCube 0 n)
        (fun x => g x + boundaryField β (openCube 0 n) (fun y => spin (ζ y)) x) G ≤ up G := by
    intro G hG ζ
    constructor
    · refine boxExpect_mono_field hβ _ (fun y _ => ?_) hG
      have := (abs_le.mp (abs_boundaryField_le hβ (openCube 0 n) ζ y)).1
      linarith
    · refine boxExpect_mono_field hβ _ (fun y _ => ?_) hG
      have := (abs_le.mp (abs_boundaryField_le hβ (openCube 0 n) ζ y)).2
      linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  have hwidth : up (linearSum (cube m) fun _ => M) - low (linearSum (cube m) fun _ => M)
      ≤ ∑ x ∈ cube m, M * influence β (fun y => g (x + y)) r := by
    rw [hup, hlow, boxExpect_linearSum, boxExpect_linearSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (boxMean_width_le hβ g hr hn hx) hM0
  have p := hbet _ hdom.add_mono η
  have p' := hbet _ hdom.add_mono η'
  have q := hbet _ hdom.sub_mono η
  have q' := hbet _ hdom.sub_mono η'
  have l := hbet _ (linearSum_mono (cube m) hdom.nonneg) η
  have l' := hbet _ (linearSum_mono (cube m) hdom.nonneg) η'
  simp only [hup, hlow, boxExpect_add, boxExpect_sub] at p p' q q' l l' hwidth
  rw [abs_le]
  constructor <;> linarith [p.1, p.2, p'.1, p'.2, q.1, q.2, q'.1, q'.2, l.1, l.2, l'.1, l'.2]

/-- If around every site the influence of a distant boundary tends to zero, two infinite-volume Gibbs
measures are equal. -/
theorem gibbs_unique {β : ℝ} (hβ : 0 ≤ β) (g : Site → ℝ)
    (h : ∀ x : Site, Tendsto (fun r => influence β (fun y => g (x + y)) r) atTop (𝓝 0))
    {μ μ' : ProbabilityMeasure (Site → Bool)} (hμ : IsGibbsMeasure β g μ) (hμ' : IsGibbsMeasure β g μ') :
    μ = μ' := by
  refine law_ext_of_local fun F hF => ?_
  obtain ⟨M, hM⟩ := hF.exists_bound
  obtain ⟨m, hm⟩ := hF
  have hFm : Measurable F := (isLocal_of_dependsOn hm).continuous.measurable
  set W : ℕ → ℝ := fun r => 3 * ∑ x ∈ cube m, M * influence β (fun y => g (x + y)) r with hW
  have hW0 : Tendsto W atTop (𝓝 0) := by
    have h1 := (tendsto_finsetSum (cube m) fun x _ => (h x).const_mul M).const_mul 3
    simpa using h1
  have hclose : ∀ r, 1 ≤ r → ∀ ν : ProbabilityMeasure (Site → Bool), IsGibbsMeasure β g ν →
      |∫ σ, F σ ∂(ν : Measure (Site → Bool))
        - kernelMean β (openCube 0 (m + r + 1)) g F fun _ => true| ≤ W r := by
    intro r hr ν hν
    have hsub : cube m ⊆ openCube 0 (m + r + 1) := fun y hy => mem_openCube.mpr fun i => by
      have h := abs_le.mp (mem_cube.mp hy i)
      rw [Pi.zero_apply]
      constructor <;> omega
    have hloc := isLocal_kernelMean β g (hm.mono (Finset.coe_subset.mpr hsub))
    have hint := hloc.integrable (ν : Measure (Site → Bool))
    rw [← hν (openCube 0 (m + r + 1)) F hFm ⟨M, hM⟩]
    have h1 : ∫ η, kernelMean β (openCube 0 (m + r + 1)) g F η ∂(ν : Measure (Site → Bool))
        - kernelMean β (openCube 0 (m + r + 1)) g F (fun _ => true)
        = ∫ η, (kernelMean β (openCube 0 (m + r + 1)) g F η
          - kernelMean β (openCube 0 (m + r + 1)) g F fun _ => true) ∂(ν : Measure (Site → Bool)) := by
      rw [integral_sub hint (integrable_const _)]
      simp
    rw [h1]
    have h2 := norm_integral_le_of_norm_le_const (μ := (ν : Measure (Site → Bool))) (C := W r)
      (f := fun η => kernelMean β (openCube 0 (m + r + 1)) g F η
        - kernelMean β (openCube 0 (m + r + 1)) g F fun _ => true)
      (Eventually.of_forall fun η => abs_kernelMean_sub_le hβ g hm hM hr (Nat.lt_succ_self (m + r)) η
        fun _ => true)
    simpa using h2
  have hle : ∀ r, 1 ≤ r → |∫ σ, F σ ∂(μ : Measure (Site → Bool)) - ∫ σ, F σ ∂(μ' : Measure (Site → Bool))|
      ≤ 2 * W r := fun r hr => by
    have h1 := abs_le.mp (hclose r hr μ hμ)
    have h2 := abs_le.mp (hclose r hr μ' hμ')
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2W : Tendsto (fun r => 2 * W r) atTop (𝓝 0) := by simpa using hW0.const_mul 2
  have h0 := ge_of_tendsto h2W (by filter_upwards [eventually_ge_atTop 1] with r hr using hle r hr)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end RandomFieldIsing
