-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Amplitude.SiteMean
public import RandomFieldIsing.Field.Uniqueness
public import RandomFieldIsing.Field.Influence
public import RandomFieldIsing.Weak.GibbsState
public import RandomFieldIsing.Weak.ShellBound

/-!
# Changing the field far away

Two fields agree in a cube about the site `x`.  Then the two means of the spin at `x` differ at most by the influence of the
boundary of the cube (`abs_siteMean_sub_le_influence`).  The influence is also the range of the central spin over a sphere in
the infinite-volume state.  For the product of two spins the influences are multiplied by bounds for the means of the other
spin (`abs_pairMean_sub_le`).  This uses the equations of Dobrushin, Lanford and Ruelle and two increasing functions.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-! ### Cubes -/

theorem mem_openCube_iff_dist {x y : Site} {r : ℕ} (hr : 1 ≤ r) : y ∈ openCube x r ↔ dist y x < r := by
  rw [mem_openCube, dist_pi_lt_iff (by exact_mod_cast hr)]
  refine forall_congr' fun i => ?_
  rw [Int.dist_eq, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (x i : ℝ) - r < y i := by exact_mod_cast h1
    have h4 : (y i : ℝ) < x i + r := by exact_mod_cast h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have h3 : ((x i - r : ℤ) : ℝ) < y i := by push_cast; linarith
      exact_mod_cast h3
    · have h3 : (y i : ℝ) < ((x i + r : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3

theorem abs_sub_le_one_of_adjacent {u v : Site} (h : Adjacent u v) (i : Fin 3) : |u i - v i| ≤ 1 := by
  have h1 := Finset.single_le_sum (f := fun j => |u j - v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ j, |u j - v j| = 1 := h
  simp only [h2] at h1
  exact h1

/-- A neighbour of a site of the cube of radius `r` lies in the cube or on the sphere of radius `r`. -/
theorem neighbour_mem_sphere {x y u : Site} {r : ℕ} (hr : 1 ≤ r) (hy : y ∈ openCube x r) (hu : u ∈ neighbours y)
    (hur : u ∉ openCube x r) : u ∈ sphere x r := by
  have h1 : dist u x ≤ r := by
    refine (dist_pi_le_iff (Nat.cast_nonneg r)).mpr fun i => ?_
    have h2 := abs_le.mp (abs_sub_le_one_of_adjacent (mem_neighbours.mp hu) i)
    have h3 := mem_openCube.mp hy i
    rw [Int.dist_eq, abs_le]
    have h4 : -(r : ℤ) ≤ u i - x i := by omega
    have h5 : u i - x i ≤ r := by omega
    constructor
    · exact_mod_cast h4
    · exact_mod_cast h5
  rw [mem_openCube_iff_dist hr, not_lt] at hur
  rw [sphere, Finset.mem_filter, mem_closedCube]
  exact ⟨h1, le_antisymm h1 hur⟩

theorem dist_of_mem_sphere {x y : Site} {r : ℕ} (hy : y ∈ sphere x r) : dist y x = r := (Finset.mem_filter.mp hy).2

/-- The neighbours of a site of the smaller cube lie in the larger one. -/
theorem boundaryField_eq_zero (β : ℝ) (x : Site) {s : ℕ} (hs : 1 ≤ s) (τ : Site → ℝ) {y : Site}
    (hy : y ∈ openCube x (s - 1)) : boundaryField β (openCube x s) τ y = 0 := by
  have h : neighbours y \ openCube x s = ∅ := by
    refine Finset.sdiff_eq_empty_iff_subset.mpr fun u hu => mem_openCube.mpr fun i => ?_
    have h2 := abs_le.mp (abs_sub_le_one_of_adjacent (mem_neighbours.mp hu) i)
    have h3 := mem_openCube.mp hy i
    push_cast [Nat.cast_sub hs] at h3
    omega
  rw [boundaryField, h, Finset.sum_empty, mul_zero]

theorem boundaryField_mono {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) {τ τ' : Site → ℝ} (h : ∀ y, τ y ≤ τ' y) (v : Site) :
    boundaryField β Λ τ v ≤ boundaryField β Λ τ' v :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => h u) hβ

/-- The mean of a combination of three functions and a constant. -/
theorem integral_combination {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (s c a d : ℝ) :
    ∫ ω, (s * f ω + c * g ω + a * h ω + d) ∂μ = s * ∫ ω, f ω ∂μ + c * ∫ ω, g ω ∂μ + a * ∫ ω, h ω ∂μ + d := by
  have h1 : Integrable (fun ω => s * f ω) μ := hf.const_mul s
  have h2 : Integrable (fun ω => c * g ω) μ := hg.const_mul c
  have h3 : Integrable (fun ω => a * h ω) μ := hh.const_mul a
  have h12 : Integrable (fun ω => s * f ω + c * g ω) μ := h1.add h2
  have h123 : Integrable (fun ω => s * f ω + c * g ω + a * h ω) μ := h12.add h3
  rw [integral_add h123 (integrable_const _), integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

/-! ### Kernels -/

/-- A factor that depends on the spins outside comes out of the mean in the box. -/
theorem kernelMean_mul_outside (β : ℝ) (Λ : Finset Site) (k : Site → ℝ) {G : (Site → Bool) → ℝ}
    (hG : DependsOn G ((Λ : Set Site)ᶜ)) (F : (Site → Bool) → ℝ) (η : Site → Bool) :
    kernelMean β Λ k (fun σ => G σ * F σ) η = G η * kernelMean β Λ k F η := by
  have h : ∀ σ : Λ → Bool, G (patch Λ σ η) = G η := fun σ => hG fun x hx => dif_neg hx
  simp only [kernelMean, gibbsMean, h]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- The mean in a box depends on the spins of the sphere around it. -/
theorem dependsOn_kernelMean_cube (β : ℝ) (k : Site → ℝ) (x : Site) {s : ℕ} (hs : 1 ≤ s) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (openCube x s : Set Site)) : DependsOn (kernelMean β (openCube x s) k F) (sphere x s : Set Site) := by
  intro η η' h
  rw [kernelMean_eq_boxExpect β k hF, kernelMean_eq_boxExpect β k hF]
  refine boxExpect_congr_field β (fun y hy => ?_) F
  rw [boundaryField, boundaryField]
  congr 2
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
  rw [h u (Finset.mem_coe.mpr (neighbour_mem_sphere hs hy h1 h2))]

theorem kernelMean_congr_field (β : ℝ) (Λ : Finset Site) {k k' : Site → ℝ} (h : ∀ y ∈ Λ, k y = k' y)
    (F : (Site → Bool) → ℝ) : kernelMean β Λ k F = kernelMean β Λ k' F := by
  funext η
  rw [kernelMean, kernelMean]
  congr 1
  funext u
  rw [h u u.2]

theorem monotone_kernelMean {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (k : Site → ℝ) {F : (Site → Bool) → ℝ}
    (hF : DependsOn F (Λ : Set Site)) (hm : Monotone F) : Monotone (kernelMean β Λ k F) := by
  intro η η' h
  rw [kernelMean_eq_boxExpect β k hF, kernelMean_eq_boxExpect β k hF]
  exact boxExpect_mono_field hβ Λ (fun y _ => add_le_add le_rfl (boundaryField_mono hβ Λ (fun z => spin_mono (h z)) y)) hm

theorem dependsOn_spin_openCube (x : Site) {s : ℕ} (hs : 1 ≤ s) :
    DependsOn (fun σ : Site → Bool => spin (σ x)) (openCube x s : Set Site) :=
  fun _ _ h => by simp only [h x (Finset.mem_coe.mpr (self_mem_openCube x hs))]

/-- The mean of a spin in a cube with any spins outside is close to the mean with free boundary. -/
theorem abs_kernelMean_spin_le {β : ℝ} (hβ : 0 ≤ β) (k : Site → ℝ) (x : Site) {s : ℕ} (hs : 1 ≤ s) (η : Site → Bool) :
    |kernelMean β (openCube x s) k (fun σ => spin (σ x)) η|
      ≤ |boxMean β (openCube x s) k x| + 2 * plusMean β (s - 1) := by
  rw [kernelMean_eq_boxExpect β k (dependsOn_spin_openCube x hs)]
  have hsub : openCube x (s - 1) ⊆ openCube x s := fun y hy => mem_openCube.mpr fun i => by
    have h3 := mem_openCube.mp hy i
    push_cast [Nat.cast_sub hs] at h3
    omega
  have h := abs_boxMean_sub_boxMean_le dingSongSunComparison hβ (s - 1) hsub hsub
    (fun y => k y + boundaryField β (openCube x s) (fun z => spin (η z)) y) k fun y hy => by
      have hy' : x + y ∈ openCube x (s - 1) := mem_openCube_shift.mpr (by rwa [add_sub_cancel_left])
      rw [boundaryField_eq_zero β x hs _ hy', add_zero]
  have h2 := abs_sub_abs_le_abs_sub (boxMean β (openCube x s)
    (fun y => k y + boundaryField β (openCube x s) (fun z => spin (η z)) y) x) (boxMean β (openCube x s) k x)
  change |boxMean β (openCube x s) (fun y => k y + boundaryField β (openCube x s) (fun z => spin (η z)) y) x| ≤ _
  linarith

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- **The equations of Dobrushin, Lanford and Ruelle** with a factor that depends on the spins outside. -/
theorem integral_mul_outside (k : Site → ℝ) (Λ : Finset Site) {G F : (Site → Bool) → ℝ} (hGc : Continuous G)
    (hG : DependsOn G ((Λ : Set Site)ᶜ)) (hF : Continuous F) :
    ∫ σ, G σ * F σ ∂(fieldState β k : Measure (Site → Bool))
      = ∫ σ, G σ * kernelMean β Λ k F σ ∂(fieldState β k : Measure (Site → Bool)) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hGc.mul hF).continuousOn
  rw [← isGibbsMeasure_fieldState hβ hplus k Λ (fun σ => G σ * F σ) (hGc.mul hF).measurable ⟨M, fun σ => hM σ trivial⟩]
  exact integral_congr_ae (Eventually.of_forall fun η => kernelMean_mul_outside β Λ k hG F η)

theorem integral_kernelMean (k : Site → ℝ) (Λ : Finset Site) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    ∫ σ, kernelMean β Λ k F σ ∂(fieldState β k : Measure (Site → Bool))
      = ∫ σ, F σ ∂(fieldState β k : Measure (Site → Bool)) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact isGibbsMeasure_fieldState hβ hplus k Λ F hF.measurable ⟨M, fun σ => hM σ trivial⟩

/-- **The range of the central spin over a sphere** is the influence of the boundary. -/
theorem stateRange_sphere_eq (k : Site → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    stateRange β k (sphere 0 r) (fun σ => spin (σ 0)) = influence β k r := by
  have hF := dependsOn_spin_openCube 0 hr
  have hout : (sphere 0 r : Set Site) ⊆ ((openCube 0 r : Finset Site) : Set Site)ᶜ := fun y hy hy' => by
    have h1 := (mem_openCube_iff_dist hr).mp (Finset.mem_coe.mp hy')
    rw [dist_of_mem_sphere (Finset.mem_coe.mp hy)] at h1
    exact lt_irrefl _ h1
  have key : ∀ s : Bool, (∫ σ, agreeOn (sphere 0 r : Set Site) (fun _ => s) σ * spin (σ 0)
        ∂(fieldState β k : Measure (Site → Bool)))
      / ∫ σ, agreeOn (sphere 0 r : Set Site) (fun _ => s) σ ∂(fieldState β k : Measure (Site → Bool))
      = boxMean β (openCube 0 r) (fun x => k x + boundaryField β (openCube 0 r) (fun _ => spin s) x) 0 := fun s => by
    have hloc : IsLocal (agreeOn (sphere 0 r : Set Site) fun _ => s) := isLocal_of_dependsOn (dependsOn_agreeOn _ _)
    have hpos : 0 < ∫ σ, agreeOn (sphere 0 r : Set Site) (fun _ => s) σ ∂(fieldState β k : Measure (Site → Bool)) :=
      stateExpect_agreeOn_pos hβ hplus k (l := atTop) (Λ := cube) (G := fun _ => k) eventually_cube_subset
        (fun _ => Eventually.of_forall fun _ _ _ => rfl) (sphere 0 r) s
    rw [div_eq_iff hpos.ne', integral_mul_outside hβ hplus k (openCube 0 r) hloc.continuous
      (dependsOn_mono_set hout (dependsOn_agreeOn _ _)) (continuous_spin_apply 0), mul_comm, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only
    by_cases hs : ∀ x ∈ (sphere 0 r : Set Site), σ x = s
    · rw [agreeOn_of_agree hs, one_mul, one_mul, kernelMean_eq_boxExpect β k hF, boxMean]
      refine boxExpect_congr_field β (fun y hy => ?_) _
      rw [boundaryField, boundaryField]
      congr 2
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
      rw [hs u (Finset.mem_coe.mpr (neighbour_mem_sphere hr hy h1 h2))]
    · rw [agreeOn_of_not hs, zero_mul, zero_mul]
  rw [stateRange, pinnedRange, setIntegral_agree, setIntegral_agree, influence_eq]
  refine congrArg₂ _ ((key true).trans ?_) ((key false).trans ?_)
  · simp only [spin, if_true]
  · simp only [spin, Bool.false_eq_true, if_false, boundaryField_neg, sub_eq_add_neg]

/-- **Two fields that agree in a cube about `x`.** -/
theorem abs_siteMean_sub_le_influence {k k₁ k₂ : Site → ℝ} (x : Site) {r : ℕ} (hr : 1 ≤ r)
    (h₁ : ∀ y ∈ openCube x r, k₁ y = k y) (h₂ : ∀ y ∈ openCube x r, k₂ y = k y) :
    |siteMean β k₁ x - siteMean β k₂ x| ≤ influence β (fun y => k (x + y)) r := by
  obtain ⟨N, hN⟩ := exists_cube_superset (openCube x r)
  have key : ∀ k' : Site → ℝ, (∀ y ∈ openCube x r, k' y = k y) →
      boxMean β (openCube 0 r) (fun y => k (x + y) - boundaryField β (openCube 0 r) (fun _ => 1) y) 0 ≤ siteMean β k' x ∧
      siteMean β k' x ≤ boxMean β (openCube 0 r) (fun y => k (x + y) + boundaryField β (openCube 0 r) (fun _ => 1) y) 0 := by
    intro k' hk'
    have hsame : ∀ y ∈ openCube (0 : Site) r, k' (x + y) = k (x + y) := fun y hy =>
      hk' _ (mem_openCube_shift.mpr (by rwa [add_sub_cancel_left]))
    constructor
    · refine ge_of_tendsto (tendsto_siteMean hβ hplus k' x) ((eventually_ge_atTop N).mono fun n hn => ?_)
      refine le_trans (le_of_eq ?_) (minus_le_boxMean hβ hr (hN n hn) k')
      exact boxExpect_congr_field β (fun y hy => by rw [hsame y hy]) _
    · refine le_of_tendsto (tendsto_siteMean hβ hplus k' x) ((eventually_ge_atTop N).mono fun n hn => ?_)
      refine (boxMean_le_plus hβ hr (hN n hn) k').trans (le_of_eq ?_)
      exact boxExpect_congr_field β (fun y hy => by rw [hsame y hy]) _
  obtain ⟨h1, h2⟩ := key k₁ h₁
  obtain ⟨h3, h4⟩ := key k₂ h₂
  rw [influence_eq, abs_le]
  constructor <;> linarith

/-- In infinite volume the mean of an increasing function does not decrease when the field is raised. -/
theorem integral_fieldState_mono {k k' : Site → ℝ} (h : ∀ y, k y ≤ k' y) {F : (Site → Bool) → ℝ} (hF : Continuous F)
    (hm : Monotone F) : ∫ σ, F σ ∂(fieldState β k : Measure (Site → Bool))
      ≤ ∫ σ, F σ ∂(fieldState β k' : Measure (Site → Bool)) :=
  le_of_tendsto_of_tendsto' (tendsto_boxExpect_cube hβ hplus k hF) (tendsto_boxExpect_cube hβ hplus k' hF)
    fun n => boxExpect_mono_field hβ (cube n) (fun y _ => h y) hm

/-- The mean of the product of two distant spins through the means in two cubes about them. -/
theorem integral_pair_eq {k k' : Site → ℝ} (x : Site) {s : ℕ} (hs : 1 ≤ s) (hx : 2 * (s : ℝ) ≤ dist x 0)
    (h₀ : ∀ y ∈ openCube 0 s, k' y = k y) (h₁ : ∀ y ∈ openCube x s, k' y = k y) :
    ∫ σ, spin (σ 0) * spin (σ x) ∂(fieldState β k' : Measure (Site → Bool))
      = ∫ σ, kernelMean β (openCube 0 s) k (fun σ => spin (σ 0)) σ
          * kernelMean β (openCube x s) k (fun σ => spin (σ x)) σ ∂(fieldState β k' : Measure (Site → Bool)) := by
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hx0 : x ∉ openCube 0 s := fun h => by
    have := (mem_openCube_iff_dist hs).mp h
    linarith
  have hsep : (sphere 0 s : Set Site) ⊆ ((openCube x s : Finset Site) : Set Site)ᶜ := fun y hy hy' => by
    have h1 := (mem_openCube_iff_dist hs).mp (Finset.mem_coe.mp hy')
    have h2 := dist_of_mem_sphere (Finset.mem_coe.mp hy)
    have h3 := dist_triangle x y 0
    rw [dist_comm x y] at h3
    linarith
  have hF₀ := dependsOn_spin_openCube 0 hs
  have hF₁ := dependsOn_spin_openCube x hs
  have hx1 : DependsOn (fun σ : Site → Bool => spin (σ x)) (((openCube 0 s : Finset Site) : Set Site)ᶜ) :=
    dependsOn_mono_set (Set.singleton_subset_iff.mpr fun h => hx0 (Finset.mem_coe.mp h)) (dependsOn_spin x)
  have hac : Continuous (kernelMean β (openCube 0 s) k' fun σ => spin (σ 0)) := (isLocal_kernelMean β k' hF₀).continuous
  calc ∫ σ, spin (σ 0) * spin (σ x) ∂(fieldState β k' : Measure (Site → Bool))
      = ∫ σ, spin (σ x) * spin (σ 0) ∂(fieldState β k' : Measure (Site → Bool)) := by simp only [mul_comm]
    _ = ∫ σ, spin (σ x) * kernelMean β (openCube 0 s) k' (fun σ => spin (σ 0)) σ ∂(fieldState β k' : Measure (Site → Bool)) :=
        integral_mul_outside hβ hplus k' (openCube 0 s) (continuous_spin_apply x) hx1 (continuous_spin_apply 0)
    _ = ∫ σ, kernelMean β (openCube 0 s) k' (fun σ => spin (σ 0)) σ * spin (σ x) ∂(fieldState β k' : Measure (Site → Bool)) := by
        simp only [mul_comm]
    _ = ∫ σ, kernelMean β (openCube 0 s) k' (fun σ => spin (σ 0)) σ
          * kernelMean β (openCube x s) k' (fun σ => spin (σ x)) σ ∂(fieldState β k' : Measure (Site → Bool)) :=
        integral_mul_outside hβ hplus k' (openCube x s) hac
          (dependsOn_mono_set hsep (dependsOn_kernelMean_cube β k' 0 hs hF₀)) (continuous_spin_apply x)
    _ = _ := by rw [kernelMean_congr_field β _ h₀, kernelMean_congr_field β _ h₁]

/-- **The product of two distant spins** in two fields that agree in cubes about the two sites. -/
theorem abs_pairMean_sub_le {k k₁ k₂ : Site → ℝ} (x : Site) {s r₀ r₁ : ℕ} (hs : 1 ≤ s) (hs₀ : s ≤ r₀) (hs₁ : s ≤ r₁)
    (hx : 2 * (s : ℝ) ≤ dist x 0) (h₁ : ∀ y, y ∈ openCube 0 r₀ ∨ y ∈ openCube x r₁ → k₁ y = k y)
    (h₂ : ∀ y, y ∈ openCube 0 r₀ ∨ y ∈ openCube x r₁ → k₂ y = k y) :
    |∫ σ, spin (σ 0) * spin (σ x) ∂(fieldState β k₁ : Measure (Site → Bool))
        - ∫ σ, spin (σ 0) * spin (σ x) ∂(fieldState β k₂ : Measure (Site → Bool))|
      ≤ 3 * ((|boxMean β (openCube x s) k x| + 2 * plusMean β (s - 1)) * influence β k r₀
        + (|boxMean β (openCube 0 s) k 0| + 2 * plusMean β (s - 1)) * influence β (fun y => k (x + y)) r₁) := by
  have hF₀ := dependsOn_spin_openCube 0 hs
  have hF₁ := dependsOn_spin_openCube x hs
  set a : (Site → Bool) → ℝ := kernelMean β (openCube 0 s) k fun σ => spin (σ 0) with ha
  set c : (Site → Bool) → ℝ := kernelMean β (openCube x s) k fun σ => spin (σ x) with hc
  set A : ℝ := |boxMean β (openCube 0 s) k 0| + 2 * plusMean β (s - 1) with hA
  set C : ℝ := |boxMean β (openCube x s) k x| + 2 * plusMean β (s - 1) with hC
  have hac : Continuous a := (isLocal_kernelMean β k hF₀).continuous
  have hcc : Continuous c := (isLocal_kernelMean β k hF₁).continuous
  have ham : Monotone a := monotone_kernelMean hβ _ k hF₀ (spin_monotone 0)
  have hcm : Monotone c := monotone_kernelMean hβ _ k hF₁ (spin_monotone x)
  have haA : ∀ η, |a η| ≤ A := fun η => abs_kernelMean_spin_le hβ k 0 hs η
  have hcC : ∀ η, |c η| ≤ C := fun η => abs_kernelMean_spin_le hβ k x hs η
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (haA fun _ => true)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hcC fun _ => true)
  have hcube : ∀ (z : Site) {n m : ℕ}, n ≤ m → openCube z n ⊆ openCube z m := fun z n m hnm y hy =>
    mem_openCube.mpr fun i => by
      have h3 := mem_openCube.mp hy i
      have h4 : (n : ℤ) ≤ m := by exact_mod_cast hnm
      omega
  have hr₀ : 1 ≤ r₀ := hs.trans hs₀
  have hr₁ : 1 ≤ r₁ := hs.trans hs₁
  -- the means in a field that agrees with `k` in the two cubes
  set S : (Site → ℝ) → Measure (Site → Bool) := fun κ => (fieldState β κ : Measure (Site → Bool)) with hS
  set good : (Site → ℝ) → Prop := fun κ => ∀ y, y ∈ openCube 0 r₀ ∨ y ∈ openCube x r₁ → κ y = k y with hgood
  have hpair : ∀ κ, good κ → ∫ σ, spin (σ 0) * spin (σ x) ∂S κ = ∫ σ, a σ * c σ ∂S κ := fun κ hκ =>
    integral_pair_eq hβ hplus x hs hx (fun y hy => hκ y (Or.inl (hcube 0 hs₀ hy))) fun y hy => hκ y (Or.inr (hcube x hs₁ hy))
  have hma : ∀ κ, good κ → ∫ σ, a σ ∂S κ = siteMean β κ 0 := fun κ hκ => by
    rw [ha, ← kernelMean_congr_field β _ fun y hy => hκ y (Or.inl (hcube 0 hs₀ hy))]
    exact integral_kernelMean hβ hplus κ _ (continuous_spin_apply 0)
  have hmc : ∀ κ, good κ → ∫ σ, c σ ∂S κ = siteMean β κ x := fun κ hκ => by
    rw [hc, ← kernelMean_congr_field β _ fun y hy => hκ y (Or.inr (hcube x hs₁ hy))]
    exact integral_kernelMean hβ hplus κ _ (continuous_spin_apply x)
  have hia : ∀ κ, Integrable a (S κ) := fun κ => integrable_of_continuous hac _
  have hic : ∀ κ, Integrable c (S κ) := fun κ => integrable_of_continuous hcc _
  have hiac : ∀ κ, Integrable (fun σ => a σ * c σ) (S κ) := fun κ => integrable_of_continuous (hac.mul hcc) _
  -- two increasing functions
  have hplusF : ∀ κ, ∫ σ, (a σ + A) * (c σ + C) ∂S κ
      = ∫ σ, a σ * c σ ∂S κ + C * ∫ σ, a σ ∂S κ + A * ∫ σ, c σ ∂S κ + A * C := fun κ => by
    have h : ∀ σ, (a σ + A) * (c σ + C) = 1 * (a σ * c σ) + C * a σ + A * c σ + A * C := fun σ => by ring
    simp only [h]
    rw [integral_combination (hiac κ) (hia κ) (hic κ), one_mul]
  have hminusF : ∀ κ, ∫ σ, -((A - a σ) * (C - c σ)) ∂S κ
      = -(∫ σ, a σ * c σ ∂S κ) + C * ∫ σ, a σ ∂S κ + A * ∫ σ, c σ ∂S κ - A * C := fun κ => by
    have h : ∀ σ, -((A - a σ) * (C - c σ)) = -1 * (a σ * c σ) + C * a σ + A * c σ + -(A * C) := fun σ => by ring
    simp only [h]
    rw [integral_combination (hiac κ) (hia κ) (hic κ)]
    ring
  have hm1 : Monotone fun σ => (a σ + A) * (c σ + C) := fun σ τ h =>
    mul_le_mul (add_le_add (ham h) le_rfl) (add_le_add (hcm h) le_rfl) (by linarith [neg_abs_le (c σ), hcC σ])
      (by linarith [neg_abs_le (a τ), haA τ])
  have hm2 : Monotone fun σ => -((A - a σ) * (C - c σ)) := fun σ τ h =>
    neg_le_neg (mul_le_mul (sub_le_sub le_rfl (ham h)) (sub_le_sub le_rfl (hcm h)) (by linarith [le_abs_self (c τ), hcC τ])
      (by linarith [le_abs_self (a σ), haA σ]))
  have hc1 : Continuous fun σ => (a σ + A) * (c σ + C) := (hac.add continuous_const).mul (hcc.add continuous_const)
  have hc2 : Continuous fun σ => -((A - a σ) * (C - c σ)) :=
    ((continuous_const.sub hac).mul (continuous_const.sub hcc)).neg
  have hw₀ : ∀ κ κ', good κ → good κ' → |siteMean β κ 0 - siteMean β κ' 0| ≤ influence β k r₀ := fun κ κ' hκ hκ' => by
    have h := abs_siteMean_sub_le_influence hβ hplus (k := k) 0 hr₀ (fun y hy => hκ y (Or.inl hy)) fun y hy => hκ' y (Or.inl hy)
    simpa only [zero_add] using h
  have hw₁ : ∀ κ κ', good κ → good κ' → |siteMean β κ x - siteMean β κ' x| ≤ influence β (fun y => k (x + y)) r₁ :=
    fun κ κ' hκ hκ' => abs_siteMean_sub_le_influence hβ hplus x hr₁ (fun y hy => hκ y (Or.inr hy)) fun y hy => hκ' y (Or.inr hy)
  -- one direction
  have key : ∀ κ κ', good κ → good κ' → ∫ σ, a σ * c σ ∂S κ - ∫ σ, a σ * c σ ∂S κ'
      ≤ 3 * (C * influence β k r₀ + A * influence β (fun y => k (x + y)) r₁) := by
    intro κ κ' hκ hκ'
    set up : Site → ℝ := fun y => max (κ y) (κ' y) with hup
    set lo : Site → ℝ := fun y => min (κ y) (κ' y) with hlo
    have hgu : good up := fun y hy => by simp only [hup, hκ y hy, hκ' y hy, max_self]
    have hgl : good lo := fun y hy => by simp only [hlo, hκ y hy, hκ' y hy, min_self]
    have h1 := integral_fieldState_mono hβ hplus (k := κ) (k' := up) (fun y => le_max_left _ _) hc1 hm1
    have h2 := integral_fieldState_mono hβ hplus (k := lo) (k' := κ') (fun y => min_le_right _ _) hc1 hm1
    have h3 := integral_fieldState_mono hβ hplus (k := lo) (k' := up) (fun y => min_le_max) hc2 hm2
    have e1 := hplusF κ
    have e2 := hplusF up
    have e3 := hplusF lo
    have e4 := hplusF κ'
    have e5 := hminusF lo
    have e6 := hminusF up
    simp only [hS] at e1 e2 e3 e4 e5 e6 ⊢
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    rw [e5, e6] at h3
    have m1 := hma κ hκ
    have m2 := hma κ' hκ'
    have m3 := hma up hgu
    have m4 := hma lo hgl
    have n1 := hmc κ hκ
    have n2 := hmc κ' hκ'
    have n3 := hmc up hgu
    have n4 := hmc lo hgl
    simp only [hS] at m1 m2 m3 m4 n1 n2 n3 n4
    rw [m1, m3, n1, n3] at h1
    rw [m4, m2, n4, n2] at h2
    rw [m4, m3, n4, n3] at h3
    have u1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hw₀ up lo hgu hgl)) hC0
    have u2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hw₁ up lo hgu hgl)) hA0
    have u3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hw₀ κ' κ hκ' hκ)) hC0
    have u4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hw₁ κ' κ hκ' hκ)) hA0
    linarith
  rw [hpair k₁ h₁, hpair k₂ h₂, abs_le]
  constructor
  · linarith [key k₂ k₁ h₂ h₁]
  · exact key k₁ k₂ h₁ h₂

end State

end RandomFieldIsing
