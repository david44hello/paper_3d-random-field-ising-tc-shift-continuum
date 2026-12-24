-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.Interpolate

/-!
# Symmetries of the infinite-volume state

Expectations in the image of a state under a symmetry of the lattice (`stateExpect_map`) and under a translation
(`stateExpect_translate`).
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace RandomFieldIsing

/-- The constant field `h`. -/
abbrev constField (h : ℝ) : Site → ℝ := fun _ => h

variable {β : ℝ}

/-- The box `φ(Λ)` in the field `g` is the image of the box `Λ` in the field `g ∘ φ`. -/
theorem boxExpect_map (β : ℝ) (φ : Site ≃ Site)
    (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v) (Λ : Finset Site) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) :
    boxExpect β Λ (fun x => g (φ x)) (fun σ => F fun x => σ (φ.symm x))
      = boxExpect β (Λ.map φ.toEmbedding) g F := by
  have hmem : ∀ a, a ∈ Λ ↔ φ a ∈ Λ.map φ.toEmbedding := fun a => by simp
  let e : Λ ≃ (Λ.map φ.toEmbedding : Finset Site) := φ.subtypeEquiv hmem
  have he : ∀ u : Λ, (e u : Site) = φ u := fun u => rfl
  have hsymm : ∀ w : (Λ.map φ.toEmbedding : Finset Site), (e.symm w : Site) = φ.symm w :=
    fun w => rfl
  have h := gibbsMean_relabel e (fun u v : Λ => coupling β u v)
    (fun u v : (Λ.map φ.toEmbedding : Finset Site) => coupling β u v) (fun u : Λ => g (φ u))
    (fun u => g u) (fun u v => by simp only [coupling, he, hφ]) (fun u => by rw [he])
    (fun σ => F (extend (Λ.map φ.toEmbedding) σ))
  unfold boxExpect
  rw [← h]
  refine congrArg _ (funext fun σ => congrArg F (funext fun x => ?_))
  by_cases hx : φ.symm x ∈ Λ
  · have hx' : x ∈ Λ.map φ.toEmbedding := by simpa using (hmem _).mp hx
    simp only [extend, hx, hx', dite_true]
    exact congrArg σ (Subtype.ext (hsymm ⟨x, hx'⟩).symm)
  · have hx' : x ∉ Λ.map φ.toEmbedding := fun h => hx ((hmem _).mpr (by simpa using h))
    simp only [extend, hx, hx', dite_false]

theorem stateExpect_add (β : ℝ) (g : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) :
    stateExpect β g (fun σ => F σ + G σ) = stateExpect β g F + stateExpect β g G :=
  integral_add (integrable_of_continuous hF _) (integrable_of_continuous hG _)

theorem stateExpect_sub (β : ℝ) (g : Site → ℝ) {F G : (Site → Bool) → ℝ} (hF : Continuous F)
    (hG : Continuous G) :
    stateExpect β g (fun σ => F σ - G σ) = stateExpect β g F - stateExpect β g G :=
  integral_sub (integrable_of_continuous hF _) (integrable_of_continuous hG _)

section State

variable (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))

include hβ hplus

/-- Expectations in the image of a state under a symmetry of the lattice. -/
theorem stateExpect_map (φ : Site ≃ Site) (hφ : ∀ u v, Adjacent (φ u) (φ v) ↔ Adjacent u v)
    (g : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    stateExpect β (fun x => g (φ x)) (fun σ => F fun x => σ (φ.symm x)) = stateExpect β g F := by
  have hcont : Continuous fun σ : Site → Bool => F fun x => σ (φ.symm x) :=
    hF.comp (continuous_pi fun x => continuous_apply (φ.symm x))
  refine tendsto_nhds_unique (tendsto_boxExpect_cube hβ hplus (fun x => g (φ x)) hcont) ?_
  have hexhaust : ∀ m, ∀ᶠ n in atTop, cube m ⊆ (cube n).map φ.toEmbedding := fun m => by
    obtain ⟨N, hN⟩ := exists_cube_superset ((cube m).map φ.symm.toEmbedding)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have h1 : φ.symm x ∈ cube n := hN n hn (mem_map_of_mem φ.symm.toEmbedding hx)
    have h2 := mem_map_of_mem φ.toEmbedding h1
    simpa using h2
  have hlim := tendsto_boxExpect hβ hplus g (Λ := fun n => (cube n).map φ.toEmbedding)
    (G := fun _ => g) hexhaust (fun _ => Eventually.of_forall fun _ _ _ => rfl) hF
  exact hlim.congr fun n => (boxExpect_map β φ hφ (cube n) g F).symm

end State

/-! ### Translations -/

theorem boxExpect_translate (β h : ℝ) {Λ Λ' : Finset Site} (a : Site)
    (hΛ : ∀ y, y ∈ Λ' ↔ y - a ∈ Λ) (F : (Site → Bool) → ℝ) :
    boxExpect β Λ' (fun _ => h) F = boxExpect β Λ (fun _ => h) fun σ => F fun z => σ (z - a) := by
  let e : Λ' ≃ Λ :=
    { toFun := fun v => ⟨v.1 - a, (hΛ _).mp v.2⟩
      invFun := fun w => ⟨w.1 + a, (hΛ _).mpr (by rw [add_sub_cancel_right]; exact w.2)⟩
      left_inv := fun v => by apply Subtype.ext; simp
      right_inv := fun w => by apply Subtype.ext; simp }
  rw [boxExpect, boxExpect, ← gibbsMean_relabel e (fun u v : Λ' => coupling β u v)
    (fun u v : Λ => coupling β u v) (fun _ => h) (fun _ => h) (fun u v => ?_) fun _ => rfl]
  · congr 1
    funext σ
    refine congrArg F (funext fun z => ?_)
    by_cases hz : z ∈ Λ'
    · have hz' : z - a ∈ Λ := (hΛ z).mp hz
      simp only [extend, hz, hz', dite_true]
      refine congrArg σ (Subtype.ext ?_)
      change z = z - a + a
      rw [sub_add_cancel]
    · have hz' : z - a ∉ Λ := fun h => hz ((hΛ z).mpr h)
      simp only [extend, hz, hz', dite_false]
  · change coupling β _ _ = coupling β ((u : Site) - a) ((v : Site) - a)
    simp only [coupling, adjacent_sub]

/-- The state in a constant field is invariant under translations. -/
theorem stateExpect_translate (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (h : ℝ)
    (a : Site) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    stateExpect β (constField h) F
      = stateExpect β (constField h) fun σ => F fun z => σ (z - a) := by
  have h1 := tendsto_boxExpect hβ hplus (constField h) (l := atTop)
    (Λ := fun n : ℕ => (cube n).image (· + a)) (G := fun _ => constField h) (fun m => by
      obtain ⟨M, hM⟩ := exists_cube_superset ((cube m).image (· - a))
      filter_upwards [eventually_ge_atTop M] with n hn y hy
      exact Finset.mem_image.mpr ⟨y - a, hM n hn (Finset.mem_image_of_mem _ hy),
        sub_add_cancel y a⟩) (fun _ => Eventually.of_forall fun _ _ _ => rfl) hF
  have hshift : Continuous fun (σ : Site → Bool) z => σ (z - a) :=
    continuous_pi fun z => continuous_apply (z - a)
  have h2 := tendsto_boxExpect_cube hβ hplus (constField h) (hF.comp hshift)
  refine tendsto_nhds_unique h1 (h2.congr fun n => (boxExpect_translate β h a (fun y => ?_) F).symm)
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    simpa using hw
  · intro hy
    exact Finset.mem_image.mpr ⟨y - a, hy, sub_add_cancel y a⟩

end RandomFieldIsing
