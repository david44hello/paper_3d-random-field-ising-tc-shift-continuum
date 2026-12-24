-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.CriticalRatio
public import RandomFieldIsing.Near.NearBounds
public import RandomFieldIsing.Weak.Cumulant

/-!
# The oscillation of a mean across a cube without random field, slightly below the critical temperature

The bound (15.9) of Huang in boxes at the coupling `β₀ + s`.  The means given that the cube `B` is plus and given that it
is minus are compared with the means under the tilts `exp (± t Z)`, where `Z` is the block spin of `B`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-! ### An event inside a sphere -/

/-- The covariance of an increasing function of the outside with an increasing function of the inside. -/
private theorem pinCov_inside_le {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (hsymm : ∀ u v, J u v = J v u) (g : V → ℝ) {I S : Set V} (hsep : ∀ u ∈ I, ∀ v, v ∉ I → v ∉ S → J u v = 0)
    {F A : (V → Bool) → ℝ} (hF : Monotone F) (hFI : ∀ σ τ : V → Bool, (∀ x, x ∉ I → σ x = τ x) → F σ = F τ)
    (hAm : Monotone A) (hAI : ∀ σ τ : V → Bool, (∀ x, x ∈ I ∨ x ∈ S → σ x = τ x) → A σ = A τ) (η : V → Bool) :
    pinCov (weight J g) ∅ η F A ≤ pinRange (weight J g) ∅ η S F
      * (pinMean (weight J g) ∅ η A - pinMean (weight J g) S (fun _ => false) A) := by
  set w := weight J g with hwdef
  have hw : IsSpinWeight w := isSpinWeight_weight J hJ g
  set p : (V → Bool) → ℝ := fun σ => pinMean w S σ A with hp
  set c := pinMean w S (fun _ => false) A with hc
  have hpc : ∀ σ, c ≤ p σ := fun σ => pinMean_mono_pins hw (fun _ _ => Bool.false_le _) hAm
  have hpdep : ∀ σ τ : V → Bool, (∀ x ∈ S, σ x = τ x) → p σ = p τ := fun σ τ h => pinMean_dependsOn S A σ τ h
  have h1 := pinCov_total hw (Set.empty_subset S) η F A
  have h2 : (fun σ => pinCov w S σ F A) = fun _ => 0 := funext fun σ => pinCov_eq_zero J hJ hsymm g hsep hFI hAI σ
  rw [h2, pinMean_const hw, add_zero] at h1
  have h3 : pinMean w ∅ η (fun σ => pinMean w S σ F * p σ) = pinMean w ∅ η fun σ => F σ * p σ := by
    have h := pinMean_mul_tower hw (Set.empty_subset S) η hpdep F
    simp only [mul_comm (p _)] at h
    exact h.symm
  have h4 : pinMean w ∅ η (fun σ => pinMean w S σ F) = pinMean w ∅ η F := pinMean_tower hw (Set.empty_subset S) η F
  have h5 : pinMean w ∅ η p = pinMean w ∅ η A := pinMean_tower hw (Set.empty_subset S) η A
  have h6 : pinCov w ∅ η F A = pinMean w ∅ η fun σ => (F σ - pinMean w ∅ η F) * (p σ - c) := by
    have h7 : (fun σ => (F σ - pinMean w ∅ η F) * (p σ - c))
        = fun σ => F σ * p σ - (pinMean w ∅ η F * p σ + (F σ * c - pinMean w ∅ η F * c)) := funext fun σ => by ring
    rw [h7, pinMean_sub, pinMean_add, pinMean_sub, pinMean_const_mul, pinMean_mul_const, pinMean_const hw, h1, pinCov,
      h3, h4]
    ring
  have h8 := abs_pinMean_centred_mul_le hw (P := ∅) (Q := S) η hF (K := fun σ => p σ - c) fun σ τ h => by
    rw [hpdep σ τ fun x hx => h x (Or.inr hx)]
  have h9 : (fun σ => |p σ - c|) = fun σ => p σ - c := funext fun σ => abs_of_nonneg (sub_nonneg.mpr (hpc σ))
  rw [h9, pinMean_sub, pinMean_const hw, h5] at h8
  rw [h6]
  exact (le_abs_self _).trans h8

variable {β : ℝ}

/-- **The mean given that `B` is plus against the mean with the field `a` on `B`,** when there is no field inside the
sphere of radius `R`. -/
theorem boxPin_plus_sub_le (hβ : 0 ≤ β) {Λ : Finset Site} {z : Site} {d R : ℕ} (hdR : d + 2 ≤ R)
    (hΛ : closedCube z R ⊆ Λ) {k : Site → ℝ} (hk : ∀ x ∈ closedCube z R, k x = 0) {F : (Site → Bool) → ℝ}
    (hF : Monotone F) (hdep : DependsOn F ((closedCube z R : Finset Site) : Set Site)ᶜ) (a : ℝ) {q : ℝ}
    (hq : shellLog β (closedCube z (R - 1) \ closedCube z d) (closedCube z d) (sphere z R)
      - tiltLog β (closedCube z (R - 1)) (closedCube z d) (sphere z R) a ≤ q) :
    boxPin β Λ k (closedCube z d) (fun _ => true) F - boxExpect β Λ (raise k (closedCube z d) a) F
      ≤ (Real.exp q - 1) * boxRange β Λ k (closedCube z R) F := by
  classical
  set B := closedCube z d with hB
  set T := sphere z R with hT
  set I := closedCube z (R - 1) with hI
  set g : Site → ℝ := raise k B a with hg
  have hBI : B ⊆ I := closedCube_mono z (by omega)
  have hIR : I ⊆ closedCube z R := closedCube_mono z (Nat.sub_le R 1)
  have hBΛ : B ⊆ Λ := hBI.trans (hIR.trans hΛ)
  have hTR : T ⊆ closedCube z R := fun x hx => mem_closedCube.mpr (mem_sphere.mp hx).le
  have hw := isSpinWeight_box hβ Λ g
  let η : Λ → Bool := fun _ => true
  -- the field on `B` does not matter when `B` is pinned
  have h1 : boxPin β Λ k B (fun _ => true) F = boxPin β Λ g B (fun _ => true) F :=
    boxPin_congr_field β (fun x _ hx => by
      have hx' : x ∉ B := hx
      simp [hg, raise, hx']) _ F
  have hE : 0 < boxExpect β Λ g (agreeOn (B : Set Site) fun _ => true) :=
    boxExpect_agreeOn_pos β Λ g (fun x hx => hBΛ hx) _
  have h2 := boxPin_eq_div hβ Λ g (P := (B : Set Site)) (fun x hx => hBΛ hx) (fun _ => true) F
  -- the covariance with the event
  have hcov : boxExpect β Λ g (fun σ => agreeOn (B : Set Site) (fun _ => true) σ * F σ)
        - boxExpect β Λ g (agreeOn (B : Set Site) fun _ => true) * boxExpect β Λ g F
      ≤ boxRange β Λ g T F * (boxExpect β Λ g (agreeOn (B : Set Site) fun _ => true)
          - boxPin β Λ g T (fun _ => false) (agreeOn (B : Set Site) fun _ => true)) := by
    have h3 := pinCov_inside_le (fun u v : Λ => coupling β u v) (fun u v => coupling_nonneg hβ u v)
      (fun u v => coupling_comm β u v) (fun u : Λ => g u) (I := {v : Λ | (v : Site) ∈ I})
      (S := Subtype.val ⁻¹' (T : Set Site)) (fun u hu v hv hv' => by
        rw [coupling, if_neg fun h => hv' (mem_sphere.mpr (dist_of_mem_outerLayer (by omega) (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨u, hu, mem_neighbours.mpr h⟩, hv⟩)))])
      (F := fun σ => F (extend Λ σ)) (A := fun σ => agreeOn (B : Set Site) (fun _ => true) (extend Λ σ))
      (hF.comp (extend_mono Λ)) (fun σ τ h => hdep fun x hx => by
        by_cases hxΛ : x ∈ Λ
        · simp only [extend, hxΛ, dite_true]
          exact h ⟨x, hxΛ⟩ fun h4 => hx (hIR h4)
        · simp only [extend, hxΛ, dite_false])
      ((agreeOn_true_mono _).comp (extend_mono Λ)) (fun σ τ h => dependsOn_agreeOn _ _ fun x hx => by
        have hxΛ : x ∈ Λ := hBΛ hx
        simp only [extend, hxΛ, dite_true]
        exact h ⟨x, hxΛ⟩ (Or.inl (hBI hx))) η
    rw [← boxRange_eq_pinRange β Λ g T η F, pinCov, pinMean_empty, pinMean_empty, pinMean_empty] at h3
    have h5 : (fun σ : Λ → Bool => F (extend Λ σ) * agreeOn (B : Set Site) (fun _ => true) (extend Λ σ))
        = fun σ : Λ → Bool => agreeOn (B : Set Site) (fun _ => true) (extend Λ σ) * F (extend Λ σ) :=
      funext fun σ => mul_comm _ _
    rw [h5, mul_comm (gibbsMean _ _ fun σ => F (extend Λ σ))] at h3
    exact h3
  -- the range over the sphere is at most the one over the cube, where the field does not matter
  have hrange : boxRange β Λ g T F ≤ boxRange β Λ k (closedCube z R) F := by
    have h3 : boxRange β Λ g (closedCube z R) F = boxRange β Λ k (closedCube z R) F :=
      boxRange_congr β hΛ (fun x _ hx => by
        have hx' : x ∉ B := fun h => hx (hIR (hBI h))
        simp [hg, raise, hx']) F
    rw [← h3]
    exact boxRange_mono hβ Λ g (fun x hx => hTR hx) hF
  have hrange0 : 0 ≤ boxRange β Λ g T F := boxRange_nonneg hβ Λ g _ hF
  -- the two conditional probabilities
  have hdepB : DependsOn (agreeOn (B : Set Site) fun _ => true) (I : Set Site) :=
    dependsOn_mono_set (fun x hx => hBI hx) (dependsOn_agreeOn _ _)
  have hfield : ∀ b : Bool, boxPin β Λ g T (fun _ => b) (agreeOn (B : Set Site) fun _ => true)
      = boxExpect β I (fun x => raise 0 B a x + spin b * (β * pinCount T x)) (agreeOn (B : Set Site) fun _ => true) :=
    fun b => by
      rw [boxPin_sphere_eq β hβ (by omega) hΛ g b hdepB]
      refine boxExpect_congr_field β (fun y hy => ?_) _
      have h3 : g y = raise 0 B a y := by
        simp only [hg, raise, hk y (hIR hy), Pi.zero_apply]
      rw [h3]
  have hBT : ∀ x ∈ B, pinCount T x = 0 := fun x hx => by
    have h3 : neighbours x ∩ T = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨h4, h5⟩ := Finset.mem_inter.mp hy
      have h6 := dist_le_dist_add_one (z := z) (mem_neighbours.mp h4)
      have h7 := mem_closedCube.mp hx
      rw [mem_sphere.mp h5] at h6
      have h8 : (R : ℝ) ≤ d + 1 := by linarith
      have h9 : R ≤ d + 1 := by exact_mod_cast h8
      omega
    rw [pinCount, h3, Finset.card_empty, Nat.cast_zero]
  have hodds := log_plus_sub_log_plus β hBI hBT a
  have e1 : (fun x => raise 0 B a x + β * pinCount T x) = fun x => raise 0 B a x + spin true * (β * pinCount T x) :=
    funext fun x => by simp [spin]
  have e2 : (fun x => raise 0 B a x - β * pinCount T x) = fun x => raise 0 B a x + spin false * (β * pinCount T x) :=
    funext fun x => by simp [spin, sub_eq_add_neg]
  rw [e1, e2, ← hfield, ← hfield] at hodds
  have hp : 0 < boxPin β Λ g T (fun _ => true) (agreeOn (B : Set Site) fun _ => true) := by
    rw [hfield]; exact boxExpect_agreeOn_pos β I _ (fun x hx => hBI hx) _
  have hm : 0 < boxPin β Λ g T (fun _ => false) (agreeOn (B : Set Site) fun _ => true) := by
    rw [hfield]; exact boxExpect_agreeOn_pos β I _ (fun x hx => hBI hx) _
  have hEp : boxExpect β Λ g (agreeOn (B : Set Site) fun _ => true)
      ≤ boxPin β Λ g T (fun _ => true) (agreeOn (B : Set Site) fun _ => true) := by
    have h3 := pinMean_le_pinMean hw (∅ : Set Λ) η
      (F := fun σ => pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) (Subtype.val ⁻¹' (T : Set Site)) σ
        fun σ => agreeOn (B : Set Site) (fun _ => true) (extend Λ σ))
      (G := fun _ => boxPin β Λ g T (fun _ => true) (agreeOn (B : Set Site) fun _ => true)) fun σ _ =>
        pinMean_mono_pins hw (fun _ _ => Bool.le_true _) ((agreeOn_true_mono _).comp (extend_mono Λ))
    rw [pinMean_tower hw (Set.empty_subset _), pinMean_const hw, pinMean_empty] at h3
    exact h3
  have hEm : boxPin β Λ g T (fun _ => false) (agreeOn (B : Set Site) fun _ => true)
      ≤ boxExpect β Λ g (agreeOn (B : Set Site) fun _ => true) := by
    have h3 := pinMean_le_pinMean hw (∅ : Set Λ) η
      (F := fun _ => boxPin β Λ g T (fun _ => false) (agreeOn (B : Set Site) fun _ => true))
      (G := fun σ => pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) (Subtype.val ⁻¹' (T : Set Site)) σ
        fun σ => agreeOn (B : Set Site) (fun _ => true) (extend Λ σ)) fun σ _ =>
        pinMean_mono_pins hw (fun _ _ => Bool.false_le _) ((agreeOn_true_mono _).comp (extend_mono Λ))
    rw [pinMean_tower hw (Set.empty_subset _), pinMean_const hw, pinMean_empty] at h3
    exact h3
  rw [h1, h2]
  generalize boxExpect β Λ g (agreeOn (B : Set Site) fun _ => true) = E at *
  generalize boxPin β Λ g T (fun _ => true) (agreeOn (B : Set Site) fun _ => true) = P at *
  generalize boxPin β Λ g T (fun _ => false) (agreeOn (B : Set Site) fun _ => true) = m at *
  generalize boxExpect β Λ g (fun σ => agreeOn (B : Set Site) (fun _ => true) σ * F σ) = N at *
  generalize boxExpect β Λ g F = f at *
  generalize boxRange β Λ g T F = D at *
  generalize boxRange β Λ k (closedCube z R) F = D' at *
  -- `m / P ≥ exp (-q)`
  have h3 : Real.exp (-q) * P ≤ m := by
    have h4 : -q + Real.log P ≤ Real.log m := by linarith
    have h5 := Real.exp_le_exp.mpr h4
    rwa [Real.exp_add, Real.exp_log hp, Real.exp_log hm] at h5
  have h6 : N / E - f = (N - E * f) / E := by field_simp
  have h7 : (N - E * f) / E ≤ D * (1 - Real.exp (-q)) := by
    rw [div_le_iff₀ hE]
    refine hcov.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hrange0
    have h8 := mul_le_mul_of_nonneg_left hEp (Real.exp_pos (-q)).le
    linarith
  have h9 : 1 - Real.exp (-q) ≤ Real.exp q - 1 := by
    have h10 := Real.add_one_le_exp q
    have h11 := Real.add_one_le_exp (-q)
    linarith
  have h12 : 0 ≤ 1 - Real.exp (-q) := by
    have h13 : Real.exp (-q) * E ≤ 1 * E := by
      rw [one_mul]
      exact ((mul_le_mul_of_nonneg_left hEp (Real.exp_pos _).le).trans h3).trans hEm
    exact sub_nonneg.mpr (le_of_mul_le_mul_right h13 hE)
  rw [h6]
  calc (N - E * f) / E ≤ D * (1 - Real.exp (-q)) := h7
    _ ≤ D' * (Real.exp q - 1) := mul_le_mul hrange h9 h12 (hrange0.trans hrange)
    _ = _ := mul_comm _ _

end RandomFieldIsing
