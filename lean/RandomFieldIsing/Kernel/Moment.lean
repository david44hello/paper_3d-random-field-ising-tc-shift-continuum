-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Lattice.PairingBound
public import RandomFieldIsing.Lattice.StateMap
public import RandomFieldIsing.Lattice.Averages
public import RandomFieldIsing.Weak.Bounds

/-!
# The zero-field moments with marked points

`markKernel b u A S` is `b^(|A| + |S|)` times the mean of the product of the spins at the marked points `u e`, `e ∈ A`, and at
the sites of the set `S`, in the infinite-volume state without field.  The pairing inequality removes a site of `S` or a
marked point together with a partner.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace RandomFieldIsing

/-- The mean of the product of the spins at the sites `z i`, `i ∈ I`, in the state without field. -/
noncomputable def listMean {ι : Type*} (β : ℝ) (z : ι → Site) (I : Finset ι) : ℝ :=
  ∫ σ, ∏ i ∈ I, spin (σ (z i)) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool))

theorem continuous_prod_spin {ι : Type*} (z : ι → Site) (I : Finset ι) :
    Continuous fun σ : Site → Bool => ∏ i ∈ I, spin (σ (z i)) :=
  continuous_finset_prod _ fun i _ => continuous_spin_apply (z i)

theorem eventually_forall_mem_cube {ι : Type*} (z : ι → Site) (I : Finset ι) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, z i ∈ cube n :=
  (Finset.eventually_all I).mpr fun i _ => by
    obtain ⟨N, hN⟩ := exists_cube fun _ : Fin 1 => z i
    exact eventually_atTop.mpr ⟨N, fun n hn => hN n hn 0⟩

section State

variable {β : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) {ι : Type*} [DecidableEq ι]

include hβ hplus

/-- The mean of two spins is the pair correlation. -/
theorem listMean_pair (x y : Site) :
    ∫ σ, spin (σ x) * spin (σ y) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) = stateCorr β 2 ![x, y] := by
  have h1 := tendsto_boxExpect_cube hβ hplus (fun _ => 0) (F := fun σ : Site → Bool => spin (σ x) * spin (σ y))
    ((continuous_spin_apply x).mul (continuous_spin_apply y))
  have h2 := tendsto_boxCorr hβ ![x, y]
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [boxCorr]
  refine congrArg _ (funext fun σ => ?_)
  rw [Fin.prod_univ_two]
  rfl

/-- **The pairing inequality in infinite volume.** -/
theorem listMean_nonneg_and_le (z : ι → Site) (I : Finset ι) :
    0 ≤ listMean β z I ∧ ∀ i ∈ I, listMean β z I
      ≤ ∑ k ∈ I.erase i, stateCorr β 2 ![z i, z k] * listMean β z ((I.erase i).erase k) := by
  have hlim : ∀ J : Finset ι, Tendsto (fun n => boxExpect β (cube n) (fun _ => 0) fun σ => ∏ j ∈ J, spin (σ (z j))) atTop
      (𝓝 (listMean β z J)) := fun J => tendsto_boxExpect_cube hβ hplus _ (continuous_prod_spin z J)
  have htwo : ∀ i k, Tendsto (fun n => boxExpect β (cube n) (fun _ => 0) fun σ => spin (σ (z i)) * spin (σ (z k))) atTop
      (𝓝 (stateCorr β 2 ![z i, z k])) := fun i k => by
    rw [← listMean_pair hβ hplus]
    exact tendsto_boxExpect_cube hβ hplus _ ((continuous_spin_apply _).mul (continuous_spin_apply _))
  -- the sites as members of the box
  let e : ∀ n : ℕ, ι → cube n := fun n i => if h : z i ∈ cube n then ⟨z i, h⟩ else ⟨0, zero_mem_cube n⟩
  have he : ∀ n i, z i ∈ cube n → ((e n i : cube n) : Site) = z i := fun n i h => by simp only [e, dif_pos h]
  have hspin : ∀ n i, z i ∈ cube n → ∀ σ : cube n → Bool, spin (extend (cube n) σ (z i)) = spin (σ (e n i)) :=
    fun n i h σ => by simp only [extend, e, dif_pos h]
  have hJ : ∀ n (u v : cube n), 0 ≤ coupling β u v := fun n u v => by
    rw [coupling]
    split_ifs <;> [exact hβ; exact le_rfl]
  have hbox : ∀ n (J : Finset ι), J ⊆ I → (∀ i ∈ I, z i ∈ cube n) →
      boxExpect β (cube n) (fun _ => 0) (fun σ => ∏ j ∈ J, spin (σ (z j)))
        = gibbsMean (fun u v : cube n => coupling β u v) 0 (spinList (e n) J) := fun n J hJI hn => by
    rw [boxExpect]
    refine congrArg _ (funext fun σ => ?_)
    exact Finset.prod_congr rfl fun i hi => hspin n i (hn i (hJI hi)) σ
  refine ⟨ge_of_tendsto (hlim I) ?_, fun i hi => ?_⟩
  · filter_upwards [eventually_forall_mem_cube z I] with n hn
    rw [hbox n I subset_rfl hn]
    exact gibbsMean_spinList_nonneg _ (hJ n) 0 (fun _ => le_rfl) _ _
  · refine le_of_tendsto_of_tendsto (hlim I) (tendsto_finset_sum _ fun k _ => (htwo i k).mul (hlim _)) ?_
    filter_upwards [eventually_forall_mem_cube z I] with n hn
    rw [hbox n I subset_rfl hn]
    refine (gibbsMean_spinList_le _ (hJ n) (e n) I hi).trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
    rw [hbox n _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hn]
    congr 1
    rw [boxExpect]
    refine congrArg _ (funext fun σ => ?_)
    rw [hspin n i (hn i hi), hspin n k (hn k (Finset.mem_of_mem_erase hk))]

end State

/-! ### Marked points -/

/-- The scaled mean of the spins at the marked points `u e`, `e ∈ A`, and at the sites of `S`. -/
noncomputable def markKernel (β b : ℝ) (u : Fin 2 → Site) (A : Finset (Fin 2)) (S : Finset Site) : ℝ :=
  b ^ (A.card + S.card) * listMean β (Sum.elim u id : Fin 2 ⊕ Site → Site) (A.disjSum S)

theorem markKernel_eq (β b : ℝ) (u : Fin 2 → Site) (A : Finset (Fin 2)) (S : Finset Site) :
    markKernel β b u A S = b ^ (A.card + S.card)
      * ∫ σ, (∏ e ∈ A, spin (σ (u e))) * ∏ i ∈ S, spin (σ i) ∂(fieldState β (fun _ => 0) : Measure (Site → Bool)) := by
  rw [markKernel, listMean]
  congr 2
  funext σ
  rw [Finset.prod_disjSum]
  rfl

/-- The scaled pair correlation. -/
noncomputable def pairKernel (β b : ℝ) (x y : Site) : ℝ := b ^ 2 * stateCorr β 2 ![x, y]

theorem disjSum_erase_inl {A : Finset (Fin 2)} (S : Finset Site) (e : Fin 2) :
    (A.disjSum S).erase (Sum.inl e) = (A.erase e).disjSum S := by
  ext x
  rcases x with x | x <;> simp

theorem disjSum_erase_inr (A : Finset (Fin 2)) (S : Finset Site) (a : Site) :
    (A.disjSum S).erase (Sum.inr a) = A.disjSum (S.erase a) := by
  ext x
  rcases x with x | x <;> simp

section Kernel

variable {β b : ℝ} (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (hb : 0 ≤ b) (u : Fin 2 → Site)

theorem markKernel_empty (b : ℝ) (u : Fin 2 → Site) : markKernel β b u ∅ ∅ = 1 := by
  simp [markKernel, listMean]

include hβ in
theorem pairKernel_nonneg (b : ℝ) (x y : Site) : 0 ≤ pairKernel β b x y :=
  mul_nonneg (sq_nonneg b) (stateCorr_nonneg hβ _)

include hβ hplus hb

theorem markKernel_nonneg (A : Finset (Fin 2)) (S : Finset Site) : 0 ≤ markKernel β b u A S :=
  mul_nonneg (pow_nonneg hb _) (listMean_nonneg_and_le hβ hplus _ _).1

/-- A site of `S` is paired with another one. -/
theorem markKernel_site_le (S : Finset Site) (a : Site) (ha : a ∈ S) :
    markKernel β b u ∅ S ≤ ∑ c ∈ S.erase a, pairKernel β b a c * markKernel β b u ∅ ((S.erase a).erase c) := by
  have h := (listMean_nonneg_and_le hβ hplus (Sum.elim u id : Fin 2 ⊕ Site → Site) ((∅ : Finset (Fin 2)).disjSum S)).2
    (Sum.inr a) (Finset.inr_mem_disjSum.mpr ha)
  rw [disjSum_erase_inr, Finset.sum_disjSum, Finset.sum_empty, zero_add] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hb _)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h1 : S.card = ((S.erase a).erase c).card + 2 := by
    rw [← Finset.card_erase_add_one ha, ← Finset.card_erase_add_one hc]
  rw [disjSum_erase_inr, pairKernel, markKernel, Finset.card_empty, h1, zero_add, zero_add, pow_add]
  simp only [Sum.elim_inr, id_eq]
  ring

/-- A marked point is paired with another marked point or with a site of `S`. -/
theorem markKernel_mark_le (A : Finset (Fin 2)) (S : Finset Site) (e : Fin 2) (he : e ∈ A) :
    markKernel β b u A S ≤ ∑ c ∈ A.erase e, pairKernel β b (u e) (u c) * markKernel β b u ((A.erase e).erase c) S
      + ∑ c ∈ S, pairKernel β b (u e) c * markKernel β b u (A.erase e) (S.erase c) := by
  have h := (listMean_nonneg_and_le hβ hplus (Sum.elim u id : Fin 2 ⊕ Site → Site) (A.disjSum S)).2
    (Sum.inl e) (Finset.inl_mem_disjSum.mpr he)
  rw [disjSum_erase_inl, Finset.sum_disjSum] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hb _)).trans (le_of_eq ?_)
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have h0 : A.card = (A.erase e).card + 1 := (Finset.card_erase_add_one he).symm
  congr 1
  · refine Finset.sum_congr rfl fun c hc => ?_
    have h1 : A.card = ((A.erase e).erase c).card + 2 := by
      rw [h0, ← Finset.card_erase_add_one hc]
    rw [disjSum_erase_inl, pairKernel, markKernel, h1]
    simp only [Sum.elim_inl]
    ring
  · refine Finset.sum_congr rfl fun c hc => ?_
    have h1 : S.card = (S.erase c).card + 1 := (Finset.card_erase_add_one hc).symm
    have h2 : b ^ (A.card + S.card) = b ^ 2 * b ^ ((A.erase e).card + (S.erase c).card) := by
      rw [← pow_add]
      congr 1
      omega
    rw [disjSum_erase_inr, pairKernel, markKernel, h2]
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq]
    ring

end Kernel

end RandomFieldIsing
