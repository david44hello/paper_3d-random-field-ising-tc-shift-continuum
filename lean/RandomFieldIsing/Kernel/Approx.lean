-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Kernel.Bounds
public import RandomFieldIsing.Kernel.PointLimit

/-!
# The zero-field kernels are close to step kernels

For two different points `y 0`, `y 1` of space the kernels with the marked sites `⌊R y e⌋`, `e ∈ A`, satisfy the criterion of
`stepApprox_of_limits`: at distinct points the scaled correlations converge to a continuous function, locally uniformly.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RandomFieldIsing

/-- The sites `⌊R y e⌋`. -/
noncomputable def markSites (y : Fin 2 → Fin 3 → ℝ) (R : ℝ) (e : Fin 2) : Site := fun k => ⌊R * y e k⌋

/-- Tuples of points in a cube with distances at least `η` in some coordinate. -/
def spread (n : ℕ) (M η : ℝ) : Set (Fin n → Space) :=
  {x | (∀ i k, |x i k| ≤ M) ∧ ∀ i j, i ≠ j → ∃ k, η ≤ |x i k - x j k|}

theorem norm_le_two_mul {x : Space} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |x i| ≤ B) : ‖x‖ ≤ 2 * B := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, B ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ ≤ (2 * B) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith [sq_nonneg B]

theorem isCompact_spread (n : ℕ) (M η : ℝ) : IsCompact (spread n M η) := by
  have hcoord : ∀ (i : Fin n) (k : Fin 3), Continuous fun x : Fin n → Space => x i k := fun i k =>
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.comp (continuous_apply i)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : spread n M η = (⋂ i, ⋂ k, {x : Fin n → Space | |x i k| ≤ M})
        ∩ ⋂ i, ⋂ j, ⋂ _ : i ≠ j, ⋃ k, {x : Fin n → Space | η ≤ |x i k - x j k|} := by
      ext x
      simp [spread]
    rw [h1]
    refine (isClosed_iInter fun i => isClosed_iInter fun k => isClosed_le (hcoord i k).abs continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun k =>
        isClosed_le continuous_const ((hcoord i k).sub (hcoord j k)).abs)
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2 * |M|, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun i => norm_le_two_mul (abs_nonneg M) fun k => (hx.1 i k).trans (le_abs_self M)

theorem spread_injective {n : ℕ} {M η : ℝ} (hη : 0 < η) : spread n M η ⊆ {x | Function.Injective x} := by
  intro x hx i j hij
  by_contra hne
  obtain ⟨k, hk⟩ := hx.2 i j hne
  rw [hij, sub_self, abs_zero] at hk
  linarith

/-- The tuple of the marked points of `A` and of points `p i`. -/
noncomputable def markTuple (y : Fin 2 → Fin 3 → ℝ) (A : Finset (Fin 2)) {j : ℕ} (p : Fin j → Fin 3 → ℝ) :
    Fin (A.card + j) → Space :=
  Fin.append (fun a => WithLp.toLp 2 (y (A.orderEmbOfFin rfl a))) fun i => WithLp.toLp 2 (p i)

theorem markTuple_mem_spread {y : Fin 2 → Fin 3 → ℝ} {A : Finset (Fin 2)} {j : ℕ} {p : Fin j → Fin 3 → ℝ} {M η : ℝ}
    (hy : ∀ e k, |y e k| ≤ M) (hp : ∀ i k, |p i k| ≤ M) (hyy : ∀ e e', e ≠ e' → ∃ k, η ≤ |y e k - y e' k|)
    (hyp : ∀ e i, ∃ k, η ≤ |p i k - y e k|) (hpp : ∀ i i', i ≠ i' → ∃ k, η ≤ |p i k - p i' k|) :
    markTuple y A p ∈ spread (A.card + j) M η := by
  constructor
  · intro i k
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simpa [markTuple, Fin.append_left] using hy _ k
    · simpa [markTuple, Fin.append_right] using hp a k
  · intro i i'
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) i' <;> intro hne
    · have h1 : a ≠ b := fun h => hne (by rw [h])
      obtain ⟨k, hk⟩ := hyy _ _ fun h => h1 ((A.orderEmbOfFin rfl).injective h)
      exact ⟨k, by simpa [markTuple, Fin.append_left] using hk⟩
    · obtain ⟨k, hk⟩ := hyp (A.orderEmbOfFin rfl a) b
      refine ⟨k, ?_⟩
      rw [abs_sub_comm] at hk
      simpa [markTuple, Fin.append_left, Fin.append_right] using hk
    · obtain ⟨k, hk⟩ := hyp (A.orderEmbOfFin rfl b) a
      exact ⟨k, by simpa [markTuple, Fin.append_left, Fin.append_right] using hk⟩
    · have h1 : a ≠ b := fun h => hne (by rw [h])
      obtain ⟨k, hk⟩ := hpp a b h1
      exact ⟨k, by simpa [markTuple, Fin.append_right] using hk⟩

/-- The kernel is a scaled correlation of a tuple. -/
theorem markKernel_eq_scaledCorr {β : ℝ} (y : Fin 2 → Fin 3 → ℝ) (A : Finset (Fin 2)) (S : Finset Site) {R : ℝ}
    (hR : 0 < R) {j : ℕ} (hj : S.card = j) (z : Fin j → Site) (hz : Function.Injective z) (hzS : ∀ i, z i ∈ S) :
    markKernel β (bOf β R) (markSites y R) A S
      = scaledCorr β R fun i c => ⌊R * markTuple y A (fun i k => (z i k : ℝ) / R) i c⌋ := by
  classical
  have himg : Finset.univ.image z = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hzS i
    · rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin, hj]
  rw [markKernel_eq, scaledCorr, hj]
  congr 1
  rw [stateExpect]
  refine congrArg _ (funext fun σ => ?_)
  rw [Fin.prod_univ_add]
  congr 1
  · rw [← Finset.prod_coe_sort, ← Equiv.prod_comp (A.orderIsoOfFin rfl).toEquiv]
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 2
    funext k
    simp only [markTuple, Fin.append_left, markSites]
    rfl
  · rw [← himg, Finset.prod_image fun a _ b _ h => hz h]
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 2
    funext k
    simp only [markTuple, Fin.append_right]
    rw [mul_div_cancel₀ _ hR.ne', Int.floor_intCast]

/-- **Closeness to a function of the boxes on separated sets.** -/
theorem markKernel_close {β : ℝ} {y : Fin 2 → Fin 3 → ℝ} (hy : y 0 ≠ y 1)
    (hlimit : ∀ k : ℕ, ∃ F : (Fin k → Space) → ℝ, ContinuousOn F {x | Function.Injective x} ∧
      TendstoLocallyUniformlyOn (fun (R : ℝ) (x : Fin k → Space) => scaledCorr β R fun i c => ⌊R * x i c⌋) F atTop
        {x | Function.Injective x}) (A : Finset (Fin 2)) (L j : ℕ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∃ c : Finset Site → ℝ, ∀ᶠ R : ℝ in atTop,
      ∀ S ⊆ window L R, S.card = j → Set.InjOn (boxOf m R) S → Separated η R (Finset.univ.image y) S →
        |markKernel β (bOf β R) (markSites y R) A S - c (S.image (boxOf m R))| ≤ δ := by
  classical
  choose F hFc hFlim using hlimit
  -- the distance of the marked points
  obtain ⟨k₀, hk₀⟩ : ∃ k, y 0 k ≠ y 1 k := Function.ne_iff.mp hy
  set η' : ℝ := min (η / 2) |y 0 k₀ - y 1 k₀| with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hk₀))
  have hyy : ∀ e e' : Fin 2, e ≠ e' → ∃ k, η' ≤ |y e k - y e' k| := fun e e' hne => by
    refine ⟨k₀, ?_⟩
    have h1 : η' ≤ |y 0 k₀ - y 1 k₀| := min_le_right _ _
    fin_cases e <;> fin_cases e'
    · exact absurd rfl hne
    · exact h1
    · simpa [abs_sub_comm] using h1
    · exact absurd rfl hne
  set M : ℝ := L + 1 + ∑ e, ∑ k, |y e k| with hM
  have hsum0 : 0 ≤ ∑ e, ∑ k, |y e k| := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hyM : ∀ e k, |y e k| ≤ M := fun e k => by
    have h1 := Finset.single_le_sum (f := fun k => |y e k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (f := fun e => ∑ k, |y e k|) (fun e _ => Finset.sum_nonneg fun k _ => abs_nonneg _)
      (Finset.mem_univ e)
    have h3 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  set n : ℕ := A.card + j with hn
  set Kset := spread n M η' with hKset
  have hcomp : IsCompact Kset := isCompact_spread n M η'
  have hinj : Kset ⊆ {x | Function.Injective x} := spread_injective hη'0
  -- uniform continuity and uniform convergence on the compact set
  obtain ⟨ρ, hρ, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous ((hFc n).mono hinj)) (δ / 2) (by positivity)
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcomp).mp ((hFlim n).mono hinj)) (δ / 2) (by positivity)
  refine ⟨1 + ⌈4 / η⌉₊ + ⌈3 / ρ⌉₊, by omega, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmη : 1 / (m : ℝ) ≤ η / 4 := by
    have h1 : 4 / η ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 / η⌉₊ ≤ m))
    rw [div_le_iff₀ hη] at h1
    rw [div_le_div_iff₀ hm0 (by norm_num)]
    linarith
  have hmρ : 2 * (1 / (m : ℝ)) < ρ := by
    have h1 : 3 / ρ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈3 / ρ⌉₊ ≤ m))
    rw [div_le_iff₀ hρ] at h1
    rw [mul_one_div, div_lt_iff₀ hm0]
    linarith
  refine ⟨fun T => F (A.card + T.card) (markTuple y A fun i k => ((T.equivFin.symm i).1 k : ℝ) / m), ?_⟩
  have hcont' : ∀ t : ℕ, t = j → ∀ x ∈ spread (A.card + t) M η', ∀ x' ∈ spread (A.card + t) M η', dist x x' < ρ →
      dist (F (A.card + t) x) (F (A.card + t) x') < δ / 2 := by
    rintro t rfl
    exact hcont
  filter_upwards [hunif, eventually_gt_atTop 0] with R hR hR0 S hSΛ hScard hSinj hSsep
  have hunif' : ∀ t : ℕ, t = j → ∀ x ∈ spread (A.card + t) M η',
      dist (F (A.card + t) x) (scaledCorr β R fun i c => ⌊R * x i c⌋) < δ / 2 := by
    rintro t rfl
    exact hR
  set T := S.image (boxOf m R) with hT
  have hTcard : T.card = j := by rw [hT, Finset.card_image_of_injOn hSinj, hScard]
  -- the site of `S` in each box
  have hex : ∀ i : Fin T.card, ∃ s ∈ S, boxOf m R s = (T.equivFin.symm i).1 := fun i =>
    Finset.mem_image.mp (T.equivFin.symm i).2
  choose z hzS hzbox using hex
  have hzinj : Function.Injective z := fun i i' h => by
    have h1 : (T.equivFin.symm i).1 = (T.equivFin.symm i').1 := by rw [← hzbox, ← hzbox, h]
    exact T.equivFin.symm.injective (Subtype.ext h1)
  have hclose : ∀ i k, |(z i k : ℝ) / R - ((T.equivFin.symm i).1 k : ℝ) / m| ≤ 1 / m := fun i k => by
    rw [← hzbox i]
    obtain ⟨h1, h2⟩ := abs_box_sub_le (m := m) hR0 (z i) k
    have h3 : (z i k : ℝ) / R - (boxOf m R (z i) k : ℝ) / m = ((m : ℝ) * z i k / R - boxOf m R (z i) k) / m := by
      field_simp
    rw [h3, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right h2.le hm0.le
  have hzL : ∀ i k, |(z i k : ℝ) / R| ≤ L := fun i k => by
    obtain ⟨h1, h2⟩ := mem_window.mp (hSΛ (hzS i)) k
    rw [abs_le, le_div_iff₀ hR0, div_le_iff₀ hR0]
    constructor <;> linarith
  have hm1' : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm0]
    exact_mod_cast hm1
  -- both tuples lie in the compact set
  have hη'η : η' ≤ η / 2 := min_le_left _ _
  have hsepz : ∀ i i', i ≠ i' → ∃ k, η ≤ |(z i k : ℝ) / R - (z i' k : ℝ) / R| := fun i i' hne => by
    obtain ⟨k, hk⟩ := hSsep.1 _ (hzS i) _ (hzS i') fun h => hne (hzinj h)
    refine ⟨k, ?_⟩
    rw [← sub_div, abs_div, abs_of_pos hR0, le_div_iff₀ hR0]
    exact hk
  have hsepy : ∀ e i, ∃ k, η ≤ |(z i k : ℝ) / R - y e k| := fun e i => by
    obtain ⟨k, hk⟩ := hSsep.2 _ (hzS i) (y e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))
    refine ⟨k, ?_⟩
    have h1 : (z i k : ℝ) / R - y e k = ((z i k : ℝ) - R * y e k) / R := by
      field_simp
    rw [h1, abs_div, abs_of_pos hR0, le_div_iff₀ hR0]
    exact hk
  have hzK : markTuple y A (fun i k => (z i k : ℝ) / R) ∈ spread (A.card + T.card) M η' := by
    refine markTuple_mem_spread hyM (fun i k => (hzL i k).trans (by linarith)) hyy (fun e i => ?_) fun i i' hne => ?_
    · obtain ⟨k, hk⟩ := hsepy e i
      exact ⟨k, by linarith⟩
    · obtain ⟨k, hk⟩ := hsepz i i' hne
      exact ⟨k, by linarith⟩
  have hpK : markTuple y A (fun i k => ((T.equivFin.symm i).1 k : ℝ) / m) ∈ spread (A.card + T.card) M η' := by
    refine markTuple_mem_spread hyM (fun i k => ?_) hyy (fun e i => ?_) fun i i' hne => ?_
    · have h1 := abs_sub_abs_le_abs_sub (((T.equivFin.symm i).1 k : ℝ) / m) ((z i k : ℝ) / R)
      have h2 := hclose i k
      rw [abs_sub_comm] at h2
      linarith [hzL i k]
    · obtain ⟨k, hk⟩ := hsepy e i
      refine ⟨k, ?_⟩
      have h1 := abs_sub_abs_le_abs_sub ((z i k : ℝ) / R - y e k) (((T.equivFin.symm i).1 k : ℝ) / m - y e k)
      rw [sub_sub_sub_cancel_right] at h1
      linarith [hclose i k]
    · obtain ⟨k, hk⟩ := hsepz i i' hne
      refine ⟨k, ?_⟩
      have h1 : |(z i k : ℝ) / R - (z i' k : ℝ) / R| ≤ |((T.equivFin.symm i).1 k : ℝ) / m - ((T.equivFin.symm i').1 k : ℝ) / m|
          + (|(z i k : ℝ) / R - ((T.equivFin.symm i).1 k : ℝ) / m|
            + |(z i' k : ℝ) / R - ((T.equivFin.symm i').1 k : ℝ) / m|) := by
        have h2 : (z i k : ℝ) / R - (z i' k : ℝ) / R
            = (((T.equivFin.symm i).1 k : ℝ) / m - ((T.equivFin.symm i').1 k : ℝ) / m)
              + (((z i k : ℝ) / R - ((T.equivFin.symm i).1 k : ℝ) / m)
                - ((z i' k : ℝ) / R - ((T.equivFin.symm i').1 k : ℝ) / m)) := by ring
        rw [h2]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      have h3 := hclose i k
      have h4 := hclose i' k
      linarith
  have h5 := hunif' T.card hTcard _ hzK
  have hdist : dist (markTuple y A fun i k => (z i k : ℝ) / R) (markTuple y A fun i k => ((T.equivFin.symm i).1 k : ℝ) / m)
      < ρ := by
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i => ?_) hmρ
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [markTuple, Fin.append_left, dist_self]
      positivity
    · simp only [markTuple, Fin.append_right]
      rw [dist_eq_norm]
      exact norm_le_two_mul (by positivity) fun k => hclose a k
  have h6 := hcont' T.card hTcard _ hzK _ hpK hdist
  rw [markKernel_eq_scaledCorr y A S hR0 (hScard.trans hTcard.symm) z hzinj hzS]
  rw [Real.dist_eq, abs_sub_comm] at h5
  rw [Real.dist_eq] at h6
  exact (abs_sub_le _ _ _).trans (by linarith)

/-- The scaled pair function at two different marked points is bounded. -/
theorem exists_markPair_le {β : ℝ} (hβ : 0 ≤ β) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) {y : Fin 2 → Fin 3 → ℝ} (hy : y 0 ≠ y 1) :
    ∃ C₀ : ℝ, ∀ R : ℝ, 1 ≤ R → pairKernel β (bOf β R) (markSites y R 0) (markSites y R 1) ≤ C₀ := by
  obtain ⟨q, C, hq0, -, hC, hker⟩ := exists_pairKernel_le hβ hpair hratio
  obtain ⟨k₀, hk₀⟩ : ∃ k, y 0 k ≠ y 1 k := Function.ne_iff.mp hy
  set d : ℝ := |y 0 k₀ - y 1 k₀| with hd
  have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hk₀)
  refine ⟨C * (1 + d ^ (-q)), fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  refine (hker R hR _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC.le)
  refine Real.rpow_le_rpow_of_nonpos hd0 ?_ (by linarith)
  rw [le_div_iff₀ hR0]
  have h1 : |((markSites y R 0 k₀ : ℤ) : ℝ) - markSites y R 1 k₀| ≤ ‖markSites y R 0 - markSites y R 1‖ := by
    have h2 := norm_le_pi_norm (markSites y R 0 - markSites y R 1) k₀
    rw [Int.norm_eq_abs, Pi.sub_apply] at h2
    push_cast at h2
    exact h2
  have h3 : d * R = |R * y 0 k₀ - R * y 1 k₀| := by rw [← mul_sub, abs_mul, abs_of_pos hR0, hd, mul_comm]
  have h4 : |R * y 0 k₀ - R * y 1 k₀| ≤ |((markSites y R 0 k₀ : ℤ) : ℝ) - markSites y R 1 k₀| + 1 := by
    have h5 := Int.floor_le (R * y 0 k₀)
    have h6 := Int.lt_floor_add_one (R * y 0 k₀)
    have h7 := Int.floor_le (R * y 1 k₀)
    have h8 := Int.lt_floor_add_one (R * y 1 k₀)
    simp only [markSites]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le ((⌊R * y 0 k₀⌋ : ℝ) - ⌊R * y 1 k₀⌋)]
    · linarith [le_abs_self ((⌊R * y 0 k₀⌋ : ℝ) - ⌊R * y 1 k₀⌋)]
  linarith

/-- **The zero-field kernels are close to step kernels**, for some exponent the same for all windows. -/
theorem stepApprox_markKernel {β Δ e K : ℝ} (hA : CriticalBounds β e K) (hpair : PairAverageBound (stateCorr β))
    (hratio : AverageRatioBound (stateCorr β)) (hmom : ZeroFieldMoments (stateCorr β) Δ) {y : Fin 2 → Fin 3 → ℝ}
    (hy : y 0 ≠ y 1) (L : ℕ) (A : Finset (Fin 2)) :
    StepApprox L fun R S => markKernel β (bOf β R) (markSites y R) A S := by
  have hβ := hA.nonneg
  have hplus := hA.tendsto_plusMean
  obtain ⟨p, hp, hbounds⟩ := exists_kernelBounds hA hpair hratio
  obtain ⟨C₀, hC₀⟩ := exists_markPair_le hβ hpair hratio hy
  obtain ⟨C', hC', hker'⟩ := hbounds L (markSites y) _ hC₀ A
  exact stepApprox_of_limits hp (fun j η δ hη hδ =>
      markKernel_close hy (exists_scaledCorr_limit hβ hplus hpair hratio hmom) A L j hη hδ)
    (power_of_bounds hker') fun δ hδ => tail_of_bounds hp hC' hker' hδ

end RandomFieldIsing
