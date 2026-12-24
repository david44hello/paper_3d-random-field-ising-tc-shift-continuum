-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Kernel.PairBound
public import RandomFieldIsing.Lattice.Directions
public import RandomFieldIsing.Lattice.PointConvergence

/-!
# The scaled correlations converge at distinct points

`scaledCorr β R z` is `b_R^k` times the correlation of the spins at the sites `z i`, `i < k`, without field.  The shift bound
and the convergence of the averages give a continuous limit at distinct points (`exists_scaledCorr_limit`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped SchwartzMap

namespace RandomFieldIsing

variable {β Δ : ℝ} {k : ℕ}

/-- The scaled correlation of the spins at the sites `z i`. -/
noncomputable def scaledCorr (β R : ℝ) {k : ℕ} (z : Fin k → Site) : ℝ :=
  bOf β R ^ k * stateExpect β (constField 0) fun σ => ∏ i, spin (σ (z i))

theorem scaledCorr_eq (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0)) (R : ℝ) (z : Fin k → Site) :
    scaledCorr β R z = bOf β R ^ k * stateCorr β k z := by
  rw [scaledCorr]
  congr 1
  exact tendsto_nhds_unique (tendsto_boxExpect_cube hβ hplus (fun _ => 0)
    (continuous_finsetProd _ fun i _ => continuous_spin_apply (z i))) (tendsto_boxCorr hβ z)

/-! ### Separated points -/

/-- If all scaled pair correlations are at most `D`, then the scaled mean of `n` spins is at most `(n D)^n`. -/
theorem listMean_separated {ι : Type*} [DecidableEq ι] (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (z : ι → Site) {b D : ℝ} (hb : 0 ≤ b) (hD : 1 ≤ D) (n : ℕ) : ∀ J : Finset ι, J.card = n →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → pairKernel β b (z i) (z j) ≤ D) → b ^ n * listMean β z J ≤ (n * D) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J hJ hsep
    rcases n with _ | n
    · rw [Finset.card_eq_zero.mp hJ]
      simp [listMean]
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    have hle := (listMean_nonneg_and_le hβ hplus z J).2 i hi
    rcases n with _ | n
    · have h1 : J.erase i = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi, hJ])
      rw [h1, Finset.sum_empty] at hle
      have h2 : b ^ (0 + 1) * listMean β z J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      exact h2.trans (by positivity)
    have hnD : (1 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) * D := by
      have : (1 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hterm : ∀ j ∈ J.erase i, b ^ (n + 1 + 1) * (stateCorr β 2 ![z i, z j] * listMean β z ((J.erase i).erase j))
        ≤ D * (((n + 1 + 1 : ℕ) : ℝ) * D) ^ n := by
      intro j hj
      have hjJ := Finset.mem_of_mem_erase hj
      have hcard : ((J.erase i).erase j).card = n := by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, hJ]
        omega
      have h1 := ih n (by omega) ((J.erase i).erase j) hcard fun a ha c hc hac =>
        hsep a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)) c
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)) hac
      have h2 := hsep i hi j hjJ (Finset.ne_of_mem_erase hj).symm
      have h3 := (listMean_nonneg_and_le hβ hplus z ((J.erase i).erase j)).1
      have h4 : ((n : ℝ) * D) ^ n ≤ (((n + 1 + 1 : ℕ) : ℝ) * D) ^ n := by
        refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by linarith)) n
        push_cast
        linarith
      calc b ^ (n + 1 + 1) * (stateCorr β 2 ![z i, z j] * listMean β z ((J.erase i).erase j))
          = pairKernel β b (z i) (z j) * (b ^ n * listMean β z ((J.erase i).erase j)) := by rw [pairKernel]; ring
        _ ≤ D * (((n + 1 + 1 : ℕ) : ℝ) * D) ^ n :=
            mul_le_mul h2 (h1.trans h4) (mul_nonneg (pow_nonneg hb _) h3) (by linarith)
    calc b ^ (n + 1 + 1) * listMean β z J
        ≤ ∑ j ∈ J.erase i, b ^ (n + 1 + 1) * (stateCorr β 2 ![z i, z j] * listMean β z ((J.erase i).erase j)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hle (pow_nonneg hb _)
      _ ≤ ∑ _j ∈ J.erase i, D * (((n + 1 + 1 : ℕ) : ℝ) * D) ^ n := Finset.sum_le_sum hterm
      _ = ((n + 1 : ℕ) : ℝ) * (D * (((n + 1 + 1 : ℕ) : ℝ) * D) ^ n) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hi, hJ, nsmul_eq_mul]
          rfl
      _ ≤ (((n + 1 + 1 : ℕ) : ℝ) * D) * (((n + 1 + 1 : ℕ) : ℝ) * D) ^ n := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (by positivity)
          push_cast
          linarith
      _ = (((n + 1 + 1 : ℕ) : ℝ) * D) ^ (n + 1) := by rw [pow_succ']
      _ ≤ (((n + 1 + 1 : ℕ) : ℝ) * D) ^ (n + 1 + 1) := pow_le_pow_right₀ hnD (by omega)

/-- The mean of two groups of spins whose sites all have distances of order `R` is bounded on the scale `b_R`. -/
theorem exists_doubled_bound (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hpair : PairAverageBound (stateCorr β)) (hratio : AverageRatioBound (stateCorr β)) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ (I : Finset (Fin k)) (u w : Fin k → Site),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ * R ≤ ‖u i - u j‖) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ * R ≤ ‖w i - w j‖) →
      (∀ i ∈ I, ∀ j ∈ I, δ * R ≤ ‖u i - w j‖) →
      bOf β R ^ (2 * I.card) *
        stateExpect β (constField 0) (fun σ => (∏ i ∈ I, spin (σ (u i))) * ∏ i ∈ I, spin (σ (w i))) ≤ K := by
  obtain ⟨q, C, hq0, -, hC, hker⟩ := exists_pairKernel_le hβ hpair hratio
  set D : ℝ := max 1 (C * (1 + δ ^ (-q))) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨(2 * k * D + 1) ^ (2 * k), by positivity, fun R hR I u w hu hw huw => ?_⟩
  have hR0 : 0 < R := by linarith
  have hfar : ∀ x y : Site, δ * R ≤ ‖x - y‖ → pairKernel β (bOf β R) x y ≤ D := fun x y hxy => by
    refine (hker R hR x y).trans (le_trans ?_ (le_max_right _ _))
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC.le
    refine Real.rpow_le_rpow_of_nonpos hδ ?_ (by linarith)
    rw [le_div_iff₀ hR0]
    linarith
  have hcard : (I.disjSum I).card = 2 * I.card := by rw [Finset.card_disjSum, two_mul]
  have h := listMean_separated hβ hplus (Sum.elim u w : Fin k ⊕ Fin k → Site) (bOf_nonneg β hR0.le) hD1 (2 * I.card)
    (I.disjSum I) hcard (by
      rintro (i | i) hi (j | j) hj hij
      · exact hfar _ _ (hu i (Finset.inl_mem_disjSum.mp hi) j (Finset.inl_mem_disjSum.mp hj) fun h => hij (by rw [h]))
      · exact hfar _ _ (huw i (Finset.inl_mem_disjSum.mp hi) j (Finset.inr_mem_disjSum.mp hj))
      · have h1 := huw j (Finset.inl_mem_disjSum.mp hj) i (Finset.inr_mem_disjSum.mp hi)
        rw [norm_sub_rev] at h1
        exact hfar _ _ h1
      · exact hfar _ _ (hw i (Finset.inr_mem_disjSum.mp hi) j (Finset.inr_mem_disjSum.mp hj) fun h => hij (by rw [h])))
  have hprod : listMean β (Sum.elim u w : Fin k ⊕ Fin k → Site) (I.disjSum I)
      = stateExpect β (constField 0) fun σ => (∏ i ∈ I, spin (σ (u i))) * ∏ i ∈ I, spin (σ (w i)) := by
    rw [listMean, stateExpect]
    congr 1
    funext σ
    rw [Finset.prod_disjSum]
    rfl
  rw [hprod] at h
  refine h.trans ?_
  have hle : I.card ≤ k := (Finset.card_le_univ I).trans (Fintype.card_fin k).le
  have hle' : ((2 * I.card : ℕ) : ℝ) * D ≤ 2 * k * D + 1 := by
    push_cast
    have : (I.card : ℝ) ≤ k := by exact_mod_cast hle
    nlinarith
  calc (((2 * I.card : ℕ) : ℝ) * D) ^ (2 * I.card) ≤ (2 * k * D + 1) ^ (2 * I.card) :=
        pow_le_pow_left₀ (by positivity) hle' _
    _ ≤ (2 * k * D + 1) ^ (2 * k) := pow_le_pow_right₀ (by
        have : 0 ≤ 2 * (k : ℝ) * D := by positivity
        linarith) (by omega)

/-! ### The shift bound -/

theorem dependsOn_prod_spin (I : Finset (Fin k)) (u : Fin k → Site) {A : Set Site}
    (h : ∀ i ∈ I, u i ∈ A) : DependsOn (fun σ : Site → Bool => ∏ i ∈ I, spin (σ (u i))) A :=
  fun σ τ hστ => Finset.prod_congr rfl fun i hi => by rw [hστ (u i) (h i hi)]

/-- The shift bound for two groups of sites on the two sides of a slab.  The plane of the reflection
passes through the site `p`.  All sites have mutual distances at least `δ R`, the first group has height
at most `height p - δ R`, the second one at least `height p + 2 n + δ R`. -/
theorem shift_of_gap (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hpair : PairAverageBound (stateCorr β)) (hratio : AverageRatioBound (stateCorr β)) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ (D : Finset (Fin 3)), D.Nonempty → D.card ≤ 2 →
      ∀ (B : Finset (Fin k)) (z : Fin k → Site) (p : Site) (n : ℕ),
        (∀ i j, i ≠ j → δ * R ≤ ‖z i - z j‖) →
        (∀ i, i ∉ B → (height D (z i) : ℝ) + δ * R ≤ height D p) →
        (∀ i ∈ B, (height D p : ℝ) + 2 * n + δ * R ≤ height D (z i)) →
        ∀ m : ℕ, |scaledCorr β R (shiftGroup B D m z)
          - scaledCorr β R z| ≤ K * (m / (n + 1)) := by
  obtain ⟨K, hK, hdouble⟩ := exists_doubled_bound hβ hplus hpair hratio k hδ
  refine ⟨K, hK, fun R hR D hne hD B z p n hsep hlow hhigh m => ?_⟩
  have hR0 : 0 < R := by linarith
  have hδR : 0 < δ * R := by positivity
  obtain ⟨θ, v, hθ⟩ := exists_direction hβ hplus hne hD
  have hinv := (hθ.shift 0).involutive
  have hv : (0 : ℤ) ≤ height D v ∧ height D v ≤ 2 := by
    have h1 : height D v = D.card := by
      rw [height, Finset.sum_congr rfl fun c hc => by rw [hθ.step c, if_pos hc]]
      simp
    rw [h1]
    exact ⟨by positivity, by exact_mod_cast hD⟩
  have hnv : height D (n • v) = n * height D v := by
    simp [height, Finset.mul_sum]
  -- the two groups, seen from the plane
  let a : Fin k → Site := fun i => θ (z i - p)
  let b : Fin k → Site := fun i => z i - p - n • v
  let F : (Site → Bool) → ℝ := fun σ => ∏ i ∈ Bᶜ, spin (σ (a i))
  let G : (Site → Bool) → ℝ := fun σ => ∏ i ∈ B, spin (σ (b i))
  have ha : ∀ i ∈ Bᶜ, δ * R ≤ (height D (a i) : ℝ) := fun i hi => by
    have h1 := hlow i (Finset.mem_compl.mp hi)
    simp only [a, hθ.height_reflect, height_sub]
    push_cast
    linarith
  have hb : ∀ i ∈ B, δ * R ≤ (height D (b i) : ℝ) := fun i hi => by
    have h1 := hhigh i hi
    have h2 : (height D v : ℝ) ≤ 2 := by exact_mod_cast hv.2
    have h3 : (n : ℝ) * height D v ≤ n * 2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    simp only [b, height_sub, hnv]
    push_cast
    linarith
  have hFdep : DependsOn F {x | 0 ≤ height D x} := dependsOn_prod_spin _ _ fun i hi => by
    have h1 : (0 : ℝ) ≤ height D (a i) := hδR.le.trans (ha i hi)
    exact_mod_cast h1
  have hGdep : DependsOn G {x | 0 ≤ height D x} := dependsOn_prod_spin _ _ fun i hi => by
    have h1 : (0 : ℝ) ≤ height D (b i) := hδR.le.trans (hb i hi)
    exact_mod_cast h1
  have hFc : Continuous F := continuous_finsetProd _ fun i _ => continuous_spin_apply _
  have hGc : Continuous G := continuous_finsetProd _ fun i _ => continuous_spin_apply _
  -- the reflected form gives the moments
  have hmoment : ∀ l : ℕ, shiftForm β 0 θ v F G (n + l)
      = stateExpect β (constField 0)
          fun σ => ∏ i, spin (σ (shiftGroup B D l z i)) := fun l => by
    have hcont : Continuous fun σ : Site → Bool => ∏ i, spin (σ (shiftGroup B D l z i)) :=
      continuous_finsetProd _ fun i _ => continuous_spin_apply _
    rw [stateExpect_translate hβ hplus 0 p hcont, shiftForm]
    congr 1
    funext σ
    rw [← Finset.prod_compl_mul_prod B]
    have hlv : ∀ c, (l • v) c = if c ∈ D then (l : ℤ) else 0 := fun c => by
      rw [Pi.smul_apply, hθ.step c]
      split_ifs <;> simp
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have h1 : θ (a i) = shiftGroup B D l z i - p := by
        simp only [a, hinv (z i - p)]
        funext c
        simp [shiftGroup, Finset.mem_compl.mp hi]
      change spin (σ (θ (a i))) = _
      rw [h1]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have h1 : b i + (n + l) • v = shiftGroup B D l z i - p := by
        funext c
        have h2 := hlv c
        simp only [b, add_smul, Pi.add_apply, Pi.sub_apply, shiftGroup, hi, true_and, h2]
        ring
      change spin (σ (b i + (n + l) • v)) = _
      rw [h1]
  have hzero : shiftGroup B D ((0 : ℕ) : ℤ) z = z := by
    funext i c
    simp [shiftGroup]
  -- the two norms are moments of doubled lists
  have hnorm : ∀ (I : Finset (Fin k)) (x : Fin k → Site),
      (∀ i ∈ I, δ * R ≤ (height D (x i) : ℝ)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ * R ≤ ‖x i - x j‖) →
      bOf β R ^ (2 * I.card) *
        shiftForm β 0 θ v (fun σ => ∏ i ∈ I, spin (σ (x i)))
          (fun σ => ∏ i ∈ I, spin (σ (x i))) 0 ≤ K := by
    intro I x hx hxx
    rw [IsShiftReflection.shiftForm_zero]
    refine hdouble R hR I (fun i => θ (x i)) x (fun i hi j hj hij => ?_) hxx fun i hi j hj => ?_
    · exact (hxx i hi j hj hij).trans (hθ.le_norm _ _)
    · have h1 := abs_height_le hD (θ (x i) - x j)
      rw [height_sub, hθ.height_reflect] at h1
      push_cast at h1
      have h2 := (abs_le.mp h1).1
      have h3 := hx i hi
      have h4 := hx j hj
      linarith
  have hFnorm := hnorm Bᶜ a ha fun i _ j _ hij => by
    refine (hsep i j hij).trans (le_trans (le_of_eq ?_) (hθ.le_norm (z i - p) (z j - p)))
    rw [sub_sub_sub_cancel_right]
  have hGnorm := hnorm B b hb fun i _ j _ hij => by
    refine (hsep i j hij).trans (le_of_eq ?_)
    simp only [b, sub_sub_sub_cancel_right]
  -- the shift bound
  have key := (hθ.shift 0).abs_sub_le hβ hplus hFdep hFc hGdep hGc n m
  have h0 := hmoment 0
  rw [add_zero, hzero] at h0
  rw [h0, hmoment m] at key
  set X := shiftForm β 0 θ v F F 0
  set Y := shiftForm β 0 θ v G G 0
  set s := bOf β R
  have hs : 0 ≤ s := bOf_nonneg β hR0.le
  have hcard : (Finset.univ : Finset (Fin k)).card = Bᶜ.card + B.card := by
    rw [Finset.card_compl, Finset.card_univ]
    have := Finset.card_le_univ B
    omega
  have hroot : ∀ (j : ℕ) (x : ℝ), s ^ (2 * j) * x ≤ K → s ^ j * √x ≤ √K := fun j x hx => by
    have h1 : s ^ j * √x = √(s ^ (2 * j) * x) := by
      rw [Real.sqrt_mul (by positivity), mul_comm 2 j, pow_mul, Real.sqrt_sq (by positivity)]
    rw [h1]
    exact Real.sqrt_le_sqrt hx
  have hmn : (0 : ℝ) ≤ m / (n + 1) := by positivity
  have hstate : ∀ z' : Fin k → Site, scaledCorr β R z'
      = s ^ (Finset.univ : Finset (Fin k)).card * stateExpect β (constField 0)
          fun σ => ∏ i, spin (σ (z' i)) := fun z' => by
    rw [scaledCorr, Finset.card_univ, Fintype.card_fin]
  rw [hstate, hstate, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
  calc s ^ (Finset.univ : Finset (Fin k)).card * |_|
      ≤ s ^ (Finset.univ : Finset (Fin k)).card * (m / (n + 1) * √X * √Y) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (s ^ Bᶜ.card * √X) * (s ^ B.card * √Y) * (m / (n + 1)) := by rw [hcard, pow_add]; ring
    _ ≤ √K * √K * (m / (n + 1)) := mul_le_mul_of_nonneg_right
        (mul_le_mul (hroot _ _ hFnorm) (hroot _ _ hGnorm) (by positivity) (Real.sqrt_nonneg _)) hmn
    _ = K * (m / (n + 1)) := by rw [Real.mul_self_sqrt hK]

theorem moment_shift (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hpair : PairAverageBound (stateCorr β)) (hratio : AverageRatioBound (stateCorr β)) (y : Fin k → Fin 3 → ℝ)
    (hy : Function.Injective y) (D : Finset (Fin 3)) (hne : D.Nonempty) (hD : D.card ≤ 2) (a : ℝ)
    (ha : ∀ i, ∑ c ∈ D, y i c ≠ a) :
    ShiftBound (fun R z => scaledCorr β R z) y D a := by
  set q : Fin k → ℝ := fun i => ∑ c ∈ D, y i c
  obtain ⟨γ, hγ, hγq⟩ := exists_pos_le (fun i => |q i - a|) fun i => abs_pos.mpr (sub_ne_zero.mpr (ha i))
  obtain ⟨δ, hδ, hδy⟩ := exists_pos_le (fun p : {p : Fin k × Fin k // p.1 ≠ p.2} =>
    ‖y p.1.1 - y p.1.2‖) fun p => norm_pos_iff.mpr (sub_ne_zero.mpr (hy.ne p.2))
  set d : ℝ := min (γ / 8) (δ / 2) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨K, hK, hshift⟩ := shift_of_gap hβ hplus hpair hratio k hd0
  obtain ⟨c₀, hc₀⟩ := hne
  refine ⟨K * (8 / γ) + 1, min (γ / 8) (δ / 4), max 1 (8 / γ), by positivity,
    lt_min (by positivity) (by positivity), by positivity, fun R hR z hz m _ => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hRγ : 1 ≤ γ / 8 * R := by
    have h1 := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hγ] at h1
    linarith
  have hη1 : min (γ / 8) (δ / 4) * R ≤ γ / 8 * R :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le
  have hη2 : min (γ / 8) (δ / 4) * R ≤ δ / 4 * R :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le
  have hd1 : d * R ≤ γ / 8 * R := mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le
  have hd2 : d * R ≤ δ / 2 * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le
  -- the heights of the sites
  have hheight : ∀ i, |(height D (z i) : ℝ) - R * q i| ≤ γ / 4 * R := fun i => by
    have h1 : (height D (z i) : ℝ) - R * q i = ∑ c ∈ D, ((z i c : ℝ) - R * y i c) := by
      simp only [height, q, Finset.sum_sub_distrib, Finset.mul_sum]
      push_cast
      rfl
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul D _ (γ / 8 * R)
      fun c _ => (hz i c).trans hη1).trans ?_)
    rw [nsmul_eq_mul]
    have h2 : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
    have h3 : 0 ≤ γ / 8 * R := by positivity
    nlinarith
  -- the plane and the number of steps
  set H : ℤ := ⌊(a - γ / 4) * R⌋
  let p : Site := Pi.single c₀ H
  have hp : height D p = H := by
    simp only [height, p]
    rw [Finset.sum_eq_single c₀ (fun c _ hc => Pi.single_eq_of_ne hc _) fun h => absurd hc₀ h,
      Pi.single_eq_same]
  have hH1 : (H : ℝ) ≤ (a - γ / 4) * R := Int.floor_le _
  have hH2 : (a - γ / 4) * R < H + 1 := Int.lt_floor_add_one _
  set n : ℕ := ⌊γ / 8 * R⌋₊
  have hn1 : (n : ℝ) ≤ γ / 8 * R := Nat.floor_le (by positivity)
  have hn2 : γ / 8 * R < n + 1 := Nat.lt_floor_add_one _
  have key := hshift R hR1 D ⟨c₀, hc₀⟩ hD (beyond y D a) z p n (fun i j hij => ?_) (fun i hi => ?_)
    (fun i hi => ?_) m
  · refine key.trans ?_
    have h1 : (m : ℝ) / (n + 1) ≤ 8 / γ * (m / R) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : γ * R ≤ 8 * (n + 1) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : (0 : ℝ) ≤ m / R := by positivity
    calc K * (m / (n + 1)) ≤ K * (8 / γ * (m / R)) := mul_le_mul_of_nonneg_left h1 hK
      _ ≤ (K * (8 / γ) + 1) * (m / R) := by rw [add_mul, mul_assoc]; linarith
  · -- distances
    have h1 : δ ≤ ‖y i - y j‖ := hδy ⟨(i, j), hij⟩
    obtain ⟨c, hc⟩ : ∃ c, δ ≤ |y i c - y j c| := by
      by_contra hno
      push Not at hno
      exact absurd h1 (not_le.mpr ((pi_norm_lt_iff hδ).mpr fun c => hno c))
    have h2 : |(z i c : ℝ) - z j c| ≤ ‖z i - z j‖ := by
      have h3 := norm_le_pi_norm (z i - z j) c
      rw [Int.norm_eq_abs, Pi.sub_apply] at h3
      push_cast at h3
      exact h3
    have h4 := abs_le.mp ((hz i c).trans hη2)
    have h5 := abs_le.mp ((hz j c).trans hη2)
    have h6 : R * |y i c - y j c| ≤ |(z i c : ℝ) - z j c| + δ / 2 * R := by
      rw [← abs_of_pos hR0, ← abs_mul, abs_of_pos hR0]
      have h7 : R * (y i c - y j c) = ((z i c : ℝ) - z j c)
          - (((z i c : ℝ) - R * y i c) - ((z j c : ℝ) - R * y j c)) := by ring
      rw [h7]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    have h8 : R * δ ≤ R * |y i c - y j c| := mul_le_mul_of_nonneg_left hc hR0.le
    linarith
  · -- the group on this side
    have h1 : q i < a := lt_of_le_of_ne (not_lt.mp fun h => hi (by simpa [beyond] using h)) (ha i)
    have h2 : q i ≤ a - γ := by
      have h3 := hγq i
      rw [abs_of_neg (by linarith)] at h3
      linarith
    have h4 := (abs_le.mp (hheight i)).2
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR0.le]
  · -- the group beyond the plane
    have h1 : a < q i := by simpa [beyond] using hi
    have h2 : a + γ ≤ q i := by
      have h3 := hγq i
      rw [abs_of_pos (by linarith)] at h3
      linarith
    have h4 := (abs_le.mp (hheight i)).1
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR0.le]

/-! ### The limits -/

theorem scaledCorr_average (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hmom : ZeroFieldMoments (stateCorr β) Δ) (f : Fin k → 𝓢(Space, ℝ)) :
    ∃ L : ℝ, Tendsto (fun R : ℝ => (∑' z : Fin k → Site, (∏ i, f i (scaled R (z i))) * scaledCorr β R z) / R ^ (3 * k))
      atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := hmom.moments k f
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : 0 < R := by linarith
  have h1 : ∀ z : Fin k → Site, (∏ i, f i (scaled R (z i))) * scaledCorr β R z
      = bOf β R ^ k * ((∏ i, f i (scaled R (z i))) * stateCorr β k z) := fun z => by
    rw [scaledCorr_eq hβ hplus]
    ring
  simp_rw [h1]
  rw [tsum_mul_left, latticeMoment, bOf, bScale, div_pow, pow_mul, inv_pow]
  field_simp

/-- **The scaled correlations converge locally uniformly at distinct points**, to a continuous function. -/
theorem exists_scaledCorr_limit (hβ : 0 ≤ β) (hplus : Tendsto (plusMean β) atTop (𝓝 0))
    (hpair : PairAverageBound (stateCorr β)) (hratio : AverageRatioBound (stateCorr β))
    (hmom : ZeroFieldMoments (stateCorr β) Δ) (k : ℕ) :
    ∃ S : (Fin k → Space) → ℝ, ContinuousOn S {x | Function.Injective x} ∧
      TendstoLocallyUniformlyOn (fun (R : ℝ) (x : Fin k → Space) => scaledCorr β R fun i c => ⌊R * x i c⌋) S atTop
        {x | Function.Injective x} :=
  exists_point_limit (T := fun R (z : Fin k → Site) => scaledCorr β R z)
    ⟨moment_shift hβ hplus hpair hratio, scaledCorr_average hβ hplus hmom⟩

end RandomFieldIsing
