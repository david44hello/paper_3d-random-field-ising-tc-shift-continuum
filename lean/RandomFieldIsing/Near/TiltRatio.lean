-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.NearOdds
public import RandomFieldIsing.Lattice.Interpolate

/-!
# The conditional weight of a strong field on a cube

`B` is a cube inside the box `Λ`, and the spins of the set `T` around `Λ` are all plus or all minus.
The density `P(σ_B = + | T) / E(exp (t Z) | T)` changes between the two assignments of `T` by the factor
`exp (shellLog - tiltLog)`.  Here `tiltLog` is the logarithm of the ratio of the partition functions
with the field `a` on `B`.  It increases with the coupling.
-/

@[expose] public section

open MeasureTheory

namespace RandomFieldIsing

variable {β : ℝ}

theorem raise_zero_of_mem {B : Finset Site} (a : ℝ) {x : Site} (hx : x ∈ B) : raise 0 B a x = a := by
  simp [raise, hx]

theorem raise_zero_of_notMem {B : Finset Site} (a : ℝ) {x : Site} (hx : x ∉ B) : raise 0 B a x = 0 := by
  simp [raise, hx]

theorem raise_zero_nonneg (B : Finset Site) {a : ℝ} (ha : 0 ≤ a) (x : Site) : 0 ≤ raise 0 B a x := by
  by_cases hx : x ∈ B
  · rw [raise_zero_of_mem a hx]; exact ha
  · rw [raise_zero_of_notMem a hx]

/-- `log (Z(T+) / Z(T-))` on `Λ`, with the field `a` on `B`. -/
noncomputable def tiltLog (β : ℝ) (Λ B T : Finset Site) (a : ℝ) : ℝ :=
  Real.log (partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => raise 0 B a u + β * pinCount T u)
    - Real.log (partitionFn (fun u v : Λ => coupling β u v) fun u : Λ => raise 0 B a u - β * pinCount T u)

/-! ### The event that `B` is plus -/

/-- The weight of the configurations that are plus on `B`. -/
private theorem sum_weight_plus (β : ℝ) {Λ B : Finset Site} (hB : B ⊆ Λ) (h n : Site → ℝ)
    (hn : ∀ x, x ∉ B → h x = n x) :
    ∑ σ : Λ → Bool, weight (fun u v : Λ => coupling β u v) (fun u : Λ => h u) σ
        * agreeOn (B : Set Site) (fun _ => true) (extend Λ σ)
      = outerWeight (fun v : Λ => (v : Site) ∉ B) (fun u v : Λ => coupling β u v) (fun u : Λ => h u) (fun _ => true)
        * partitionFn (fun u v : (Λ \ B : Finset Site) => coupling β u v)
            fun u : (Λ \ B : Finset Site) => β * pinCount B u + n u := by
  classical
  have h1 : ∀ σ : Λ → Bool, weight (fun u v : Λ => coupling β u v) (fun u : Λ => h u) σ
        * agreeOn (B : Set Site) (fun _ => true) (extend Λ σ)
      = pinWeight (weight (fun u v : Λ => coupling β u v) fun u : Λ => h u) {v : Λ | ¬ (v : Site) ∉ B}
          (fun _ => true) σ := by
    intro σ
    by_cases h2 : ∀ x ∈ {v : Λ | ¬ (v : Site) ∉ B}, σ x = true
    · rw [pinWeight_of_agree _ h2, agreeOn_of_agree, mul_one]
      intro x hx
      have hx' : x ∈ Λ := hB hx
      simp only [extend, hx', dite_true]
      exact h2 ⟨x, hx'⟩ (not_not.mpr hx)
    · rw [pinWeight_of_not _ h2, agreeOn_of_not, mul_zero]
      intro h3
      refine h2 fun x hx => ?_
      have h4 := h3 x (not_not.mp hx)
      simpa only [extend, x.2, dite_true] using h4
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, sum_pinWeight_eq (fun u v : Λ => coupling β u v) (fun u : Λ => h u)
    (fun u v => coupling_comm β u v) (fun v : Λ => (v : Site) ∉ B)]
  congr 1
  let e : {v : Λ // (v : Site) ∉ B} ≃ (Λ \ B : Finset Site) :=
    { toFun := fun v => ⟨v, Finset.mem_sdiff.mpr ⟨v.1.2, v.2⟩⟩
      invFun := fun q => ⟨⟨q, (Finset.mem_sdiff.mp q.2).1⟩, (Finset.mem_sdiff.mp q.2).2⟩
      left_inv := fun v => rfl
      right_inv := fun q => rfl }
  refine partitionFn_relabel e _ _ _ _ (fun _ _ => rfl) fun u => ?_
  change h u + ∑ v : {v : Λ // ¬ (v : Site) ∉ B}, coupling β u v * spin true = β * pinCount B u + n u
  have h5 : ∑ v : {v : Λ // ¬ (v : Site) ∉ B}, coupling β u v * spin true
      = pull (fun u v : Λ => coupling β u v) (fun v : Λ => (v : Site) ∈ B) u := by
    have h6 : ∀ f : Λ → ℝ, ∑ v : {v : Λ // ¬ (v : Site) ∉ B}, f v = ∑ v : Λ, if (v : Site) ∈ B then f v else 0 := fun f => by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) f).symm
    rw [h6 fun v => coupling β u v * spin true, pull]
    exact Finset.sum_congr rfl fun v _ => by rw [show spin true = 1 by norm_num [spin], mul_one]
  rw [h5, pull_coupling β Λ (fun v => v ∈ B), Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB, hn u u.2,
    add_comm]
  rfl

/-- **The odds of the event that `B` is plus,** when `B` has a field `a`. -/
theorem log_plus_sub_log_plus (β : ℝ) {Λ B T : Finset Site} (hB : B ⊆ Λ) (hBT : ∀ x ∈ B, pinCount T x = 0) (a : ℝ) :
    Real.log (boxExpect β Λ (fun x => raise 0 B a x + β * pinCount T x) (agreeOn B fun _ => true))
        - Real.log (boxExpect β Λ (fun x => raise 0 B a x - β * pinCount T x) (agreeOn B fun _ => true))
      = shellLog β (Λ \ B) B T - tiltLog β Λ B T a := by
  classical
  have hw : outerWeight (fun v : Λ => (v : Site) ∉ B) (fun u v : Λ => coupling β u v)
        (fun u : Λ => raise 0 B a u + β * pinCount T u) (fun _ => true)
      = outerWeight (fun v : Λ => (v : Site) ∉ B) (fun u v : Λ => coupling β u v)
        (fun u : Λ => raise 0 B a u - β * pinCount T u) (fun _ => true) := by
    unfold outerWeight
    congr 2
    refine Finset.sum_congr rfl fun u _ => ?_
    have h3 : pinCount T ((u : Λ) : Site) = 0 := hBT _ (not_not.mp u.2)
    simp only [h3, mul_zero, add_zero, sub_zero]
  have hp := sum_weight_plus β hB (fun x => raise 0 B a x + β * pinCount T x) (fun x => β * pinCount T x)
    fun x hx => by simp only [raise_zero_of_notMem a hx, zero_add]
  have hm := sum_weight_plus β hB (fun x => raise 0 B a x - β * pinCount T x) (fun x => -(β * pinCount T x))
    fun x hx => by simp only [raise_zero_of_notMem a hx, zero_sub]
  have e1 : (fun u : (Λ \ B : Finset Site) => β * pinCount B u + β * pinCount T u)
      = fun u : (Λ \ B : Finset Site) => β * (pinCount B u + pinCount T u) := funext fun u => by ring
  have e2 : (fun u : (Λ \ B : Finset Site) => β * pinCount B u + -(β * pinCount T u))
      = fun u : (Λ \ B : Finset Site) => β * (pinCount B u - pinCount T u) := funext fun u => by ring
  rw [e1] at hp
  rw [e2, ← hw] at hm
  have hZ1 := partitionFn_pos (fun u v : Λ => coupling β u v) fun u : Λ => raise 0 B a u + β * pinCount T u
  have hZ2 := partitionFn_pos (fun u v : Λ => coupling β u v) fun u : Λ => raise 0 B a u - β * pinCount T u
  have hY1 := partitionFn_pos (fun u v : (Λ \ B : Finset Site) => coupling β u v)
    fun u : (Λ \ B : Finset Site) => β * (pinCount B u + pinCount T u)
  have hY2 := partitionFn_pos (fun u v : (Λ \ B : Finset Site) => coupling β u v)
    fun u : (Λ \ B : Finset Site) => β * (pinCount B u - pinCount T u)
  have hW : 0 < outerWeight (fun v : Λ => (v : Site) ∉ B) (fun u v : Λ => coupling β u v)
      (fun u : Λ => raise 0 B a u + β * pinCount T u) (fun _ => true) := Real.exp_pos _
  rw [boxExpect, boxExpect, gibbsMean, gibbsMean, hp, hm, Real.log_div (mul_pos hW hY1).ne' hZ1.ne',
    Real.log_div (mul_pos hW hY2).ne' hZ2.ne', Real.log_mul hW.ne' hY1.ne', Real.log_mul hW.ne' hY2.ne', shellLog,
    tiltLog]
  ring

theorem tiltLog_zero (β : ℝ) (Λ B T : Finset Site) : tiltLog β Λ B T 0 = 0 := by
  have h0 : ∀ x, raise 0 B 0 x = 0 := fun x => by simp [raise]
  have h := partitionFn_neg (fun u v : Λ => coupling β u v) fun u : Λ => β * pinCount T u
  rw [tiltLog]
  simp only [h0, zero_add, zero_sub]
  rw [h, sub_self]

/-! ### The ratio with a field increases with the coupling -/

/-- Griffiths' inequality for a field of any sign: a field that is larger than its absolute value gives larger
correlations. -/
theorem gibbsMean_spinProd_le_of_abs {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (hJ : ∀ u v, 0 ≤ J u v) (g g' : V → ℝ) (hg : ∀ v, |g v| ≤ g' v) (e : V → ℕ) :
    gibbsMean J g (spinProd e) ≤ gibbsMean J g' (spinProd e) := by
  have hpart : ∀ x y s : ℝ, |x| ≤ y → |s| ≤ 1 → 0 ≤ y + x * s := fun x y s hxy hs => by
    have h1 : |x * s| ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) hs
    have h2 := (abs_le.mp h1).1
    linarith
  have hinv : ∀ σ : V → Bool, Function.Involutive fun (τ : V → Bool) v => σ v == τ v := by
    intro σ τ
    funext v
    change (σ v == (σ v == τ v)) = τ v
    cases σ v <;> cases τ v <;> rfl
  have hkey : 0 ≤ ∑ σ, ∑ ρ, weight J g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ) := by
    have hchange : ∀ σ : V → Bool,
        ∑ ρ, weight J g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ)
          = ∑ τ, (1 - spinProd e τ) * (weight (fun u v => J u v + J u v * (spin (τ u) * spin (τ v)))
              (fun v => g' v + g v * spin (τ v)) σ * spinProd e σ) := by
      intro σ
      rw [← Equiv.sum_comp (hinv σ).toPerm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change weight J g' σ * weight J g (fun v => σ v == τ v)
        * (spinProd e σ - spinProd e fun v => σ v == τ v) = _
      rw [weight_mul_weight_beq, spinProd_beq]
      ring
    simp only [hchange]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_nonneg (sub_nonneg.mpr (spinProd_le_one e τ))
      (sum_weight_mul_spinProd_nonneg _ (fun u v => hpart _ _ _ (abs_of_nonneg (hJ u v)).le ?_) _
        (fun v => hpart _ _ _ (hg v) (abs_spin _).le) e)
    rw [abs_mul, abs_spin, abs_spin, mul_one]
  have hexpand : ∑ σ, ∑ ρ, weight J g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ)
      = (∑ σ, weight J g' σ * spinProd e σ) * partitionFn J g
        - (∑ σ, weight J g σ * spinProd e σ) * partitionFn J g' := by
    have h1 : (∑ σ, weight J g' σ * spinProd e σ) * partitionFn J g
        = ∑ σ, ∑ ρ, weight J g' σ * spinProd e σ * weight J g ρ := by
      rw [partitionFn, Finset.sum_mul_sum]
    have h2 : (∑ σ, weight J g σ * spinProd e σ) * partitionFn J g'
        = ∑ σ, ∑ ρ, weight J g' σ * (weight J g ρ * spinProd e ρ) := by
      rw [mul_comm, partitionFn, Finset.sum_mul_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hexpand] at hkey
  unfold gibbsMean
  rw [div_le_div_iff₀ (partitionFn_pos J g) (partitionFn_pos J g')]
  linarith

/-- The derivative of `tiltLog` in the coupling is nonnegative. -/
private theorem exists_hasDerivAt_tiltLog (hβ : 0 ≤ β) (Λ B T : Finset Site) {a : ℝ} (ha : 0 ≤ a) :
    ∃ D : ℝ, HasDerivAt (fun t => tiltLog t Λ B T a) D β ∧ 0 ≤ D := by
  have hp := hasDerivAt_log_partitionFn (fun u v : Λ => bond u v) (fun u : Λ => raise 0 B a u)
    (fun v : Λ => pinCount T v) β
  have hm := hasDerivAt_log_partitionFn (fun u v : Λ => bond u v) (fun u : Λ => raise 0 B a u)
    (fun v : Λ => -pinCount T v) β
  simp only [mul_bond, mul_neg, ← sub_eq_add_neg] at hp hm
  refine ⟨_, hp.sub hm, ?_⟩
  have hle : ∀ v : Λ, |raise 0 B a v - β * pinCount T v| ≤ raise 0 B a v + β * pinCount T v := fun v => by
    have h1 := raise_zero_nonneg B ha v
    have h2 := mul_nonneg hβ (pinCount_nonneg T v)
    rw [abs_le]
    constructor <;> linarith
  have hpair : ∀ u v : Λ, gibbsMean (fun u v : Λ => coupling β u v)
        (fun v : Λ => raise 0 B a v - β * pinCount T v) (fun σ => spin (σ u) * spin (σ v))
      ≤ gibbsMean (fun u v : Λ => coupling β u v)
        (fun v : Λ => raise 0 B a v + β * pinCount T v) (fun σ => spin (σ u) * spin (σ v)) := fun u v => by
    have h := gibbsMean_spinProd_le_of_abs (fun u v : Λ => coupling β u v) (fun u v => coupling_nonneg hβ u v) _ _ hle
      (Pi.single u 1 + Pi.single v 1)
    have h1 : spinProd (Pi.single u 1 + Pi.single v 1 : Λ → ℕ) = fun σ => spin (σ u) * spin (σ v) := funext fun σ => by
      rw [spinProd_add, spinProd_single, spinProd_single]
    rwa [h1] at h
  have hone : ∀ v : Λ, 0 ≤ gibbsMean (fun u v : Λ => coupling β u v)
        (fun v : Λ => raise 0 B a v + β * pinCount T v) (fun σ => spin (σ v))
      + gibbsMean (fun u v : Λ => coupling β u v)
        (fun v : Λ => raise 0 B a v - β * pinCount T v) (fun σ => spin (σ v)) := fun v => by
    have h := gibbsMean_spinProd_le_of_abs (fun u v : Λ => coupling β u v) (fun u v => coupling_nonneg hβ u v)
      (fun v : Λ => -(raise 0 B a v - β * pinCount T v)) (fun v : Λ => raise 0 B a v + β * pinCount T v) (fun v => by rw [abs_neg]; exact hle v) (Pi.single v 1)
    have h1 : spinProd (Pi.single v 1 : Λ → ℕ) = fun σ => spin (σ v) := funext fun σ => spinProd_single v σ
    rw [h1] at h
    have h2 := spinMean_neg (fun u v : Λ => coupling β u v) (fun v : Λ => raise 0 B a v - β * pinCount T v) v
    rw [spinMean, spinMean] at h2
    linarith
  have h1 : ∑ u : Λ, ∑ v : Λ, bond u v * gibbsMean (fun u v : Λ => coupling β u v)
        (fun v : Λ => raise 0 B a v - β * pinCount T v) (fun σ => spin (σ u) * spin (σ v))
      ≤ ∑ u : Λ, ∑ v : Λ, bond u v * gibbsMean (fun u v : Λ => coupling β u v)
        (fun v : Λ => raise 0 B a v + β * pinCount T v) (fun σ => spin (σ u) * spin (σ v)) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpair u v) (bond_nonneg _ _)
  have h2 := Finset.sum_nonneg fun v (_ : v ∈ (Finset.univ : Finset Λ)) =>
    mul_nonneg (pinCount_nonneg T v) (hone v)
  simp only [mul_add, Finset.sum_add_distrib] at h2
  simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- The ratio with a nonnegative field on `B` increases with the coupling. -/
theorem tiltLog_mono {β₀ s : ℝ} (hβ : 0 ≤ β₀) (hs : 0 ≤ s) (Λ B T : Finset Site) {a : ℝ} (ha : 0 ≤ a) :
    tiltLog β₀ Λ B T a ≤ tiltLog (β₀ + s) Λ B T a := by
  have hstep : ∀ t ∈ Set.Icc 0 s, ∃ D : ℝ, HasDerivAt (fun t => tiltLog (β₀ + t) Λ B T a) D t ∧ 0 ≤ D := by
    intro t ht
    obtain ⟨D, hD, h0⟩ := exists_hasDerivAt_tiltLog (by linarith [ht.1] : 0 ≤ β₀ + t) Λ B T ha
    exact ⟨D, HasDerivAt.comp_const_add β₀ t hD, h0⟩
  have hbar := le_add_mul_of_barrier (ι := Unit) (f := fun _ t => -tiltLog (β₀ + t) Λ B T a)
    (f' := fun _ t => -deriv (fun t => tiltLog (β₀ + t) Λ B T a) t) (S := s) (D := fun _ => 0)
    (B := fun _ => -tiltLog (β₀ + 0) Λ B T a + 1)
    (fun _ t ht => by
      obtain ⟨D, hD, -⟩ := hstep t ht
      exact hD.differentiableAt.hasDerivAt.neg)
    (fun t ht _ _ => by
      obtain ⟨D, hD, h0⟩ := hstep t ht
      rw [hD.deriv]
      linarith)
    (fun _ => le_rfl) (fun _ => by linarith) s ⟨hs, le_rfl⟩ ()
  simp only [add_zero, zero_mul] at hbar
  linarith

/-! ### Translation -/

private theorem pinCount_shift {S S' : Finset Site} (z : Site) (h : ∀ y, y ∈ S ↔ y - z ∈ S') (x : Site) :
    pinCount S x = pinCount S' (x - z) := by
  unfold pinCount
  congr 1
  refine Finset.card_nbij' (fun y => y - z) (fun y => y + z) (fun y hy => ?_) (fun y hy => ?_)
    (fun y _ => sub_add_cancel y z) fun y _ => add_sub_cancel_right y z
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hy)
    exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
      ⟨mem_neighbours.mpr ((adjacent_sub x y z).mpr (mem_neighbours.mp h1)), (h y).mp h2⟩)
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hy)
    refine Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨mem_neighbours.mpr ?_, (h _).mpr (by rwa [add_sub_cancel_right])⟩)
    have h3 := mem_neighbours.mp h1
    rwa [← adjacent_sub x (y + z) z, add_sub_cancel_right]

private theorem partitionFn_shift (β : ℝ) {Λ Λ' : Finset Site} (z : Site) (h : ∀ y, y ∈ Λ ↔ y - z ∈ Λ') (k k' : Site → ℝ)
    (hk : ∀ y, k y = k' (y - z)) :
    partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => k u)
      = partitionFn (fun u v : Λ' => coupling β u v) fun u : Λ' => k' u := by
  let e : Λ ≃ Λ' :=
    { toFun := fun v => ⟨v - z, (h v).mp v.2⟩
      invFun := fun q => ⟨q + z, (h _).mpr (by rw [add_sub_cancel_right]; exact q.2)⟩
      left_inv := fun v => Subtype.ext (sub_add_cancel (v : Site) z)
      right_inv := fun q => Subtype.ext (add_sub_cancel_right (q : Site) z) }
  refine partitionFn_relabel e _ _ _ _ (fun u v => ?_) fun u => hk u
  change coupling β u v = coupling β ((u : Site) - z) ((v : Site) - z)
  unfold coupling
  exact if_congr (adjacent_sub (u : Site) v z).symm rfl rfl

theorem shellLog_shift (β : ℝ) {Λ Λ' S S' T T' : Finset Site} (z : Site) (hΛ : ∀ y, y ∈ Λ ↔ y - z ∈ Λ')
    (hS : ∀ y, y ∈ S ↔ y - z ∈ S') (hT : ∀ y, y ∈ T ↔ y - z ∈ T') : shellLog β Λ S T = shellLog β Λ' S' T' := by
  rw [shellLog, shellLog, partitionFn_shift β z hΛ (fun u => β * (pinCount S u + pinCount T u))
      (fun u => β * (pinCount S' u + pinCount T' u)) fun y => by rw [pinCount_shift z hS, pinCount_shift z hT],
    partitionFn_shift β z hΛ (fun u => β * (pinCount S u - pinCount T u))
      (fun u => β * (pinCount S' u - pinCount T' u)) fun y => by rw [pinCount_shift z hS, pinCount_shift z hT]]

theorem tiltLog_shift (β : ℝ) {Λ Λ' B B' T T' : Finset Site} (z : Site) (hΛ : ∀ y, y ∈ Λ ↔ y - z ∈ Λ')
    (hB : ∀ y, y ∈ B ↔ y - z ∈ B') (hT : ∀ y, y ∈ T ↔ y - z ∈ T') (a : ℝ) :
    tiltLog β Λ B T a = tiltLog β Λ' B' T' a := by
  have hr : ∀ y, raise 0 B a y = raise 0 B' a (y - z) := fun y => by
    by_cases hy : y ∈ B
    · rw [raise_zero_of_mem a hy, raise_zero_of_mem a ((hB y).mp hy)]
    · rw [raise_zero_of_notMem a hy, raise_zero_of_notMem a fun h => hy ((hB y).mpr h)]
  rw [tiltLog, tiltLog, partitionFn_shift β z hΛ (fun u => raise 0 B a u + β * pinCount T u)
      (fun u => raise 0 B' a u + β * pinCount T' u) fun y => by rw [hr, pinCount_shift z hT],
    partitionFn_shift β z hΛ (fun u => raise 0 B a u - β * pinCount T u)
      (fun u => raise 0 B' a u - β * pinCount T' u) fun y => by rw [hr, pinCount_shift z hT]]

/-! ### Conditioning on the sphere -/

/-- Given that all spins of the sphere of radius `R` have the value `b`, the inside is the box of radius `R - 1` in the
field of these spins. -/
theorem boxPin_sphere_eq (β : ℝ) (hβ : 0 ≤ β) {Λ : Finset Site} {z : Site} {R : ℕ} (hR : 1 ≤ R)
    (hΛ : closedCube z R ⊆ Λ) (g : Site → ℝ) (b : Bool) {G : (Site → Bool) → ℝ}
    (hG : DependsOn G ((closedCube z (R - 1) : Finset Site) : Set Site)) :
    boxPin β Λ g (sphere z R) (fun _ => b) G
      = boxExpect β (closedCube z (R - 1)) (fun x => g x + spin b * (β * pinCount (sphere z R) x)) G := by
  classical
  set I := closedCube z (R - 1) with hI
  set T := sphere z R with hT
  have hIΛ : I ⊆ Λ := (closedCube_mono z (Nat.sub_le R 1)).trans hΛ
  have hTΛ : T ⊆ Λ := fun x hx => hΛ (mem_closedCube.mpr (mem_sphere.mp hx).le)
  have hw := isSpinWeight_box hβ Λ g
  have hsub : (Subtype.val ⁻¹' (T : Set Site) : Set Λ) ⊆ {v : Λ | ¬ (v : Site) ∈ I} := fun v hv hvI => by
    have h1 := mem_sphere.mp hv
    have h2 := mem_closedCube.mp hvI
    rw [h1, Nat.cast_le] at h2
    omega
  have hinner : ∀ σ : Λ → Bool, (∀ x ∈ (Subtype.val ⁻¹' (T : Set Site) : Set Λ), σ x = b) →
      pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) {v : Λ | ¬ (v : Site) ∈ I} σ
        (fun σ => G (extend Λ σ))
        = boxExpect β I (fun x => g x + spin b * (β * pinCount T x)) G := by
    intro σ hσ
    rw [pinMean_eq_gibbsMean (fun u v : Λ => coupling β u v) (fun u v => coupling_comm β u v) (fun u : Λ => g u)
      (fun v : Λ => (v : Site) ∈ I) σ fun σ => G (extend Λ σ)]
    have hfield : inducedField (fun v : Λ => (v : Site) ∈ I) (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
        (fun v => σ v) = fun u : {v : Λ // (v : Site) ∈ I} => g u + spin b * (β * pinCount T u) := by
      funext u
      rw [inducedField]
      congr 1
      have h1 : ∀ v : {v : Λ // ¬ (v : Site) ∈ I}, coupling β u v * spin (σ v) = coupling β u v * spin b := fun v => by
        by_cases h2 : Adjacent (u : Site) v
        · have h3 : (v : Site) ∈ outerLayer I := Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨u, u.2, mem_neighbours.mpr h2⟩, v.2⟩
          rw [hσ v (mem_sphere.mpr (dist_of_mem_outerLayer hR h3))]
        · rw [coupling, if_neg h2, zero_mul, zero_mul]
      have h6 : ∀ f : Λ → ℝ, ∑ v : {v : Λ // ¬ (v : Site) ∈ I}, f v = ∑ v : Λ, if ¬ (v : Site) ∈ I then f v else 0 :=
        fun f => by
          rw [← Finset.sum_filter]
          exact (Finset.sum_subtype _ (by simp) f).symm
      rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.sum_mul, h6 fun v => coupling β u v, mul_comm]
      congr 1
      have h7 := pull_coupling β Λ (fun v => ¬ v ∈ I) u
      rw [pull] at h7
      rw [h7, pinCount]
      congr 3
      ext v
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨h8, -, h9⟩
        exact ⟨h8, mem_sphere.mpr (dist_of_mem_outerLayer hR (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨u, u.2, h8⟩, h9⟩))⟩
      · rintro ⟨h8, h9⟩
        exact ⟨h8, hTΛ h9, fun h10 => hsub (a := ⟨v, hTΛ h9⟩) h9 h10⟩
    rw [hfield, ← gibbsMean_inside_eq β hIΛ (fun x => g x + spin b * (β * pinCount T x)) G]
    congr 1
    funext ξ
    rw [dependsOn_extend hIΛ hG]
    congr 2
    funext q
    simp only [glue, q.2, dite_true]
  calc boxPin β Λ g T (fun _ => b) G
      = pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) (Subtype.val ⁻¹' (T : Set Site)) (fun _ => b)
          (fun σ => pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) {v : Λ | ¬ (v : Site) ∈ I} σ
            fun σ => G (extend Λ σ)) := (pinMean_tower hw hsub _ _).symm
    _ = pinMean (weight (fun u v : Λ => coupling β u v) fun u : Λ => g u) (Subtype.val ⁻¹' (T : Set Site)) (fun _ => b)
          (fun _ => boxExpect β I (fun x => g x + spin b * (β * pinCount T x)) G) :=
        pinMean_congr _ (fun _ _ => rfl) hinner
    _ = _ := pinMean_const hw _ _ _

end RandomFieldIsing
