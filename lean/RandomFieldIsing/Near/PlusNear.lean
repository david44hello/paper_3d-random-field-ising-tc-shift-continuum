-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.BoxPair
public import RandomFieldIsing.Near.ProfileSums
public import RandomFieldIsing.Near.ShellRatio
public import RandomFieldIsing.Weak.BlockRestore

/-!
# Plus boundary conditions slightly below the critical temperature

Section 3 of the paper, (18) and (19).  `β₀` is the critical coupling, `s ≥ 0` and `s χ_M` is small.
-/

@[expose] public section

namespace RandomFieldIsing

variable {β : ℝ}

/-! ### Means in a nonnegative field that vanishes near the site -/

/-- The mean in a nonnegative field grows with the box. -/
theorem boxMean_mono_set (hβ : 0 ≤ β) {Λ Λ' : Finset Site} (hΛ : Λ ⊆ Λ') {g : Site → ℝ} (hg : ∀ y, 0 ≤ g y) {x : Site}
    (hx : x ∈ Λ) : boxMean β Λ g x ≤ boxMean β Λ' g x := by
  let p : Λ' → Prop := fun v => (v : Site) ∈ Λ
  let cut : Λ' → Λ' → ℝ := fun u v => if p u ∧ p v then coupling β u v else 0
  let k : Λ' → ℝ := fun v => if p v then g v else 0
  have hcut0 : ∀ u v, 0 ≤ cut u v := fun u v => by
    simp only [cut]; split_ifs
    · exact coupling_nonneg hβ _ _
    · exact le_rfl
  have hcutle : ∀ u v, cut u v ≤ coupling β u v := fun u v => by
    simp only [cut]; split_ifs
    · exact le_rfl
    · exact coupling_nonneg hβ _ _
  have hcutsymm : ∀ u v, cut u v = cut v u := fun u v => by
    simp only [cut, and_comm (a := p u), coupling_comm β u v]
  let e : {v : Λ' // p v} ≃ Λ :=
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun w => ⟨⟨w.1, hΛ w.2⟩, w.2⟩
      left_inv := fun v => rfl
      right_inv := fun w => rfl }
  have hinside : ∀ η, inducedField p cut k η = fun u : {v // p v} => g u := by
    intro η
    funext u
    have h1 : ∑ v : {v // ¬ p v}, cut u v * spin (η v) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp only [cut, v.2, and_false, if_false, zero_mul]
    rw [inducedField, h1, add_zero]
    simp only [k, u.2, if_true]
  have hsmall : spinMean (fun u v : {v // p v} => cut u v) (fun u => g u) ⟨⟨x, hΛ hx⟩, hx⟩ = boxMean β Λ g x := by
    rw [boxMean_of_mem β g hx]
    refine spinMean_relabel e _ _ _ (fun u : Λ => g u) (fun u v => ?_) (fun _ => rfl) _
    simp only [cut, u.2, v.2, and_self, if_true]
    rfl
  calc boxMean β Λ g x ≤ spinMean cut k ⟨x, hΛ hx⟩ :=
        le_spinMean_of_conditional p cut hcutsymm k ⟨⟨x, hΛ hx⟩, hx⟩ _ fun η => by rw [hinside, hsmall]
    _ ≤ boxMean β Λ' g x := by
        rw [boxMean_of_mem β g (hΛ hx)]
        have h := gibbsMean_spinProd_mono cut (fun u v : Λ' => coupling β u v) hcut0 hcutle k (fun u : Λ' => g u)
          (fun v => by simp only [k]; split_ifs <;> [exact hg v; exact le_rfl])
          (fun v => by simp only [k]; split_ifs <;> [exact le_rfl; exact hg v]) (Pi.single ⟨x, hΛ hx⟩ 1)
        have h1 : spinProd (Pi.single (⟨x, hΛ hx⟩ : Λ') 1) = fun σ => spin (σ ⟨x, hΛ hx⟩) :=
          funext fun σ => spinProd_single _ σ
        rwa [h1] at h

/-- In a nonnegative field that vanishes at distances below `l` from `x` the mean of `σ_x` is at most the mean in the
centre of a cube of radius `l` with plus boundary. -/
theorem boxMean_le_plusMean (hβ : 0 ≤ β) {Λ : Finset Site} {g : Site → ℝ} (hg : ∀ y, 0 ≤ g y) {x : Site}
    (hx : x ∈ Λ) {l : ℕ} (hl : ∀ y ∈ openCube x l, g y = 0) : boxMean β Λ g x ≤ plusMean β l := by
  classical
  refine (boxMean_mono_set hβ (Finset.subset_union_left (s₂ := openCube x l)) hg hx).trans ?_
  have hx' : x ∈ Λ ∪ openCube x l := Finset.mem_union_left _ hx
  have h1 := abs_boxMean_sub_le dingSongSunComparison hβ (Λ ∪ openCube x l) x l Finset.subset_union_right g
    (fun y => -g y) fun y hy => by rw [hl y hy, neg_zero]
  have h2 : boxMean β (Λ ∪ openCube x l) (fun y => -g y) x = -boxMean β (Λ ∪ openCube x l) g x := by
    rw [boxMean_of_mem β _ hx', boxMean_of_mem β _ hx']
    exact spinMean_neg (fun u v : ↥(Λ ∪ openCube x l) => coupling β u v) (fun u => g u) ⟨x, hx'⟩
  rw [h2] at h1
  linarith [le_abs_self (boxMean β (Λ ∪ openCube x l) g x - -boxMean β (Λ ∪ openCube x l) g x)]

variable {β₀ e K : ℝ}

/-! ### Comparison of the averages -/

/-- The profile at a radius that is not much smaller. -/
theorem CriticalBounds.sqrt_avg_le_mul (hA : CriticalBounds β₀ e K) {k l q : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hq : 1 ≤ q)
    (h : k ≤ q * l) : √(avg β₀ l) ≤ K * q * √(avg β₀ k) := by
  have hK := hA.K_pos hA.nonneg
  rcases le_total l k with h1 | h1
  · exact hA.sqrt_avg_le hl h1 h
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hAk := avg_pos hA.nonneg hk
    calc √(avg β₀ l) ≤ √(K ^ 2 * avg β₀ k) := Real.sqrt_le_sqrt ((hA.avg_le hA.nonneg hk h1).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [hA.one_le]) hAk.le))
      _ = K * 1 * √(avg β₀ k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK.le, mul_one]
      _ ≤ _ := by gcongr

/-- The average is at most a constant times the pair function at any distance up to the radius. -/
theorem CriticalBounds.avg_le_pair (hA : CriticalBounds β₀ e K) {r : ℕ} (hr : 1 ≤ r) {x : Site} (hx : ‖x‖ ≤ r) :
    avg β₀ r ≤ (K ^ 2 + K * avg β₀ 1) * stateCorr β₀ 2 ![0, x] := by
  have hK := hA.K_pos hA.nonneg
  have hA1 := avg_pos hA.nonneg le_rfl
  have hG := stateCorr_nonneg hA.nonneg ![0, x]
  obtain ⟨j, hj⟩ := exists_nat_dist x 0
  rw [dist_zero_right] at hj
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · have hx0 : x = 0 := by rw [h0, Nat.cast_zero] at hj; exact norm_eq_zero.mp hj
    subst hx0
    rw [pair_self hA.nonneg, mul_one]
    nlinarith [hA.avg_le hA.nonneg le_rfl hr, sq_nonneg K]
  · have hjr : j ≤ r := by rw [hj] at hx; exact_mod_cast hx
    have h1 := hA.avg_le hA.nonneg h0 hjr
    have h2 := mul_le_mul_of_nonneg_left (hA.le_pair x j h0 hj) hK.le
    nlinarith [mul_nonneg (mul_nonneg hK.le hA1.le) hG]

theorem CriticalBounds.one_le_sqrt_avg_one (hA : CriticalBounds β₀ e K) : 1 ≤ √(avg β₀ 1) := by
  rw [Real.one_le_sqrt]
  have h := one_le_chi hA.nonneg 1
  rw [chi_eq β₀ le_rfl] at h
  simpa using h

theorem spinMean_coupling_le_one {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (g : V → ℝ) (x : V) :
    spinMean J g x ≤ 1 :=
  (le_abs_self _).trans (abs_gibbsMean_le J g _ 1 fun σ => by rw [abs_spin])

/-- A site and its neighbours have nearly the same distance from `z`. -/
theorem dist_le_dist_add_one {x y z : Site} (h : Adjacent x y) : dist y z ≤ dist x z + 1 := by
  linarith [dist_triangle y x z, dist_le_one_of_adjacent h]

/-- A sum over the neighbours. -/
private theorem sum_bond_mul_le {Λ : Finset Site} (u : Site) {f : Λ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : Λ, Adjacent u v → f v ≤ c) : ∑ v : Λ, bond u v * f v ≤ 6 * c := by
  calc ∑ v : Λ, bond u v * f v ≤ ∑ v : Λ, bond u v * c := Finset.sum_le_sum fun v _ => by
        unfold bond
        split_ifs with h1
        · exact mul_le_mul_of_nonneg_left (h v h1) zero_le_one
        · rw [zero_mul, zero_mul]
    _ = (∑ v : Λ, bond u v) * c := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_bond_le Λ u) hc

theorem mem_openCube_of_dist {x y : Site} {r : ℕ} (h : dist y x < r) : y ∈ openCube x r := by
  refine mem_openCube.mpr fun i => ?_
  have h1 := (dist_le_pi_dist y x i).trans_lt h
  rw [Int.dist_eq, abs_lt] at h1
  obtain ⟨h2, h3⟩ := h1
  constructor
  · have h4 : ((x i - r : ℤ) : ℝ) < y i := by push_cast; linarith
    exact_mod_cast h4
  · have h4 : (y i : ℝ) < ((x i + r : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4

/-- The mean of a spin in terms of the profile, if the field vanishes at distances below `l`. -/
theorem boxMean_le_profile (hA : CriticalBounds β₀ e K) (hβ : 0 ≤ β) {C : ℝ} (hC : 1 ≤ C) {b : ℕ}
    (hall : ∀ i : ℕ, 1 ≤ i → i ≤ b → plusMean β i ≤ C * √(avg β₀ i)) {Λ : Finset Site} {g : Site → ℝ}
    (hg : ∀ y, 0 ≤ g y) {x : Site} (hx : x ∈ Λ) {l : ℕ} (hlb : l ≤ b) (hl : ∀ y ∈ openCube x l, g y = 0) :
    boxMean β Λ g x ≤ C * √(avg β₀ (max 1 l)) := by
  refine (boxMean_le_plusMean hβ hg hx hl).trans ?_
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h
    rw [plusMean_zero, Nat.max_eq_left zero_le_one]
    exact one_le_mul_of_one_le_of_one_le hC hA.one_le_sqrt_avg_one
  · rw [Nat.max_eq_right h]
    exact hall l h hlb

/-! ### The plus boundary -/

/-- The number of neighbours outside `Λ`. -/
noncomputable def outCount (Λ : Finset Site) (v : Site) : ℝ := ((neighbours v \ Λ).card : ℝ)

theorem boundaryField_one (β : ℝ) (Λ : Finset Site) (v : Site) :
    boundaryField β Λ (fun _ => 1) v = β * outCount Λ v := by
  rw [boundaryField, outCount, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem outCount_nonneg (Λ : Finset Site) (v : Site) : 0 ≤ outCount Λ v := Nat.cast_nonneg _

theorem outCount_le (Λ : Finset Site) (v : Site) : outCount Λ v ≤ 6 := by
  unfold outCount
  exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (card_neighbours_le v)

theorem plusMean_eq (β : ℝ) (r : ℕ) :
    plusMean β r = boxMean β (openCube 0 r) (fun v => β * outCount (openCube 0 r) v) 0 := by
  rw [plusMean]
  congr 1
  exact funext fun v => boundaryField_one β _ v

/-- The derivative in the coupling of a mean, when the field is the coupling times a nonnegative function. -/
private theorem exists_hasDerivAt_boxMean (hβ : 0 ≤ β) (Λ : Finset Site) (n : Site → ℝ) (hn : ∀ v, 0 ≤ n v) (o : Λ) :
    ∃ D : ℝ, HasDerivAt (fun t => boxMean t Λ (fun v => t * n v) o) D β ∧
      D ≤ ∑ v : Λ, boxPair β Λ o v * (∑ u : Λ, bond v u * boxMean β Λ (fun v => β * n v) u + n v) := by
  have h := hasDerivAt_gibbsMean_coupling (fun u v : Λ => bond u v) (fun _ => 0) (fun v : Λ => n v)
    (fun σ => spin (σ o)) β
  simp only [mul_bond, zero_add] at h
  have hfun : (fun t => boxMean t Λ (fun v => t * n v) o)
      = fun t => gibbsMean (fun u v : Λ => coupling t u v) (fun v : Λ => t * n v) fun σ => spin (σ o) :=
    funext fun t => boxMean_of_mem t _ o.2
  rw [hfun]
  refine ⟨_, h, ?_⟩
  have hm : ∀ u : Λ, boxMean β Λ (fun v => β * n v) u
      = spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) u := fun u => boxMean_of_mem β _ u.2
  simp only [hm]
  have h0 : ∀ v : Λ, 0 ≤ β * n v := fun v => mul_nonneg hβ (hn v)
  have h1 : ∀ u v : Λ, bond u v * (gibbsMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v)
          (fun σ => spin (σ o) * (spin (σ u) * spin (σ v)))
        - gibbsMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) (fun σ => spin (σ o))
          * gibbsMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) fun σ => spin (σ u) * spin (σ v))
      ≤ boxPair β Λ o v * (bond v u * spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) u)
        + boxPair β Λ o u * (bond u v * spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) v) := by
    intro u v
    refine (mul_le_mul_of_nonneg_left (gibbsMean_triple_sub_le (fun u v : Λ => coupling β u v)
      (fun u v => coupling_comm β u v) (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ u v)
      (fun v : Λ => β * n v) h0 o u v) (bond_nonneg u v)).trans (le_of_eq ?_)
    rw [bond_comm v u]
    unfold boxPair
    ring
  have h2 : ∀ v : Λ, n v * (gibbsMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v)
          (fun σ => spin (σ o) * spin (σ v))
        - gibbsMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) (fun σ => spin (σ o))
          * gibbsMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) fun σ => spin (σ v))
      ≤ boxPair β Λ o v * n v := fun v => by
    rw [mul_comm (boxPair β Λ o v)]
    exact mul_le_mul_of_nonneg_left (spin_cov_le (fun u v : Λ => coupling β u v) (fun u v => coupling_comm β u v)
      (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ u v) (fun v : Λ => β * n v) o v) (hn v)
  have h3 := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset Λ)) =>
    Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset Λ)) => h1 u v
  have h4 := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset Λ)) => h2 v
  simp only [Finset.sum_add_distrib] at h3
  rw [Finset.sum_comm (f := fun u v : Λ => boxPair β Λ o v
    * (bond v u * spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) u))] at h3
  have h5 : ∑ v : Λ, boxPair β Λ o v * (∑ u : Λ, bond v u
        * spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) u + n v)
      = ∑ v : Λ, ∑ u : Λ, boxPair β Λ o v * (bond v u
          * spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * n v) u) + ∑ v : Λ, boxPair β Λ o v * n v := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [h5]
  linarith

/-- The factor of the pair function in the derivative of the mean in the centre. -/
private theorem centre_factor_le (hA : CriticalBounds β₀ e K) (hβ : 0 ≤ β) {r : ℕ} (hr : 1 ≤ r)
    (hall : ∀ i : ℕ, 1 ≤ i → i ≤ r → plusMean β i ≤ (K + 1) * √(avg β₀ i)) (v : openCube 0 r) :
    ∑ u : openCube 0 r, bond v u * boxMean β (openCube 0 r) (fun v => β * outCount (openCube 0 r) v) u
        + outCount (openCube 0 r) v
      ≤ (18 * K * (K + 1) + 6) * √(avg β₀ (max 1 (r - ⌊‖(v : Site)‖⌋₊))) := by
  have hK := hA.K_pos hA.nonneg
  obtain ⟨j, hj⟩ := exists_nat_dist (v : Site) 0
  have hjr : j < r := by
    have h1 := dist_lt_of_mem_openCube v.2
    rw [hj] at h1
    exact_mod_cast h1
  rw [← dist_zero_right, hj, Nat.floor_natCast]
  have hmean : ∀ u : openCube 0 r, Adjacent (v : Site) u →
      boxMean β (openCube 0 r) (fun v => β * outCount (openCube 0 r) v) u
        ≤ (K + 1) * (K * (3 : ℕ) * √(avg β₀ (max 1 (r - j)))) := by
    intro u hu
    obtain ⟨i, hi⟩ := exists_nat_dist (u : Site) 0
    have hir : i < r := by
      have h1 := dist_lt_of_mem_openCube u.2
      rw [hi] at h1
      exact_mod_cast h1
    have hij : i ≤ j + 1 := by
      have h1 := dist_le_dist_add_one (z := 0) hu
      rw [hi, hj] at h1
      exact_mod_cast h1
    refine (boxMean_le_profile hA hβ (by linarith) hall (fun y => mul_nonneg hβ (outCount_nonneg _ y)) u.2
      (l := r - 1 - i) (by omega) fun y hy => ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · have h1 := dist_lt_of_mem_openCube hy
      have h2 : neighbours y \ openCube 0 r = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr fun w hw => by
        refine mem_openCube_of_dist ?_
        have h3 := dist_le_dist_add_one (z := 0) (mem_neighbours.mp hw)
        have h4 := dist_triangle y u 0
        have h5 : ((r - 1 - i : ℕ) : ℝ) = r - 1 - i := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hr, Nat.cast_one]
        rw [h5] at h1
        rw [hi] at h4
        linarith
      rw [outCount, h2, Finset.card_empty, Nat.cast_zero, mul_zero]
    · exact hA.sqrt_avg_le_mul (le_max_left _ _) (le_max_left _ _) (by norm_num) (by omega)
  have h6 := sum_bond_mul_le (v : Site) (by positivity) hmean
  have h7 : outCount (openCube 0 r) v ≤ 6 * √(avg β₀ (max 1 (r - j))) := by
    rcases Finset.eq_empty_or_nonempty (neighbours (v : Site) \ openCube 0 r) with h | ⟨w, hw⟩
    · rw [outCount, h, Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨h8, h9⟩ := Finset.mem_sdiff.mp hw
      have h10 := dist_le_dist_add_one (z := 0) (mem_neighbours.mp h8)
      have h11 : r ≤ j + 1 := by
        by_contra h12
        refine h9 (mem_openCube_of_dist (h10.trans_lt ?_))
        rw [hj]
        exact_mod_cast not_le.mp h12
      rw [show max 1 (r - j) = 1 by omega]
      linarith [outCount_le (openCube 0 r) (v : Site), hA.one_le_sqrt_avg_one]
  push_cast at h6
  linarith

/-- The derivative of the mean in the centre, as long as all means obey the barrier. -/
private theorem exists_hasDerivAt_plusMean (hA : CriticalBounds β₀ e K) (hβ : 0 ≤ β) {r : ℕ} (hr : 1 ≤ r)
    (hall : ∀ i : ℕ, 1 ≤ i → i ≤ r → plusMean β i ≤ (K + 1) * √(avg β₀ i)) {C₄ C₅ : ℝ}
    (hpair : ∀ v : openCube 0 r, boxPair β (openCube 0 r) ⟨0, self_mem_openCube 0 hr⟩ v ≤ C₄ * stateCorr β₀ 2 ![0, v])
    (hC₄ : 0 ≤ C₄) (h₅ : ∑ x ∈ cube r, √(avg β₀ (max 1 (r - ⌊‖x‖⌋₊))) * stateCorr β₀ 2 ![0, x]
      ≤ C₅ * (chi β₀ r * √(avg β₀ r))) :
    ∃ D : ℝ, HasDerivAt (fun t => plusMean t r) D β ∧
      D ≤ C₄ * (18 * K * (K + 1) + 6) * C₅ * chi β₀ r * √(avg β₀ r) := by
  have hK := hA.K_pos hA.nonneg
  obtain ⟨D, hD, hle⟩ := exists_hasDerivAt_boxMean hβ (openCube 0 r) (outCount (openCube 0 r)) (outCount_nonneg _)
    ⟨0, self_mem_openCube 0 hr⟩
  have hfun : (fun t => plusMean t r)
      = fun t => boxMean t (openCube 0 r) (fun v => t * outCount (openCube 0 r) v) 0 :=
    funext fun t => plusMean_eq t r
  rw [hfun]
  refine ⟨D, hD, hle.trans ?_⟩
  have hW : 0 ≤ 18 * K * (K + 1) + 6 := by positivity
  calc _ ≤ ∑ v : openCube 0 r, C₄ * (18 * K * (K + 1) + 6)
          * (√(avg β₀ (max 1 (r - ⌊‖(v : Site)‖⌋₊))) * stateCorr β₀ 2 ![0, (v : Site)]) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have h1 := centre_factor_le hA hβ hr hall v
        have h2 := boxPair_nonneg hβ (openCube 0 r) ⟨0, self_mem_openCube 0 hr⟩ v
        have h3 := stateCorr_nonneg hA.nonneg ![0, (v : Site)]
        calc _ ≤ boxPair β (openCube 0 r) ⟨0, self_mem_openCube 0 hr⟩ v
              * ((18 * K * (K + 1) + 6) * √(avg β₀ (max 1 (r - ⌊‖(v : Site)‖⌋₊)))) := mul_le_mul_of_nonneg_left h1 h2
          _ ≤ C₄ * stateCorr β₀ 2 ![0, (v : Site)]
              * ((18 * K * (K + 1) + 6) * √(avg β₀ (max 1 (r - ⌊‖(v : Site)‖⌋₊)))) :=
              mul_le_mul_of_nonneg_right (hpair v) (mul_nonneg hW (Real.sqrt_nonneg _))
          _ = _ := by ring
    _ = C₄ * (18 * K * (K + 1) + 6) * ∑ x ∈ openCube 0 r,
          √(avg β₀ (max 1 (r - ⌊‖x‖⌋₊))) * stateCorr β₀ 2 ![0, x] := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_coe_sort (openCube 0 r) fun x => √(avg β₀ (max 1 (r - ⌊‖x‖⌋₊))) * stateCorr β₀ 2 ![0, x]
    _ ≤ C₄ * (18 * K * (K + 1) + 6) * (C₅ * (chi β₀ r * √(avg β₀ r))) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h₅) (mul_nonneg hC₄ hW)
        exact Finset.sum_le_sum_of_subset_of_nonneg (openCube_subset_cube le_rfl) fun x _ _ =>
          mul_nonneg (Real.sqrt_nonneg _) (stateCorr_nonneg hA.nonneg _)
    _ = _ := by ring

/-- The mean of the central spin of a cube of radius `r ≤ M` with plus boundary. -/
theorem exists_plusMean_near (hA : CriticalBounds β₀ e K) : ∃ C lam : ℝ, 1 ≤ C ∧ 0 < lam ∧ ∀ (M : ℕ) (s : ℝ), 1 ≤ M →
    0 ≤ s → s * chi β₀ M ≤ lam → ∀ r : ℕ, 1 ≤ r → r ≤ M → plusMean (β₀ + s) r ≤ C * √(avg β₀ r) := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hA1 := avg_pos hβ le_rfl
  obtain ⟨C₂, lam₂, hC₂, hlam₂, h₂⟩ := exists_boxPair_near hA
  obtain ⟨C₅, hC₅, h₅⟩ := exists_sum_profile_mul_pair_le hA
  obtain ⟨C₄, hC₄⟩ : ∃ C₄ : ℝ, C₄ = 1 + C₂ * lam₂ * (K ^ 2 + K * avg β₀ 1) := ⟨_, rfl⟩
  have hC₄0 : 0 ≤ C₄ := by rw [hC₄]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = C₄ * (18 * K * (K + 1) + 6) * C₅ := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁, hC₄]; positivity
  refine ⟨K + 1, min lam₂ (1 / (2 * C₁)), by linarith, lt_min hlam₂ (by positivity), fun M s hM hs hsM r hr hrM => ?_⟩
  have hsM₂ := hsM.trans (min_le_left _ _)
  have hroom : ∀ i : ℕ, i ≤ M → ∀ t : ℝ, 0 ≤ t → t ≤ s → C₁ * chi β₀ i * √(avg β₀ i) * t ≤ 1 / 2 * √(avg β₀ i) := by
    intro i hi t ht hts
    have h1 : t * chi β₀ i ≤ 1 / (2 * C₁) := (mul_le_mul hts (chi_mono hβ hi)
      (zero_le_one.trans (one_le_chi hβ i)) hs).trans (hsM.trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hC₁0.le
    have h3 : C₁ * (1 / (2 * C₁)) = 1 / 2 := by field_simp
    rw [h3] at h2
    calc C₁ * chi β₀ i * √(avg β₀ i) * t = C₁ * (t * chi β₀ i) * √(avg β₀ i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  -- the derivative for all radii up to `M`
  have hder : ∀ i : ℕ, 1 ≤ i → i ≤ M → ∀ t ∈ Set.Icc 0 s,
      (∀ k : ℕ, 1 ≤ k → k ≤ M → plusMean (β₀ + t) k ≤ (K + 1) * √(avg β₀ k)) →
      deriv (fun t => plusMean (β₀ + t) i) t ≤ C₁ * chi β₀ i * √(avg β₀ i) := by
    intro i hi hiM t ht hall
    have hβt : 0 ≤ β₀ + t := by linarith [ht.1]
    have hv : ∀ v : openCube 0 i, boxPair (β₀ + t) (openCube 0 i) ⟨0, self_mem_openCube 0 hi⟩ v
        ≤ C₄ * stateCorr β₀ 2 ![0, v] := fun v => by
      have h1 : t * chi β₀ i ≤ lam₂ := (mul_le_mul ht.2 (chi_mono hβ hiM)
        (zero_le_one.trans (one_le_chi hβ i)) hs).trans hsM₂
      have h2 := h₂ i t hi ht.1 h1 0 (openCube 0 i)
        (fun y hy => mem_closedCube.mpr (dist_lt_of_mem_openCube hy).le) 0 (self_mem_openCube 0 hi) v v.2
      have h3 : boxExpect (β₀ + t) (openCube 0 i) (fun _ => 0) (fun σ => spin (σ 0) * spin (σ v))
          = boxPair (β₀ + t) (openCube 0 i) ⟨0, self_mem_openCube 0 hi⟩ v := by
        simp only [boxExpect, boxPair, extend, v.2, self_mem_openCube 0 hi, dite_true, Subtype.coe_eta]
      rw [h3] at h2
      have h4 : ‖(v : Site)‖ ≤ i := by
        rw [← dist_zero_right]
        exact (dist_lt_of_mem_openCube v.2).le
      have h5 := hA.avg_le_pair hi h4
      have h6 := avg_pos hβ hi
      calc _ ≤ _ := h2
        _ ≤ stateCorr β₀ 2 ![0, (v : Site)] + C₂ * lam₂ * ((K ^ 2 + K * avg β₀ 1) * stateCorr β₀ 2 ![0, (v : Site)]) :=
            add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₂.le) h5 h6.le (by positivity))
        _ = _ := by rw [hC₄]; ring
    obtain ⟨D, hD, hDle⟩ := exists_hasDerivAt_plusMean hA hβt hi (fun k hk hki => hall k hk (hki.trans hiM)) hv hC₄0
      (h₅ i hi)
    rw [(HasDerivAt.comp_const_add β₀ t hD).deriv, hC₁]
    exact hDle
  have hdiff : ∀ i : ℕ, 1 ≤ i → ∀ t ∈ Set.Icc 0 s,
      HasDerivAt (fun t => plusMean (β₀ + t) i) (deriv (fun t => plusMean (β₀ + t) i) t) t := by
    intro i hi t ht
    obtain ⟨D, hD, -⟩ := exists_hasDerivAt_boxMean (by linarith [ht.1] : 0 ≤ β₀ + t) (openCube 0 i)
      (outCount (openCube 0 i)) (outCount_nonneg _) ⟨0, self_mem_openCube 0 hi⟩
    have hfun : (fun t => plusMean t i)
        = fun t => boxMean t (openCube 0 i) (fun v => t * outCount (openCube 0 i) v) 0 :=
      funext fun t => plusMean_eq t i
    have hD' : HasDerivAt (fun t => plusMean t i) D (β₀ + t) := by rw [hfun]; exact hD
    exact (HasDerivAt.comp_const_add β₀ t hD').differentiableAt.hasDerivAt
  have hbar := le_add_mul_of_barrier (ι := Finset.Icc 1 M) (f := fun i t => plusMean (β₀ + t) i)
    (f' := fun i t => deriv (fun t => plusMean (β₀ + t) i) t) (S := s)
    (D := fun i => C₁ * chi β₀ i * √(avg β₀ i)) (B := fun i => (K + 1) * √(avg β₀ i))
    (fun i t ht => hdiff i (Finset.mem_Icc.mp i.2).1 t ht)
    (fun t ht hall i => hder i (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 t ht
      fun k hk hkM => hall ⟨k, Finset.mem_Icc.mpr ⟨hk, hkM⟩⟩)
    (fun i => mul_nonneg (mul_nonneg hC₁0.le (zero_le_one.trans (one_le_chi hβ i))) (Real.sqrt_nonneg _))
    (fun i => ?_) s ⟨hs, le_rfl⟩ ⟨r, Finset.mem_Icc.mpr ⟨hr, hrM⟩⟩
  · simp only [add_zero] at hbar
    have h1 := hroom r hrM s hs le_rfl
    have h2 := hA.plus_le r hr
    have h3 := Real.sqrt_nonneg (avg β₀ r)
    linarith
  · obtain ⟨h4, h5⟩ := Finset.mem_Icc.mp i.2
    simp only [add_zero]
    have h1 := hroom i h5 s hs le_rfl
    have h2 := hA.plus_le i h4
    have h3 := Real.sqrt_pos.mpr (avg_pos hβ h4)
    linarith

/-! ### The ratio of a shell -/

/-- Turning a nonnegative field `h₂` changes a mean at most by twice the mean in the field `h₂` alone. -/
private theorem spinMean_turn_sub_le {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u)
    (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v) (h₁ h₂ : V → ℝ) (h₂0 : ∀ v, 0 ≤ h₂ v) (z : V) :
    spinMean J (fun v => h₁ v + h₂ v) z - spinMean J (fun v => h₁ v - h₂ v) z ≤ 2 * spinMean J h₂ z := by
  have h := dingSongSunComparison V J hJ hJ' hJ0 h₁ h₂ h₂0 z
  rw [spinMean_neg] at h
  linarith

private theorem spinMean_turn_add_le {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u)
    (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v) (h₁ h₂ : V → ℝ) (h₁0 : ∀ v, 0 ≤ h₁ v) (z : V) :
    spinMean J (fun v => h₁ v + h₂ v) z + spinMean J (fun v => h₁ v - h₂ v) z ≤ 2 * spinMean J h₁ z := by
  have h := spinMean_turn_sub_le J hJ hJ' hJ0 h₂ h₁ h₁0 z
  have h1 : (fun v => h₂ v + h₁ v) = fun v => h₁ v + h₂ v := funext fun v => add_comm _ _
  have h2 : (fun v => h₂ v - h₁ v) = fun v => -(h₁ v - h₂ v) := funext fun v => by ring
  rw [h1, h2, spinMean_neg] at h
  linarith

theorem pinCount_nonneg (S : Finset Site) (v : Site) : 0 ≤ pinCount S v := Nat.cast_nonneg _

theorem pinCount_le (S : Finset Site) (v : Site) : pinCount S v ≤ 6 := by
  unfold pinCount
  exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (card_neighbours_le v)

/-- The derivative of the logarithm of the ratio in the coupling. -/
private theorem exists_hasDerivAt_shellLog (hβ : 0 ≤ β) (Λ S₁ S₂ : Finset Site) :
    ∃ D : ℝ, HasDerivAt (fun t => shellLog t Λ S₁ S₂) D β ∧
      D ≤ 2 * ∑ u : Λ, boxMean β Λ (fun v => β * pinCount S₁ v) u
            * ∑ v : Λ, bond u v * boxMean β Λ (fun v => β * pinCount S₂ v) v
          + 2 * ∑ v : Λ, pinCount S₁ v * boxMean β Λ (fun v => β * pinCount S₂ v) v
          + 2 * ∑ v : Λ, pinCount S₂ v * boxMean β Λ (fun v => β * pinCount S₁ v) v := by
  have hp := hasDerivAt_log_partitionFn (fun u v : Λ => bond u v) (fun _ => 0)
    (fun v : Λ => pinCount S₁ v + pinCount S₂ v) β
  have hm := hasDerivAt_log_partitionFn (fun u v : Λ => bond u v) (fun _ => 0)
    (fun v : Λ => pinCount S₁ v - pinCount S₂ v) β
  simp only [mul_bond, zero_add] at hp hm
  refine ⟨_, hp.sub hm, ?_⟩
  have e1 : ∀ u : Λ, boxMean β Λ (fun v => β * pinCount S₁ v) u
      = spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * pinCount S₁ v) u := fun u => boxMean_of_mem β _ u.2
  have e2 : ∀ u : Λ, boxMean β Λ (fun v => β * pinCount S₂ v) u
      = spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * pinCount S₂ v) u := fun u => boxMean_of_mem β _ u.2
  have e3 : (fun v : Λ => β * (pinCount S₁ v + pinCount S₂ v)) = fun v : Λ => β * pinCount S₁ v + β * pinCount S₂ v :=
    funext fun v => mul_add _ _ _
  have e4 : (fun v : Λ => β * (pinCount S₁ v - pinCount S₂ v)) = fun v : Λ => β * pinCount S₁ v - β * pinCount S₂ v :=
    funext fun v => mul_sub _ _ _
  simp only [e1, e2, e3, e4]
  have h10 : ∀ v : Λ, 0 ≤ β * pinCount S₁ v := fun v => mul_nonneg hβ (pinCount_nonneg _ _)
  have h20 : ∀ v : Λ, 0 ≤ β * pinCount S₂ v := fun v => mul_nonneg hβ (pinCount_nonneg _ _)
  have hpair := gibbsMean_pair_sub_le (fun u v : Λ => coupling β u v) (fun u v => coupling_comm β u v)
    (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ u v) (fun v : Λ => β * pinCount S₁ v)
    (fun v : Λ => β * pinCount S₂ v) h10 h20
  have hsub := spinMean_turn_sub_le (fun u v : Λ => coupling β u v) (fun u v => coupling_comm β u v)
    (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ u v) (fun v : Λ => β * pinCount S₁ v)
    (fun v : Λ => β * pinCount S₂ v) h20
  have hadd := spinMean_turn_add_le (fun u v : Λ => coupling β u v) (fun u v => coupling_comm β u v)
    (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ u v) (fun v : Λ => β * pinCount S₁ v)
    (fun v : Λ => β * pinCount S₂ v) h10
  change ∀ z : Λ, gibbsMean _ _ _ - gibbsMean _ _ _ ≤ _ at hsub
  change ∀ z : Λ, gibbsMean _ _ _ + gibbsMean _ _ _ ≤ _ at hadd
  generalize spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * pinCount S₁ v) = m₁ at *
  generalize spinMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * pinCount S₂ v) = m₂ at *
  generalize gibbsMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * pinCount S₁ v + β * pinCount S₂ v) = Ep at *
  generalize gibbsMean (fun u v : Λ => coupling β u v) (fun v : Λ => β * pinCount S₁ v - β * pinCount S₂ v) = Em at *
  have h1 : ∑ u : Λ, ∑ v : Λ, bond u v * Ep (fun σ => spin (σ u) * spin (σ v))
        - ∑ u : Λ, ∑ v : Λ, bond u v * Em (fun σ => spin (σ u) * spin (σ v))
      ≤ 2 * ∑ u : Λ, m₁ u * ∑ v : Λ, bond u v * m₂ v + 2 * ∑ u : Λ, m₁ u * ∑ v : Λ, bond u v * m₂ v := by
    have h2 : ∑ u : Λ, m₁ u * ∑ v : Λ, bond u v * m₂ v = ∑ u : Λ, ∑ v : Λ, bond u v * (m₂ u * m₁ v) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [bond_comm u v]; ring
    conv_rhs => rw [h2]
    have h3 : ∑ u : Λ, ∑ v : Λ, bond u v * (m₂ u * m₁ v) = ∑ u : Λ, ∑ v : Λ, bond u v * (m₁ u * m₂ v) := by
      rw [← h2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    conv_rhs => lhs; rw [h3]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h4 := mul_le_mul_of_nonneg_left (hpair u v) (bond_nonneg (u : Site) v)
    linarith
  have h5 : ∑ v : Λ, (pinCount S₁ v + pinCount S₂ v) * Ep (fun σ => spin (σ v))
        - ∑ v : Λ, (pinCount S₁ v - pinCount S₂ v) * Em (fun σ => spin (σ v))
      ≤ 2 * ∑ v : Λ, pinCount S₁ v * m₂ v + 2 * ∑ v : Λ, pinCount S₂ v * m₁ v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h6 := mul_le_mul_of_nonneg_left (hsub v) (pinCount_nonneg S₁ v)
    have h7 := mul_le_mul_of_nonneg_left (hadd v) (pinCount_nonneg S₂ v)
    linarith
  linarith

/-- The two profiles bound the derivative. -/
private theorem shell_derivative_le (hA : CriticalBounds β₀ e K) (hβ : 0 ≤ β) {C : ℝ} (hC : 1 ≤ C) {a b : ℕ}
    (hall : ∀ i : ℕ, 1 ≤ i → i ≤ b → plusMean β i ≤ C * √(avg β₀ i)) (z : Site) {Λ S₁ S₂ : Finset Site}
    (hΛ : ∀ x ∈ Λ, (a : ℝ) < dist x z ∧ dist x z < b) (hS₁ : ∀ x ∈ S₁, dist x z ≤ a)
    (hS₂ : ∀ x ∈ S₂, (b : ℝ) ≤ dist x z) :
    2 * ∑ u : Λ, boxMean β Λ (fun v => β * pinCount S₁ v) u
            * ∑ v : Λ, bond u v * boxMean β Λ (fun v => β * pinCount S₂ v) v
          + 2 * ∑ v : Λ, pinCount S₁ v * boxMean β Λ (fun v => β * pinCount S₂ v) v
          + 2 * ∑ v : Λ, pinCount S₂ v * boxMean β Λ (fun v => β * pinCount S₁ v) v
      ≤ (72 * K ^ 2 * C ^ 2 + 48 * K * C) * ∑ x ∈ closedCube 0 b \ closedCube 0 a,
          √(avg β₀ (max 1 (⌊‖x‖⌋₊ - a))) * √(avg β₀ (max 1 (b - ⌊‖x‖⌋₊))) := by
  classical
  have hK := hA.K_pos hA.nonneg
  have hC0 : 0 < C := by linarith
  -- the radius of a site
  have hrad : ∀ u : Λ, ∃ j : ℕ, dist (u : Site) z = j ∧ a < j ∧ j < b := fun u => by
    obtain ⟨j, hj⟩ := exists_nat_dist (u : Site) z
    have h1 := hΛ u u.2
    rw [hj] at h1
    exact ⟨j, hj, by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hinner : ∀ (u : Λ) (j : ℕ), dist (u : Site) z = j → a < j → j < b →
      boxMean β Λ (fun v => β * pinCount S₁ v) u ≤ C * √(avg β₀ (max 1 (j - a - 1))) := by
    intro u j hj h1 h2
    refine boxMean_le_profile hA hβ hC hall (fun y => mul_nonneg hβ (pinCount_nonneg _ y)) u.2 (by omega) fun y hy => ?_
    have h3 : neighbours y ∩ S₁ = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by
      obtain ⟨h4, h5⟩ := Finset.mem_inter.mp hw
      have h6 := dist_le_dist_add_one (z := z) ((adjacent_comm y w).mp (mem_neighbours.mp h4))
      have h7 := hS₁ w h5
      have h8 := dist_lt_of_mem_openCube hy
      have h9 := dist_triangle_left (u : Site) z y
      have h10 : ((j - a - 1 : ℕ) : ℝ) = j - a - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [h10] at h8
      rw [hj] at h9
      linarith
    rw [pinCount, h3, Finset.card_empty, Nat.cast_zero, mul_zero]
  have houter : ∀ (u : Λ) (j : ℕ), dist (u : Site) z = j → a < j → j < b →
      boxMean β Λ (fun v => β * pinCount S₂ v) u ≤ C * √(avg β₀ (max 1 (b - j - 1))) := by
    intro u j hj h1 h2
    refine boxMean_le_profile hA hβ hC hall (fun y => mul_nonneg hβ (pinCount_nonneg _ y)) u.2 (by omega) fun y hy => ?_
    have h3 : neighbours y ∩ S₂ = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by
      obtain ⟨h4, h5⟩ := Finset.mem_inter.mp hw
      have h6 := dist_le_dist_add_one (z := z) (mem_neighbours.mp h4)
      have h7 := hS₂ w h5
      have h8 := dist_lt_of_mem_openCube hy
      have h9 := dist_triangle y u z
      have h10 : ((b - j - 1 : ℕ) : ℝ) = b - j - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [h10] at h8
      rw [hj] at h9
      linarith
    rw [pinCount, h3, Finset.card_empty, Nat.cast_zero, mul_zero]
  have hm0 : ∀ (S : Finset Site) (u : Λ), 0 ≤ boxMean β Λ (fun v => β * pinCount S v) u := fun S u => by
    rw [boxMean_of_mem β _ u.2]
    exact spinMean_nonneg_of_nonneg (fun u v : Λ => coupling β u v) (fun u v => coupling_nonneg hβ u v)
      (fun v : Λ => β * pinCount S v) (fun y => mul_nonneg hβ (pinCount_nonneg _ _)) _
  have hterm : ∀ u : Λ, 2 * (boxMean β Λ (fun v => β * pinCount S₁ v) u
            * ∑ v : Λ, bond u v * boxMean β Λ (fun v => β * pinCount S₂ v) v)
          + 2 * (pinCount S₁ u * boxMean β Λ (fun v => β * pinCount S₂ v) u)
          + 2 * (pinCount S₂ u * boxMean β Λ (fun v => β * pinCount S₁ v) u)
      ≤ (72 * K ^ 2 * C ^ 2 + 48 * K * C)
        * (√(avg β₀ (max 1 (⌊‖(u : Site) - z‖⌋₊ - a))) * √(avg β₀ (max 1 (b - ⌊‖(u : Site) - z‖⌋₊)))) := by
    intro u
    obtain ⟨j, hj, h1, h2⟩ := hrad u
    rw [← dist_eq_norm, hj, Nat.floor_natCast]
    have hx : √(avg β₀ (max 1 (j - a - 1))) ≤ K * (2 : ℕ) * √(avg β₀ (max 1 (j - a))) :=
      hA.sqrt_avg_le_mul (le_max_left _ _) (le_max_left _ _) (by norm_num) (by omega)
    have hy : √(avg β₀ (max 1 (b - j - 1))) ≤ K * (2 : ℕ) * √(avg β₀ (max 1 (b - j))) :=
      hA.sqrt_avg_le_mul (le_max_left _ _) (le_max_left _ _) (by norm_num) (by omega)
    push_cast at hx hy
    have m1 := (hinner u j hj h1 h2).trans (mul_le_mul_of_nonneg_left hx hC0.le)
    have m2 := (houter u j hj h1 h2).trans (mul_le_mul_of_nonneg_left hy hC0.le)
    have m3 : ∑ v : Λ, bond u v * boxMean β Λ (fun v => β * pinCount S₂ v) v
        ≤ 6 * (C * (K * (3 : ℕ) * √(avg β₀ (max 1 (b - j))))) := by
      refine sum_bond_mul_le (u : Site) (by positivity) fun v hv => ?_
      obtain ⟨i, hi, h3, h4⟩ := hrad v
      have h5 := dist_le_dist_add_one (z := z) hv
      rw [hi, hj] at h5
      have h6 : i ≤ j + 1 := by exact_mod_cast h5
      exact (houter v i hi h3 h4).trans (mul_le_mul_of_nonneg_left (hA.sqrt_avg_le_mul (le_max_left _ _)
        (le_max_left _ _) (by norm_num) (by omega)) hC0.le)
    push_cast at m3
    have n1 : pinCount S₁ u ≤ 6 * √(avg β₀ (max 1 (j - a))) := by
      rcases Finset.eq_empty_or_nonempty (neighbours (u : Site) ∩ S₁) with h | ⟨w, hw⟩
      · rw [pinCount, h, Finset.card_empty, Nat.cast_zero]
        positivity
      · obtain ⟨h4, h5⟩ := Finset.mem_inter.mp hw
        have h6 := dist_le_dist_add_one (z := z) ((adjacent_comm (u : Site) w).mp (mem_neighbours.mp h4))
        have h7 := hS₁ w h5
        rw [hj] at h6
        have h8 : j ≤ a + 1 := by exact_mod_cast h6.trans (add_le_add_left h7 1)
        rw [show max 1 (j - a) = 1 by omega]
        linarith [pinCount_le S₁ (u : Site), hA.one_le_sqrt_avg_one]
    have n2 : pinCount S₂ u ≤ 6 * √(avg β₀ (max 1 (b - j))) := by
      rcases Finset.eq_empty_or_nonempty (neighbours (u : Site) ∩ S₂) with h | ⟨w, hw⟩
      · rw [pinCount, h, Finset.card_empty, Nat.cast_zero]
        positivity
      · obtain ⟨h4, h5⟩ := Finset.mem_inter.mp hw
        have h6 := dist_le_dist_add_one (z := z) (mem_neighbours.mp h4)
        have h7 := hS₂ w h5
        rw [hj] at h6
        have h8 : b ≤ j + 1 := by exact_mod_cast h7.trans h6
        rw [show max 1 (b - j) = 1 by omega]
        linarith [pinCount_le S₂ (u : Site), hA.one_le_sqrt_avg_one]
    have p1 := pinCount_nonneg S₁ (u : Site)
    have p2 := pinCount_nonneg S₂ (u : Site)
    have hX := Real.sqrt_nonneg (avg β₀ (max 1 (j - a)))
    have hY := Real.sqrt_nonneg (avg β₀ (max 1 (b - j)))
    have hs0 : 0 ≤ ∑ v : Λ, bond u v * boxMean β Λ (fun v => β * pinCount S₂ v) v :=
      Finset.sum_nonneg fun v _ => mul_nonneg (bond_nonneg _ _) (hm0 S₂ v)
    generalize √(avg β₀ (max 1 (j - a))) = X at *
    generalize √(avg β₀ (max 1 (b - j))) = Y at *
    have q1 := mul_le_mul m1 m3 hs0 (by positivity)
    have q2 := mul_le_mul n1 m2 (hm0 S₂ u) (by positivity)
    have q3 := mul_le_mul n2 m1 (hm0 S₁ u) (by positivity)
    calc _ ≤ 2 * (C * (K * 2 * X) * (6 * (C * (K * 3 * Y)))) + 2 * (6 * X * (C * (K * 2 * Y)))
          + 2 * (6 * Y * (C * (K * 2 * X))) := by linarith
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset Λ)) => hterm u
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 : ∑ u : Λ, √(avg β₀ (max 1 (⌊‖(u : Site) - z‖⌋₊ - a))) * √(avg β₀ (max 1 (b - ⌊‖(u : Site) - z‖⌋₊)))
      = ∑ x ∈ Λ.image fun u => u - z, √(avg β₀ (max 1 (⌊‖x‖⌋₊ - a))) * √(avg β₀ (max 1 (b - ⌊‖x‖⌋₊))) := by
    rw [Finset.sum_image fun u _ v _ h => sub_left_injective h]
    exact Finset.sum_coe_sort Λ fun u =>
      √(avg β₀ (max 1 (⌊‖u - z‖⌋₊ - a))) * √(avg β₀ (max 1 (b - ⌊‖u - z‖⌋₊)))
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  have h2 := hΛ u hu
  rw [Finset.mem_sdiff, mem_closedCube, mem_closedCube, dist_zero_right, ← dist_eq_norm, not_le]
  exact ⟨h2.2.le, h2.1⟩

/-- The zero-field ratio between a set in the cube of radius `a` and a set outside the open cube of radius `b` grows
at most by a constant times `s χ_b`, if the width of the shell is a fixed fraction of `b`. -/
theorem exists_shellLog_near (hA : CriticalBounds β₀ e K) (q : ℕ) (hq : 1 ≤ q) : ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
    ∀ (M : ℕ) (s : ℝ), 1 ≤ M → 0 ≤ s → s * chi β₀ M ≤ lam → ∀ (z : Site) (a b : ℕ), a < b → b ≤ M → b ≤ q * (b - a) →
      ∀ Λ S₁ S₂ : Finset Site, (∀ x ∈ Λ, (a : ℝ) < dist x z ∧ dist x z < b) → (∀ x ∈ S₁, dist x z ≤ a) →
        (∀ x ∈ S₂, (b : ℝ) ≤ dist x z) →
        shellLog (β₀ + s) Λ S₁ S₂ ≤ shellLog β₀ Λ S₁ S₂ + C * (s * chi β₀ b) := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  obtain ⟨C, lam, hC, hlam, h⟩ := exists_plusMean_near hA
  obtain ⟨C₈, hC₈, h₈⟩ := exists_sum_two_profiles_le hA q hq
  have hC0 : 0 < C := by linarith
  obtain ⟨C₇, hC₇⟩ : ∃ C₇ : ℝ, C₇ = 72 * K ^ 2 * C ^ 2 + 48 * K * C := ⟨_, rfl⟩
  have hC₇0 : 0 < C₇ := by rw [hC₇]; positivity
  refine ⟨C₇ * C₈, lam, by positivity, hlam, fun M s hM hs hsM z a b hab hbM hbq Λ S₁ S₂ hΛ hS₁ hS₂ => ?_⟩
  have hchi : 0 ≤ chi β₀ b := zero_le_one.trans (one_le_chi hβ b)
  have hstep : ∀ t ∈ Set.Icc 0 s, ∃ D : ℝ, HasDerivAt (fun t => shellLog (β₀ + t) Λ S₁ S₂) D t ∧
      D ≤ C₇ * C₈ * chi β₀ b := by
    intro t ht
    have hβt : 0 ≤ β₀ + t := by linarith [ht.1]
    obtain ⟨D, hD, hDle⟩ := exists_hasDerivAt_shellLog hβt Λ S₁ S₂
    refine ⟨D, HasDerivAt.comp_const_add β₀ t hD, hDle.trans ?_⟩
    have h1 : t * chi β₀ M ≤ lam :=
      (mul_le_mul_of_nonneg_right ht.2 (zero_le_one.trans (one_le_chi hβ M))).trans hsM
    refine (shell_derivative_le hA hβt hC (fun i hi hib => h M t hM ht.1 h1 i hi (hib.trans hbM)) z hΛ hS₁ hS₂).trans ?_
    rw [← hC₇, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₈ a b hab hbq) hC₇0.le
  have hbar := le_add_mul_of_barrier (ι := Unit) (f := fun _ t => shellLog (β₀ + t) Λ S₁ S₂)
    (f' := fun _ t => deriv (fun t => shellLog (β₀ + t) Λ S₁ S₂) t) (S := s) (D := fun _ => C₇ * C₈ * chi β₀ b)
    (B := fun _ => shellLog (β₀ + 0) Λ S₁ S₂ + C₇ * C₈ * chi β₀ b * s + 1)
    (fun _ t ht => by
      obtain ⟨D, hD, -⟩ := hstep t ht
      exact hD.differentiableAt.hasDerivAt)
    (fun t ht _ _ => by
      obtain ⟨D, hD, hDle⟩ := hstep t ht
      rw [hD.deriv]
      exact hDle)
    (fun _ => by positivity) (fun _ => by linarith) s ⟨hs, le_rfl⟩ ()
  simp only [add_zero] at hbar
  linarith

end RandomFieldIsing
