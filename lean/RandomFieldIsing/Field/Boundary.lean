-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.SingleSite

/-!
# From the boundary to the centre
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

private theorem pinCov_spin_range {V : Type*} [Fintype V] [DecidableEq V]
    {w : (V → Bool) → ℝ} (hw : IsSpinWeight w) (η : V → Bool)
    (i : V) (F : (V → Bool) → ℝ) :
    pinCov w ∅ η F (fun σ => spin (σ i)) =
      pinRange w ∅ η {i} F / 2 *
        (1 - (pinMean w ∅ η (fun σ => spin (σ i))) ^ 2) := by
  classical
  let a := pinMean w ({i} : Set V) (setOn {i} true η) F
  let b := pinMean w ({i} : Set V) (setOn {i} false η) F
  have hcond (σ : V → Bool) :
      pinMean w ({i} : Set V) σ F =
        (a + b) / 2 + (a - b) / 2 * spin (σ i) := by
    cases hσ : σ i
    · have heq : pinMean w ({i} : Set V) σ F = b := by
        dsimp only [b]
        apply pinMean_dependsOn
        intro x hx
        have hxi : x = i := Set.mem_singleton_iff.mp hx
        subst x
        rw [setOn_of_mem (by simp)]
        exact hσ
      rw [heq]
      simp [spin, hσ] <;> ring
    · have heq : pinMean w ({i} : Set V) σ F = a := by
        dsimp only [a]
        apply pinMean_dependsOn
        intro x hx
        have hxi : x = i := Set.mem_singleton_iff.mp hx
        subst x
        rw [setOn_of_mem (by simp)]
        exact hσ
      rw [heq]
      simp [spin, hσ] <;> ring
  have hmean :
      pinMean w ∅ η F =
        (a + b) / 2 +
          (a - b) / 2 * pinMean w ∅ η (fun σ => spin (σ i)) := by
    calc
      pinMean w ∅ η F =
          pinMean w ∅ η (fun σ => pinMean w ({i} : Set V) σ F) :=
        (pinMean_tower hw (P := ∅) (Q := ({i} : Set V))
          (Set.empty_subset _) η F).symm
      _ = pinMean w ∅ η
          (fun σ => (a + b) / 2 + (a - b) / 2 * spin (σ i)) :=
        congrArg (pinMean w ∅ η) (funext hcond)
      _ = _ := by
        rw [pinMean_add, pinMean_const hw, pinMean_const_mul]
  have hprod :
      pinMean w ∅ η (fun σ => F σ * spin (σ i)) =
        (a + b) / 2 * pinMean w ∅ η (fun σ => spin (σ i)) +
          (a - b) / 2 := by
    calc
      pinMean w ∅ η (fun σ => F σ * spin (σ i)) =
          pinMean w ∅ η (fun σ => spin (σ i) * F σ) := by
        apply congrArg (pinMean w ∅ η)
        funext σ
        exact mul_comm _ _
      _ = pinMean w ∅ η
          (fun σ => spin (σ i) * pinMean w ({i} : Set V) σ F) :=
        pinMean_mul_tower hw (P := ∅) (Q := ({i} : Set V))
          (Set.empty_subset _) η (φ := fun σ => spin (σ i))
          (fun σ τ h => congrArg spin (h i (by simp))) F
      _ = pinMean w ∅ η
          (fun σ => (a + b) / 2 * spin (σ i) + (a - b) / 2) := by
        apply congrArg (pinMean w ∅ η)
        funext σ
        rw [hcond σ]
        calc
          spin (σ i) * ((a + b) / 2 + (a - b) / 2 * spin (σ i)) =
              (a + b) / 2 * spin (σ i) +
                (a - b) / 2 * (spin (σ i) * spin (σ i)) := by ring
          _ = _ := by rw [spin_mul_self, mul_one]
      _ = _ := by
        rw [pinMean_add, pinMean_const_mul, pinMean_const hw]
  have hrange : pinRange w ∅ η {i} F = a - b := by
    simp only [pinRange, Set.empty_union]
    rfl
  unfold pinCov
  rw [hprod, hmean, hrange]
  ring

private theorem boxCov_spin_eq_range {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset Site) (g : Site → ℝ) {y : Site} (hy : y ∈ Λ)
    (F : (Site → Bool) → ℝ) :
    boxCov β Λ g F (fun σ => spin (σ y)) =
      boxRange β Λ g {y} F / 2 * (1 - (boxMean β Λ g y) ^ 2) := by
  classical
  let η : Λ → Bool := fun _ => true
  have hpre :
      Subtype.val ⁻¹' ({y} : Set Site) =
        ({(⟨y, hy⟩ : Λ)} : Set Λ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
  have hmean :
      boxMean β Λ g y =
        pinMean
          (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
          ∅ η (fun σ => spin (σ (⟨y, hy⟩ : Λ))) := by
    rw [pinMean_empty]
    simp only [boxMean, boxExpect, extend, dif_pos hy]
  rw [boxCov_eq_pinCov β Λ g η F (fun σ => spin (σ y)),
    boxRange_eq_pinRange β Λ g {y} η F, hpre, hmean]
  simpa only [extend, dif_pos hy] using
    (pinCov_spin_range (isSpinWeight_box hβ Λ g) η (⟨y, hy⟩ : Λ)
      (fun σ => F (extend Λ σ)))

/-- The remaining single-site analytic estimate. -/
private theorem one_le_cosh_sq_mul_spin_variance {β : ℝ} (hβ : 0 ≤ β)
    {Λ : Finset Site} {y : Site} (hy : y ∈ Λ)
    (g : Site → ℝ) (hgy : g y = 0) :
    1 ≤ Real.cosh (6 * β) ^ 2 * (1 - (boxMean β Λ g y) ^ 2) := by
  classical
  have hp (b : Bool) :
      boxPin β Λ g {y} (fun _ => b) (fun σ => spin (σ y)) = spin b := by
    change
      pinMean
        (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
        (Subtype.val ⁻¹' ({y} : Set Site)) (fun _ => b)
        (fun σ => spin (extend Λ σ y)) = spin b
    calc
      _ = pinMean
          (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
          (Subtype.val ⁻¹' ({y} : Set Site)) (fun _ => b)
          (fun _ => spin b) := by
        apply pinMean_congr _ (fun _ _ => rfl)
        intro σ hσ
        have heq : σ (⟨y, hy⟩ : Λ) = b :=
          hσ ⟨y, hy⟩ (by simp)
        simpa only [extend, dif_pos hy] using congrArg spin heq
      _ = spin b := pinMean_const (isSpinWeight_box hβ Λ g) _ _ _
  have hD : boxRange β Λ g {y} (fun σ => spin (σ y)) = 2 := by
    unfold boxRange
    rw [hp true, hp false]
    norm_num [spin]
  obtain ⟨u, A, hu, hupdate⟩ :=
    exists_boxExpect_update hβ hy g (fun σ => spin (σ y))
  have hm (t : ℝ) :
      spinMean (fun v w : Λ => coupling β v w)
          (fun v : Λ => Function.update g y t v) (⟨y, hy⟩ : Λ) =
        A + Real.tanh (u + t) := by
    calc
      _ = boxExpect β Λ (Function.update g y t) (fun σ => spin (σ y)) :=
        (boxMean_of_mem β (Function.update g y t) hy).symm
      _ = _ := by
        simpa only [hD, show (2 : ℝ) / 2 = 1 by norm_num, one_mul] using hupdate t
  let k : Λ → ℝ := fun v => Function.update g y (-u) v
  have hbase :
      spinMean (fun v w : Λ => coupling β v w) k (⟨y, hy⟩ : Λ) = A := by
    simpa only [k, add_neg_cancel, Real.tanh_zero, add_zero] using hm (-u)
  have hadd (H : ℝ) :
      (A + Real.tanh H) * (1 + A * Real.tanh H) = A + Real.tanh H := by
    obtain ⟨hden, he⟩ :=
      spinMean_add_field (fun v w : Λ => coupling β v w) k
        (fun v : Λ => Function.update g y (-u + H) v) (⟨y, hy⟩ : Λ) H
        (by
          intro v hv
          have hval : (v : Site) ≠ y := by
            intro h
            apply hv
            exact Subtype.ext h
          simp [k, hval])
        (by simp [k])
    rw [hbase] at hden he
    rw [hm] at he
    have harg : u + (-u + H) = H := by ring
    rw [harg] at he
    exact (eq_div_iff (ne_of_gt hden)).mp he
  have ht : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq]
    exact div_pos
      (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have hp1 := hadd 1
  have hn1 := hadd (-1)
  rw [Real.tanh_neg] at hn1
  have hAz : A * Real.tanh 1 ^ 2 = 0 := by
    nlinarith only [hp1, hn1]
  have hA : A = 0 :=
    (mul_eq_zero.mp hAz).resolve_right (pow_ne_zero 2 (ne_of_gt ht))
  have hmean : boxMean β Λ g y = Real.tanh u := by
    have hzero : Function.update g y 0 = g := by
      funext x
      by_cases hxy : x = y
      · subst x
        simp [hgy]
      · simp [hxy]
    have he := hupdate 0
    rw [hzero, hD, hA] at he
    simpa only [boxMean, show (2 : ℝ) / 2 = 1 by norm_num,
      one_mul, zero_add, add_zero] using he
  have hcpos : 0 < Real.cosh u := Real.cosh_pos u
  have hid : Real.cosh u ^ 2 * (1 - Real.tanh u ^ 2) = 1 := by
    have hmul : Real.tanh u * Real.cosh u = Real.sinh u := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (ne_of_gt hcpos)]
    have hsquare := congrArg (fun t : ℝ => t ^ 2) hmul
    nlinarith only [hsquare, Real.cosh_sq_sub_sinh_sq u]
  have hv : 0 ≤ 1 - Real.tanh u ^ 2 := by
    by_contra h
    have hneg : Real.cosh u ^ 2 * (1 - Real.tanh u ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hcpos) (lt_of_not_ge h)
    rw [hid] at hneg
    norm_num at hneg
  have hcosh : Real.cosh u ≤ Real.cosh (6 * β) :=
    Real.cosh_le_cosh.mpr (hu.trans (le_abs_self _))
  have hsq : Real.cosh u ^ 2 ≤ Real.cosh (6 * β) ^ 2 :=
    pow_le_pow_left₀ hcpos.le hcosh 2
  rw [hmean]
  calc
    1 = Real.cosh u ^ 2 * (1 - Real.tanh u ^ 2) := hid.symm
    _ ≤ Real.cosh (6 * β) ^ 2 * (1 - Real.tanh u ^ 2) :=
      mul_le_mul_of_nonneg_right hsq hv

private theorem boxRange_spin_le_cosh_sq {β : ℝ} (hβ : 0 ≤ β)
    {Λ : Finset Site} {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (g : Site → ℝ) (hgy : g y = 0) :
    boxRange β Λ g {y} (fun σ => spin (σ x)) ≤
      Real.cosh (6 * β) ^ 2 *
        boxRange β Λ g {x} (fun σ => spin (σ y)) := by
  have hcomm :
      boxCov β Λ g (fun σ => spin (σ x)) (fun σ => spin (σ y)) =
        boxCov β Λ g (fun σ => spin (σ y)) (fun σ => spin (σ x)) := by
    unfold boxCov
    have hfun :
        (fun σ : Site → Bool => spin (σ x) * spin (σ y)) =
          (fun σ : Site → Bool => spin (σ y) * spin (σ x)) := by
      funext σ
      exact mul_comm _ _
    rw [hfun]
    ring
  have hxy := boxCov_spin_eq_range hβ Λ g hy (fun σ => spin (σ x))
  have hyx := boxCov_spin_eq_range hβ Λ g hx (fun σ => spin (σ y))
  rw [hcomm] at hxy
  have hid :
      (1 - (boxMean β Λ g y) ^ 2) *
          boxRange β Λ g {y} (fun σ => spin (σ x)) =
        (1 - (boxMean β Λ g x) ^ 2) *
          boxRange β Λ g {x} (fun σ => spin (σ y)) := by
    nlinarith only [hxy, hyx]
  have hDy :
      0 ≤ boxRange β Λ g {y} (fun σ => spin (σ x)) :=
    boxRange_nonneg hβ Λ g {y} (F := fun σ => spin (σ x))
      (fun σ τ h => spin_mono (h x))
  have hDx :
      0 ≤ boxRange β Λ g {x} (fun σ => spin (σ y)) :=
    boxRange_nonneg hβ Λ g {x} (F := fun σ => spin (σ y))
      (fun σ τ h => spin_mono (h y))
  have hvar := one_le_cosh_sq_mul_spin_variance hβ hy g hgy
  calc
    boxRange β Λ g {y} (fun σ => spin (σ x)) =
        1 * boxRange β Λ g {y} (fun σ => spin (σ x)) := by ring
    _ ≤ (Real.cosh (6 * β) ^ 2 * (1 - (boxMean β Λ g y) ^ 2)) *
        boxRange β Λ g {y} (fun σ => spin (σ x)) :=
      mul_le_mul_of_nonneg_right hvar hDy
    _ = Real.cosh (6 * β) ^ 2 *
        ((1 - (boxMean β Λ g x) ^ 2) *
          boxRange β Λ g {x} (fun σ => spin (σ y))) := by
      rw [mul_assoc, hid]
    _ ≤ Real.cosh (6 * β) ^ 2 *
        (1 * boxRange β Λ g {x} (fun σ => spin (σ y))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (sub_le_self 1 (sq_nonneg (boxMean β Λ g x))) hDx)
        (sq_nonneg _)
    _ = _ := by rw [one_mul]

private theorem int_dist_zero_eq_abs_cast (z : ℤ) :
    dist z 0 = |(z : ℝ)| := by
  first
  | simpa using (Int.dist_eq z 0)
  | simp [dist_eq_norm, Int.norm_def]
  | simp [dist_eq_norm, Int.norm_eq_abs]

private theorem neighbour_coordinate_bounds {x y : Site}
    (hy : y ∈ neighbours x) (i : Fin 3) :
    x i - 1 ≤ y i ∧ y i ≤ x i + 1 := by
  exact Finset.mem_Icc.mp
    (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1 i)

private theorem sphere_not_mem_openCube {r : ℕ} {y : Site}
    (hy : y ∈ sphere 0 r) :
    y ∉ openCube 0 r := by
  intro hyo
  have hz := mem_openCube.mp hyo (0 : Fin 3)
  simp only [Pi.zero_apply, zero_sub, zero_add] at hz
  have hrpos : 0 < r := by omega
  have hd : dist y (0 : Site) < (r : ℝ) := by
    apply (dist_pi_lt_iff (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hrpos)).2
    intro i
    rw [Pi.zero_apply, int_dist_zero_eq_abs_cast]
    have hi := mem_openCube.mp hyo i
    simp only [Pi.zero_apply, zero_sub, zero_add] at hi
    exact_mod_cast (abs_lt.mpr hi)
  have heq : dist y (0 : Site) = (r : ℝ) :=
    (Finset.mem_filter.mp hy).2
  linarith

private theorem neighbour_mem_openCube_of_mem_smaller
    {r : ℕ} (hr : 2 ≤ r) {x y : Site}
    (hx : x ∈ openCube 0 (r - 1)) (hy : y ∈ neighbours x) :
    y ∈ openCube 0 r := by
  apply mem_openCube.mpr
  intro i
  have hxi := mem_openCube.mp hx i
  have hyi := neighbour_coordinate_bounds hy i
  have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  simp only [Pi.zero_apply, zero_sub, zero_add] at hxi ⊢
  rw [hcast] at hxi
  omega

private theorem neighbour_outside_openCube_mem_sphere
    {r : ℕ} {x y : Site} (hx : x ∈ openCube 0 r)
    (hy : y ∈ neighbours x) (hyo : y ∉ openCube 0 r) :
    y ∈ sphere 0 r := by
  have hcoord (i : Fin 3) :
      -(r : ℤ) ≤ y i ∧ y i ≤ (r : ℤ) := by
    have hxi := mem_openCube.mp hx i
    have hyi := neighbour_coordinate_bounds hy i
    simp only [Pi.zero_apply, zero_sub, zero_add] at hxi
    omega
  have hclosed : y ∈ closedCube 0 r := by
    simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc,
      Pi.zero_apply, zero_sub, zero_add]
    exact hcoord
  have hle : dist y (0 : Site) ≤ (r : ℝ) := by
    apply (dist_pi_le_iff (Nat.cast_nonneg r)).2
    intro i
    rw [Pi.zero_apply, int_dist_zero_eq_abs_cast]
    exact_mod_cast (abs_le.mpr (hcoord i))
  have hge : (r : ℝ) ≤ dist y (0 : Site) := by
    by_contra h
    have hd : dist y (0 : Site) < (r : ℝ) := lt_of_not_ge h
    apply hyo
    apply mem_openCube.mpr
    intro i
    have hi : |(y i : ℝ)| < (r : ℝ) := by
      have hi := (dist_le_pi_dist y (0 : Site) i).trans_lt hd
      simpa only [Pi.zero_apply, int_dist_zero_eq_abs_cast] using hi
    have hi' : |y i| < (r : ℤ) := by exact_mod_cast hi
    simpa only [Pi.zero_apply, zero_sub, zero_add] using (abs_lt.mp hi')
  exact Finset.mem_filter.mpr ⟨hclosed, le_antisymm hle hge⟩

private noncomputable def boundaryMean (β : ℝ) (r : ℕ)
    (s : Finset Site) (g : Site → ℝ) : ℝ :=
  boxMean β (openCube 0 r)
    (fun x => g x +
      boundaryField β (openCube 0 r) (fun u => if u ∈ s then 1 else -1) x) 0

private theorem boundaryMean_empty (β : ℝ) (r : ℕ) (g : Site → ℝ) :
    boundaryMean β r ∅ g =
      boxMean β (openCube 0 r)
        (fun x => g x + boundaryField β (openCube 0 r) (fun _ => -1) x) 0 := by
  simp [boundaryMean]

private theorem boundaryMean_sphere (β : ℝ) (r : ℕ) (g : Site → ℝ) :
    boundaryMean β r (sphere 0 r) g =
      boxMean β (openCube 0 r)
        (fun x => g x + boundaryField β (openCube 0 r) (fun _ => 1) x) 0 := by
  unfold boundaryMean boxMean
  apply boxExpect_congr_field β
  intro x hx
  apply congrArg (fun t : ℝ => g x + t)
  unfold boundaryField
  apply congrArg (fun t : ℝ => β * t)
  apply Finset.sum_congr rfl
  intro y hy
  have hys : y ∈ sphere 0 r :=
    neighbour_outside_openCube_mem_sphere hx
      (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2
  simp only [if_pos hys]

/-- Identifying a single boundary flip with a range in the box with that site inserted. -/
private theorem exists_boundary_step {β : ℝ} {r : ℕ} (hr : 2 ≤ r)
    {s : Finset Site} (hs : s ⊆ sphere 0 r)
    {y : Site} (hy : y ∈ sphere 0 r) (hys : y ∉ s) :
    ∃ m : Site → ℝ,
      (∀ x ∈ openCube 0 (r - 1), m x = 0) ∧
      (∀ g : Site → ℝ,
        mixedField m (fun x => if x ∈ openCube 0 r then 1 else 0) g y = 0) ∧
      ∀ g : Site → ℝ,
        boundaryMean β r (insert y s) g - boundaryMean β r s g =
          boxRange β (insert y (openCube 0 r))
            (mixedField m (fun x => if x ∈ openCube 0 r then 1 else 0) g)
            {y} (fun σ => spin (σ 0)) := by
  classical
  let I : Finset Site := openCube 0 r
  let m : Site → ℝ := fun x =>
    if x ∈ I then
      β * ∑ u ∈ (neighbours x \ I).erase y, if u ∈ s then 1 else -1
    else 0
  have hyout : y ∉ I := sphere_not_mem_openCube hy
  have hm : ∀ x ∈ openCube 0 (r - 1), m x = 0 := by
    intro x hx
    have he : (neighbours x \ I).erase y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu' := Finset.mem_sdiff.mp (Finset.mem_erase.mp hu).2
      exact hu'.2 (neighbour_mem_openCube_of_mem_smaller hr hx hu'.1)
    simp [m, he]
  refine ⟨m, hm, ?_, ?_⟩
  · intro g
    change m y + (if y ∈ I then (1 : ℝ) else 0) * g y = 0
    simp [m, hyout]
  · intro g
    let k : Site → ℝ :=
      mixedField m (fun x => if x ∈ I then 1 else 0) g
    let τ : Bool → Site → ℝ := fun b u =>
      if u = y then spin b else if u ∈ s then 1 else -1
    have hzero : (0 : Site) ∈ I := self_mem_openCube 0 (by omega)
    have hdep : DependsOn (fun σ : Site → Bool => spin (σ 0)) (I : Set Site) := by
      intro σ ξ h
      exact congrArg spin (h 0 hzero)
    have hremove : insert y I \ ({y} : Finset Site) = I := by
      ext x
      by_cases hxy : x = y
      · subst x
        simp [hyout]
      · simp [hxy]
    have hinter : insert y I ∩ ({y} : Finset Site) = {y} := by
      ext x
      by_cases hxy : x = y
      · subst x
        simp
      · simp [hxy]
    have hsum (b : Bool) (x : Site) :
        (∑ u ∈ neighbours x \ I, τ b u) =
          (∑ u ∈ (neighbours x \ I).erase y, if u ∈ s then 1 else -1) +
            if y ∈ neighbours x \ I then spin b else 0 := by
      by_cases hymem : y ∈ neighbours x \ I
      · rw [if_pos hymem, ← Finset.sum_erase_add _ _ hymem]
        have he :
            (∑ u ∈ (neighbours x \ I).erase y, τ b u) =
              ∑ u ∈ (neighbours x \ I).erase y, if u ∈ s then 1 else -1 := by
          apply Finset.sum_congr rfl
          intro u hu
          have huy : u ≠ y := (Finset.mem_erase.mp hu).1
          simp only [τ, if_neg huy]
        rw [he]
        simp [τ]
      · rw [if_neg hymem, Finset.erase_eq_of_notMem hymem, add_zero]
        apply Finset.sum_congr rfl
        intro u hu
        have huy : u ≠ y := by
          intro heq
          subst u
          exact hymem hu
        simp only [τ, if_neg huy]
    have hfield (b : Bool) :
        ∀ x ∈ I,
          pinnedField β (insert y I) {y} k (fun _ => b) x =
            g x + boundaryField β I (τ b) x := by
      intro x hx
      have hk :
          k x =
            β * (∑ u ∈ (neighbours x \ I).erase y, if u ∈ s then 1 else -1) +
              g x := by
        simp only [k, mixedField, m, if_pos hx, one_mul]
      have hc :
          coupling β x y =
            if y ∈ neighbours x \ I then β else 0 := by
        simp [coupling, Finset.mem_sdiff, mem_neighbours, hyout]
      change
        k x + (∑ u ∈ insert y I ∩ ({y} : Finset Site),
          coupling β x u * spin b) =
            g x + boundaryField β I (τ b) x
      rw [hinter, Finset.sum_singleton, hk, hc]
      unfold boundaryField
      rw [hsum b x]
      split_ifs <;> ring
    have hpins (b : Bool) :
        boxPin β (insert y I) k ({y} : Set Site) (fun _ => b)
            (fun σ => spin (σ 0)) =
          boxMean β I (fun x => g x + boundaryField β I (τ b) x) 0 := by
      have hp :=
        boxPin_eq_boxExpect β (insert y I) {y} k (fun _ => b)
          (F := fun σ => spin (σ 0))
          (by simpa only [hremove] using hdep)
      rw [hremove] at hp
      calc
        boxPin β (insert y I) k ({y} : Set Site) (fun _ => b)
            (fun σ => spin (σ 0)) =
            boxExpect β I (pinnedField β (insert y I) {y} k (fun _ => b))
              (fun σ => spin (σ 0)) := by
          simpa only [Finset.coe_singleton] using hp
        _ = boxMean β I (fun x => g x + boundaryField β I (τ b) x) 0 :=
          boxExpect_congr_field β (hfield b) (fun σ => spin (σ 0))
    have hplus :
        τ true = (fun u => if u ∈ insert y s then 1 else -1) := by
      funext u
      by_cases huy : u = y
      · subst u
        simp [τ, spin]
      · simp [τ, huy, spin]
    have hminus :
        τ false = (fun u => if u ∈ s then 1 else -1) := by
      funext u
      by_cases huy : u = y
      · subst u
        simp [τ, spin, hys]
      · simp [τ, huy]
    change
      boundaryMean β r (insert y s) g - boundaryMean β r s g =
        boxPin β (insert y I) k {y} (fun _ => true) (fun σ => spin (σ 0)) -
          boxPin β (insert y I) k {y} (fun _ => false) (fun σ => spin (σ 0))
    rw [hpins true, hpins false, hplus, hminus]
    rfl

/-- A finite telescoping argument which keeps every chosen auxiliary field fixed in `g`. -/
private theorem finite_boundary_telescope
    {ι E G : Type*} [DecidableEq ι]
    (s : Finset ι) (P : E → Prop) (e₀ : E) (he₀ : P e₀)
    (M : Finset ι → G → ℝ) (R : ι → E → G → ℝ) (C : ℝ)
    (hstep : ∀ t : Finset ι, t ⊆ s → ∀ y ∈ s, y ∉ t →
      ∃ e : E, P e ∧ ∀ g : G,
        M (insert y t) g - M t g ≤ C * R y e g) :
    ∃ m : ι → E, (∀ y, P (m y)) ∧
      ∀ g : G, M s g - M ∅ g ≤ C * ∑ y ∈ s, R y (m y) g := by
  classical
  have hall : ∀ t : Finset ι, t ⊆ s →
      ∃ m : ι → E, (∀ y, P (m y)) ∧
        ∀ g : G, M t g - M ∅ g ≤ C * ∑ y ∈ t, R y (m y) g := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨fun _ => e₀, fun _ => he₀, ?_⟩
        intro g
        simp
    | @insert y t hyt ih =>
        intro ht
        have hts : t ⊆ s := by
          intro z hz
          exact ht (Finset.mem_insert.mpr (Or.inr hz))
        obtain ⟨m, hm, hbound⟩ := ih hts
        obtain ⟨e, he, hebound⟩ := hstep t hts y (ht (by simp)) hyt
        refine ⟨Function.update m y e, ?_, ?_⟩
        · intro z
          by_cases hzy : z = y
          · subst z
            simpa using he
          · simpa [Function.update, hzy, Ne.symm hzy] using hm z
        · intro g
          have hsum :
              (∑ z ∈ t, R z (Function.update m y e z) g) =
                ∑ z ∈ t, R z (m z) g := by
            apply Finset.sum_congr rfl
            intro z hz
            have hzy : z ≠ y := by
              intro h
              apply hyt
              simpa only [h] using hz
            simp [Function.update, hzy, Ne.symm hzy]
          have hsum' :
              (∑ z ∈ insert y t, R z (Function.update m y e z) g) =
                R y e g + ∑ z ∈ t, R z (m z) g := by
            rw [Finset.sum_insert hyt, hsum]
            simp
          rw [hsum', mul_add]
          linarith [hbound g, hebound g]
  exact hall s (fun _ h => h)

/-- **The influence of the boundary through single boundary spins** (end of Section 2.4).  The boundary spins
are turned one after the other.  By the symmetry of the covariance the effect of one of them, `y`, on the
centre is at most `cosh² (6 β)` times the range of the spin at `y` over the central spin.  The other boundary
spins act through a fixed field `m y`, which vanishes at distance at least `2` from the boundary. -/
theorem exists_influence_le {β : ℝ} (hβ : 0 ≤ β) {r : ℕ} (hr : 2 ≤ r) :
    ∃ m : Site → Site → ℝ, (∀ y, ∀ x ∈ openCube 0 (r - 1), m y x = 0) ∧
      ∀ g : Site → ℝ, influence β g r ≤ Real.cosh (6 * β) ^ 2 * ∑ y ∈ sphere 0 r,
        boxRange β (insert y (openCube 0 r))
          (mixedField (m y) (fun x => if x ∈ openCube 0 r then 1 else 0) g) {0} fun σ => spin (σ y) := by
  classical
  have hstep :
      ∀ s : Finset Site, s ⊆ sphere 0 r → ∀ y ∈ sphere 0 r, y ∉ s →
        ∃ m : Site → ℝ, (∀ x ∈ openCube 0 (r - 1), m x = 0) ∧
          ∀ g : Site → ℝ,
            boundaryMean β r (insert y s) g - boundaryMean β r s g ≤
              Real.cosh (6 * β) ^ 2 *
                boxRange β (insert y (openCube 0 r))
                  (mixedField m (fun x => if x ∈ openCube 0 r then 1 else 0) g)
                  {0} (fun σ => spin (σ y)) := by
    intro s hs y hy hys
    obtain ⟨m, hm, hmy, hchange⟩ :=
      exists_boundary_step (β := β) hr hs hy hys
    refine ⟨m, hm, ?_⟩
    intro g
    rw [hchange g]
    apply boxRange_spin_le_cosh_sq hβ
    · exact Finset.mem_insert.mpr
        (Or.inr (self_mem_openCube 0 (by omega)))
    · simp
    · exact hmy g
  obtain ⟨m, hm, hbound⟩ :=
    finite_boundary_telescope (sphere 0 r)
      (fun m : Site → ℝ => ∀ x ∈ openCube 0 (r - 1), m x = 0)
      (fun _ => 0) (by intro x hx; rfl)
      (fun s g => boundaryMean β r s g)
      (fun y m g =>
        boxRange β (insert y (openCube 0 r))
          (mixedField m (fun x => if x ∈ openCube 0 r then 1 else 0) g)
          {0} (fun σ => spin (σ y)))
      (Real.cosh (6 * β) ^ 2) hstep
  refine ⟨m, hm, ?_⟩
  intro g
  have h := hbound g
  rw [boundaryMean_sphere, boundaryMean_empty] at h
  exact h

end RandomFieldIsing
