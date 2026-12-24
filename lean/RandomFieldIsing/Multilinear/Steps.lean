-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Multilinear.Products

/-!
# Step kernels on boxes

Space is cut into boxes of side `1 / m`.  At the scale `R` the box of the site `i` is `⌊m i / R⌋`, coordinate by
coordinate.  A step kernel is a function of finite sets `S` of sites that depends only on the set of the boxes of `S`, and is
zero if two sites of `S` lie in the same box.  Its multilinear polynomial is a polynomial of the sums over the boxes.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- The sites `i` with `-L R ≤ i k < L R` for all coordinates `k`. -/
noncomputable def window (L : ℕ) (R : ℝ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Ico ⌈-((L : ℝ) * R)⌉ ⌈(L : ℝ) * R⌉

/-- The box of the site `i`: the integer parts of `m i / R`. -/
noncomputable def boxOf (m : ℕ) (R : ℝ) (i : Site) : Site := fun k => ⌊(m : ℝ) * i k / R⌋

/-- The boxes in `[-L, L)³`. -/
def boxes (L m : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Ico (-((L : ℤ) * m)) (L * m)

/-- The sites of a box. -/
noncomputable def boxSites (m : ℕ) (R : ℝ) (a : Site) : Finset Site :=
  Fintype.piFinset fun k => Finset.Ico ⌈(a k : ℝ) * R / m⌉ ⌈((a k : ℝ) + 1) * R / m⌉

open scoped Classical in
/-- The step kernel with the values `c T` at the sets `T` of boxes. -/
noncomputable def stepKernel (L m : ℕ) (c : Finset Site → ℝ) (R : ℝ) (S : Finset Site) : ℝ :=
  if Set.InjOn (boxOf m R) S ∧ S.image (boxOf m R) ⊆ boxes L m then c (S.image (boxOf m R)) else 0

theorem mem_boxSites {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {a i : Site} :
    i ∈ boxSites m R a ↔ boxOf m R i = a := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [boxSites, Fintype.mem_piFinset, funext_iff]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, boxOf, Int.floor_eq_iff, div_le_iff₀ hm0, lt_div_iff₀ hm0,
    le_div_iff₀ hR, div_lt_iff₀ hR, mul_comm (m : ℝ)]

theorem mem_window {L : ℕ} {R : ℝ} {i : Site} : i ∈ window L R ↔ ∀ k, -((L : ℝ) * R) ≤ i k ∧ (i k : ℝ) < L * R := by
  rw [window, Fintype.mem_piFinset]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

/-- The box of a site of the window is one of the boxes in `[-L, L)³`. -/
theorem boxOf_mem_boxes {L m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {i : Site} (hi : i ∈ window L R) :
    boxOf m R i ∈ boxes L m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [boxes, Fintype.mem_piFinset]
  intro k
  obtain ⟨h1, h2⟩ := mem_window.mp hi k
  rw [Finset.mem_Ico, boxOf, Int.le_floor, Int.floor_lt, le_div_iff₀ hR, div_lt_iff₀ hR]
  push_cast
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hm0.le]
  · nlinarith [mul_lt_mul_of_pos_left h2 hm0]

theorem boxSites_subset_window {L m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {a : Site} (ha : a ∈ boxes L m) :
    boxSites m R a ⊆ window L R := fun i hi => by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mem_boxSites hm hR] at hi
  rw [mem_window]
  intro k
  have hak := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ha k)
  have h1 : (-((L : ℝ) * m)) ≤ a k := by exact_mod_cast hak.1
  have h2 : (a k : ℝ) + 1 ≤ L * m := by exact_mod_cast hak.2
  have h3 := (Int.floor_eq_iff.mp (congrFun hi k))
  rw [le_div_iff₀ hR, div_lt_iff₀ hR] at h3
  constructor
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hm0, mul_le_mul_of_nonneg_right h1 hR.le, h3.1]
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hm0.le, mul_le_mul_of_nonneg_right h2 hR.le, h3.2]

theorem disjoint_boxSites {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {a b : Site} (hab : a ≠ b) :
    Disjoint (boxSites m R a) (boxSites m R b) :=
  Finset.disjoint_left.mpr fun i hi hj => hab (by
    rw [mem_boxSites hm hR] at hi hj
    exact hi.symm.trans hj)

/-- The integer part from above of `x R`, divided by `R`, tends to `x`. -/
theorem tendsto_ceil_mul_div (x : ℝ) : Tendsto (fun R : ℝ => (⌈x * R⌉ : ℝ) / R) atTop (𝓝 x) := by
  have h1 : Tendsto (fun R : ℝ => x + R⁻¹) atTop (𝓝 x) := by simpa using tendsto_inv_atTop_zero.const_add x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [le_div_iff₀ hR]
    exact Int.le_ceil _
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [div_le_iff₀ hR, add_mul, inv_mul_cancel₀ hR.ne']
    exact (Int.ceil_lt_add_one _).le

/-- The number of sites of a box is asymptotically `R³ / m³`. -/
theorem tendsto_card_boxSites {m : ℕ} (hm : 1 ≤ m) (a : Site) :
    Tendsto (fun R : ℝ => ((boxSites m R a).card : ℝ) / R ^ 3) atTop (𝓝 (((m : ℝ)⁻¹) ^ 3)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hone : ∀ k : Fin 3, Tendsto (fun R : ℝ =>
      ((Finset.Ico ⌈(a k : ℝ) * R / m⌉ ⌈((a k : ℝ) + 1) * R / m⌉).card : ℝ) / R) atTop (𝓝 ((m : ℝ)⁻¹)) := fun k => by
    have h := (tendsto_ceil_mul_div (((a k : ℝ) + 1) / m)).sub (tendsto_ceil_mul_div ((a k : ℝ) / m))
    have hlim : ((a k : ℝ) + 1) / m - (a k : ℝ) / m = (m : ℝ)⁻¹ := by
      field_simp
      ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hle : ⌈(a k : ℝ) * R / m⌉ ≤ ⌈((a k : ℝ) + 1) * R / m⌉ := Int.ceil_le_ceil (by gcongr; linarith)
    have hcard : ((⌈((a k : ℝ) + 1) * R / m⌉ - ⌈(a k : ℝ) * R / m⌉).toNat : ℝ)
        = (⌈((a k : ℝ) + 1) * R / m⌉ : ℝ) - ⌈(a k : ℝ) * R / m⌉ := by
      have h1 : (((⌈((a k : ℝ) + 1) * R / m⌉ - ⌈(a k : ℝ) * R / m⌉).toNat : ℤ) : ℝ)
          = ((⌈((a k : ℝ) + 1) * R / m⌉ - ⌈(a k : ℝ) * R / m⌉ : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by linarith)]
      rw [Int.cast_sub] at h1
      exact h1
    rw [Int.card_Ico, hcard, ← sub_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have h := tendsto_finset_prod (Finset.univ : Finset (Fin 3)) fun k _ => hone k
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine h.congr fun R => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, boxSites, Fintype.card_piFinset]
  push_cast
  rfl

open scoped Classical in
/-- The product over a set `T` of boxes of the sums over the boxes is the sum over the sets with exactly one site in each box
of `T`. -/
theorem prod_sum_boxes {𝕜 : Type*} [CommSemiring 𝕜] {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {Λ T : Finset Site}
    (hT : ∀ a ∈ T, boxSites m R a ⊆ Λ) (y : Site → 𝕜) :
    ∏ a ∈ T, ∑ i ∈ boxSites m R a, y i
      = ∑ S ∈ Λ.powerset.filter fun S : Finset Site => Set.InjOn (boxOf m R) (S : Set Site) ∧ S.image (boxOf m R) = T,
          ∏ i ∈ S, y i := by
  classical
  rw [Finset.prod_sum]
  have hbox : ∀ p ∈ T.pi fun a => boxSites m R a, ∀ a (ha : a ∈ T), boxOf m R (p a ha) = a := fun p hp a ha =>
    (mem_boxSites hm hR).mp (Finset.mem_pi.mp hp a ha)
  refine Finset.sum_bij (fun p _ => T.attach.image fun a => p a.1 a.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      exact hT a.1 a.2 (Finset.mem_pi.mp hp a.1 a.2)
    · intro i hi j hj hij
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
      rw [hbox p hp, hbox p hp] at hij
      rw [Subtype.ext hij]
    · ext a
      rw [Finset.image_image, Finset.mem_image]
      constructor
      · rintro ⟨b, _, rfl⟩
        rw [Function.comp_apply, hbox p hp]
        exact b.2
      · exact fun ha => ⟨⟨a, ha⟩, Finset.mem_attach _ _, hbox p hp a ha⟩
  · intro p hp p' hp' h
    funext a ha
    have h1 : p a ha ∈ T.attach.image fun a => p' a.1 a.2 := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h1
    have h2 : b.1 = a := by rw [← hbox p' hp' b.1 b.2, hb, hbox p hp]
    obtain ⟨b, hbT⟩ := b
    subst h2
    exact hb.symm
  · intro S hS
    obtain ⟨hSΛ, hinj, himg⟩ := Finset.mem_filter.mp hS
    have hex : ∀ a ∈ T, ∃ i ∈ S, boxOf m R i = a := fun a ha => by
      rw [← himg] at ha
      exact Finset.mem_image.mp ha
    choose p hpS hpbox using hex
    refine ⟨p, Finset.mem_pi.mpr fun a ha => (mem_boxSites hm hR).mpr (hpbox a ha), ?_⟩
    ext i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact hpS a.1 a.2
    · intro hi
      have ha : boxOf m R i ∈ T := by
        rw [← himg]
        exact Finset.mem_image_of_mem _ hi
      exact ⟨⟨_, ha⟩, Finset.mem_attach _ _, hinj (hpS _ ha) hi (hpbox _ ha)⟩
  · intro p hp
    rw [Finset.prod_image]
    intro a _ b _ hab
    simp only at hab
    exact Subtype.ext (by rw [← hbox p hp a.1 a.2, hab, hbox p hp])

/-- The polynomial of a step kernel is a polynomial of the box sums. -/
theorem multilinear_stepKernel {L m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (c : Finset Site → ℝ) (y : Site → ℝ) :
    multilinear (window L R).powerset (stepKernel L m c R) y
      = ∑ T ∈ (boxes L m).powerset, c T * ∏ a ∈ T, ∑ i ∈ boxSites m R a, y i := by
  classical
  have hterm : ∀ T ∈ (boxes L m).powerset, c T * ∏ a ∈ T, ∑ i ∈ boxSites m R a, y i
      = ∑ S ∈ (window L R).powerset, if Set.InjOn (boxOf m R) S ∧ S.image (boxOf m R) = T
          then c T * ∏ i ∈ S, y i else 0 := fun T hT => by
    rw [prod_sum_boxes hm hR (fun a ha => boxSites_subset_window hm hR (Finset.mem_powerset.mp hT ha)) y,
      Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, multilinear]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [stepKernel]
  by_cases h : Set.InjOn (boxOf m R) S ∧ S.image (boxOf m R) ⊆ boxes L m
  · rw [if_pos h, Finset.sum_eq_single_of_mem (S.image (boxOf m R)) (Finset.mem_powerset.mpr h.2), if_pos ⟨h.1, rfl⟩]
    intro T _ hT
    exact if_neg fun h' => hT h'.2.symm
  · rw [if_neg h, zero_mul]
    refine (Finset.sum_eq_zero fun T hT => if_neg fun h' => h ⟨h'.1, ?_⟩).symm
    rw [h'.2]
    exact Finset.mem_powerset.mp hT

end RandomFieldIsing
