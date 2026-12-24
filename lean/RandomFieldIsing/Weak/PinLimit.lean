-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.SingleSite

/-!
# Pins as strong fields, and the covariance with a distant spin
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- A pinned mean is the limit of means in a strong field on the pinned sites. -/
theorem tendsto_strong_field {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (k : V → ℝ)
    (P : Finset V) (η : V → Bool) (F : (V → Bool) → ℝ) :
    Tendsto (fun t : ℝ => gibbsMean J (fun v => k v + if v ∈ P then t * spin (η v) else 0) F) atTop
      (𝓝 (pinMean (weight J k) P η F)) := by
  classical
  let φ : V → ℝ := fun v => if v ∈ P then spin (η v) else 0
  let L : (V → Bool) → ℝ := linearSpin φ
  let q : ℝ → (V → Bool) → ℝ :=
    fun t σ => weight J k σ * Real.exp (t * (L σ - (P.card : ℝ)))
  have hpair_le (a b : Bool) : spin a * spin b ≤ 1 := by
    cases a <;> cases b <;> norm_num [spin]
  have hpair_lt (a b : Bool) (hab : a ≠ b) : spin a * spin b < 1 := by
    cases a <;> cases b <;> norm_num [spin] at *
  have hLsum (σ : V → Bool) :
      L σ = ∑ v ∈ P, spin (η v) * spin (σ v) := by
    calc
      L σ = ∑ v : V, φ v * spin (σ v) := rfl
      _ = ∑ v ∈ P, φ v * spin (σ v) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ P)
        intro v hv hvP
        simp [φ, hvP]
      _ = ∑ v ∈ P, spin (η v) * spin (σ v) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [φ, hv]
  have hpw (σ : V → Bool) :
      pinWeight (weight J k) P η σ =
        if ∀ v ∈ P, σ v = η v then weight J k σ else 0 := by
    by_cases hσ : ∀ v ∈ P, σ v = η v
    · have hσ' : ∀ v ∈ P, η v = σ v := by
        intro v hv
        exact (hσ v hv).symm
      simp [pinWeight, Set.EqOn, hσ, hσ']
    · have hσ' : ¬ ∀ v ∈ P, η v = σ v := by
        intro hs
        apply hσ
        intro v hv
        exact (hs v hv).symm
      simp [pinWeight, Set.EqOn, hσ, hσ']
  have hq (σ : V → Bool) :
      Tendsto (fun t : ℝ => q t σ) atTop
        (𝓝 (pinWeight (weight J k) P η σ)) := by
    by_cases hσ : ∀ v ∈ P, σ v = η v
    · have hL : L σ = (P.card : ℝ) := by
        rw [hLsum]
        calc
          (∑ v ∈ P, spin (η v) * spin (σ v)) = ∑ v ∈ P, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [hσ v hv, spin_mul_self]
          _ = (P.card : ℝ) := by simp
      simpa only [q, hL, sub_self, mul_zero, Real.exp_zero, mul_one,
        hpw, if_pos hσ] using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℝ => weight J k σ) atTop (𝓝 (weight J k σ)))
    · have hbad := hσ
      push_neg at hbad
      obtain ⟨v, hv, hne⟩ := hbad
      have hlt :
          (∑ u ∈ P, spin (η u) * spin (σ u)) < ∑ u ∈ P, (1 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro u hu
          exact hpair_le _ _
        · exact ⟨v, hv, hpair_lt _ _ (Ne.symm hne)⟩
      have hLlt : L σ < (P.card : ℝ) := by
        calc
          L σ = ∑ u ∈ P, spin (η u) * spin (σ u) := hLsum σ
          _ < ∑ u ∈ P, (1 : ℝ) := hlt
          _ = (P.card : ℝ) := by simp
      have hneg : L σ - (P.card : ℝ) < 0 := sub_neg.mpr hLlt
      have htbot :
          Tendsto (fun t : ℝ => t * (L σ - (P.card : ℝ))) atTop atBot := by
        refine tendsto_atBot.2 ?_
        intro b
        filter_upwards [eventually_ge_atTop (b / (L σ - (P.card : ℝ)))] with t ht
        have hh := mul_le_mul_of_nonpos_right ht hneg.le
        simpa only [div_mul_cancel₀ b (ne_of_lt hneg)] using hh
      have he :
          Tendsto (fun t : ℝ => Real.exp (t * (L σ - (P.card : ℝ))))
            atTop (𝓝 (0 : ℝ)) :=
        Real.tendsto_exp_atBot.comp htbot
      have hz :
          Tendsto
            (fun t : ℝ => weight J k σ * Real.exp (t * (L σ - (P.card : ℝ))))
            atTop (𝓝 (weight J k σ * 0)) :=
        tendsto_const_nhds.mul he
      simpa only [q, hpw, if_neg hσ, mul_zero] using hz
  have hscaled (t : ℝ) (σ : V → Bool) :
      weight J (fun v => k v + if v ∈ P then t * spin (η v) else 0) σ =
        Real.exp (t * (P.card : ℝ)) * q t σ := by
    have hfield :
        (fun v => k v + if v ∈ P then t * spin (η v) else 0) =
          (fun v => k v + t * φ v) := by
      funext v
      by_cases hv : v ∈ P <;> simp [φ, hv]
    rw [hfield, weight_add_smul]
    change weight J k σ * Real.exp (t * L σ) =
      Real.exp (t * (P.card : ℝ)) *
        (weight J k σ * Real.exp (t * (L σ - (P.card : ℝ))))
    calc
      weight J k σ * Real.exp (t * L σ) =
          weight J k σ *
            (Real.exp (t * (P.card : ℝ)) *
              Real.exp (t * (L σ - (P.card : ℝ)))) := by
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
      _ = Real.exp (t * (P.card : ℝ)) *
          (weight J k σ * Real.exp (t * (L σ - (P.card : ℝ)))) := by ring
  have hquot (t : ℝ) :
      gibbsMean J (fun v => k v + if v ∈ P then t * spin (η v) else 0) F =
        (∑ σ : V → Bool, q t σ * F σ) / ∑ σ : V → Bool, q t σ := by
    calc
      gibbsMean J (fun v => k v + if v ∈ P then t * spin (η v) else 0) F =
          (Real.exp (t * (P.card : ℝ)) * (∑ σ : V → Bool, q t σ * F σ)) /
            (Real.exp (t * (P.card : ℝ)) * ∑ σ : V → Bool, q t σ) := by
        unfold gibbsMean partitionFn
        congr 1
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ hσ
          rw [hscaled]
          exact mul_assoc _ _ _
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ hσ
          exact hscaled t σ
      _ = (∑ σ : V → Bool, q t σ * F σ) / ∑ σ : V → Bool, q t σ :=
        mul_div_mul_left _ _ (Real.exp_ne_zero _)
  have hnonneg (σ : V → Bool) : 0 ≤ pinWeight (weight J k) P η σ := by
    rw [hpw]
    split_ifs
    · exact (weight_pos J k σ).le
    · exact le_rfl
  have hpos : 0 < ∑ σ : V → Bool, pinWeight (weight J k) P η σ := by
    apply Finset.sum_pos'
    · intro σ hσ
      exact hnonneg σ
    · refine ⟨η, Finset.mem_univ _, ?_⟩
      rw [pinWeight_of_agree (weight J k) (fun _ _ => rfl)]
      exact weight_pos J k η
  have hn :
      Tendsto (fun t : ℝ => ∑ σ : V → Bool, q t σ * F σ) atTop
        (𝓝 (∑ σ : V → Bool, pinWeight (weight J k) P η σ * F σ)) := by
    exact tendsto_finsetSum Finset.univ
      (fun σ _ => (hq σ).mul tendsto_const_nhds)
  have hd :
      Tendsto (fun t : ℝ => ∑ σ : V → Bool, q t σ) atTop
        (𝓝 (∑ σ : V → Bool, pinWeight (weight J k) P η σ)) := by
    exact tendsto_finsetSum Finset.univ (fun σ _ => hq σ)
  have hdiv := hn.div hd (ne_of_gt hpos)
  have hfun :
      ((fun t : ℝ => ∑ σ : V → Bool, q t σ * F σ) /
          (fun t : ℝ => ∑ σ : V → Bool, q t σ)) =
        (fun t : ℝ => (∑ σ : V → Bool, q t σ * F σ) /
          ∑ σ : V → Bool, q t σ) := by
    funext t
    simp only [Pi.div_apply]
  rw [hfun] at hdiv
  simpa only [hquot, pinMean] using hdiv

/-- **Distant pins move a spin little:** if two assignments of the pinned sites agree in the cube of radius `r`
around `i`, the pinned means of the spin at `i` differ by at most twice the plus mean at distance `r`. -/
theorem abs_boxPin_spin_sub_le {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {i : Site} {r : ℕ}
    (hΛ : openCube i r ⊆ Λ) (g : Site → ℝ) (P : Finset Site) (η η' : Site → Bool)
    (h : ∀ y ∈ openCube i r, y ∈ P → η y = η' y) :
    |boxPin β Λ g P η (fun σ => spin (σ i)) - boxPin β Λ g P η' fun σ => spin (σ i)| ≤ 2 * plusMean β r := by
  classical
  let p : Finset Λ := Finset.univ.filter fun v => (v : Site) ∈ P
  let G : (Site → Bool) → ℝ → Site → ℝ :=
    fun ζ t y => g y + if y ∈ P then t * spin (ζ y) else 0
  have hp (v : Λ) : v ∈ p ↔ (v : Site) ∈ P := by
    simp [p]
  have hps : (p : Set Λ) = Subtype.val ⁻¹' (P : Set Site) := by
    ext v
    exact hp v
  have hfield (ζ : Site → Bool) (t : ℝ) :
      (fun v : Λ => g v + if v ∈ p then t * spin (ζ v) else 0) =
        (fun v : Λ => G ζ t v) := by
    funext v
    change g v + (if v ∈ p then t * spin (ζ v) else 0) =
      g v + (if (v : Site) ∈ P then t * spin (ζ v) else 0)
    simp only [hp v]
  have hlim (ζ : Site → Bool) :
      Tendsto (fun t : ℝ => boxMean β Λ (G ζ t) i) atTop
        (𝓝 (boxPin β Λ g P ζ (fun σ => spin (σ i)))) := by
    have ht := tendsto_strong_field
      (fun u v : Λ => coupling β u v) (fun v : Λ => g v)
      p (fun v : Λ => ζ v) (fun σ : Λ → Bool => spin (extend Λ σ i))
    simpa only [hfield, hps, boxMean, boxExpect, boxPin] using ht
  have hbound (t : ℝ) :
      |boxMean β Λ (G η t) i - boxMean β Λ (G η' t) i| ≤
        2 * plusMean β r := by
    refine abs_boxMean_sub_le dingSongSunComparison hβ Λ i r hΛ
      (G η t) (G η' t) ?_
    intro y hy
    by_cases hyP : y ∈ P
    · simp only [G, if_pos hyP, h y hy hyP]
    · simp only [G, if_neg hyP]
  exact le_of_tendsto ((hlim η).sub (hlim η')).abs
    (Filter.Eventually.of_forall hbound)

/-- **The covariance across a separating set.**  The set `S` separates the region `I`, which contains the pins `P`
and the site `i`, from the spins of `F`, and it has no site in the cube of radius `r` around `i`.  Then the pinned
covariance of `F` with the spin at `i` is at most twice the plus mean at distance `r` times the range of `F` over `S`. -/
theorem abs_boxPin_cov_spin_le {β : ℝ} (hβ : 0 ≤ β) {Λ S P : Finset Site} {I : Set Site} (hSΛ : S ⊆ Λ)
    (hPI : (P : Set Site) ⊆ I) (hSI : ∀ x ∈ S, x ∉ I)
    (hsep : ∀ u ∈ I, ∀ v, Adjacent u v → v ∈ I ∨ v ∈ S) {i : Site} (hi : i ∈ I) {r : ℕ} (hr : 1 ≤ r)
    (hΛ : openCube i r ⊆ Λ) (hSr : Disjoint S (openCube i r)) (g : Site → ℝ) (η : Site → Bool)
    {F : (Site → Bool) → ℝ} (hF : Monotone F) (hFI : DependsOn F Iᶜ) :
    |boxPin β Λ g P η (fun σ => F σ * spin (σ i))
        - boxPin β Λ g P η F * boxPin β Λ g P η fun σ => spin (σ i)|
      ≤ 2 * plusMean β r * boxRange β Λ g S F := by
  classical
  set w := weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) with hwdef
  have hw : IsSpinWeight w := isSpinWeight_box hβ Λ g
  have hiΛ : i ∈ Λ := hΛ (mem_openCube.mpr fun j => by constructor <;> omega)
  set P' : Set Λ := Subtype.val ⁻¹' (P : Set Site) with hP'
  set S' : Set Λ := Subtype.val ⁻¹' (S : Set Site) with hS'
  set I' : Set Λ := Subtype.val ⁻¹' I with hI'
  set η' : Λ → Bool := fun v => η v with hη'
  set F' : (Λ → Bool) → ℝ := fun σ => F (extend Λ σ) with hF'
  set W' : (Λ → Bool) → ℝ := fun σ => spin (extend Λ σ i) with hW'
  have hmono : Monotone F' := fun _ _ h => hF (extend_mono Λ h)
  have hsymm : ∀ u v : Λ, coupling β u v = coupling β v u := fun u v => coupling_comm β u v
  have hJ0 : ∀ u v : Λ, 0 ≤ coupling β u v := fun u v => coupling_nonneg hβ _ _
  have hPI' : P' ⊆ I' := fun x hx => hPI hx
  have hFdep : ∀ σ τ : Λ → Bool, (∀ x, x ∉ I' → σ x = τ x) → F' σ = F' τ := fun σ τ h =>
    hFI fun x hx => by
      by_cases hxΛ : x ∈ Λ
      · simp only [extend, dif_pos hxΛ]
        exact h ⟨x, hxΛ⟩ hx
      · simp only [extend, dif_neg hxΛ]
  have hsepI : ∀ u ∈ I', ∀ v : Λ, v ∉ I' → v ∉ S' → coupling β u v = 0 := fun u hu v hv hvS => by
    refine if_neg fun hadj => ?_
    exact (hsep u hu v hadj).elim hv hvS
  -- the pins `P` do not act on `F` when the spins of `S` are given
  have hfS : ∀ σ : Λ → Bool, pinMean w (P' ∪ S') σ F' = pinMean w S' σ F' := by
    intro σ
    let A : (Λ → Bool) → ℝ := fun τ => if ∀ x ∈ P', τ x = σ x then 1 else 0
    have hA : ∀ τ ρ : Λ → Bool, (∀ x, x ∈ I' ∨ x ∈ S' → τ x = ρ x) → A τ = A ρ := fun τ ρ h => by
      have hiff : (∀ x ∈ P', τ x = σ x) ↔ ∀ x ∈ P', ρ x = σ x :=
        ⟨fun ht x hx => (h x (Or.inl (hPI' hx))).symm.trans (ht x hx),
          fun ht x hx => (h x (Or.inl (hPI' hx))).trans (ht x hx)⟩
      by_cases ht : ∀ x ∈ P', τ x = σ x
      · simp only [A, if_pos ht, if_pos (hiff.mp ht)]
      · simp only [A, if_neg ht, if_neg fun h' => ht (hiff.mpr h')]
    have hpw : ∀ τ, pinWeight w (P' ∪ S') σ τ = pinWeight w S' σ τ * A τ := by
      intro τ
      by_cases hS : ∀ x ∈ S', τ x = σ x
      · by_cases hP : ∀ x ∈ P', τ x = σ x
        · rw [pinWeight_of_agree w (P := P' ∪ S') fun x hx => hx.elim (hP x) (hS x),
            pinWeight_of_agree w hS]
          simp only [A, if_pos hP, mul_one]
        · rw [pinWeight_of_not w (P := P' ∪ S') fun h => hP fun x hx => h x (Or.inl hx)]
          simp only [A, if_neg hP, mul_zero]
      · rw [pinWeight_of_not w (P := P' ∪ S') fun h => hS fun x hx => h x (Or.inr hx),
          pinWeight_of_not w hS, zero_mul]
    have hZS := sum_pinWeight_pos hw S' σ
    have hZQ := sum_pinWeight_pos hw (P' ∪ S') σ
    have hcov : pinCov w S' σ F' A = 0 :=
      pinCov_eq_zero (fun u v : Λ => coupling β u v) hJ0 hsymm (fun u : Λ => g u) hsepI hFdep hA σ
    have h1 : ∑ τ, pinWeight w S' σ τ * A τ * F' τ
        = pinMean w S' σ (fun τ => F' τ * A τ) * ∑ τ, pinWeight w S' σ τ := by
      rw [pinMean, div_mul_cancel₀ _ hZS.ne']
      exact Finset.sum_congr rfl fun τ _ => by ring
    have h2 : ∑ τ, pinWeight w S' σ τ * A τ = pinMean w S' σ A * ∑ τ, pinWeight w S' σ τ := by
      rw [pinMean, div_mul_cancel₀ _ hZS.ne']
    rw [pinMean, div_eq_iff hZQ.ne']
    simp only [hpw]
    rw [h1, h2, sub_eq_zero.mp hcov]
    ring
  -- given the spins of `P` and `S`, the function and the spin are independent
  have h0 : ∀ σ : Λ → Bool, pinCov w (P' ∪ S') σ F' W' = 0 := fun σ => by
    refine pinCov_eq_zero (fun u v : Λ => coupling β u v) hJ0 hsymm (fun u : Λ => g u) (I := I' \ P')
      (S := P' ∪ S') (fun u hu v hv hvQ => ?_) (fun τ ρ h => hFdep τ ρ fun x hx => h x fun hx' => hx hx'.1)
      (fun τ ρ h => ?_) σ
    · refine hsepI u hu.1 v (fun hvI => ?_) fun hvS => hvQ (Or.inr hvS)
      exact hv ⟨hvI, fun hvP => hvQ (Or.inl hvP)⟩
    · have hx : τ ⟨i, hiΛ⟩ = ρ ⟨i, hiΛ⟩ := by
        by_cases hiP : (⟨i, hiΛ⟩ : Λ) ∈ P'
        · exact h _ (Or.inr (Or.inl hiP))
        · exact h _ (Or.inl ⟨hi, hiP⟩)
      simp only [hW', extend, dif_pos hiΛ, hx]
  -- the range of the mean of `F`
  have hlo : ∀ σ : Λ → Bool, pinMean w S' (fun _ => false) F' ≤ pinMean w (P' ∪ S') σ F' := fun σ => by
    rw [hfS]
    exact pinMean_mono_pins hw (fun x _ => Bool.false_le _) hmono
  have hhi : ∀ σ : Λ → Bool, pinMean w (P' ∪ S') σ F' ≤ pinMean w S' (fun _ => true) F' := fun σ => by
    rw [hfS]
    exact pinMean_mono_pins hw (fun x _ => Bool.le_true _) hmono
  have hrange : boxRange β Λ g S F = pinMean w S' (fun _ => true) F' - pinMean w S' (fun _ => false) F' := rfl
  -- the mean of the spin at `i`
  have hφ : ∀ σ : Λ → Bool, (∀ x ∈ P', σ x = η' x) →
      |pinMean w (P' ∪ S') σ W' - pinMean w (P' ∪ S') η' W'| ≤ 2 * plusMean β r := by
    intro σ hσ
    have h := abs_boxPin_spin_sub_le hβ hΛ g (P ∪ S) (extend Λ σ) η fun y hy hyPS => by
      rcases Finset.mem_union.mp hyPS with hyP | hyS
      · have hyΛ := hΛ hy
        simp only [extend, dif_pos hyΛ]
        exact hσ ⟨y, hyΛ⟩ hyP
      · exact absurd hy (Finset.disjoint_left.mp hSr hyS)
    have hext : (fun v : Λ => extend Λ σ v) = σ := funext fun v => by
      simp only [extend, dif_pos v.2]
    have hset : (Subtype.val ⁻¹' ((P ∪ S : Finset Site) : Set Site) : Set Λ) = P' ∪ S' := by
      rw [Finset.coe_union, Set.preimage_union]
    unfold boxPin at h
    rw [hext, hset] at h
    exact h
  -- the total covariance
  change |pinCov w P' η' F' W'| ≤ _
  rw [pinCov_total hw (Set.subset_union_left : P' ⊆ P' ∪ S') η' F' W']
  simp only [h0]
  rw [pinMean_const hw, add_zero, hrange]
  set f : (Λ → Bool) → ℝ := fun σ => pinMean w (P' ∪ S') σ F' with hf
  set φ : (Λ → Bool) → ℝ := fun σ => pinMean w (P' ∪ S') σ W' with hφdef
  set m := pinMean w P' η' f with hm
  have hmlo : pinMean w S' (fun _ => false) F' ≤ m := by
    have h := pinMean_le_pinMean hw P' η' (F := fun _ => pinMean w S' (fun _ => false) F') (G := f)
      fun σ _ => hlo σ
    rwa [pinMean_const hw] at h
  have hmhi : m ≤ pinMean w S' (fun _ => true) F' := by
    have h := pinMean_le_pinMean hw P' η' (F := f) (G := fun _ => pinMean w S' (fun _ => true) F')
      fun σ _ => hhi σ
    rwa [pinMean_const hw] at h
  have key : pinCov w P' η' f φ = pinMean w P' η' fun σ => (f σ - m) * (φ σ - φ η') := by
    have h : (fun σ => (f σ - m) * (φ σ - φ η')) = fun σ => f σ * φ σ - φ η' * f σ - (m * φ σ - m * φ η') :=
      funext fun σ => by ring
    rw [h, pinMean_sub, pinMean_sub, pinMean_sub, pinMean_const_mul, pinMean_const_mul, pinMean_const hw]
    unfold pinCov
    ring
  rw [key]
  refine abs_pinMean_le_of_le hw P' η' fun σ hσ => ?_
  rw [abs_mul, mul_comm]
  refine mul_le_mul (hφ σ hσ) (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
    ((abs_nonneg _).trans (hφ σ hσ))
  · have := hlo σ
    simp only [hf]
    linarith
  · have := hhi σ
    simp only [hf]
    linarith

end RandomFieldIsing
