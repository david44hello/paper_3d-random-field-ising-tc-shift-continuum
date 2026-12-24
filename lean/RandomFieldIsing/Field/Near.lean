-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.Geometry

/-!
# Odds bounds near a given coupling
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

/-- Pairwise bounds on conditional means pass to averages over any smaller pinned set. -/
private theorem abs_log_pinMean_div_le_of_pairwise
    {V : Type*} [Fintype V] [DecidableEq V]
    {w : (V → Bool) → ℝ} (hw : IsSpinWeight w)
    {P Q : Set V} (hQP : Q ⊆ P) (η : V → Bool)
    (F : (V → Bool) → ℝ) (M : ℝ)
    (hbase : 0 < pinMean w ∅ η F)
    (hcond : 0 < pinMean w Q η F)
    (hpair : ∀ σ τ : V → Bool,
      pinMean w P σ F ≤ Real.exp M * pinMean w P τ F) :
    |Real.log (pinMean w Q η F / pinMean w ∅ η F)| ≤ M := by
  classical
  have hupper : ∀ σ : V → Bool,
      pinMean w P σ F ≤ Real.exp M * pinMean w ∅ η F := by
    intro σ
    have hmean := pinMean_le_pinMean hw (∅ : Set V) η
      (F := fun _ => pinMean w P σ F)
      (G := fun τ => Real.exp M * pinMean w P τ F)
      (fun τ _ => hpair σ τ)
    rw [pinMean_const hw, pinMean_const_mul,
      pinMean_tower hw (Set.empty_subset P)] at hmean
    exact hmean
  have hlower : ∀ σ : V → Bool,
      pinMean w ∅ η F ≤ Real.exp M * pinMean w P σ F := by
    intro σ
    have hmean := pinMean_le_pinMean hw (∅ : Set V) η
      (F := fun τ => pinMean w P τ F)
      (G := fun _ => Real.exp M * pinMean w P σ F)
      (fun τ _ => hpair τ σ)
    rw [pinMean_tower hw (Set.empty_subset P), pinMean_const hw] at hmean
    exact hmean
  have hu : pinMean w Q η F ≤ Real.exp M * pinMean w ∅ η F := by
    have hmean := pinMean_le_pinMean hw Q η
      (F := fun σ => pinMean w P σ F)
      (G := fun _ => Real.exp M * pinMean w ∅ η F)
      (fun σ _ => hupper σ)
    rw [pinMean_tower hw hQP, pinMean_const hw] at hmean
    exact hmean
  have hl : pinMean w ∅ η F ≤ Real.exp M * pinMean w Q η F := by
    have hmean := pinMean_le_pinMean hw Q η
      (F := fun _ => pinMean w ∅ η F)
      (G := fun σ => Real.exp M * pinMean w P σ F)
      (fun σ _ => hlower σ)
    rw [pinMean_const hw, pinMean_const_mul, pinMean_tower hw hQP] at hmean
    exact hmean
  have hratio : 0 < pinMean w Q η F / pinMean w ∅ η F :=
    div_pos hcond hbase
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hbound :
        Real.exp (-M) ≤ pinMean w Q η F / pinMean w ∅ η F := by
      apply (le_div_iff₀ hbase).2
      have hexp : Real.exp (-M) * Real.exp M = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        Real.exp (-M) * pinMean w ∅ η F
            ≤ Real.exp (-M) * (Real.exp M * pinMean w Q η F) :=
          mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
        _ = pinMean w Q η F := by
          rw [← mul_assoc, hexp, one_mul]
    simpa only [Real.log_exp] using
      (Real.log_le_log (Real.exp_pos (-M)) hbound)
  · have hbound :
        pinMean w Q η F / pinMean w ∅ η F ≤ Real.exp M :=
      (div_le_iff₀ hbase).2 hu
    simpa only [Real.log_exp] using
      (Real.log_le_log hratio hbound)

/-- Two positive quantities whose logarithmic ratios to the same positive reference
are bounded by `b` differ by at most the factor `exp (2 * b)`. -/
private theorem le_exp_two_mul_of_abs_log_div_le
    {x y z b : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxlog : |Real.log (x / z)| ≤ b)
    (hylog : |Real.log (y / z)| ≤ b) :
    x ≤ Real.exp (2 * b) * y := by
  have hx' := (abs_le.mp hxlog).2
  have hy' := (abs_le.mp hylog).1
  rw [Real.log_div hx.ne' hz.ne'] at hx'
  rw [Real.log_div hy.ne' hz.ne'] at hy'
  have hlog : Real.log x - Real.log y ≤ 2 * b := by
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy] at hexp
  exact (div_le_iff₀ hy).mp hexp

/-- Given every spin outside `A`, the mean of an observable supported in `A`
depends on the exterior assignment only through a separating set `S`. -/
private theorem pinMean_compl_congr_of_separator
    {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (g : V → ℝ)
    {A S : Set V}
    (hsep : ∀ u ∈ A, ∀ v, v ∉ A → v ∉ S → J u v = 0)
    (F : (V → Bool) → ℝ)
    (hF : ∀ σ τ : V → Bool, (∀ x ∈ A, σ x = τ x) → F σ = F τ)
    {η η' : V → Bool} (hη : ∀ x ∈ S, η x = η' x) :
    pinMean (weight J g) Aᶜ η F = pinMean (weight J g) Aᶜ η' F := by
  classical
  have hfield :
      inducedField (fun v => v ∈ A) J g (fun v => η v)
        = inducedField (fun v => v ∈ A) J g (fun v => η' v) := by
    funext u
    dsimp only [inducedField]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : (v : V) ∈ S
    · rw [hη v hv]
    · simp only [hsep u u.property v v.property hv, zero_mul]
  have hobs :
      (fun ξ : {v // v ∈ A} → Bool =>
        F (glue (fun v => v ∈ A) ξ η))
        = (fun ξ : {v // v ∈ A} → Bool =>
          F (glue (fun v => v ∈ A) ξ η')) := by
    funext ξ
    apply hF
    intro x hx
    simp only [glue, dif_pos hx]
  change
    pinMean (weight J g) {v | ¬ v ∈ A} η F
      = pinMean (weight J g) {v | ¬ v ∈ A} η' F
  rw [pinMean_eq_gibbsMean J hJ g (fun v => v ∈ A) η F,
    pinMean_eq_gibbsMean J hJ g (fun v => v ∈ A) η' F,
    hfield, hobs]

/-- Pinning a separating exterior set is enough to determine the conditional
mean of an observable in the interior. -/
private theorem pinMean_separator_eq_compl
    {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (g : V → ℝ)
    (hw : IsSpinWeight (weight J g))
    {A S : Set V} (hSA : S ⊆ Aᶜ)
    (hsep : ∀ u ∈ A, ∀ v, v ∉ A → v ∉ S → J u v = 0)
    (F : (V → Bool) → ℝ)
    (hF : ∀ σ τ : V → Bool, (∀ x ∈ A, σ x = τ x) → F σ = F τ)
    (η : V → Bool) :
    pinMean (weight J g) S η F = pinMean (weight J g) Aᶜ η F := by
  classical
  calc
    pinMean (weight J g) S η F
        = pinMean (weight J g) S η
            (fun σ => pinMean (weight J g) Aᶜ σ F) :=
      (pinMean_tower hw hSA η F).symm
    _ = pinMean (weight J g) S η
          (fun _ => pinMean (weight J g) Aᶜ η F) := by
      apply pinMean_congr S (η := η) (η' := η) (fun _ _ => rfl)
      intro σ hσ
      exact pinMean_compl_congr_of_separator J hJ g hsep F hF hσ
    _ = pinMean (weight J g) Aᶜ η F := pinMean_const hw S η _

/-- At the reference coupling, the odds bound on the outer layer compares
all conditional probabilities obtained by pinning the exterior of `I`. -/
private theorem pinMean_inner_same_coupling
    {β b : ℝ} (hβ : 0 ≤ β)
    {B I : Finset Site} (hBI : B ⊆ I)
    (h : OddsBound β B (outerLayer I) b)
    (Λ : Finset Site) (hBΛ : B ⊆ Λ) (g : Site → ℝ)
    (η η' : Λ → Bool) (τ : Site → Bool) :
    pinMean
        (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
        {v : Λ | (v : Site) ∉ I} η
        (fun σ => agreeOn (B : Set Site) τ (extend Λ σ))
      ≤ Real.exp (2 * b) *
        pinMean
          (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
          {v : Λ | (v : Site) ∉ I} η'
          (fun σ => agreeOn (B : Set Site) τ (extend Λ σ)) := by
  classical
  let S : Finset Site := Λ ∩ outerLayer I
  let A : Set Λ := {v | (v : Site) ∈ I}
  let Q : Set Λ := Subtype.val ⁻¹' (S : Set Site)
  let F : (Λ → Bool) → ℝ :=
    fun σ => agreeOn (B : Set Site) τ (extend Λ σ)
  have hQA : Q ⊆ Aᶜ := by
    intro v hv
    change (v : Site) ∉ I
    change (v : Site) ∈ Λ ∩ outerLayer I at hv
    have hvO := (Finset.mem_inter.mp hv).2
    change (v : Site) ∈ (I.biUnion neighbours) \ I at hvO
    exact (Finset.mem_sdiff.mp hvO).2
  have hsep :
      ∀ u ∈ A, ∀ v : Λ, v ∉ A → v ∉ Q → coupling β u v = 0 := by
    intro u hu v hvA hvQ
    unfold coupling
    split_ifs with hadj
    · exfalso
      apply hvQ
      change (v : Site) ∈ Λ ∩ ((I.biUnion neighbours) \ I)
      refine Finset.mem_inter.mpr
        ⟨v.property, Finset.mem_sdiff.mpr ⟨?_, hvA⟩⟩
      exact Finset.mem_biUnion.mpr
        ⟨(u : Site), hu, mem_neighbours.mpr hadj⟩
    · rfl
  have hdep :
      ∀ σ σ' : Λ → Bool, (∀ v ∈ A, σ v = σ' v) → F σ = F σ' := by
    intro σ σ' hσ
    have hext :
        ∀ x ∈ (B : Set Site), extend Λ σ x = extend Λ σ' x := by
      intro x hx
      simpa only [extend, dif_pos (hBΛ hx)] using
        hσ (⟨x, hBΛ hx⟩ : Λ) (hBI hx)
    have hevent :
        (∀ x ∈ (B : Set Site), extend Λ σ x = τ x)
          ↔ (∀ x ∈ (B : Set Site), extend Λ σ' x = τ x) := by
      constructor
      · intro hs x hx
        rw [← hext x hx]
        exact hs x hx
      · intro hs x hx
        rw [hext x hx]
        exact hs x hx
    change agreeOn (B : Set Site) τ (extend Λ σ)
      = agreeOn (B : Set Site) τ (extend Λ σ')
    exact congrArg (fun p : Prop => if p then (1 : ℝ) else 0) (propext hevent)
  have hmarkov (ξ : Λ → Bool) :
      pinMean
          (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
          {v : Λ | (v : Site) ∉ I} ξ F
        = pinProb β Λ g (S : Set Site) (extend Λ ξ) (B : Set Site) τ := by
    have hM := pinMean_separator_eq_compl
      (fun u v : Λ => coupling β u v)
      (fun u v => coupling_comm β u v)
      (fun u : Λ => g u) (isSpinWeight_box hβ Λ g)
      hQA hsep F hdep ξ
    calc
      pinMean
          (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
          {v : Λ | (v : Site) ∉ I} ξ F
          = pinMean
              (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
              Q ξ F := hM.symm
      _ = pinProb β Λ g (S : Set Site) (extend Λ ξ) (B : Set Site) τ := by
        unfold pinProb boxPin
        change
          pinMean
              (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
              Q ξ F
            = pinMean
                (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
                Q (fun v : Λ => extend Λ ξ v) F
        apply pinMean_congr Q
        · intro v hv
          simp [extend]
        · intro σ hσ
          rfl
  have hSΛ : S ⊆ Λ := Finset.inter_subset_left
  have hBS : Disjoint B S := by
    apply Finset.disjoint_left.mpr
    intro x hxB hxS
    have hxO : x ∈ outerLayer I := (Finset.mem_inter.mp hxS).2
    change x ∈ (I.biUnion neighbours) \ I at hxO
    exact (Finset.mem_sdiff.mp hxO).2 (hBI hxB)
  have hBremaining : B ⊆ Λ \ S := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hBΛ hx, ?_⟩
    intro hxS
    exact (Finset.disjoint_left.mp hBS) hx hxS
  have hSbound : OddsBound β B S b := by
    intro Ω T k ζ hTS hBΩ hTΩ
    apply h Ω T k ζ ?_ hBΩ hTΩ
    intro x hx
    exact (Finset.mem_inter.mp (hTS hx)).2
  have hlogs (ξ : Λ → Bool) :
      |Real.log
        (pinProb β Λ g (S : Set Site) (extend Λ ξ) (B : Set Site) τ /
          boxExpect β Λ g (agreeOn (B : Set Site) τ))| ≤ b := by
    have hh := abs_log_pinProb_ratio_le hβ
      (Λ := Λ) (B := B) (P := ∅) (T := S)
      (by simp) hSΛ hBΛ (by simp) hBS hSbound g (extend Λ ξ) τ
    simpa only [Finset.coe_empty, Set.empty_union, pinProb, boxPin_empty] using hh
  have hbase : 0 < boxExpect β Λ g (agreeOn (B : Set Site) τ) :=
    boxExpect_agreeOn_pos β Λ g (by intro x hx; exact hBΛ hx) τ
  change
    pinMean
        (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
        {v : Λ | (v : Site) ∉ I} η F
      ≤ Real.exp (2 * b) *
        pinMean
          (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
          {v : Λ | (v : Site) ∉ I} η' F
  rw [hmarkov η, hmarkov η']
  exact le_exp_two_mul_of_abs_log_div_le
    (pinProb_pos hβ Λ S g (extend Λ η) hBremaining τ)
    (pinProb_pos hβ Λ S g (extend Λ η') hBremaining τ)
    hbase (hlogs η) (hlogs η')

/-- A uniform bound on the difference of exponents compares expectations
of every nonnegative observable. -/
private theorem gibbsMean_le_exp_mul_of_abs_interaction_sub_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (J J' : V → V → ℝ) (g g' : V → ℝ)
    (F : (V → Bool) → ℝ) (hF : ∀ σ, 0 ≤ F σ)
    (c : ℝ)
    (hc : ∀ σ, |interaction J g σ - interaction J' g' σ| ≤ c) :
    gibbsMean J g F ≤ Real.exp (2 * c) * gibbsMean J' g' F := by
  classical
  have hw : ∀ σ, weight J g σ ≤ Real.exp c * weight J' g' σ := by
    intro σ
    unfold weight
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hσ := (abs_le.mp (hc σ)).2
    linarith
  have hw' : ∀ σ, weight J' g' σ ≤ Real.exp c * weight J g σ := by
    intro σ
    unfold weight
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hσ := (abs_le.mp (hc σ)).1
    linarith
  let n : ℝ := ∑ σ, weight J g σ * F σ
  let n' : ℝ := ∑ σ, weight J' g' σ * F σ
  let Z : ℝ := partitionFn J g
  let Z' : ℝ := partitionFn J' g'
  have hZ : 0 < Z := partitionFn_pos J g
  have hZ' : 0 < Z' := partitionFn_pos J' g'
  have hn' : 0 ≤ n' := by
    dsimp only [n']
    exact Finset.sum_nonneg fun σ _ =>
      mul_nonneg (weight_pos J' g' σ).le (hF σ)
  have hnum : n ≤ Real.exp c * n' := by
    dsimp only [n, n']
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (hw σ) (hF σ)
  have hden : Z' ≤ Real.exp c * Z := by
    change (∑ σ, weight J' g' σ) ≤ Real.exp c * ∑ σ, weight J g σ
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => hw' σ
  have hratio : Z' / Z ≤ Real.exp c :=
    (div_le_iff₀ hZ).2 hden
  change n / Z ≤ Real.exp (2 * c) * (n' / Z')
  calc
    n / Z ≤ (Real.exp c * n') / Z :=
      div_le_div_of_nonneg_right hnum hZ.le
    _ = ((Real.exp c * n') / Z') * (Z' / Z) := by
      field_simp [ne_of_gt hZ, ne_of_gt hZ'] <;> ring
    _ ≤ ((Real.exp c * n') / Z') * Real.exp c :=
      mul_le_mul_of_nonneg_left hratio
        (div_nonneg (mul_nonneg (Real.exp_pos c).le hn') hZ'.le)
    _ = Real.exp (2 * c) * (n' / Z') := by
      rw [show 2 * c = c + c by ring, Real.exp_add]
      ring

/-- Rewrite a sum over a subtype as a sum with an indicator. -/
private theorem sum_subtype_eq_sum_ite
    {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Prop) [DecidablePred p] (f : V → ℝ) :
    (∑ v : {v // p v}, f v) = ∑ v : V, if p v then f v else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun v hv => (⟨v, (Finset.mem_filter.mp hv).2⟩ : {v // p v}))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro v hv w hw h
    exact congrArg Subtype.val h
  · intro v hv
    exact ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩, rfl⟩
  · intro v hv
    rfl

set_option maxRecDepth 4096 in
/-- The origin has six nearest neighbours. -/
private theorem card_neighbours_zero : (neighbours (0 : Site)).card = 6 := by
  decide

/-- Translation embeds the neighbours of any site into those of the origin. -/
private theorem card_neighbours_le_six (u : Site) : (neighbours u).card ≤ 6 := by
  classical
  let f : neighbours u → neighbours (0 : Site) :=
    fun v => ⟨(v : Site) - u, by
      apply mem_neighbours.mpr
      simpa only [sub_self] using
        (adjacent_sub u (v : Site) u).mpr (mem_neighbours.mp v.property)⟩
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    have hvw : (v : Site) - u = (w : Site) - u :=
      congrArg Subtype.val h
    simpa only [sub_add_cancel] using
      congrArg (fun z : Site => z + u) hvw
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, card_neighbours_zero] using hc

/-- The absolute couplings in any row sum to at most six times the strength. -/
private theorem sum_abs_coupling_le
    (δ : ℝ) (Λ : Finset Site) (u : Site) :
    (∑ v : Λ, |coupling δ u v|) ≤ 6 * |δ| := by
  classical
  let place : Λ ↪ Site :=
    ⟨fun v => v.val, fun a b h => Subtype.ext h⟩
  calc
    (∑ v : Λ, |coupling δ u v|)
        = ∑ w ∈ Finset.univ.map place, |coupling δ u w| := by
      exact (Finset.sum_map (Finset.univ : Finset Λ) place
        (fun w : Site => |coupling δ u w|)).symm
    _ = ∑ w ∈ (Finset.univ.map place).filter (Adjacent u), |δ| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : Adjacent u w <;> simp [coupling, hw]
    _ ≤ ∑ w ∈ neighbours u, |δ| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro w hw
        exact mem_neighbours.mpr (Finset.mem_filter.mp hw).2
      · intro w hw hnot
        exact abs_nonneg δ
    _ = (neighbours u).card * |δ| := by
      simp
    _ ≤ 6 * |δ| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg δ)
      exact_mod_cast card_neighbours_le_six u

/-- Splitting a coupling row into its interior and exterior preserves its bound. -/
private theorem sum_abs_coupling_inner_outer_le
    (δ : ℝ) (Λ I : Finset Site) (u : Site) :
    (∑ v : {v : Λ // (v : Site) ∈ I}, |coupling δ u v|) +
        (∑ v : {v : Λ // (v : Site) ∉ I}, |coupling δ u v|)
      ≤ 6 * |δ| := by
  classical
  calc
    (∑ v : {v : Λ // (v : Site) ∈ I}, |coupling δ u v|) +
        (∑ v : {v : Λ // (v : Site) ∉ I}, |coupling δ u v|)
        = ∑ v : Λ, |coupling δ u v| := by
      rw [sum_subtype_eq_sum_ite
          (fun v : Λ => (v : Site) ∈ I)
          (fun v : Λ => |coupling δ u v|),
        sum_subtype_eq_sum_ite
          (fun v : Λ => (v : Site) ∉ I)
          (fun v : Λ => |coupling δ u v|),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : (v : Site) ∈ I <;> simp [hv]
    _ ≤ 6 * |δ| := sum_abs_coupling_le δ Λ u

/-- Only bonds with an endpoint in `I` occur in the conditional exponent.
Their total contribution to its change is at most six per site of `I`. -/
private theorem abs_inner_interaction_sub_le
    {β₀ β : ℝ} {I : Finset Site}
    (Λ : Finset Site) (g : Site → ℝ) (η : Λ → Bool)
    (ξ : {v : Λ // (v : Site) ∈ I} → Bool) :
    |interaction
        (fun u v : {v : Λ // (v : Site) ∈ I} => coupling β u v)
        (inducedField (fun v : Λ => (v : Site) ∈ I)
          (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
          (fun v => η v)) ξ
      - interaction
        (fun u v : {v : Λ // (v : Site) ∈ I} => coupling β₀ u v)
        (inducedField (fun v : Λ => (v : Site) ∈ I)
          (fun u v : Λ => coupling β₀ u v) (fun u : Λ => g u)
          (fun v => η v)) ξ|
      ≤ 6 * |β - β₀| * I.card := by
  classical
  let T := {v : Λ // (v : Site) ∈ I}
  let E := {v : Λ // (v : Site) ∉ I}
  let a (u : T) : ℝ := ∑ v : T, |coupling (β - β₀) u v|
  let e (u : T) : ℝ := ∑ v : E, |coupling (β - β₀) u v|
  let X : ℝ :=
    ∑ u : T, ∑ v : T,
      coupling (β - β₀) u v * (spin (ξ u) * spin (ξ v))
  let Y : ℝ :=
    ∑ u : T,
      (∑ v : E, coupling (β - β₀) u v * spin (η v)) * spin (ξ u)
  have hcoup (u v : Site) :
      coupling β u v - coupling β₀ u v = coupling (β - β₀) u v := by
    by_cases h : Adjacent u v <;> simp [coupling, h]
  have hdiff :
      interaction
          (fun u v : {v : Λ // (v : Site) ∈ I} => coupling β u v)
          (inducedField (fun v : Λ => (v : Site) ∈ I)
            (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
            (fun v => η v)) ξ
        - interaction
          (fun u v : {v : Λ // (v : Site) ∈ I} => coupling β₀ u v)
          (inducedField (fun v : Λ => (v : Site) ∈ I)
            (fun u v : Λ => coupling β₀ u v) (fun u : Λ => g u)
            (fun v => η v)) ξ
        = (1 / 2) * X + Y := by
    dsimp only [X, Y, T, E]
    simp_rw [← hcoup]
    simp only [interaction, inducedField, sub_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hX : |X| ≤ ∑ u : T, a u := by
    dsimp only [X, a]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro u _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro v _
    simpa only [abs_mul, abs_spin, one_mul, mul_one] using
      (le_refl |coupling (β - β₀) u v|)
  have hY : |Y| ≤ ∑ u : T, e u := by
    dsimp only [Y, e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro u _
    rw [abs_mul, abs_spin, mul_one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro v _
    simpa only [abs_mul, abs_spin, mul_one] using
      (le_refl |coupling (β - β₀) u v|)
  have ha : 0 ≤ ∑ u : T, a u := by
    apply Finset.sum_nonneg
    intro u _
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  have hrow (u : T) : a u + e u ≤ 6 * |β - β₀| :=
    sum_abs_coupling_inner_outer_le (β - β₀) Λ I u
  have hcard : Fintype.card T ≤ I.card := by
    let f : T → I := fun v => ⟨(v : Λ).val, v.property⟩
    have hf : Function.Injective f := by
      intro v w h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : I => (z : Site)) h
    simpa only [Fintype.card_coe] using
      (Fintype.card_le_of_injective f hf)
  rw [hdiff]
  calc
    |(1 / 2) * X + Y| ≤ |(1 / 2 : ℝ) * X| + |Y| := abs_add_le _ _
    _ = (1 / 2) * |X| + |Y| := by
      rw [abs_mul]
      norm_num
    _ ≤ (1 / 2) * (∑ u : T, a u) + (∑ u : T, e u) :=
      add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num)) hY
    _ ≤ (∑ u : T, a u) + (∑ u : T, e u) := by
      linarith
    _ = ∑ u : T, (a u + e u) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ _u : T, 6 * |β - β₀| :=
      Finset.sum_le_sum fun u _ => hrow u
    _ = (6 * |β - β₀|) * (Fintype.card T : ℝ) := by
      simp [mul_comm]
    _ ≤ 6 * |β - β₀| * I.card := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hcard

/-- Changing the coupling in the conditional model on `I ∩ Λ` costs at most
`exp (12 * |β - β₀| * I.card)` for a nonnegative assignment indicator.

It suffices to bound the difference of the conditional Gibbs exponents by
`6 * |β - β₀| * I.card`; the numerator and partition function each incur
one such factor. -/
private theorem pinMean_inner_change_coupling
    {β₀ β : ℝ} {B I : Finset Site} (hBI : B ⊆ I)
    (Λ : Finset Site) (hBΛ : B ⊆ Λ) (g : Site → ℝ)
    (η : Λ → Bool) (τ : Site → Bool) :
    pinMean
        (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
        {v : Λ | (v : Site) ∉ I} η
        (fun σ => agreeOn (B : Set Site) τ (extend Λ σ))
      ≤ Real.exp (12 * |β - β₀| * I.card) *
        pinMean
          (weight (fun u v : Λ => coupling β₀ u v) (fun u : Λ => g u))
          {v : Λ | (v : Site) ∉ I} η
          (fun σ => agreeOn (B : Set Site) τ (extend Λ σ)) := by
  classical
  rw [pinMean_eq_gibbsMean
    (fun u v : Λ => coupling β u v)
    (fun u v => coupling_comm β u v)
    (fun u : Λ => g u)
    (fun v : Λ => (v : Site) ∈ I) η
    (fun σ => agreeOn (B : Set Site) τ (extend Λ σ))]
  rw [pinMean_eq_gibbsMean
    (fun u v : Λ => coupling β₀ u v)
    (fun u v => coupling_comm β₀ u v)
    (fun u : Λ => g u)
    (fun v : Λ => (v : Site) ∈ I) η
    (fun σ => agreeOn (B : Set Site) τ (extend Λ σ))]
  rw [show 12 * |β - β₀| * I.card =
    2 * (6 * |β - β₀| * I.card) by ring]
  apply gibbsMean_le_exp_mul_of_abs_interaction_sub_le
  · intro ξ
    exact agreeOn_nonneg _ _ _
  · intro ξ
    exact abs_inner_interaction_sub_le Λ g η ξ

/-- The local comparison needed for stability: after all sites outside `I` are pinned,
the probabilities of an assignment on `B` are uniformly comparable.

The remaining ingredients are the separator comparison at `β₀` and the comparison of
the conditional Gibbs weights when the coupling changes. -/
private theorem pinMean_inner_near
    {β₀ β b : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : 0 ≤ β)
    {B I : Finset Site} (hBI : B ⊆ I)
    (h : OddsBound β₀ B (outerLayer I) b)
    (Λ : Finset Site) (hBΛ : B ⊆ Λ) (g : Site → ℝ)
    (η η' : Λ → Bool) (τ : Site → Bool) :
    pinMean
        (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
        {v : Λ | (v : Site) ∉ I} η
        (fun σ => agreeOn (B : Set Site) τ (extend Λ σ))
      ≤ Real.exp (2 * b + 24 * |β - β₀| * I.card) *
        pinMean
          (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
          {v : Λ | (v : Site) ∉ I} η'
          (fun σ => agreeOn (B : Set Site) τ (extend Λ σ)) := by
  classical
  let p (γ : ℝ) (ξ : Λ → Bool) : ℝ :=
    pinMean
      (weight (fun u v : Λ => coupling γ u v) (fun u : Λ => g u))
      {v : Λ | (v : Site) ∉ I} ξ
      (fun σ => agreeOn (B : Set Site) τ (extend Λ σ))
  let c : ℝ := 12 * |β - β₀| * I.card
  have h1 : p β η ≤ Real.exp c * p β₀ η :=
    pinMean_inner_change_coupling hBI Λ hBΛ g η τ
  have h2 : p β₀ η ≤ Real.exp (2 * b) * p β₀ η' :=
    pinMean_inner_same_coupling hβ₀ hBI h Λ hBΛ g η η' τ
  have h3 := pinMean_inner_change_coupling
    (β₀ := β) (β := β₀) hBI Λ hBΛ g η' τ
  rw [abs_sub_comm β₀ β] at h3
  change p β₀ η' ≤ Real.exp c * p β η' at h3
  have hexp :
      Real.exp (2 * b + 24 * |β - β₀| * I.card)
        = Real.exp c * Real.exp (2 * b) * Real.exp c := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [c]
    ring
  change p β η ≤ Real.exp (2 * b + 24 * |β - β₀| * I.card) * p β η'
  calc
    p β η ≤ Real.exp c * p β₀ η := h1
    _ ≤ Real.exp c * (Real.exp (2 * b) * p β₀ η') :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ ≤ Real.exp c * (Real.exp (2 * b) * (Real.exp c * p β η')) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = Real.exp (2 * b + 24 * |β - β₀| * I.card) * p β η' := by
      rw [hexp]
      ring

/-- **Odds bounds are stable in the coupling.**  Let `B ⊆ I` and let `b` bound the log odds between `B`
and the layer around `I` at the coupling `β₀`, in every finite box and every field.  Then at every other
coupling `β` the log odds between `B` and any set outside `I` are at most `2 b + 24 |β - β₀| |I|`. -/
theorem oddsBound_near {β₀ β b : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : 0 ≤ β) {B I D : Finset Site} (hBI : B ⊆ I)
    (hD : Disjoint D I) (h : OddsBound β₀ B (outerLayer I) b) :
    OddsBound β B D (2 * b + 24 * |β - β₀| * I.card) := by
  classical
  intro Λ D' g τ hD'D hBΛ hD'Λ
  have hBset : (B : Set Site) ⊆ (Λ : Set Site) := by
    intro x hx
    exact hBΛ hx
  have hD'set : (D' : Set Site) ⊆ (Λ : Set Site) := by
    intro x hx
    exact hD'Λ hx
  have hBsub : B ⊆ Λ \ D' := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hBΛ hx, ?_⟩
    intro hxD'
    exact (Finset.disjoint_left.mp hD) (hD'D hxD') (hBI hx)
  have hbase :
      0 < boxExpect β Λ g (agreeOn (B : Set Site) τ) :=
    boxExpect_agreeOn_pos β Λ g hBset τ
  have hcond :
      0 < boxPin β Λ g (D' : Set Site) τ (agreeOn (B : Set Site) τ) := by
    simpa only [pinProb] using
      (pinProb_pos hβ Λ D' g τ hBsub τ)
  have hQP :
      (Subtype.val ⁻¹' (D' : Set Site) : Set Λ) ⊆
        {v : Λ | (v : Site) ∉ I} := by
    intro v hv hvI
    exact (Finset.disjoint_left.mp hD) (hD'D hv) hvI
  have hbase' :
      0 < pinMean
        (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u))
        ∅ (fun v : Λ => τ v)
        (fun σ => agreeOn (B : Set Site) τ (extend Λ σ)) := by
    rw [pinMean_empty]
    exact hbase
  have hlog := abs_log_pinMean_div_le_of_pairwise
    (isSpinWeight_box hβ Λ g) hQP
    (fun v : Λ => τ v)
    (fun σ : Λ → Bool => agreeOn (B : Set Site) τ (extend Λ σ))
    (2 * b + 24 * |β - β₀| * I.card)
    hbase' hcond
    (fun η η' => pinMean_inner_near hβ₀ hβ hBI h Λ hBΛ g η η' τ)
  rw [pinMean_empty] at hlog
  change
    |Real.log
      (boxPin β Λ g (D' : Set Site) τ (agreeOn (B : Set Site) τ) /
        boxExpect β Λ g (agreeOn (B : Set Site) τ))|
      ≤ 2 * b + 24 * |β - β₀| * I.card at hlog
  have hprod :
      (fun σ : Site → Bool =>
        agreeOn (D' : Set Site) τ σ * agreeOn (B : Set Site) τ σ)
        = agreeOn ((B ∪ D' : Finset Site) : Set Site) τ := by
    funext σ
    rw [Finset.coe_union, agreeOn_union, mul_comm]
  have hpin :
      boxPin β Λ g (D' : Set Site) τ (agreeOn (B : Set Site) τ)
        = assignmentMass (boxLaw β Λ g : Measure (Site → Bool)) (B ∪ D') τ /
          assignmentMass (boxLaw β Λ g : Measure (Site → Bool)) D' τ := by
    simp only [boxPin_eq_div hβ Λ g hD'set τ, hprod, boxExpect_agreeOn]
  simpa only [logOdds, hpin, boxExpect_agreeOn, div_div, mul_comm] using hlog

end RandomFieldIsing
