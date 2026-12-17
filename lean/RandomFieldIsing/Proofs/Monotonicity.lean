-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Defs.Ising
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Monotonicity of pinned Gibbs means for ferromagnetic couplings

For nonnegative couplings the Gibbs weight on the distributive lattice `V → Bool` is
log-supermodular: `w σ * w σ' ≤ w (σ ⊓ σ') * w (σ ⊔ σ')`. The Holley inequality then compares the
means of an increasing observable over two sets `S₁`, `S₂` of allowed configurations whenever
`σ ∈ S₁`, `σ' ∈ S₂` imply `σ ⊓ σ' ∈ S₁` and `σ ⊔ σ' ∈ S₂`. Pinned sets have this property, which
gives:

* with extra pins on a set `U` disjoint from `B`, the mean for any assignment of the spins of `B`
  lies between the all-minus and the all-plus pinned means;
* the oscillation `D(F, B)` increases with `B`;
* extra pins on a set `W` disjoint from `B`, averaged over the Gibbs law, do not increase the
  oscillation (the conditioned plus mean is increasing in the pins, the plus-pinned law dominates
  the free law, and the tower property of conditional means closes the argument).
-/

@[expose] public section

namespace RandomFieldIsing

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Log-supermodularity of the Gibbs weight -/

lemma monotonicity_bool_inf (x y : Bool) : x ⊓ y = (x && y) := rfl

lemma monotonicity_bool_sup (x y : Bool) : x ⊔ y = (x || y) := rfl

/-- The product of two spins is supermodular on `{±1}²` (stated on the Boolean values). -/
lemma monotonicity_spin_pair_bool (x y z t : Bool) :
    ((if x then 1 else -1 : ℝ) * (if y then 1 else -1) + (if z then 1 else -1) *
        (if t then 1 else -1)) ≤
      (if (x && z) then 1 else -1 : ℝ) * (if (y && t) then 1 else -1) +
        (if (x || z) then 1 else -1) * (if (y || t) then 1 else -1) := by
  cases x <;> cases y <;> cases z <;> cases t <;> norm_num

omit [Fintype V] [DecidableEq V] in
/-- The product of two spins is supermodular on `{±1}²`. -/
lemma monotonicity_spin_pair (a b : V → Bool) (u v : V) :
    spin a u * spin a v + spin b u * spin b v ≤
      spin (a ⊓ b) u * spin (a ⊓ b) v + spin (a ⊔ b) u * spin (a ⊔ b) v :=
  monotonicity_spin_pair_bool (a u) (a v) (b u) (b v)

/-- A single spin is modular (stated on the Boolean values). -/
lemma monotonicity_spin_modular_bool (x z : Bool) :
    ((if x then 1 else -1 : ℝ) + (if z then 1 else -1)) =
      (if (x && z) then 1 else -1 : ℝ) + (if (x || z) then 1 else -1) := by
  cases x <;> cases z <;> norm_num

omit [Fintype V] [DecidableEq V] in
/-- A single spin is modular. -/
lemma monotonicity_spin_modular (a b : V → Bool) (v : V) :
    spin a v + spin b v = spin (a ⊓ b) v + spin (a ⊔ b) v :=
  monotonicity_spin_modular_bool (a v) (b v)

omit [DecidableEq V] in
lemma monotonicity_energy_supermod {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (a b : V → Bool) :
    energy J h a + energy J h b ≤ energy J h (a ⊓ b) + energy J h (a ⊔ b) := by
  have hpair : ∑ u, ∑ v, J u v * spin a u * spin a v + ∑ u, ∑ v, J u v * spin b u * spin b v ≤
      ∑ u, ∑ v, J u v * spin (a ⊓ b) u * spin (a ⊓ b) v +
        ∑ u, ∑ v, J u v * spin (a ⊔ b) u * spin (a ⊔ b) v := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have := mul_le_mul_of_nonneg_left (monotonicity_spin_pair a b u v) (hJ u v)
    linarith
  have hfield : ∑ v, h v * spin a v + ∑ v, h v * spin b v =
      ∑ v, h v * spin (a ⊓ b) v + ∑ v, h v * spin (a ⊔ b) v := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_add, ← mul_add, monotonicity_spin_modular]
  unfold energy
  linarith

omit [DecidableEq V] in
lemma monotonicity_weight_supermod {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (a b : V → Bool) :
    weight J h a * weight J h b ≤ weight J h (a ⊓ b) * weight J h (a ⊔ b) := by
  unfold weight
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (monotonicity_energy_supermod hJ h a b)

omit [DecidableEq V] in
lemma monotonicity_weight_pos (J : V → V → ℝ) (h : V → ℝ) (σ : V → Bool) :
    0 < weight J h σ :=
  Real.exp_pos _

/-! ## The Holley comparison of means -/

lemma monotonicity_sum_shift (F k : (V → Bool) → ℝ) (c d : ℝ) :
    ∑ a, (F a - c) * (d * k a) = d * ∑ a, F a * k a - c * d * ∑ a, k a := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- Holley's inequality for normalized weights and an increasing observable of any sign. -/
lemma monotonicity_holley_ratio {f g F : (V → Bool) → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hg : ∀ a, 0 ≤ g a) (hf₀ : 0 < ∑ a, f a) (hg₀ : 0 < ∑ a, g a)
    (hfg : ∀ a b, f a * g b ≤ f (a ⊓ b) * g (a ⊔ b)) (hF : Monotone F) :
    (∑ a, F a * f a) / ∑ a, f a ≤ (∑ a, F a * g a) / ∑ a, g a := by
  have key := holley (μ := fun a => F a - F ⊥) (f := fun a => (∑ b, g b) * f a)
    (g := fun a => (∑ b, f b) * g a)
    (fun a => sub_nonneg.mpr (hF bot_le)) (fun a => mul_nonneg hg₀.le (hf a))
    (fun a => mul_nonneg hf₀.le (hg a)) (fun a b hab => sub_le_sub_right (hF hab) _)
    (by rw [← mul_sum, ← mul_sum, mul_comm])
    (fun a b => by
      calc (∑ b, g b) * f a * ((∑ b, f b) * g b)
          = (∑ b, g b) * (∑ b, f b) * (f a * g b) := by ring
        _ ≤ (∑ b, g b) * (∑ b, f b) * (f (a ⊓ b) * g (a ⊔ b)) :=
          mul_le_mul_of_nonneg_left (hfg a b) (mul_nonneg hg₀.le hf₀.le)
        _ = (∑ b, g b) * f (a ⊓ b) * ((∑ b, f b) * g (a ⊔ b)) := by ring)
  simp only [monotonicity_sum_shift] at key
  rw [div_le_div_iff₀ hf₀ hg₀]
  linarith

lemma monotonicity_sum_indicator (S : Finset (V → Bool)) (k : (V → Bool) → ℝ) :
    ∑ a, (if a ∈ S then k a else 0) = ∑ a ∈ S, k a := by
  rw [sum_ite_mem, univ_inter]

/-- The Holley comparison of the Gibbs means over two sets of allowed configurations, the first
closed under meets with the second and the second under joins with the first. -/
lemma monotonicity_mean_le {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    {S₁ S₂ : Finset (V → Bool)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hlat : ∀ a ∈ S₁, ∀ b ∈ S₂, a ⊓ b ∈ S₁ ∧ a ⊔ b ∈ S₂)
    {F : (V → Bool) → ℝ} (hF : Monotone F) :
    meanOn J h S₁ F ≤ meanOn J h S₂ F := by
  have hw := monotonicity_weight_pos J h
  have hnn : ∀ (S : Finset (V → Bool)) a, 0 ≤ (if a ∈ S then weight J h a else 0) := by
    intro S a
    split_ifs
    exacts [(hw a).le, le_rfl]
  have key := monotonicity_holley_ratio (f := fun a => if a ∈ S₁ then weight J h a else 0)
    (g := fun a => if a ∈ S₂ then weight J h a else 0) (F := F) (hnn S₁) (hnn S₂)
    (by rw [monotonicity_sum_indicator]; exact sum_pos (fun a _ => hw a) h₁)
    (by rw [monotonicity_sum_indicator]; exact sum_pos (fun a _ => hw a) h₂)
    (fun a b => by
      by_cases ha : a ∈ S₁
      · by_cases hb : b ∈ S₂
        · obtain ⟨hab₁, hab₂⟩ := hlat a ha b hb
          simp only [ha, hb, hab₁, hab₂, ↓reduceIte]
          exact monotonicity_weight_supermod hJ h a b
        · simp only [hb, ↓reduceIte, mul_zero]
          exact mul_nonneg (hnn S₁ _) (hnn S₂ _)
      · simp only [ha, ↓reduceIte, zero_mul]
        exact mul_nonneg (hnn S₁ _) (hnn S₂ _))
    hF
  simp only [mul_ite, mul_zero, monotonicity_sum_indicator] at key
  exact key

/-! ## Pinned sets -/

@[simp] lemma monotonicity_mem_pinnedTo (U : Finset V) (τ σ : V → Bool) :
    σ ∈ pinnedTo U τ ↔ ∀ v ∈ U, σ v = τ v := by
  simp [pinnedTo]

@[simp] lemma monotonicity_mem_pinOn (S : Finset (V → Bool)) (B : Finset V) (b : Bool)
    (σ : V → Bool) : σ ∈ pinOn S B b ↔ σ ∈ S ∧ ∀ v ∈ B, σ v = b := by
  simp [pinOn]

/-- Pins `τ` on `U` and `ρ` on a set `B` disjoint from `U` are compatible. -/
lemma monotonicity_pin_nonempty {U B : Finset V} (τ ρ : V → Bool) (hBU : Disjoint B U) :
    ((pinnedTo U τ).filter fun σ => ∀ v ∈ B, σ v = ρ v).Nonempty := by
  refine ⟨fun v => if v ∈ B then ρ v else τ v, ?_⟩
  simp only [mem_filter, monotonicity_mem_pinnedTo]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · simp [Finset.disjoint_right.mp hBU hv]
  · simp [hv]

lemma monotonicity_pinOn_nonempty {U B : Finset V} (τ : V → Bool) (b : Bool)
    (hBU : Disjoint B U) : (pinOn (pinnedTo U τ) B b).Nonempty :=
  monotonicity_pin_nonempty τ (fun _ => b) hBU

/-! ## The all-minus and all-plus pins bound every pin of `B` -/

theorem osc_is_range_proof {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (B : Finset V) (hBU : Disjoint B U)
    {F : (V → Bool) → ℝ} (hF : Monotone F) (ρ : V → Bool) :
    meanOn J h (pinOn (pinnedTo U τ) B false) F ≤
        meanOn J h ((pinnedTo U τ).filter fun σ => ∀ v ∈ B, σ v = ρ v) F ∧
      meanOn J h ((pinnedTo U τ).filter fun σ => ∀ v ∈ B, σ v = ρ v) F ≤
        meanOn J h (pinOn (pinnedTo U τ) B true) F := by
  refine ⟨monotonicity_mean_le hJ.nonneg h (monotonicity_pinOn_nonempty τ false hBU)
      (monotonicity_pin_nonempty τ ρ hBU) ?_ hF,
    monotonicity_mean_le hJ.nonneg h (monotonicity_pin_nonempty τ ρ hBU)
      (monotonicity_pinOn_nonempty τ true hBU) ?_ hF⟩
  · intro a ha c hc
    simp only [monotonicity_mem_pinOn, mem_filter, monotonicity_mem_pinnedTo] at ha hc ⊢
    refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_, fun v hv => ?_⟩
    · rw [Pi.inf_apply, ha.1 v hv, hc.1 v hv, inf_idem]
    · rw [Pi.inf_apply, ha.2 v hv, monotonicity_bool_inf, Bool.false_and]
    · rw [Pi.sup_apply, ha.1 v hv, hc.1 v hv, sup_idem]
    · rw [Pi.sup_apply, ha.2 v hv, hc.2 v hv, monotonicity_bool_sup, Bool.false_or]
  · intro a ha c hc
    simp only [monotonicity_mem_pinOn, mem_filter, monotonicity_mem_pinnedTo] at ha hc ⊢
    refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_, fun v hv => ?_⟩
    · rw [Pi.inf_apply, ha.1 v hv, hc.1 v hv, inf_idem]
    · rw [Pi.inf_apply, ha.2 v hv, hc.2 v hv, monotonicity_bool_inf, Bool.and_true]
    · rw [Pi.sup_apply, ha.1 v hv, hc.1 v hv, sup_idem]
    · rw [Pi.sup_apply, hc.2 v hv, monotonicity_bool_sup, Bool.or_true]

/-! ## The oscillation increases with `B` -/

theorem osc_mono_proof {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) {B B' : Finset V} (hBB' : B ⊆ B') (hB'U : Disjoint B' U)
    {F : (V → Bool) → ℝ} (hF : Monotone F) :
    osc J h (pinnedTo U τ) F B ≤ osc J h (pinnedTo U τ) F B' := by
  have hBU : Disjoint B U := hB'U.mono_left hBB'
  have hplus : meanOn J h (pinOn (pinnedTo U τ) B true) F ≤
      meanOn J h (pinOn (pinnedTo U τ) B' true) F := by
    refine monotonicity_mean_le hJ.nonneg h (monotonicity_pinOn_nonempty τ true hBU)
      (monotonicity_pinOn_nonempty τ true hB'U) ?_ hF
    intro a ha c hc
    simp only [monotonicity_mem_pinOn, monotonicity_mem_pinnedTo] at ha hc ⊢
    refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_, fun v hv => ?_⟩
    · rw [Pi.inf_apply, ha.1 v hv, hc.1 v hv, inf_idem]
    · rw [Pi.inf_apply, ha.2 v hv, hc.2 v (hBB' hv), inf_idem]
    · rw [Pi.sup_apply, ha.1 v hv, hc.1 v hv, sup_idem]
    · rw [Pi.sup_apply, hc.2 v hv, monotonicity_bool_sup, Bool.or_true]
  have hminus : meanOn J h (pinOn (pinnedTo U τ) B' false) F ≤
      meanOn J h (pinOn (pinnedTo U τ) B false) F := by
    refine monotonicity_mean_le hJ.nonneg h (monotonicity_pinOn_nonempty τ false hB'U)
      (monotonicity_pinOn_nonempty τ false hBU) ?_ hF
    intro a ha c hc
    simp only [monotonicity_mem_pinOn, monotonicity_mem_pinnedTo] at ha hc ⊢
    refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_, fun v hv => ?_⟩
    · rw [Pi.inf_apply, ha.1 v hv, hc.1 v hv, inf_idem]
    · rw [Pi.inf_apply, ha.2 v hv, monotonicity_bool_inf, Bool.false_and]
    · rw [Pi.sup_apply, ha.1 v hv, hc.1 v hv, sup_idem]
    · rw [Pi.sup_apply, ha.2 v (hBB' hv), hc.2 v hv, sup_idem]
  unfold osc
  linarith

/-! ## Averaging extra pins does not increase the oscillation -/

omit [DecidableEq V] in
lemma monotonicity_meanOn_congr (J : V → V → ℝ) (h : V → ℝ) {S : Finset (V → Bool)}
    {F G : (V → Bool) → ℝ} (hFG : ∀ σ ∈ S, F σ = G σ) : meanOn J h S F = meanOn J h S G := by
  unfold meanOn
  rw [sum_congr rfl fun σ hσ => by rw [hFG σ hσ]]

omit [DecidableEq V] in
lemma monotonicity_meanOn_sub (J : V → V → ℝ) (h : V → ℝ) (S : Finset (V → Bool))
    (F G : (V → Bool) → ℝ) :
    meanOn J h S (fun σ => F σ - G σ) = meanOn J h S F - meanOn J h S G := by
  unfold meanOn
  rw [← sub_div, ← sum_sub_distrib]
  exact congrArg (· / _) (sum_congr rfl fun σ _ => sub_mul _ _ _)

/-- Summing fiber averages against the weights of a finite set gives back the total. -/
lemma monotonicity_fiber_sum {ι κ : Type*} [DecidableEq κ] [Fintype κ] (T : Finset ι)
    (key : ι → κ) (w F : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ T, (∑ j ∈ T with key j = key i, F j * w j) / (∑ j ∈ T with key j = key i, w j) * w i =
      ∑ i ∈ T, F i * w i := by
  rw [← sum_fiberwise T key (fun i => F i * w i), ← sum_fiberwise T key]
  refine sum_congr rfl fun k _ => ?_
  calc ∑ i ∈ T with key i = k,
        (∑ j ∈ T with key j = key i, F j * w j) / (∑ j ∈ T with key j = key i, w j) * w i
      = ∑ i ∈ T with key i = k,
          (∑ j ∈ T with key j = k, F j * w j) / (∑ j ∈ T with key j = k, w j) * w i :=
        sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = (∑ j ∈ T with key j = k, F j * w j) / (∑ j ∈ T with key j = k, w j) *
          ∑ i ∈ T with key i = k, w i := by rw [mul_sum]
    _ = ∑ j ∈ T with key j = k, F j * w j := by
        refine div_mul_cancel_of_imp fun hZ => ?_
        have hzero := (sum_eq_zero_iff_of_nonneg fun j _ => hw j).mp hZ
        exact sum_eq_zero fun j hj => by rw [hzero j hj, mul_zero]

/-- The tower property: averaging the means conditioned on the spins of `W` gives the mean. -/
lemma monotonicity_tower (J : V → V → ℝ) (h : V → ℝ) (T : Finset (V → Bool)) (W : Finset V)
    (F : (V → Bool) → ℝ) :
    meanOn J h T (fun ζ => meanOn J h (T.filter fun σ => ∀ v ∈ W, σ v = ζ v) F) =
      meanOn J h T F := by
  let key : (V → Bool) → (V → Bool) := fun σ v => if v ∈ W then σ v else false
  have hkey : ∀ σ ζ : V → Bool, (∀ v ∈ W, σ v = ζ v) ↔ key σ = key ζ := by
    intro σ ζ
    refine ⟨fun hσζ => funext fun v => ?_, fun hσζ v hv => ?_⟩
    · by_cases hv : v ∈ W
      · simp [key, hv, hσζ v hv]
      · simp [key, hv]
    · simpa [key, hv] using congrFun hσζ v
  have hfilt : ∀ ζ, (T.filter fun σ => ∀ v ∈ W, σ v = ζ v) = T.filter fun σ => key σ = key ζ :=
    fun ζ => filter_congr fun σ _ => hkey σ ζ
  simp only [meanOn, partitionOn]
  congr 1
  rw [← monotonicity_fiber_sum T key (weight J h) F fun σ => (monotonicity_weight_pos J h σ).le]
  exact sum_congr rfl fun ζ _ => by rw [hfilt ζ]

/-- The mean of `F` with extra pins `ζ` on `W` and all spins of `B` pinned to `b`. -/
noncomputable def monotonicity_condMean (J : V → V → ℝ) (h : V → ℝ) (U : Finset V)
    (τ : V → Bool) (B W : Finset V) (F : (V → Bool) → ℝ) (b : Bool) (ζ : V → Bool) : ℝ :=
  meanOn J h (pinOn ((pinnedTo U τ).filter fun σ => ∀ v ∈ W, σ v = ζ v) B b) F

/-- Overwrite the spins of `ζ` on `U` by those of `τ`. -/
def monotonicity_fix (U : Finset V) (τ ζ : V → Bool) : V → Bool :=
  fun v => if v ∈ U then τ v else ζ v

lemma monotonicity_fix_mem (U : Finset V) (τ ζ : V → Bool) :
    monotonicity_fix U τ ζ ∈ pinnedTo U τ := by
  simp only [monotonicity_mem_pinnedTo, monotonicity_fix]
  intro v hv
  simp [hv]

lemma monotonicity_fix_of_mem {U : Finset V} {τ ζ : V → Bool} (hζ : ζ ∈ pinnedTo U τ) :
    monotonicity_fix U τ ζ = ζ := by
  rw [monotonicity_mem_pinnedTo] at hζ
  funext v
  by_cases hv : v ∈ U
  · simp [monotonicity_fix, hv, hζ v hv]
  · simp [monotonicity_fix, hv]

omit [Fintype V] in
lemma monotonicity_fix_mono (U : Finset V) (τ : V → Bool) : Monotone (monotonicity_fix U τ) := by
  intro ζ ζ' hle v
  unfold monotonicity_fix
  split_ifs
  · exact le_rfl
  · exact hle v

lemma monotonicity_condMean_nonempty {U B W : Finset V} {τ ζ : V → Bool}
    (hζ : ζ ∈ pinnedTo U τ) (hBU : Disjoint B U) (hBW : Disjoint B W) (b : Bool) :
    (pinOn ((pinnedTo U τ).filter fun σ => ∀ v ∈ W, σ v = ζ v) B b).Nonempty := by
  refine ⟨fun v => if v ∈ B then b else ζ v, ?_⟩
  rw [monotonicity_mem_pinnedTo] at hζ
  simp only [monotonicity_mem_pinOn, mem_filter, monotonicity_mem_pinnedTo]
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩
  · simp [Finset.disjoint_right.mp hBU hv, hζ v hv]
  · simp [Finset.disjoint_right.mp hBW hv]
  · simp [hv]

/-- With all spins of `B` pinned, the conditioned mean is increasing in the extra pins. -/
lemma monotonicity_condMean_mono {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (B W : Finset V) (hBU : Disjoint B U) (hBW : Disjoint B W)
    {F : (V → Bool) → ℝ} (hF : Monotone F) (b : Bool) :
    Monotone fun ζ => monotonicity_condMean J h U τ B W F b (monotonicity_fix U τ ζ) := by
  intro ζ₀ ζ₀' hle₀
  have hle := monotonicity_fix_mono U τ hle₀
  refine monotonicity_mean_le hJ h
    (monotonicity_condMean_nonempty (monotonicity_fix_mem U τ ζ₀) hBU hBW b)
    (monotonicity_condMean_nonempty (monotonicity_fix_mem U τ ζ₀') hBU hBW b) ?_ hF
  intro a ha c hc
  simp only [monotonicity_mem_pinOn, mem_filter, monotonicity_mem_pinnedTo] at ha hc ⊢
  refine ⟨⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩,
    ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩⟩
  · rw [Pi.inf_apply, ha.1.1 v hv, hc.1.1 v hv, inf_idem]
  · rw [Pi.inf_apply, ha.1.2 v hv, hc.1.2 v hv]
    exact inf_eq_left.mpr (hle v)
  · rw [Pi.inf_apply, ha.2 v hv, hc.2 v hv, inf_idem]
  · rw [Pi.sup_apply, ha.1.1 v hv, hc.1.1 v hv, sup_idem]
  · rw [Pi.sup_apply, ha.1.2 v hv, hc.1.2 v hv]
    exact sup_eq_right.mpr (hle v)
  · rw [Pi.sup_apply, ha.2 v hv, hc.2 v hv, sup_idem]

/-- Averaged over the Gibbs law, the conditioned plus mean equals the plus mean after
conditioning, by the tower property. -/
lemma monotonicity_condMean_tower (J : V → V → ℝ) (h : V → ℝ) (U : Finset V) (τ : V → Bool)
    (B W : Finset V) (F : (V → Bool) → ℝ) (b : Bool) :
    meanOn J h (pinOn (pinnedTo U τ) B b) (monotonicity_condMean J h U τ B W F b) =
      meanOn J h (pinOn (pinnedTo U τ) B b) F := by
  rw [← monotonicity_tower J h (pinOn (pinnedTo U τ) B b) W F]
  congr 1
  funext ζ
  unfold monotonicity_condMean pinOn
  rw [filter_comm]

/-- Replacing the argument `ζ` by its fix on `U` changes nothing inside the pinned set. -/
lemma monotonicity_condMean_fix (J : V → V → ℝ) (h : V → ℝ) (U : Finset V) (τ : V → Bool)
    (B W : Finset V) (F : (V → Bool) → ℝ) (b : Bool) {S : Finset (V → Bool)}
    (hS : S ⊆ pinnedTo U τ) :
    meanOn J h S (monotonicity_condMean J h U τ B W F b) =
      meanOn J h S fun ζ => monotonicity_condMean J h U τ B W F b (monotonicity_fix U τ ζ) :=
  monotonicity_meanOn_congr J h fun ζ hζ => by rw [monotonicity_fix_of_mem (hS hζ)]

lemma monotonicity_pinOn_subset (S : Finset (V → Bool)) (B : Finset V) (b : Bool) :
    pinOn S B b ⊆ S :=
  filter_subset _ _

lemma monotonicity_avg_plus {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (B W : Finset V) (hBU : Disjoint B U) (hBW : Disjoint B W)
    {F : (V → Bool) → ℝ} (hF : Monotone F) :
    meanOn J h (pinnedTo U τ) (monotonicity_condMean J h U τ B W F true) ≤
      meanOn J h (pinOn (pinnedTo U τ) B true) F := by
  rw [← monotonicity_condMean_tower J h U τ B W F true,
    monotonicity_condMean_fix J h U τ B W F true subset_rfl,
    monotonicity_condMean_fix J h U τ B W F true (monotonicity_pinOn_subset _ _ _)]
  refine monotonicity_mean_le hJ h ⟨τ, by simp⟩ (monotonicity_pinOn_nonempty τ true hBU) ?_
    (monotonicity_condMean_mono hJ h U τ B W hBU hBW hF true)
  intro a ha c hc
  simp only [monotonicity_mem_pinOn, monotonicity_mem_pinnedTo] at ha hc ⊢
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [Pi.inf_apply, ha v hv, hc.1 v hv, inf_idem]
  · rw [Pi.sup_apply, ha v hv, hc.1 v hv, sup_idem]
  · rw [Pi.sup_apply, hc.2 v hv, monotonicity_bool_sup, Bool.or_true]

lemma monotonicity_avg_minus {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (B W : Finset V) (hBU : Disjoint B U) (hBW : Disjoint B W)
    {F : (V → Bool) → ℝ} (hF : Monotone F) :
    meanOn J h (pinOn (pinnedTo U τ) B false) F ≤
      meanOn J h (pinnedTo U τ) (monotonicity_condMean J h U τ B W F false) := by
  rw [← monotonicity_condMean_tower J h U τ B W F false,
    monotonicity_condMean_fix J h U τ B W F false subset_rfl,
    monotonicity_condMean_fix J h U τ B W F false (monotonicity_pinOn_subset _ _ _)]
  refine monotonicity_mean_le hJ h (monotonicity_pinOn_nonempty τ false hBU) ⟨τ, by simp⟩ ?_
    (monotonicity_condMean_mono hJ h U τ B W hBU hBW hF false)
  intro a ha c hc
  simp only [monotonicity_mem_pinOn, monotonicity_mem_pinnedTo] at ha hc ⊢
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩
  · rw [Pi.inf_apply, ha.1 v hv, hc v hv, inf_idem]
  · rw [Pi.inf_apply, ha.2 v hv, monotonicity_bool_inf, Bool.false_and]
  · rw [Pi.sup_apply, ha.1 v hv, hc v hv, sup_idem]

theorem eq_3_pins_proof {J : V → V → ℝ} (hJ : Ferro J) (h : V → ℝ)
    (U : Finset V) (τ : V → Bool) (B W : Finset V) (hBU : Disjoint B U) (hBW : Disjoint B W)
    {F : (V → Bool) → ℝ} (hF : Monotone F) :
    meanOn J h (pinnedTo U τ)
        (fun ζ => osc J h ((pinnedTo U τ).filter fun σ => ∀ v ∈ W, σ v = ζ v) F B) ≤
      osc J h (pinnedTo U τ) F B := by
  have hsplit := monotonicity_meanOn_sub J h (pinnedTo U τ)
    (monotonicity_condMean J h U τ B W F true) (monotonicity_condMean J h U τ B W F false)
  have hplus := monotonicity_avg_plus hJ.nonneg h U τ B W hBU hBW hF
  have hminus := monotonicity_avg_minus hJ.nonneg h U τ B W hBU hBW hF
  change meanOn J h (pinnedTo U τ) (fun ζ => monotonicity_condMean J h U τ B W F true ζ -
    monotonicity_condMean J h U τ B W F false ζ) ≤ _
  rw [hsplit]
  unfold osc
  linarith

end RandomFieldIsing
