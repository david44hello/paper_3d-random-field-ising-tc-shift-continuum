-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Limits of a random point together with a random probability measure
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace RandomFieldIsing

/-! ### Two lemmas on measurability -/

/-- A function whose graph is covered by countably many compact sets, up to one constant value, is Borel. -/
theorem measurable_comp_of_compact_graph {X Y Z : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] {K : ℕ → Set (X × Y)}
    (hK : ∀ n, IsCompact (K n)) {g : X → Y} (hg : ∀ n x y, (x, y) ∈ K n → g x = y) {d : Y}
    (hd : ∀ x, (∀ n y, (x, y) ∉ K n) → g x = d) {f : Y → Z} (hf : Continuous f) : Measurable fun x => f (g x) := by
  have himg : ∀ A : Set Y, IsClosed A → MeasurableSet (⋃ n, Prod.fst '' (K n ∩ Prod.snd ⁻¹' A)) := fun A hA =>
    MeasurableSet.iUnion fun n => (((hK n).inter_right (hA.preimage continuous_snd)).image continuous_fst).measurableSet
  refine measurable_of_isClosed fun B hB => ?_
  have hA := hB.preimage hf
  have key : (fun x => f (g x)) ⁻¹' B = (⋃ n, Prod.fst '' (K n ∩ Prod.snd ⁻¹' (f ⁻¹' B))) ∪
      ((⋃ n, Prod.fst '' (K n ∩ Prod.snd ⁻¹' univ))ᶜ ∩ {_x | f d ∈ B}) := by
    ext x
    by_cases h : ∃ n y, (x, y) ∈ K n
    · obtain ⟨n, y, h⟩ := h
      have hx := hg n x y h
      constructor
      · intro hx'
        exact Or.inl (mem_iUnion.2 ⟨n, (x, y), ⟨h, by simpa [hx] using hx'⟩, rfl⟩)
      · rintro (hx' | hx')
        · obtain ⟨n', ⟨x', y'⟩, ⟨h', hy⟩, rfl⟩ := mem_iUnion.1 hx'
          have := hg n' _ _ h'
          simpa [this] using hy
        · exact (hx'.1 (mem_iUnion.2 ⟨n, (x, y), ⟨h, mem_univ _⟩, rfl⟩)).elim
    · push Not at h
      have hx := hd x h
      constructor
      · intro hx'
        refine Or.inr ⟨fun hx'' => ?_, by simpa [hx] using hx'⟩
        obtain ⟨n', ⟨x', y'⟩, ⟨h', -⟩, rfl⟩ := mem_iUnion.1 hx''
        exact h n' y' h'
      · rintro (hx' | hx')
        · obtain ⟨n', ⟨x', y'⟩, ⟨h', -⟩, rfl⟩ := mem_iUnion.1 hx'
          exact absurd h' (h n' y')
        · simpa [hx] using hx'.2
  rw [key]
  exact (himg _ hA).union ((himg _ isClosed_univ).compl.inter (.const _))

section

variable {H : Type*} [TopologicalSpace H] [PolishSpace H] [MeasurableSpace H] [BorelSpace H]

/-- A map into the probability measures is measurable if the integrals of the continuous functions are. -/
theorem measurable_probabilityMeasure_of_lintegral {Y : Type*} [MeasurableSpace Y] {g : Y → ProbabilityMeasure H}
    (hg : ∀ f : H →ᵇ ℝ≥0, Measurable fun y => ∫⁻ x, f x ∂(g y : Measure H)) : Measurable g := by
  have h : Measurable fun y => (g y : Measure H) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      ((BorelSpace.measurable_eq (α := H)).trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed fun A hA => ?_
    exact measurable_of_tendsto_metrizable (fun n => hg (IsClosed.apprSeq hA n))
      (tendsto_pi_nhds.2 fun y => HasOuterApproxClosed.tendsto_lintegral_apprSeq hA (g y : Measure H))
  exact h.subtype_mk

/-- A continuous map into the probability measures is measurable for the evaluations. -/
theorem measurable_probabilityMeasure_of_continuous {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {g : Y → ProbabilityMeasure H} (hg : Continuous g) : Measurable g :=
  measurable_probabilityMeasure_of_lintegral fun f =>
    ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f).comp hg).measurable

/-! ### The data for one strength -/

/-- The probability measures with mass at most `2⁻ⁿ` outside `C n` for all `n ≥ N`. -/
def tightSet (C : ℕ → Set H) (N : ℕ) : Set (ProbabilityMeasure H) :=
  {q | ∀ n, N ≤ n → (q : Measure H) (C n)ᶜ ≤ ENNReal.ofReal ((1 / 2) ^ n)}

theorem isCompact_tightSet {C : ℕ → Set H} (hC : ∀ n, IsCompact (C n)) (N : ℕ) : IsCompact (tightSet C N) := by
  have hu : Tendsto (fun n : ℕ => Real.toNNReal ((1 / 2 : ℝ) ^ (N + n))) atTop (𝓝 0) := by
    rw [← Real.toNNReal_zero]
    refine (continuous_real_toNNReal.tendsto 0).comp ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)
  have h := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu (fun n => hC (N + n))
    (Or.inl inferInstance)
  convert h using 1
  ext q
  constructor
  · intro hq n
    have := hq (N + n) (Nat.le_add_right N n)
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact this
  · intro hq n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := hq m
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at this
    exact this

/-- compact sets, and continuous functions that come close to the means of the functions `p a` -/
structure GraphData (H : Type*) [TopologicalSpace H] where
  /-- the compact sets -/
  C : ℕ → Set H
  compact : ∀ n, IsCompact (C n)
  mono : Monotone C
  /-- the continuous functions -/
  F : ℕ → ℕ → H →ᵇ ℝ

namespace GraphData

variable (D : GraphData H) (p : ℕ → H →ᵇ ℝ)

/-- The pairs `(w, q)` for which all bounds hold from the index `N` on. -/
def level (N : ℕ) : Set (H × ProbabilityMeasure H) :=
  {x | x.1 ∈ D.C N ∧ (∀ n, N ≤ n → (x.2 : Measure H) (D.C n)ᶜ ≤ ENNReal.ofReal ((1 / 2) ^ n)) ∧
    ∀ a m, |∫ y, p a y ∂(x.2 : Measure H) - D.F a (N + a + m) x.1| ≤ (1 / 2) ^ (N + a + m)}

theorem isCompact_level (N : ℕ) : IsCompact (D.level p N) := by
  have h1 : IsCompact (D.C N ×ˢ tightSet D.C N) := (D.compact N).prod (isCompact_tightSet D.compact N)
  have h2 : IsClosed {x : H × ProbabilityMeasure H |
      ∀ a m, |∫ y, p a y ∂(x.2 : Measure H) - D.F a (N + a + m) x.1| ≤ (1 / 2) ^ (N + a + m)} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun m => isClosed_le ?_ continuous_const
    exact (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (p a)).comp continuous_snd).sub
      ((D.F a (N + a + m)).continuous.comp continuous_fst)).abs
  convert h1.inter_right h2 using 1
  ext x
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

variable {D p}

omit [PolishSpace H] [BorelSpace H] in
/-- On a level the mean of `p a` is the limit of the functions `F a k`. -/
theorem tendsto_of_mem_level {N : ℕ} {x : H × ProbabilityMeasure H} (hx : x ∈ D.level p N) (a : ℕ) :
    Tendsto (fun k => D.F a k x.1) atTop (𝓝 (∫ y, p a y ∂(x.2 : Measure H))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun k => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop (N + a)] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [norm_sub_rev]
  exact hx.2.2 a m

omit [PolishSpace H] [BorelSpace H] in
/-- Two points of levels at which all functions `F a k` agree have the same measure. -/
theorem snd_eq_of_mem_level
    (hp : ∀ q q' : ProbabilityMeasure H, (∀ a, ∫ x, p a x ∂(q : Measure H) = ∫ x, p a x ∂(q' : Measure H)) → q = q')
    {N N' : ℕ} {x x' : H × ProbabilityMeasure H} (hx : x ∈ D.level p N) (hx' : x' ∈ D.level p N')
    (hF : ∀ a k, D.F a k x.1 = D.F a k x'.1) : x.2 = x'.2 := by
  refine hp _ _ fun a => tendsto_nhds_unique (tendsto_of_mem_level hx a) ?_
  simpa only [hF] using tendsto_of_mem_level hx' a

variable (D p)

open Classical in
/-- The value of the graph map outside the levels: the measure of some point of some level, if there is one. -/
noncomputable def graphDefault (h₀ : Nonempty H) : ProbabilityMeasure H :=
  if h : ∃ x : H × ProbabilityMeasure H, ∃ N, x ∈ D.level p N then h.choose.2 else diracProba h₀.some

open Classical in
/-- The measure `q` with `(w, q)` in some level, and a constant if there is none. -/
noncomputable def graphMap (w : H) : ProbabilityMeasure H :=
  if h : ∃ q, ∃ N, (w, q) ∈ D.level p N then h.choose else D.graphDefault p ⟨w⟩

variable {D p}

omit [PolishSpace H] [BorelSpace H] in
theorem graphMap_eq
    (hp : ∀ q q' : ProbabilityMeasure H, (∀ a, ∫ x, p a x ∂(q : Measure H) = ∫ x, p a x ∂(q' : Measure H)) → q = q')
    {N : ℕ} {w : H} {q : ProbabilityMeasure H} (h : (w, q) ∈ D.level p N) : D.graphMap p w = q := by
  have h' : ∃ q, ∃ N, (w, q) ∈ D.level p N := ⟨q, N, h⟩
  rw [graphMap, dite_eq_left h']
  exact snd_eq_of_mem_level hp h'.choose_spec.choose_spec h fun _ _ => rfl

omit [PolishSpace H] [BorelSpace H] in
theorem graphMap_eq_default {w : H} (h : ∀ N q, (w, q) ∉ D.level p N) : D.graphMap p w = D.graphDefault p ⟨w⟩ := by
  rw [graphMap, dite_eq_right]
  rintro ⟨q, N, hq⟩
  exact h N q hq

theorem measurable_graphMap
    (hp : ∀ q q' : ProbabilityMeasure H, (∀ a, ∫ x, p a x ∂(q : Measure H) = ∫ x, p a x ∂(q' : Measure H)) → q = q') :
    Measurable (D.graphMap p) := by
  rcases isEmpty_or_nonempty H with h₀ | h₀
  · exact measurable_of_empty _
  · exact measurable_probabilityMeasure_of_lintegral fun f =>
      measurable_comp_of_compact_graph (D.isCompact_level p) (fun N w q h => graphMap_eq hp h)
        (d := D.graphDefault p h₀) (fun w h => graphMap_eq_default h)
        (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f)

omit [PolishSpace H] [BorelSpace H] in
theorem graphMap_const
    (hp : ∀ q q' : ProbabilityMeasure H, (∀ a, ∫ x, p a x ∂(q : Measure H) = ∫ x, p a x ∂(q' : Measure H)) → q = q')
    (hF : ∀ a k, ∃ c, ∀ w, D.F a k w = c) (w w' : H) : D.graphMap p w = D.graphMap p w' := by
  have key : ∀ v : H, D.graphMap p v = D.graphDefault p ⟨w⟩ := by
    intro v
    by_cases h : ∃ q, ∃ N, (v, q) ∈ D.level p N
    · obtain ⟨q, N, h⟩ := h
      have h' : ∃ x : H × ProbabilityMeasure H, ∃ N, x ∈ D.level p N := ⟨(v, q), N, h⟩
      rw [graphMap_eq hp h, graphDefault, dite_eq_left h']
      refine snd_eq_of_mem_level hp h h'.choose_spec.choose_spec fun a k => ?_
      obtain ⟨c, hc⟩ := hF a k
      rw [hc, hc]
    · rw [graphMap, dite_eq_right h]
  rw [key w, key w']

end GraphData

/-! ### The space of the pairs -/

/-- The pairs of a point and a finite family of probability measures, with the Borel σ-algebra of the topology. -/
def GraphSpace (H κ : Type*) [MeasurableSpace H] : Type _ := H × (κ → ProbabilityMeasure H)

variable {κ : Type*}

noncomputable instance : TopologicalSpace (GraphSpace H κ) := inferInstanceAs (TopologicalSpace (H × (κ → ProbabilityMeasure H)))

noncomputable instance : MeasurableSpace (GraphSpace H κ) := borel _

instance : BorelSpace (GraphSpace H κ) := ⟨rfl⟩

instance [Finite κ] : TopologicalSpace.MetrizableSpace (GraphSpace H κ) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (H × (κ → ProbabilityMeasure H)))

namespace GraphSpace

omit [PolishSpace H] in
theorem continuous_fst : Continuous fun x : GraphSpace H κ => x.1 := _root_.continuous_fst

omit [PolishSpace H] in
theorem continuous_snd (j : κ) : Continuous fun x : GraphSpace H κ => x.2 j :=
  (continuous_apply j).comp _root_.continuous_snd

omit [PolishSpace H] in
theorem continuous_pair (j : κ) : Continuous fun x : GraphSpace H κ => (x.1, x.2 j) :=
  continuous_fst.prodMk (continuous_snd j)

omit [PolishSpace H] in
/-- The difference of the mean of `f` and the function `F` is a continuous function of the pair. -/
theorem continuous_diff (f F : H →ᵇ ℝ) (j : κ) :
    Continuous fun x : GraphSpace H κ => ∫ y, f y ∂(x.2 j : Measure H) - F x.1 :=
  ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp (continuous_snd j)).sub
    (F.continuous.comp continuous_fst)

theorem measurable_apply (j : κ) {A : Set H} (hA : MeasurableSet A) :
    Measurable fun x : GraphSpace H κ => (x.2 j : Measure H) A :=
  (Measure.measurable_coe hA).comp
    (measurable_subtype_coe.comp (measurable_probabilityMeasure_of_continuous (continuous_snd j)))

end GraphSpace

/-! ### Estimates -/

theorem tsum_ofReal_half {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    ∑' n, ENNReal.ofReal (c * (1 / 2) ^ (N + n)) = ENNReal.ofReal (c * 2 * (1 / 2) ^ N) := by
  have h : HasSum (fun n : ℕ => c * (1 / 2 : ℝ) ^ (N + n)) (c * 2 * (1 / 2) ^ N) := by
    have := (hasSum_geometric_two).mul_left (c * (1 / 2 : ℝ) ^ N)
    convert this using 1
    · ext n; rw [pow_add]; ring
    · ring
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable]

/-- Markov's inequality for the powers of `1 / 4` and `1 / 2`. -/
theorem measure_lt_le_half {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ≥0∞} (hf : Measurable f) {k : ℕ}
    (h : ∫⁻ y, f y ∂ν ≤ ENNReal.ofReal ((1 / 4) ^ k)) :
    ν {y | ENNReal.ofReal ((1 / 2) ^ k) < f y} ≤ ENNReal.ofReal ((1 / 2) ^ k) := by
  have hpos : (0 : ℝ) < (1 / 2) ^ k := by positivity
  calc ν {y | ENNReal.ofReal ((1 / 2) ^ k) < f y} ≤ ν {y | ENNReal.ofReal ((1 / 2) ^ k) ≤ f y} :=
        measure_mono (ofPred_subset_ofPred.2 fun y hy => le_of_lt hy)
    _ ≤ (∫⁻ y, f y ∂ν) / ENNReal.ofReal ((1 / 2) ^ k) :=
        meas_ge_le_lintegral_div hf.aemeasurable (by simp) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((1 / 4) ^ k) / ENNReal.ofReal ((1 / 2) ^ k) := by gcongr
    _ = ENNReal.ofReal ((1 / 2) ^ k) := by
        rw [← ENNReal.ofReal_div_of_pos hpos, ← div_pow]
        norm_num

/-- The pairs with the point in `C₀ N` and all measures in the Prokhorov sets. -/
def tightGraph (D : κ → GraphData H) (C₀ : ℕ → Set H) (N : ℕ) : Set (GraphSpace H κ) :=
  {x | x.1 ∈ C₀ N ∧ ∀ j, x.2 j ∈ tightSet (D j).C N}

theorem isCompact_tightGraph (D : κ → GraphData H) {C₀ : ℕ → Set H} (hC₀ : ∀ n, IsCompact (C₀ n)) (N : ℕ) :
    IsCompact (tightGraph D C₀ N) := by
  have h : IsCompact (C₀ N ×ˢ univ.pi fun j => tightSet (D j).C N) :=
    (hC₀ N).prod (isCompact_univ_pi fun j => isCompact_tightSet (D j).compact N)
  have h' : (C₀ N ×ˢ univ.pi fun j => tightSet (D j).C N) = tightGraph D C₀ N := by
    ext x
    exact ⟨fun hx => ⟨hx.1, fun j => hx.2 j (mem_univ j)⟩, fun hx => ⟨hx.1, fun j _ => hx.2 j⟩⟩
  exact h' ▸ h

/-- The part of `tightGraph` on which all pairs lie in the levels with index `N`. -/
def goodGraph (D : κ → GraphData H) (p : ℕ → H →ᵇ ℝ) (C₀ : ℕ → Set H) (N : ℕ) : Set (GraphSpace H κ) :=
  tightGraph D C₀ N ∩ {x | ∀ j, (x.1, x.2 j) ∈ (D j).level p N}

theorem isCompact_goodGraph (D : κ → GraphData H) (p : ℕ → H →ᵇ ℝ) {C₀ : ℕ → Set H} (hC₀ : ∀ n, IsCompact (C₀ n))
    (N : ℕ) : IsCompact (goodGraph D p C₀ N) := by
  refine (isCompact_tightGraph D hC₀ N).inter_right ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => ((D j).isCompact_level p N).isClosed.preimage (GraphSpace.continuous_pair j)

variable [Fintype κ]

/-- The mass outside `tightGraph`, by Markov's inequality. -/
theorem measure_compl_tightGraph_le (D : κ → GraphData H) {C₀ : ℕ → Set H} {ν : Measure (GraphSpace H κ)}
    (h₁ : ∀ n, ν {x | x.1 ∉ C₀ n} ≤ ENNReal.ofReal ((1 / 4) ^ n))
    (h₂ : ∀ j n, ∫⁻ x, (x.2 j : Measure H) ((D j).C n)ᶜ ∂ν ≤ ENNReal.ofReal ((1 / 4) ^ n)) (N : ℕ) :
    ν (tightGraph D C₀ N)ᶜ ≤ ENNReal.ofReal ((1 / 4) ^ N + Fintype.card κ * (2 * (1 / 2) ^ N)) := by
  have hsub : (tightGraph D C₀ N)ᶜ ⊆ {x | x.1 ∉ C₀ N} ∪ ⋃ j, ⋃ n,
      {x : GraphSpace H κ | ENNReal.ofReal ((1 / 2) ^ (N + n)) < (x.2 j : Measure H) ((D j).C (N + n))ᶜ} := by
    intro x hx
    by_contra hcon
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not, not_lt] at hcon
    refine hx ⟨hcon.1, fun j n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hcon.2 j m
  have hj : ∀ j, ν (⋃ n, {x : GraphSpace H κ | ENNReal.ofReal ((1 / 2) ^ (N + n)) <
      (x.2 j : Measure H) ((D j).C (N + n))ᶜ}) ≤ ENNReal.ofReal (2 * (1 / 2) ^ N) := by
    intro j
    refine (measure_iUnion_le _).trans ?_
    have := tsum_ofReal_half zero_le_one N
    simp only [one_mul] at this
    rw [← this]
    exact ENNReal.tsum_le_tsum fun n => measure_lt_le_half
      (GraphSpace.measurable_apply j ((D j).compact _).measurableSet.compl) (h₂ j (N + n))
  calc ν (tightGraph D C₀ N)ᶜ ≤ ENNReal.ofReal ((1 / 4) ^ N) + ∑ _j : κ, ENNReal.ofReal (2 * (1 / 2) ^ N) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (h₁ N) ?_))
        exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => hj j)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, nsmul_eq_mul]

omit [PolishSpace H] in
/-- The mass outside `goodGraph`. -/
theorem measure_compl_goodGraph_le (D : κ → GraphData H) (p : ℕ → H →ᵇ ℝ) {C₀ : ℕ → Set H}
    (hsub : ∀ j n, C₀ n ⊆ (D j).C n) {ν : Measure (GraphSpace H κ)} {N : ℕ} {e : ℝ} (he : 0 ≤ e)
    (h₁ : ν (tightGraph D C₀ N)ᶜ ≤ ENNReal.ofReal e)
    (h₂ : ∀ j a k, ν {x | (1 / 2) ^ k < |∫ y, p a y ∂(x.2 j : Measure H) - (D j).F a k x.1|} ≤
      ENNReal.ofReal ((1 / 2) ^ k)) :
    ν (goodGraph D p C₀ N)ᶜ ≤ ENNReal.ofReal (e + Fintype.card κ * (2 * 2 * (1 / 2) ^ N)) := by
  have hsub : (goodGraph D p C₀ N)ᶜ ⊆ (tightGraph D C₀ N)ᶜ ∪ ⋃ j, ⋃ a, ⋃ m, {x : GraphSpace H κ |
      (1 / 2) ^ (N + a + m) < |∫ y, p a y ∂(x.2 j : Measure H) - (D j).F a (N + a + m) x.1|} := by
    intro x hx
    by_contra hcon
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, mem_compl_iff, not_not, not_lt] at hcon
    exact hx ⟨hcon.1, fun j => ⟨hsub j N hcon.1.1, hcon.1.2 j, hcon.2 j⟩⟩
  have hj : ∀ j, ν (⋃ a, ⋃ m, {x : GraphSpace H κ | (1 / 2) ^ (N + a + m) <
      |∫ y, p a y ∂(x.2 j : Measure H) - (D j).F a (N + a + m) x.1|}) ≤ ENNReal.ofReal (2 * 2 * (1 / 2) ^ N) := by
    intro j
    refine (measure_iUnion_le _).trans ?_
    rw [← tsum_ofReal_half zero_le_two N]
    refine ENNReal.tsum_le_tsum fun a => (measure_iUnion_le _).trans ?_
    have := tsum_ofReal_half zero_le_one (N + a)
    simp only [one_mul] at this
    rw [← this]
    exact ENNReal.tsum_le_tsum fun m => h₂ j a (N + a + m)
  calc ν (goodGraph D p C₀ N)ᶜ ≤ ENNReal.ofReal e + ∑ _j : κ, ENNReal.ofReal (2 * 2 * (1 / 2) ^ N) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h₁ ?_))
        exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => hj j)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ENNReal.ofReal_add he (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, nsmul_eq_mul]

/-! ### The limit theorem -/

omit [Fintype κ] in
/-- The limit theorem for the laws on `GraphSpace`: every cluster point is the law of the graph under `W`. -/
theorem tendsto_graph_law [Finite κ] {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℕ → H →ᵇ ℝ}
    (hp : ∀ q q' : ProbabilityMeasure H, (∀ a, ∫ x, p a x ∂(q : Measure H) = ∫ x, p a x ∂(q' : Measure H)) → q = q')
    (D : κ → GraphData H) {Λ : ι → ProbabilityMeasure (GraphSpace H κ)} {W : ProbabilityMeasure H}
    (hW : Tendsto (fun i => (Λ i).map fun x : GraphSpace H κ => x.1) l (𝓝 W)) {C₀ : ℕ → Set H}
    (hC₀ : ∀ n, IsCompact (C₀ n)) (hsub : ∀ j n, C₀ n ⊆ (D j).C n)
    (h₁ : ∀ᶠ i in l, ∀ n, (Λ i : Measure (GraphSpace H κ)) {x | x.1 ∉ C₀ n} ≤ ENNReal.ofReal ((1 / 4) ^ n))
    (h₂ : ∀ j, ∀ᶠ i in l, ∀ n, ∫⁻ x, (x.2 j : Measure H) ((D j).C n)ᶜ ∂(Λ i : Measure (GraphSpace H κ)) ≤
      ENNReal.ofReal ((1 / 4) ^ n))
    (h₃ : ∀ j a k, ∀ᶠ i in l, ∫⁻ x, ‖∫ y, p a y ∂(x.2 j : Measure H) - (D j).F a k x.1‖ₑ
      ∂(Λ i : Measure (GraphSpace H κ)) ≤ ENNReal.ofReal ((1 / 4) ^ k)) :
    ∃ J : H → GraphSpace H κ, Measurable J ∧
      (∀ᵐ w ∂(W : Measure H), J w = (w, fun j => (D j).graphMap p w)) ∧ Tendsto Λ l (𝓝 (W.map J)) := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨w₀⟩ := W.nonempty
  let J₀ : H → GraphSpace H κ := fun w => (w, fun j => (D j).graphMap p w)
  let S : Set H := ⋃ N, (fun x : GraphSpace H κ => x.1) '' goodGraph D p C₀ N
  have hS : MeasurableSet S := .iUnion fun N =>
    ((isCompact_goodGraph D p hC₀ N).image GraphSpace.continuous_fst).measurableSet
  let J : H → GraphSpace H κ := fun w => if w ∈ S then J₀ w else J₀ w₀
  have hJS : ∀ w ∈ S, J w = J₀ w := fun w hw => ite_eq_left hw
  have hJ : ∀ N, ∀ x ∈ goodGraph D p C₀ N, J x.1 = x := by
    intro N x hx
    rw [hJS _ (mem_iUnion.2 ⟨N, x, hx, rfl⟩)]
    exact Prod.ext rfl (funext fun j => GraphData.graphMap_eq hp (hx.2 j))
  have hJm : Measurable J := by
    refine measurable_comp_of_compact_graph (K := fun N => (fun x : GraphSpace H κ => (x.1, x)) '' goodGraph D p C₀ N)
      (fun N => (isCompact_goodGraph D p hC₀ N).image (GraphSpace.continuous_fst.prodMk continuous_id)) (g := J) ?_
      (d := J₀ w₀) ?_ continuous_id
    · rintro N w y ⟨x, hx, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact hJ N _ hx
    · intro w hw
      refine ite_eq_right fun hwS => ?_
      obtain ⟨N, x, hx, rfl⟩ := mem_iUnion.1 hwS
      exact hw N x ⟨x, hx, rfl⟩
  have hpow : ∀ r : ℝ, 0 ≤ r → r < 1 → Tendsto (fun N : ℕ => r ^ N) atTop (𝓝 0) :=
    fun r => tendsto_pow_atTop_nhds_zero_of_lt_one
  let e : ℕ → ℝ := fun N => (1 / 4) ^ N + Fintype.card κ * (2 * (1 / 2) ^ N)
  have he0 : ∀ N, 0 ≤ e N := fun N => by positivity
  have he : Tendsto e atTop (𝓝 0) := by
    have := (hpow (1 / 4) (by norm_num) (by norm_num)).add
      (((hpow (1 / 2) (by norm_num) (by norm_num)).const_mul 2).const_mul (Fintype.card κ : ℝ))
    rwa [mul_zero, mul_zero, add_zero] at this
  let 𝒞 : Set (ProbabilityMeasure (GraphSpace H κ)) := {ν | ∀ N, ν (tightGraph D C₀ N)ᶜ ≤ Real.toNNReal (e N)}
  have h𝒞 : IsCompact 𝒞 := by
    refine isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le ?_ (isCompact_tightGraph D hC₀)
      (Or.inl inferInstance)
    rw [← Real.toNNReal_zero]
    exact (continuous_real_toNNReal.tendsto 0).comp he
  have hmem : ∀ᶠ i in l, Λ i ∈ 𝒞 := by
    filter_upwards [h₁, eventually_all.2 h₂] with i hi₁ hi₂ N
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact measure_compl_tightGraph_le D hi₁ hi₂ N
  have key : ∀ ν ∈ 𝒞, MapClusterPt ν l Λ → ν = W.map J ∧ ∀ᵐ w ∂(W : Measure H), w ∈ S := by
    intro ν hν hcl
    obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have hfst : ν.map (fun x : GraphSpace H κ => x.1) = W := tendsto_nhds_unique
      (((ProbabilityMeasure.continuous_map GraphSpace.continuous_fst).tendsto ν).comp hlim) (hW.mono_left hU)
    have hO : ∀ j a k, (ν : Measure (GraphSpace H κ))
        {x | (1 / 2) ^ k < |∫ y, p a y ∂(x.2 j : Measure H) - (D j).F a k x.1|} ≤ ENNReal.ofReal ((1 / 2) ^ k) := by
      intro j a k
      have hc := GraphSpace.continuous_diff (p a) ((D j).F a k) j
      refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (isOpen_lt continuous_const hc.abs)).trans
        (liminf_le_of_frequently_le' (Eventually.frequently ?_))
      filter_upwards [hU (h₃ j a k)] with i hi
      refine (measure_mono fun x (hx : _ < _) => ?_).trans (measure_lt_le_half hc.measurable.enorm hi)
      rw [mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hx
    have hN : ∀ N, (ν : Measure (GraphSpace H κ)) (goodGraph D p C₀ N)ᶜ ≤
        ENNReal.ofReal (e N + Fintype.card κ * (2 * 2 * (1 / 2) ^ N)) := by
      intro N
      refine measure_compl_goodGraph_le D p hsub (he0 N) ?_ hO
      have := hν N
      rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at this
      exact this
    have hgood : ∀ᵐ x ∂(ν : Measure (GraphSpace H κ)), ∃ N, x ∈ goodGraph D p C₀ N := by
      have hlim0 : Tendsto (fun N => ENNReal.ofReal (e N + Fintype.card κ * (2 * 2 * (1 / 2) ^ N))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
        have := he.add
          (((hpow (1 / 2) (by norm_num) (by norm_num)).const_mul (2 * 2)).const_mul (Fintype.card κ : ℝ))
        rwa [mul_zero, mul_zero, add_zero] at this
      refine le_antisymm (ge_of_tendsto' hlim0 fun N => (measure_mono fun x hx => ?_).trans (hN N)) zero_le
      exact fun hx' => hx ⟨N, hx'⟩
    constructor
    · apply ProbabilityMeasure.toMeasure_injective
      rw [← hfst, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map hJm GraphSpace.continuous_fst.measurable]
      conv_lhs => rw [← Measure.map_id (μ := (ν : Measure (GraphSpace H κ)))]
      exact Measure.map_congr (hgood.mono fun x ⟨N, hx⟩ => (hJ N x hx).symm)
    · rw [← hfst, ProbabilityMeasure.toMeasure_map]
      exact (ae_map_iff GraphSpace.continuous_fst.measurable.aemeasurable hS).2
        (hgood.mono fun x ⟨N, hx⟩ => mem_iUnion.2 ⟨N, x, hx, rfl⟩)
  obtain ⟨ν, hν, hcl⟩ := h𝒞.exists_mapClusterPt (le_principal_iff.2 hmem)
  exact ⟨J, hJm, (key ν hν hcl).2.mono hJS,
    h𝒞.tendsto_nhds_of_unique_mapClusterPt hmem fun ν hν hcl => (key ν hν hcl).1⟩

omit [Fintype κ] in
/-- **Main theorem.** If the points converge in law to `W`, the pairs are tight, and the means of the functions `p a`
are close to the continuous functions `F a k` of the point, then the pairs converge in law to the graph under `W`. -/
theorem tendsto_graph [Finite κ] {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : Filter ι} [l.NeBot] {p : ℕ → H →ᵇ ℝ}
    (hp : ∀ q q' : ProbabilityMeasure H, (∀ a, ∫ x, p a x ∂(q : Measure H) = ∫ x, p a x ∂(q' : Measure H)) → q = q')
    (D : κ → GraphData H) {X : ι → Ω → H} {q : ι → Ω → κ → ProbabilityMeasure H}
    (hmeas : ∀ i, Measurable fun ω => (show GraphSpace H κ from (X i ω, q i ω)))
    {W : ProbabilityMeasure H} (hW : Tendsto (fun i => μ.toProbabilityMeasure.map (X i)) l (𝓝 W))
    {C₀ : ℕ → Set H} (hC₀ : ∀ n, IsCompact (C₀ n)) (hsub : ∀ j n, C₀ n ⊆ (D j).C n)
    (hXtight : ∀ᶠ i in l, ∀ n, μ {ω | X i ω ∉ C₀ n} ≤ ENNReal.ofReal ((1 / 4) ^ n))
    (hqtight : ∀ j, ∀ᶠ i in l, ∀ n,
      ∫⁻ ω, (q i ω j : Measure H) ((D j).C n)ᶜ ∂μ ≤ ENNReal.ofReal ((1 / 4) ^ n))
    (hF : ∀ j a k, ∀ᶠ i in l,
      ∫⁻ ω, ‖∫ x, p a x ∂(q i ω j : Measure H) - (D j).F a k (X i ω)‖ₑ ∂μ ≤ ENNReal.ofReal ((1 / 4) ^ k)) :
    (∀ Φ : (H × (κ → ProbabilityMeasure H)) →ᵇ ℝ,
      AEStronglyMeasurable (fun w => Φ (w, fun j => (D j).graphMap p w)) (W : Measure H)) ∧
    ∀ Φ : (H × (κ → ProbabilityMeasure H)) →ᵇ ℝ,
      Tendsto (fun i => ∫ ω, Φ (X i ω, q i ω) ∂μ) l
        (𝓝 (∫ w, Φ (w, fun j => (D j).graphMap p w) ∂(W : Measure H))) := by
  let Y : ι → Ω → GraphSpace H κ := fun i ω => (X i ω, q i ω)
  have hY : ∀ i, Measurable (Y i) := hmeas
  let Λ : ι → ProbabilityMeasure (GraphSpace H κ) := fun i => μ.toProbabilityMeasure.map (Y i)
  have hΛ : ∀ i, (Λ i : Measure (GraphSpace H κ)) = μ.map (Y i) := fun i => rfl
  obtain ⟨J, hJ, hae, hlim⟩ := tendsto_graph_law hp D (Λ := Λ) (W := W) (C₀ := C₀) (by
      refine hW.congr fun i => ProbabilityMeasure.toMeasure_injective ?_
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hΛ,
        Measure.map_map GraphSpace.continuous_fst.measurable (hY i)]
      rfl) hC₀ hsub (by
      filter_upwards [hXtight] with i hi n
      rw [hΛ]
      exact (Measure.map_apply (hY i)
        ((hC₀ n).measurableSet.compl.preimage GraphSpace.continuous_fst.measurable)).trans_le (hi n)) (fun j => by
      filter_upwards [hqtight j] with i hi n
      rw [hΛ, lintegral_map (GraphSpace.measurable_apply j ((D j).compact n).measurableSet.compl) (hY i)]
      exact hi n) (fun j a k => by
      filter_upwards [hF j a k] with i hi
      rw [hΛ, lintegral_map (GraphSpace.continuous_diff (p a) ((D j).F a k) j).measurable.enorm (hY i)]
      exact hi)
  constructor
  · intro Φ
    let Φ' : GraphSpace H κ →ᵇ ℝ := Φ
    refine ⟨fun w => Φ' (J w), (Φ'.continuous.measurable.comp hJ).stronglyMeasurable, hae.mono fun w hw => ?_⟩
    exact (congrArg Φ' hw).symm
  · intro Φ
    let Φ' : GraphSpace H κ →ᵇ ℝ := Φ
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim Φ'
    have hleft : ∀ i, ∫ x, Φ' x ∂(Λ i : Measure (GraphSpace H κ)) = ∫ ω, Φ (X i ω, q i ω) ∂μ := fun i =>
      integral_map (hY i).aemeasurable Φ'.continuous.aestronglyMeasurable
    have hright : ∫ x, Φ' x ∂(W.map J : Measure (GraphSpace H κ)) =
        ∫ w, Φ (w, fun j => (D j).graphMap p w) ∂(W : Measure H) :=
      (integral_map hJ.aemeasurable Φ'.continuous.aestronglyMeasurable).trans
        (integral_congr_ae (hae.mono fun w hw => congrArg Φ' hw))
    simpa only [hleft, hright] using h

end

end RandomFieldIsing
