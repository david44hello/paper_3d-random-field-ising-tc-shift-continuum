-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Continuum.Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The space `H⁻²_loc(ℝ³)` is Polish, and a criterion for tightness

The space `LocalDual` is Polish, and countably many test functions separate the probability measures on it.  A bound for the
second moments of `T φ` by a multiple of `∫ φ²` gives one compact set that has almost full measure
(`exists_compact_of_second_moment`), because the embedding of `H²` of a ball into `L²` is a Hilbert-Schmidt operator.  The last
fact follows from the bound of the supremum by the norm of `H²`, which is a hypothesis `hsup` here.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped InnerProductSpace ENNReal BoundedContinuousFunction

namespace RandomFieldIsing

/-! ### Subspaces of a Hilbert space, in the form of a seminormed space with an isometry into the Hilbert space -/

section Abstract

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The dual of a subspace of a separable Hilbert space is separable. -/
theorem separableSpace_strongDual [CompleteSpace H] [SecondCountableTopology H] (j : E →ₗᵢ[ℝ] H) :
    SeparableSpace (StrongDual ℝ E) := by
  let K : Submodule ℝ H := (LinearMap.range j.toLinearMap).topologicalClosure
  have hmem : ∀ e, j e ∈ K := fun e => Submodule.le_topologicalClosure _ ⟨e, rfl⟩
  let i : E →L[ℝ] K := j.toContinuousLinearMap.codRestrict K hmem
  have hi : DenseRange i := fun u => by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨e, rfl⟩, he⟩ := Metric.mem_closure_iff.mp (show (u : H) ∈ closure _ from u.2) ε hε
    exact ⟨i e, ⟨e, rfl⟩, he⟩
  have hK : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let F : K → StrongDual ℝ E := fun u => (InnerProductSpace.toDual ℝ K u).comp i
  have hF : Continuous F := (InnerProductSpace.toDual ℝ K).continuous.clm_comp_const i
  have hsurj : Function.Surjective F := fun T => by
    have hT : ∃ C, ∀ e, ‖T.toLinearMap e‖ ≤ C * ‖i.toLinearMap e‖ := ⟨‖T‖, fun e => by
      have h : ‖i e‖ = ‖e‖ := j.norm_map e
      exact (T.le_opNorm e).trans_eq (by rw [← h]; rfl)⟩
    refine ⟨(InnerProductSpace.toDual ℝ K).symm (T.toLinearMap.extendOfNorm i.toLinearMap), ?_⟩
    ext e
    change InnerProductSpace.toDual ℝ K _ (i e) = T e
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact LinearMap.extendOfNorm_eq hi hT e
  exact hsurj.denseRange.separableSpace hF

/-- A sequence `b` of vectors of `E` that are orthogonal, of norm `1` or `0`, and span a dense subspace. -/
structure IsOrthoSystem (j : E →ₗᵢ[ℝ] H) (b : ℕ → E) : Prop where
  inner_eq_zero : ∀ i k, i ≠ k → ⟪j (b i), j (b k)⟫_ℝ = 0
  norm_eq : ∀ i, ‖b i‖ = 1 ∨ j (b i) = 0
  dense : Dense (Submodule.span ℝ (range b) : Set E)

/-- The Gram-Schmidt process inside of a subspace of a Hilbert space. -/
theorem exists_isOrthoSystem [SeparableSpace E] (j : E →ₗᵢ[ℝ] H) : ∃ b, IsOrthoSystem j b := by
  let f : ℕ → H := fun i => j (denseSeq E i)
  have hf : ∀ d : ℕ → E, Submodule.span ℝ (range fun i => j (d i)) = (Submodule.span ℝ (range d)).map j.toLinearMap :=
    fun d => by rw [Submodule.map_span, ← range_comp]; rfl
  have hspan : Submodule.span ℝ (range (InnerProductSpace.gramSchmidtNormed ℝ f)) = Submodule.span ℝ (range f) := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
  have hex : ∀ i, ∃ e : E, j e = InnerProductSpace.gramSchmidtNormed ℝ f i := fun i => by
    have h1 : InnerProductSpace.gramSchmidtNormed ℝ f i ∈ Submodule.span ℝ (range f) :=
      hspan ▸ Submodule.subset_span (mem_range_self i)
    rw [hf] at h1
    obtain ⟨e, _, he⟩ := h1
    exact ⟨e, he⟩
  choose b hb using hex
  refine ⟨b, fun i k hik => ?_, fun i => ?_, ?_⟩
  · rw [hb, hb, InnerProductSpace.gramSchmidtNormed, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal ℝ f hik, mul_zero, mul_zero]
  · by_cases h : InnerProductSpace.gramSchmidtNormed ℝ f i = 0
    · exact Or.inr ((hb i).trans h)
    · refine Or.inl ?_
      rw [← j.norm_map, hb]
      exact InnerProductSpace.gramSchmidtNormed_unit_length' h
  · have h2 : range (denseSeq E) ⊆ closure (Submodule.span ℝ (range b) : Set E) := by
      rintro _ ⟨k, rfl⟩
      have h3 : f k ∈ Submodule.span ℝ (range fun i => j (b i)) := by
        rw [funext hb, hspan]
        exact Submodule.subset_span (mem_range_self k)
      rw [hf] at h3
      obtain ⟨y, hy, hyk⟩ := h3
      rw [Metric.mem_closure_iff]
      refine fun ε hε => ⟨y, hy, ?_⟩
      rw [← j.dist_map]
      change dist (f k) (j.toLinearMap y) < ε
      rwa [hyk, dist_self]
    exact fun x => closure_minimal h2 isClosed_closure (denseRange_denseSeq E x)

namespace IsOrthoSystem

variable {j : E →ₗᵢ[ℝ] H} {b : ℕ → E}

theorem norm_le_one (hb : IsOrthoSystem j b) (i : ℕ) : ‖b i‖ ≤ 1 := by
  rcases hb.norm_eq i with h | h
  · exact h.le
  · rw [← j.norm_map, h, norm_zero]
    exact zero_le_one

/-- The norm of a linear combination. -/
theorem norm_sum_sq_le (hb : IsOrthoSystem j b) (s : Finset ℕ) (c : ℕ → ℝ) : ‖∑ i ∈ s, c i • b i‖ ^ 2 ≤ ∑ i ∈ s, c i ^ 2 := by
  rw [← j.norm_map, ← real_inner_self_eq_norm_sq, map_sum, sum_inner]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun k _ hk => by
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hb.inner_eq_zero i k hk.symm, mul_zero, mul_zero]]
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, j.norm_map]
  have h1 : ‖b i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hb.norm_le_one i)
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (c i))]

/-- The inequality of Bessel. -/
theorem sum_inner_sq_le (hb : IsOrthoSystem j b) (s : Finset ℕ) (e : E) : ∑ i ∈ s, ⟪j (b i), j e⟫_ℝ ^ 2 ≤ ‖e‖ ^ 2 := by
  have h1 := hb.norm_sum_sq_le s fun i => ⟪j (b i), j e⟫_ℝ
  have h2 := norm_sub_sq_real (j e) (j (∑ i ∈ s, ⟪j (b i), j e⟫_ℝ • b i))
  have h3 : ⟪j e, j (∑ i ∈ s, ⟪j (b i), j e⟫_ℝ • b i)⟫_ℝ = ∑ i ∈ s, ⟪j (b i), j e⟫_ℝ ^ 2 := by
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_smul_right, real_inner_comm, sq]
  rw [h3, j.norm_map, j.norm_map] at h2
  linarith [sq_nonneg ‖j e - j (∑ i ∈ s, ⟪j (b i), j e⟫_ℝ • b i)‖]

/-- The expansion of a vector of the span, as seen by a functional. -/
theorem eventually_eq_sum (hb : IsOrthoSystem j b) (T : StrongDual ℝ E) {e : E} (he : e ∈ Submodule.span ℝ (range b)) :
    ∀ᶠ m in atTop, T e = ∑ i ∈ Finset.range m, ⟪j (b i), j e⟫_ℝ * T (b i) := by
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨k, rfl⟩ := he
    filter_upwards [eventually_gt_atTop k] with m hm
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hm) fun i _ hi => by rw [hb.inner_eq_zero i k hi, zero_mul],
      real_inner_self_eq_norm_sq, j.norm_map]
    rcases hb.norm_eq k with h | h
    · rw [h, one_pow, one_mul]
    · have h0 : ‖b k‖ = 0 := by rw [← j.norm_map, h, norm_zero]
      have h1 : T (b k) = 0 := norm_le_zero_iff.mp ((T.le_opNorm _).trans_eq (by rw [h0, mul_zero]))
      rw [h1, mul_zero]
  | zero => exact Eventually.of_forall fun m => by simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with m h1 h2
    rw [map_add, h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, inner_add_right, add_mul]
  | smul c x _ hx =>
    filter_upwards [hx] with m h1
    rw [map_smul, h1, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, real_inner_smul_right, mul_assoc]

/-- The functional `e ↦ ⟪b i, e⟫`. -/
noncomputable def coord (j : E →ₗᵢ[ℝ] H) (b : ℕ → E) (i : ℕ) : StrongDual ℝ E :=
  (innerSL ℝ (j (b i))).comp j.toContinuousLinearMap

theorem coord_apply (i : ℕ) (e : E) : coord j b i e = ⟪j (b i), j e⟫_ℝ := rfl

/-- The distance of a functional from its first `N` terms. -/
theorem norm_sub_sum_le (hb : IsOrthoSystem j b) {lam : ℕ → ℝ} (hpos : ∀ i, 0 < lam i) {δ M : ℝ} (hδ : 0 ≤ δ) {N : ℕ}
    (hN : ∀ i, N ≤ i → 1 ≤ δ * lam i) {T : StrongDual ℝ E} (hT : ∀ m, ∑ i ∈ Finset.range m, lam i * T (b i) ^ 2 ≤ M) :
    ‖T - ∑ i ∈ Finset.range N, T (b i) • coord j b i‖ ≤ √(δ * M) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun e => ?_
  have hM : 0 ≤ M := by simpa using hT 0
  refine hb.dense.induction (P := fun e => ‖(T - ∑ i ∈ Finset.range N, T (b i) • coord j b i) e‖ ≤ √(δ * M) * ‖e‖)
    (fun e he => ?_) (isClosed_le (ContinuousLinearMap.continuous _).norm (continuous_const.mul continuous_norm)) e
  obtain ⟨m, hm, hNm⟩ := ((hb.eventually_eq_sum T he).and (eventually_ge_atTop N)).exists
  have h1 : (T - ∑ i ∈ Finset.range N, T (b i) • coord j b i) e = ∑ i ∈ Finset.Ico N m, ⟪j (b i), j e⟫_ℝ * T (b i) := by
    rw [Finset.sum_Ico_eq_sub _ hNm, ← hm, sub_apply, sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [smul_apply, coord_apply, smul_eq_mul, mul_comm]
  have h2 : ∑ i ∈ Finset.Ico N m, T (b i) ^ 2 ≤ δ * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hT m) hδ)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun i _ _ =>
        mul_nonneg hδ (mul_nonneg (hpos i).le (sq_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_right (hN i (Finset.mem_Ico.mp hi).1) (sq_nonneg (T (b i)))]
  rw [h1, Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hδ hM), mul_comm (δ * M)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (hb.sum_inner_sq_le _ e) h2 (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))

/-- A bound with weights that tend to infinity gives a compact set of functionals. -/
theorem isCompact_weighted (hb : IsOrthoSystem j b) {lam : ℕ → ℝ} (hpos : ∀ i, 0 < lam i) (hlim : Tendsto lam atTop atTop)
    (M : ℝ) : IsCompact {T : StrongDual ℝ E | ∀ N, ∑ i ∈ Finset.range N, lam i * T (b i) ^ 2 ≤ M} := by
  refine TotallyBounded.isCompact_of_isClosed ?_ ?_
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    set δ : ℝ := (ε / 4) ^ 2 / (|M| + 1) with hδdef
    have hδ : 0 < δ := by positivity
    have hδM : √(δ * M) ≤ ε / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) (sq_nonneg _)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop δ⁻¹)
    have hcont : Continuous fun c : ℕ → ℝ => ∑ i ∈ Finset.range N, c i • coord j b i :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
    have hcomp := (isCompact_univ_pi fun i : ℕ => isCompact_Icc (a := -√(M / lam i)) (b := √(M / lam i))).image hcont
    obtain ⟨t, ht, htc⟩ := Metric.totallyBounded_iff.mp hcomp.totallyBounded (ε / 2) (by positivity)
    refine ⟨t, ht, fun T hT => ?_⟩
    have h1 : ∑ i ∈ Finset.range N, T (b i) • coord j b i ∈ (fun c : ℕ → ℝ => ∑ i ∈ Finset.range N, c i • coord j b i) ''
        univ.pi fun i => Icc (-√(M / lam i)) (√(M / lam i)) := by
      refine ⟨fun i => T (b i), fun i _ => abs_le.mp (Real.abs_le_sqrt ?_), rfl⟩
      rw [le_div_iff₀ (hpos i), mul_comm]
      exact (Finset.single_le_sum (f := fun i => lam i * T (b i) ^ 2) (fun k _ => mul_nonneg (hpos k).le (sq_nonneg _))
        (Finset.self_mem_range_succ i)).trans (hT (i + 1))
    obtain ⟨y, hy, hyT⟩ := mem_iUnion₂.mp (htc h1)
    refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    have h2 : ∀ i, N ≤ i → 1 ≤ δ * lam i := fun i hi => by
      have h3 := mul_le_mul_of_nonneg_left (hN i hi) hδ.le
      rwa [mul_inv_cancel₀ hδ.ne'] at h3
    have h4 := (hb.norm_sub_sum_le hpos hδ.le h2 hT).trans hδM
    rw [← dist_eq_norm] at h4
    rw [Metric.mem_ball] at hyT ⊢
    linarith [dist_triangle T (∑ i ∈ Finset.range N, T (b i) • coord j b i) y]
  · have h : {T : StrongDual ℝ E | ∀ N, ∑ i ∈ Finset.range N, lam i * T (b i) ^ 2 ≤ M}
        = ⋂ N, {T | ∑ i ∈ Finset.range N, lam i * T (b i) ^ 2 ≤ M} := by
      ext T
      simp
    rw [h]
    refine isClosed_iInter fun N => isClosed_le (continuous_finsetSum _ fun i _ => ?_) continuous_const
    exact continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.pow 2)

end IsOrthoSystem

end Abstract

/-- A summable sequence stays summable with weights that tend to infinity. -/
theorem exists_weights {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    ∃ lam : ℕ → ℝ, (∀ i, 0 < lam i) ∧ Tendsto lam atTop atTop ∧ Summable fun i => lam i * a i := by
  let a' : ℕ → ℝ := fun i => a i + (1 / 2) ^ i
  have ha' : ∀ i, 0 < a' i := fun i => add_pos_of_nonneg_of_pos (ha i) (by positivity)
  have hs' : Summable a' := hs.add summable_geometric_two
  let r : ℕ → ℝ := fun i => ∑' k, a' (k + i)
  have hr : ∀ i, r i = a' i + r (i + 1) := fun i => by
    have h := ((summable_nat_add_iff i).mpr hs').tsum_eq_zero_add
    simp only [zero_add] at h
    refine h.trans (congrArg _ (tsum_congr fun k => ?_))
    congr 1
    ring
  have hr0 : ∀ i, 0 < r i := fun i => by
    rw [hr]
    exact add_pos_of_pos_of_nonneg (ha' i) (tsum_nonneg fun k => (ha' _).le)
  have hlim : Tendsto (fun i => √(r i)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => Real.sqrt_pos.mpr (hr0 i)⟩
    simpa using (tendsto_sum_nat_add a').sqrt
  refine ⟨fun i => (√(r i))⁻¹, fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hr0 i)), tendsto_inv_nhdsGT_zero.comp hlim, ?_⟩
  have hstep : ∀ i, (√(r i))⁻¹ * a i ≤ 2 * (√(r i) - √(r (i + 1))) := fun i => by
    have h1 := Real.sqrt_pos.mpr (hr0 i)
    have h2 := Real.sq_sqrt (hr0 i).le
    have h3 := Real.sq_sqrt (hr0 (i + 1)).le
    have h4 : √(r (i + 1)) ≤ √(r i) := Real.sqrt_le_sqrt (by rw [hr i]; linarith [ha' i])
    have h5 : a i ≤ r i - r (i + 1) := by
      rw [hr i]
      have : 0 < ((1 : ℝ) / 2) ^ i := by positivity
      simp only [a']
      linarith
    rw [inv_mul_le_iff₀ h1]
    nlinarith [sq_nonneg (√(r i) - √(r (i + 1)))]
  refine summable_of_sum_range_le (c := 2 * √(r 0)) (fun i => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (ha i)) fun N => ?_
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => hstep i
  rw [← Finset.mul_sum, Finset.sum_range_sub'] at h6
  linarith [Real.sqrt_nonneg (r N)]

/-! ### The space is Polish -/

namespace TestFn

/-- The pair `(φ, Δ φ)`, as an isometry. -/
noncomputable def pairLI (n : ℕ) :
    TestFn n →ₗᵢ[ℝ] WithLp 2 (Lp ℝ 2 (volume : Measure Space) × Lp ℝ 2 (volume : Measure Space)) := ⟨pair n, fun _ => rfl⟩

instance : SecondCountableTopology (Lp ℝ 2 (volume : Measure Space)) :=
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  Lp.SecondCountableTopology

instance : SecondCountableTopology (WithLp 2 (Lp ℝ 2 (volume : Measure Space) × Lp ℝ 2 (volume : Measure Space))) :=
  (WithLp.homeomorphProd 2 _ _).secondCountableTopology

instance (n : ℕ) : SecondCountableTopology (TestFn n) :=
  (show IsInducing (pair n) from ⟨rfl⟩).secondCountableTopology

instance (n : ℕ) : SeparableSpace (StrongDual ℝ (TestFn n)) := separableSpace_strongDual (pairLI n)

end TestFn

namespace LocalDual

theorem isClosedEmbedding_val : IsClosedEmbedding fun T : LocalDual => T.1 := by
  refine IsClosed.isClosedEmbedding_subtypeVal ?_
  have h : {T : (n : ℕ) → StrongDual ℝ (TestFn n) | ∀ n (φ : TestFn n), T (n + 1) φ.enlarge = T n φ}
      = ⋂ (n : ℕ) (φ : TestFn n), {T | T (n + 1) φ.enlarge = T n φ} := by
    ext T
    simp
  change IsClosed {T : (n : ℕ) → StrongDual ℝ (TestFn n) | ∀ n (φ : TestFn n), T (n + 1) φ.enlarge = T n φ}
  rw [h]
  refine isClosed_iInter fun n => isClosed_iInter fun φ => ?_
  exact isClosed_eq ((ContinuousLinearMap.apply ℝ ℝ φ.enlarge).continuous.comp (continuous_apply (n + 1)))
    ((ContinuousLinearMap.apply ℝ ℝ φ).continuous.comp (continuous_apply n))

instance : PolishSpace LocalDual := isClosedEmbedding_val.polishSpace

@[simp] theorem eval_add (T : LocalDual) {n : ℕ} (φ ψ : TestFn n) : T.eval n (φ + ψ) = T.eval n φ + T.eval n ψ :=
  map_add (T.1 n) φ ψ

@[simp] theorem eval_neg (T : LocalDual) {n : ℕ} (φ : TestFn n) : T.eval n (-φ) = -T.eval n φ := map_neg (T.1 n) φ

@[simp] theorem eval_zero (T : LocalDual) (n : ℕ) : T.eval n 0 = 0 := map_zero (T.1 n)

@[simp] theorem eval_smul (T : LocalDual) {n : ℕ} (c : ℝ) (φ : TestFn n) : T.eval n (c • φ) = c * T.eval n φ :=
  map_smul (T.1 n) c φ

/-- A test function on a ball is a test function on every larger ball. -/
theorem exists_eval_eq {n m : ℕ} (h : n ≤ m) (φ : TestFn n) : ∃ ψ : TestFn m, ∀ T : LocalDual, T.eval m ψ = T.eval n φ := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨φ, fun _ => rfl⟩
  | succ m _ ih =>
    obtain ⟨ψ, hψ⟩ := ih
    exact ⟨ψ.enlarge, fun T => (T.2 m ψ).trans (hψ T)⟩

/-- The function `T ↦ exp (i T φ)`. -/
noncomputable def expEval (n : ℕ) (φ : TestFn n) : LocalDual →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun T => Complex.exp (T.eval n φ * Complex.I))
    (by have := continuous_eval n φ; fun_prop) 1 fun T => (Complex.norm_exp_ofReal_mul_I _).le

theorem expEval_apply (n : ℕ) (φ : TestFn n) (T : LocalDual) : expEval n φ T = Complex.exp (T.eval n φ * Complex.I) := rfl

/-- The functions `T ↦ exp (i T φ)` are closed under products. -/
noncomputable def expSubmonoid : Submonoid (LocalDual →ᵇ ℂ) where
  carrier := {g | ∃ (n : ℕ) (φ : TestFn n), g = expEval n φ}
  one_mem' := ⟨0, 0, by ext T; simp [expEval_apply]⟩
  mul_mem' := by
    rintro _ _ ⟨n, φ, rfl⟩ ⟨m, ψ, rfl⟩
    obtain ⟨φ', hφ⟩ := exists_eval_eq (le_max_left n m) φ
    obtain ⟨ψ', hψ⟩ := exists_eval_eq (le_max_right n m) ψ
    refine ⟨max n m, φ' + ψ', ?_⟩
    ext T
    rw [BoundedContinuousFunction.mul_apply, expEval_apply, expEval_apply, expEval_apply, eval_add, hφ, hψ, ← Complex.exp_add]
    push_cast
    ring_nf

/-- A probability measure on `H⁻²_loc` is determined by the integrals of `exp (i T φ)`. -/
theorem ext_of_integral_expEval {q q' : Measure LocalDual} [IsProbabilityMeasure q] [IsProbabilityMeasure q']
    (h : ∀ (n : ℕ) (φ : TestFn n), ∫ T, expEval n φ T ∂q = ∫ T, expEval n φ T ∂q') : q = q' := by
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℂ)
    (A := StarAlgebra.adjoin ℂ (expSubmonoid : Set (LocalDual →ᵇ ℂ))) ?_ fun g hg => ?_
  · intro T T' hT
    have h1 : ∃ (n : ℕ) (φ : TestFn n), T.eval n φ ≠ T'.eval n φ := by
      by_contra hcon
      push Not at hcon
      exact hT (Subtype.ext (funext fun n => ContinuousLinearMap.ext fun φ => hcon n φ))
    obtain ⟨n, φ, hφ⟩ := h1
    refine ⟨_, ⟨_, ⟨expEval n ((Real.pi / (T.eval n φ - T'.eval n φ)) • φ),
      StarAlgebra.subset_adjoin ℂ _ ⟨n, _, rfl⟩, rfl⟩, rfl⟩, fun hcon => ?_⟩
    change Complex.exp _ = Complex.exp _ at hcon
    have h2 := sub_ne_zero.mpr hφ
    rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub, eval_smul, eval_smul,
      ← mul_sub, div_mul_cancel₀ _ h2, Complex.exp_pi_mul_I] at hcon
    norm_num at hcon
  · have hstar : star (expSubmonoid : Set (LocalDual →ᵇ ℂ)) ⊆ expSubmonoid := by
      rintro g ⟨n, φ, hg⟩
      refine ⟨n, -φ, ?_⟩
      rw [← star_star g, hg]
      ext T
      rw [BoundedContinuousFunction.star_apply, expEval_apply, expEval_apply, eval_neg, Complex.star_def, ← Complex.exp_conj]
      simp
    have hg' : g ∈ Submodule.span ℂ (expSubmonoid : Set (LocalDual →ᵇ ℂ)) := by
      have h3 := StarAlgebra.adjoin_eq_span (R := ℂ) (expSubmonoid : Set (LocalDual →ᵇ ℂ))
      rw [union_eq_self_of_subset_right hstar, Submonoid.closure_eq] at h3
      rw [← h3]
      exact hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, φ, rfl⟩ := hg
      exact h n φ
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [BoundedContinuousFunction.add_apply]
      rw [integral_add (f.integrable _) (g.integrable _), integral_add (f.integrable _) (g.integrable _), hf, hg]
    | smul c f _ hf =>
      simp only [BoundedContinuousFunction.smul_apply]
      rw [integral_smul, integral_smul, hf]

/-- Integrals of a bounded continuous function of `T φ` are continuous in `φ`. -/
theorem continuous_integral_eval (q : Measure LocalDual) [IsProbabilityMeasure q] {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ t, |f t| ≤ 1) (n : ℕ) : Continuous fun φ : TestFn n => ∫ T, f (T.eval n φ) ∂q :=
  continuous_of_dominated (bound := fun _ => 1)
    (fun φ => (hf.comp (continuous_eval n φ)).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => hb _) (integrable_const _)
    (Eventually.of_forall fun T => hf.comp (T.1 n).continuous)

end LocalDual

open LocalDual in
/-- Countably many test functions separate the probability measures on `H⁻²_loc`. -/
theorem exists_separating_sequence : ∃ (n : ℕ → ℕ) (φ : (a : ℕ) → TestFn (n a)), ∀ q q' : ProbabilityMeasure LocalDual,
    (∀ a, ∫ T, Real.cos (T.eval (n a) (φ a)) ∂(q : Measure LocalDual)
      = ∫ T, Real.cos (T.eval (n a) (φ a)) ∂(q' : Measure LocalDual)) →
    (∀ a, ∫ T, Real.sin (T.eval (n a) (φ a)) ∂(q : Measure LocalDual)
      = ∫ T, Real.sin (T.eval (n a) (φ a)) ∂(q' : Measure LocalDual)) → q = q' := by
  refine ⟨fun a => a.unpair.1, fun a => denseSeq (TestFn a.unpair.1) a.unpair.2, fun q q' hcos hsin => ?_⟩
  have hall : ∀ {f : ℝ → ℝ}, Continuous f → (∀ t, |f t| ≤ 1) →
      (∀ a : ℕ, ∫ T, f (T.eval a.unpair.1 (denseSeq (TestFn a.unpair.1) a.unpair.2)) ∂(q : Measure LocalDual)
        = ∫ T, f (T.eval a.unpair.1 (denseSeq (TestFn a.unpair.1) a.unpair.2)) ∂(q' : Measure LocalDual)) →
      ∀ (n : ℕ) (φ : TestFn n), ∫ T, f (T.eval n φ) ∂(q : Measure LocalDual) = ∫ T, f (T.eval n φ) ∂(q' : Measure LocalDual) :=
    fun {f} hf hb h n φ => by
      refine congrFun ((denseRange_denseSeq (TestFn n)).equalizer (continuous_integral_eval _ hf hb n)
        (continuous_integral_eval _ hf hb n) (funext fun k => ?_)) φ
      have h1 := h (Nat.pair n k)
      rw [Nat.unpair_pair] at h1
      exact h1
  refine Subtype.ext (ext_of_integral_expEval (q := q) (q' := q') fun n φ => ?_)
  have hint : ∀ (p : ProbabilityMeasure LocalDual), ∫ T, expEval n φ T ∂(p : Measure LocalDual)
      = (∫ T, Real.cos (T.eval n φ) ∂(p : Measure LocalDual) : ℝ)
        + (∫ T, Real.sin (T.eval n φ) ∂(p : Measure LocalDual) : ℝ) * Complex.I := fun p => by
    have h1 : Integrable (fun T => expEval n φ T) (p : Measure LocalDual) := (expEval n φ).integrable _
    rw [← integral_re_add_im h1]
    simp [expEval_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hint, hint, hall Real.continuous_cos Real.abs_cos_le_one hcos, hall Real.continuous_sin Real.abs_sin_le_one hsin]

/-! ### Compact sets -/

namespace TestFn

/-- Orthogonal test functions of norm `1` or `0` with a dense span. -/
theorem exists_orthogonal_sequence (n : ℕ) : ∃ b : ℕ → TestFn n, (∀ i k, i ≠ k → ⟪pair n (b i), pair n (b k)⟫_ℝ = 0) ∧
    (∀ i, ‖b i‖ ≤ 1) ∧ (∀ i, ‖b i‖ = 1 ∨ pair n (b i) = 0) ∧ Dense (Submodule.span ℝ (range b) : Set (TestFn n)) := by
  obtain ⟨b, hb⟩ := exists_isOrthoSystem (pairLI n)
  exact ⟨b, hb.inner_eq_zero, hb.norm_le_one, hb.norm_eq, hb.dense⟩

theorem sum_apply {n : ℕ} (s : Finset ℕ) (f : ℕ → TestFn n) (x : Space) : (∑ i ∈ s, f i : TestFn n) x = ∑ i ∈ s, f i x :=
  map_sum (AddMonoidHom.mk' (fun φ : TestFn n => φ x) fun _ _ => rfl) f s

theorem integrable_sq {n : ℕ} (φ : TestFn n) : Integrable fun x => φ x ^ 2 :=
  (memLp_two_iff_integrable_sq φ.contDiff.continuous.aestronglyMeasurable).mp φ.memLp

theorem eq_zero_of_notMem {n : ℕ} (φ : TestFn n) {x : Space} (hx : x ∉ Metric.closedBall 0 (n : ℝ)) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (φ.support_subset h)

/-- The embedding of `H²` of a ball into the bounded functions bounds the sum of the squares of an orthogonal system. -/
theorem sum_sq_apply_le {n : ℕ} {C : ℝ} (hC : ∀ (φ : TestFn n) (x : Space), |φ x| ≤ C * ‖φ‖) {b : ℕ → TestFn n}
    (hb : IsOrthoSystem (pairLI n) b) (N : ℕ) (x : Space) : ∑ i ∈ Finset.range N, b i x ^ 2 ≤ C ^ 2 := by
  have h1 := hC (∑ i ∈ Finset.range N, b i x • b i) x
  have h2 := hb.norm_sum_sq_le (Finset.range N) fun i => b i x
  have h3 : (∑ i ∈ Finset.range N, b i x • b i : TestFn n) x = ∑ i ∈ Finset.range N, b i x ^ 2 := by
    rw [sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_apply, sq]
  rw [h3] at h1
  have h0 : 0 ≤ ∑ i ∈ Finset.range N, b i x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [abs_of_nonneg h0] at h1
  have h4 := pow_le_pow_left₀ h0 h1 2
  rw [mul_pow] at h4
  rcases h0.eq_or_lt with h5 | h5
  · rw [← h5]
    exact sq_nonneg C
  · refine le_of_mul_le_mul_right ?_ h5
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg C)]

/-- The embedding of `H²` of a ball into `L²` is a Hilbert-Schmidt operator. -/
theorem summable_integral_sq {n : ℕ} {C : ℝ} (hC : ∀ (φ : TestFn n) (x : Space), |φ x| ≤ C * ‖φ‖) {b : ℕ → TestFn n}
    (hb : IsOrthoSystem (pairLI n) b) : Summable fun i => ∫ x, b i x ^ 2 := by
  have hB : MeasurableSet (Metric.closedBall (0 : Space) (n : ℝ)) := Metric.isClosed_closedBall.measurableSet
  have hBfin : volume (Metric.closedBall (0 : Space) (n : ℝ)) ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  refine summable_of_sum_range_le (c := ∫ x, (Metric.closedBall (0 : Space) (n : ℝ)).indicator (fun _ => C ^ 2) x)
    (fun i => integral_nonneg fun x => sq_nonneg _) fun N => ?_
  rw [← integral_finsetSum _ fun i _ => (b i).integrable_sq]
  refine integral_mono (integrable_finsetSum _ fun i _ => (b i).integrable_sq)
    ((integrable_indicator_iff hB).mpr (integrableOn_const hBfin)) fun x => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : Space) (n : ℝ)
  · simp only [indicator_of_mem hx]
    exact sum_sq_apply_le hC hb N x
  · simp [indicator_of_notMem hx, eq_zero_of_notMem _ hx]

/-- For each ball: test functions and weights that give compact sets of functionals, for which `∑ λ i ∫ (b i)²` converges. -/
theorem exists_compact_sets (hsup : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (φ : TestFn n) (x : Space), |φ x| ≤ C * ‖φ‖) (n : ℕ) :
    ∃ (b : ℕ → TestFn n) (lam : ℕ → ℝ), (∀ i, 0 < lam i) ∧ (Summable fun i => lam i * ∫ x, b i x ^ 2) ∧
      ∀ M : ℝ, IsCompact {T : StrongDual ℝ (TestFn n) | ∀ N, ∑ i ∈ Finset.range N, lam i * T (b i) ^ 2 ≤ M} := by
  obtain ⟨C, -, hC⟩ := hsup
  obtain ⟨b, hb⟩ := exists_isOrthoSystem (pairLI n)
  obtain ⟨lam, hpos, hlim, hsum⟩ := exists_weights (fun i => integral_nonneg fun x => sq_nonneg (b i x))
    (summable_integral_sq (hC n) hb)
  exact ⟨b, lam, hpos, hsum, hb.isCompact_weighted hpos hlim⟩

end TestFn

namespace LocalDual

/-- The inequality of Markov for a sum of squares with weights. -/
theorem measure_le_of_second_moment {n : ℕ} {b : ℕ → TestFn n} {lam : ℕ → ℝ} (hpos : ∀ i, 0 < lam i)
    (hsum : Summable fun i => lam i * ∫ x, b i x ^ 2) {a : ℝ} {δ : NNReal} (hδ : 0 < δ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {T : Ω → LocalDual} (hT : Measurable T)
    (h : ∀ φ : TestFn n, ∫⁻ ω, ENNReal.ofReal ((T ω).eval n φ ^ 2) ∂μ ≤ ENNReal.ofReal (a * ∫ x, φ x ^ 2)) :
    μ {ω | ¬ ∀ N, ∑ i ∈ Finset.range N, lam i * (T ω).eval n (b i) ^ 2 ≤ (|a| * (∑' i, lam i * ∫ x, b i x ^ 2) + 1) / δ} ≤ δ := by
  set S : ℝ := ∑' i, lam i * ∫ x, b i x ^ 2 with hS
  have hterm : ∀ i, 0 ≤ lam i * ∫ x, b i x ^ 2 := fun i => mul_nonneg (hpos i).le (integral_nonneg fun x => sq_nonneg _)
  have hS0 : 0 ≤ S := tsum_nonneg hterm
  have hδ' : (0 : ℝ) < δ := hδ
  have hM : 0 < (|a| * S + 1) / δ := by positivity
  have hmeas : ∀ i, Measurable fun ω => ENNReal.ofReal (lam i * (T ω).eval n (b i) ^ 2) := fun i =>
    ((((continuous_eval n (b i)).measurable.comp hT).pow_const 2).const_mul _).ennreal_ofReal
  have hsub : {ω | ¬ ∀ N, ∑ i ∈ Finset.range N, lam i * (T ω).eval n (b i) ^ 2 ≤ (|a| * S + 1) / δ}
      ⊆ {ω | ENNReal.ofReal ((|a| * S + 1) / δ) ≤ ∑' i, ENNReal.ofReal (lam i * (T ω).eval n (b i) ^ 2)} := fun ω hω => by
    obtain ⟨N, hN⟩ := not_forall.mp hω
    refine (ENNReal.ofReal_le_ofReal (not_le.mp hN).le).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hpos i).le (sq_nonneg _)]
    exact ENNReal.sum_le_tsum _
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (Measurable.tsum hmeas).aemeasurable
    (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top).trans ?_)
  have hint : ∫⁻ ω, ∑' i, ENNReal.ofReal (lam i * (T ω).eval n (b i) ^ 2) ∂μ ≤ ENNReal.ofReal (|a| * S) := by
    rw [lintegral_tsum fun i => (hmeas i).aemeasurable, hS, ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (abs_nonneg a) (hterm i)) (hsum.mul_left _)]
    refine ENNReal.tsum_le_tsum fun i => ?_
    simp_rw [ENNReal.ofReal_mul (hpos i).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h (b i)) _).trans ?_
    rw [← ENNReal.ofReal_mul (hpos i).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self a) (hterm i)
  refine ENNReal.div_le_of_le_mul (hint.trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul δ.coe_nonneg, mul_div_cancel₀ _ hδ'.ne']
  exact ENNReal.ofReal_le_ofReal (by linarith)

end LocalDual

open LocalDual in
/-- A criterion for tightness:if the second moment of `T φ` is at most `A n ∫ φ²` for all test functions on the ball of radius
`n`, then `T` lies in a compact set that depends only on `A` and `η`, up to an event of probability `η`. -/
theorem exists_compact_of_second_moment
    (hsup : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (φ : TestFn n) (x : Space), |φ x| ≤ C * ‖φ‖)
    (A : ℕ → ℝ) {η : ℝ} (hη : 0 < η) : ∃ K : Set LocalDual, IsCompact K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → LocalDual), Measurable T →
        (∀ n (φ : TestFn n), ∫⁻ ω, ENNReal.ofReal ((T ω).eval n φ ^ 2) ∂μ ≤ ENNReal.ofReal (A n * ∫ x, φ x ^ 2)) →
        μ {ω | T ω ∉ K} ≤ ENNReal.ofReal η := by
  choose b lam hpos hsum hcomp using TestFn.exists_compact_sets hsup
  obtain ⟨δ, hδ, hδη⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.mpr hη).ne' ℕ
  let M : ℕ → ℝ := fun n => (|A n| * (∑' i, lam n i * ∫ x, b n i x ^ 2) + 1) / δ n
  refine ⟨(fun T : LocalDual => T.1) ⁻¹' univ.pi fun n =>
      {T : StrongDual ℝ (TestFn n) | ∀ N, ∑ i ∈ Finset.range N, lam n i * T (b n i) ^ 2 ≤ M n},
    isClosedEmbedding_val.isCompact_preimage (isCompact_univ_pi fun n => hcomp n (M n)), fun {Ω} _ μ _ T hT h => ?_⟩
  refine (measure_mono (t := ⋃ n, {ω | ¬ ∀ N, ∑ i ∈ Finset.range N, lam n i * (T ω).eval n (b n i) ^ 2 ≤ M n})
    fun ω hω => ?_).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun n =>
      measure_le_of_second_moment (hpos n) (hsum n) (hδ n) μ hT (h n)).trans hδη.le))
  rw [mem_iUnion]
  by_contra hcon
  refine hω fun n _ => ?_
  by_contra hn
  exact hcon ⟨n, hn⟩

end RandomFieldIsing
