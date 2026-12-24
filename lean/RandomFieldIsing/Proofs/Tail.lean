-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Proofs.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Uniform integrability by coordinate truncation

Split off a coordinate and center the change from its value at zero.
The bounded part and the discarded part are centered separately, conditionally
on all the other coordinates. The fourth moment of the bounded sum is
controlled by expanding the fourth power one increment at a time.
-/

public section
namespace RandomFieldIsing
open MeasureTheory Filter
open scoped Topology

namespace Truncation

variable {Ω : Type*} [MeasurableSpace Ω]

private def Bound (P : Measure Ω) (f : Ω → ℝ) (b : ℝ) : Prop :=
  Integrable f P ∧ (∫ y, f y ∂P) ≤ b

private theorem product_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ × Ω → ℝ} {g : Ω → ℝ} {b : ℝ}
    (hm : Measurable f) (hp : ∀ z, 0 ≤ f z)
    (hstep : ∀ y, Bound ν (fun x => f (x, y)) (g y))
    (hb : Bound P g b) : Bound (ν.prod P) f b := by
  have hfi : Integrable f (ν.prod P) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨.of_forall fun y => (hstep y).1, ?_⟩
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
    refine hb.1.mono' hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    refine .of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => hp (x, y))]
    exact (hstep y).2
  refine ⟨hfi, ?_⟩
  rw [integral_prod_symm _ hfi]
  exact (integral_mono hfi.integral_prod_right hb.1 fun y => (hstep y).2).trans hb.2

private theorem shift_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {w : ℝ → ℝ} {b : ℝ} (hi : Integrable w ν)
    (h2 : Bound ν (fun x => w x ^ 2) b) (t : ℝ) :
    Bound ν (fun x => (t + w x - (∫ z, w z ∂ν)) ^ 2) (t ^ 2 + b) := by
  let a := t - ∫ z, w z ∂ν
  have heq : (fun x => (t + w x - (∫ z, w z ∂ν)) ^ 2) =
      fun x => w x ^ 2 + 2 * a * w x + a ^ 2 := by
    ext x
    unfold a
    ring
  rw [heq]
  have hi' : Integrable (fun x => w x ^ 2 + 2 * a * w x) ν :=
    h2.1.add (hi.const_mul _)
  refine ⟨hi'.add (integrable_const _), ?_⟩
  rw [integral_add hi' (integrable_const _), integral_add h2.1 (hi.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  unfold a
  linarith [h2.2, sq_nonneg (∫ z, w z ∂ν)]

private theorem shift_fourth_point {d L : ℝ} (hd : |d| ≤ 2 * L) (t : ℝ) :
    (t + d) ^ 4 ≤ 4 * t ^ 3 * d + (t ^ 4 + 32 * L ^ 2 * t ^ 2 + 48 * L ^ 4) := by
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h2
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg t), sq_nonneg (t * d - d ^ 2)]

private theorem shift_fourth {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {w : ℝ → ℝ} {L : ℝ} (hm : Measurable w) (h : ∀ x, |w x| ≤ L) (t : ℝ) :
    Bound ν (fun x => (t + w x - (∫ z, w z ∂ν)) ^ 4)
      (t ^ 4 + 32 * L ^ 2 * t ^ 2 + 48 * L ^ 4) := by
  let d := fun x => w x - ∫ z, w z ∂ν
  have hi : Integrable w ν := (integrable_const L).mono' hm.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  have hd (x : ℝ) : |d x| ≤ 2 * L := by
    have hmean := (norm_integral_le_integral_norm w (μ := ν)).trans
      (integral_mono hi.norm (integrable_const L) (fun y => by simpa using h y))
    simp only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at hmean
    exact (abs_sub _ _).trans (by linarith [h x])
  have hdi : Integrable d ν := hi.sub (integrable_const _)
  have hzero : ∫ x, d x ∂ν = 0 := by
    unfold d
    rw [integral_sub hi (integrable_const _)]
    simp
  let M := t ^ 4 + 32 * L ^ 2 * t ^ 2 + 48 * L ^ 4
  have hiM : Integrable (fun x => 4 * t ^ 3 * d x + M) ν :=
    (hdi.const_mul _).add (integrable_const _)
  have hle (x : ℝ) : (t + w x - (∫ z, w z ∂ν)) ^ 4 ≤ 4 * t ^ 3 * d x + M := by
    rw [add_sub_assoc]
    exact shift_fourth_point (hd x) t
  have h4 : Integrable (fun x => (t + w x - (∫ z, w z ∂ν)) ^ 4) ν := by
    refine hiM.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle x
  refine ⟨h4, (integral_mono h4 hiM hle).trans_eq ?_⟩
  rw [integral_add (hdi.const_mul _) (integrable_const _), integral_const_mul, hzero]
  simp [M]

private def Decomposition (P : Measure Ω) (Y : Ω → ℝ) (B L T : ℝ) : Prop :=
  ∃ U V : Ω → ℝ, Measurable U ∧ Measurable V ∧
    (∀ y, Y y - (∫ z, Y z ∂P) = U y + V y) ∧
    Bound P (fun y => U y ^ 2) (B * L ^ 2) ∧
    Bound P (fun y => U y ^ 4) (64 * B ^ 2 * L ^ 4) ∧
    Bound P (fun y => V y ^ 2) (B * T)

private theorem bound_add {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {b : ℝ}
    (h : Bound P f b) (d : ℝ) : Bound P (fun x => f x + d) (b + d) := by
  refine ⟨h.1.add (integrable_const _), ?_⟩
  rw [integral_add h.1 (integrable_const _), integral_const, probReal_univ, one_smul]
  exact add_le_add_left h.2 _

private theorem bound_fourth {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ} {B L : ℝ} (h2 : Bound P (fun y => U y ^ 2) (B * L ^ 2))
    (h4 : Bound P (fun y => U y ^ 4) (64 * B ^ 2 * L ^ 4)) (a : ℝ) (hB : 0 ≤ B) :
    Bound P (fun y => U y ^ 4 + 32 * (a * L) ^ 2 * U y ^ 2 + 48 * (a * L) ^ 4)
      (64 * (a ^ 2 + B) ^ 2 * L ^ 4) := by
  have hsum : Integrable (fun y => U y ^ 4 + 32 * (a * L) ^ 2 * U y ^ 2) P :=
    h4.1.add (h2.1.const_mul _)
  refine ⟨hsum.add (integrable_const _), ?_⟩
  rw [integral_add hsum (integrable_const _), integral_add h4.1 (h2.1.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hcross : 0 ≤ a ^ 2 * B * L ^ 4 := by positivity
  have hpure : 0 ≤ a ^ 4 * L ^ 4 := by positivity
  linarith [h4.2, mul_le_mul_of_nonneg_left h2.2 (show 0 ≤ 32 * (a * L) ^ 2 by positivity)]

private theorem bound_heavy {ν : Measure ℝ} [IsProbabilityMeasure ν] {K a : ℝ}
    {w : ℝ → ℝ} (hm : Measurable w) (hw : ∀ x, |w x| ≤ a * |x|)
    (ht : Integrable (fun x : ℝ => (|x| + 1) ^ 2) ν) :
    Bound ν (fun x => (if K < |x| then w x else 0) ^ 2)
      (a ^ 2 * ∫ x in {x : ℝ | K < |x|}, (|x| + 1) ^ 2 ∂ν) := by
  let E := {x : ℝ | K < |x|}
  have he : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  have hi := (ht.indicator he).const_mul (a ^ 2)
  have hle (x : ℝ) : (if K < |x| then w x else 0) ^ 2 ≤
      a ^ 2 * E.indicator (fun x => (|x| + 1) ^ 2) x := by
    by_cases hx : K < |x|
    · rw [ite_eq_left hx, Set.indicator_of_mem (show x ∈ E from hx)]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hw x) 2
      rw [sq_abs, mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2) (sq_nonneg a))
    · simp [Set.indicator, E, hx]
  have hw' : Integrable (fun x => (if K < |x| then w x else 0) ^ 2) ν := by
    refine hi.mono' ((hm.ite he measurable_const).pow_const 2).aestronglyMeasurable ?_
    exact .of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle x
  refine ⟨hw', (integral_mono hw' hi hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_indicator he]

private theorem split_coordinate {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℝ × Ω → ℝ} (hm : Measurable F) (hi : Integrable F (ν.prod P))
    (hsec : ∀ y, Integrable (fun x => F (x, y)) ν)
    {a B K : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hK : 0 < K)
    (hlip : ∀ x y, |F (x, y) - F (0, y)| ≤ a * |x|)
    (ht : Integrable (fun x : ℝ => (|x| + 1) ^ 2) ν)
    (ih : Decomposition P (fun y => ∫ x, F (x, y) ∂ν) B (K + 1)
      (∫ x in {x : ℝ | K < |x|}, (|x| + 1) ^ 2 ∂ν)) :
    Decomposition (ν.prod P) F (a ^ 2 + B) (K + 1)
      (∫ x in {x : ℝ | K < |x|}, (|x| + 1) ^ 2 ∂ν) := by
  obtain ⟨U, V, hU, hV, hsum, hu2, hu4, hv2⟩ := ih
  let L := K + 1
  let T := ∫ x in {x : ℝ | K < |x|}, (|x| + 1) ^ 2 ∂ν
  let W := fun z : ℝ × Ω => F z - F (0, z.2)
  let big := fun z : ℝ × Ω => if K < |z.1| then W z else 0
  let small := fun z : ℝ × Ω => W z - big z
  have hW : Measurable W := hm.sub (hm.comp (measurable_const.prodMk measurable_snd))
  have hbig : Measurable big :=
    hW.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst))
      measurable_const
  have hsmall : Measurable small := hW.sub hbig
  have hb (y : Ω) : Bound ν (fun x => big (x, y) ^ 2) (a ^ 2 * T) :=
    bound_heavy (w := fun x => W (x, y))
      (hW.comp (measurable_id.prodMk measurable_const)) (fun x => hlip x y) ht
  have hbi (y : Ω) : Integrable (fun x => big (x, y)) ν := by
    have hmajor := (hb y).1.add (integrable_const 1)
    refine hmajor.mono' (hbig.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    change |big (x, y)| ≤ big (x, y) ^ 2 + 1
    nlinarith [sq_nonneg (|big (x, y)| - 1), sq_abs (big (x, y)), abs_nonneg (big (x, y))]
  have hs (y : Ω) (x : ℝ) : |small (x, y)| ≤ a * L := by
    unfold small big
    split
    · rw [sub_self, abs_zero]
      unfold L
      positivity
    next h =>
      rw [sub_zero]
      exact (hlip x y).trans (mul_le_mul_of_nonneg_left (by unfold L; linarith) ha)
  have hsi (y : Ω) : Integrable (fun x => small (x, y)) ν :=
    ((hsec y).sub (integrable_const (F (0, y)))).sub (hbi y)
  have hs2 (y : Ω) : Bound ν (fun x => small (x, y) ^ 2) ((a * L) ^ 2) := by
    have hle (x : ℝ) : small (x, y) ^ 2 ≤ (a * L) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs y x) 2
    have hi2 : Integrable (fun x => small (x, y) ^ 2) ν :=
      (integrable_const _).mono' ((hsi y).aestronglyMeasurable.pow 2)
        (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle x)
    exact ⟨hi2, (integral_mono hi2 (integrable_const _) hle).trans_eq (by simp)⟩
  let upd := fun (u : Ω → ℝ) (w : ℝ × Ω → ℝ) (z : ℝ × Ω) =>
    u z.2 + w z - ∫ x, w (x, z.2) ∂ν
  have meas (u : Ω → ℝ) (w : ℝ × Ω → ℝ) (hu : Measurable u) (hw : Measurable w) :
      Measurable (upd u w) := ((hu.comp measurable_snd).add hw).sub
        (hw.stronglyMeasurable.integral_prod_left'.measurable.comp measurable_snd)
  have hmu := meas U small hU hsmall
  have hmv := meas V big hV hbig
  refine ⟨upd U small, upd V big, hmu, hmv, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [integral_prod_symm _ hi]
    have he : (∫ x, small (x, y) ∂ν) + (∫ x, big (x, y) ∂ν) =
        (∫ x, F (x, y) ∂ν) - F (0, y) := by
      rw [← integral_add (hsi y) (hbi y)]
      simp only [small, sub_add_cancel, W]
      rw [integral_sub (hsec y) (integrable_const _)]
      simp
    have hpt : small (x, y) + big (x, y) = F (x, y) - F (0, y) := sub_add_cancel _ _
    dsimp only [upd]
    linarith [hsum y]
  · rw [add_mul, add_comm (a ^ 2 * _), ← mul_pow]
    exact product_bound (hmu.pow_const 2) (fun _ => sq_nonneg _)
      (fun y => shift_sq (hsi y) (hs2 y) (U y)) (bound_add hu2 _)
  · exact product_bound (hmu.pow_const 4) (fun _ => by positivity)
      (fun y => shift_fourth (hsmall.comp (measurable_id.prodMk measurable_const))
        (hs y) (U y)) (bound_fourth hu2 hu4 a hB)
  · rw [add_mul, add_comm (a ^ 2 * _)]
    exact product_bound (hmv.pow_const 2) (fun _ => sq_nonneg _)
      (fun y => shift_sq (hbi y) (hb y) (V y)) (bound_add hv2 _)

private theorem pull_bound {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {e : Ω ≃ᵐ Ω'} (he : MeasurePreserving e P Q) {f : Ω → ℝ} {b : ℝ}
    (h : Bound P f b) : Bound Q (fun z => f (e.symm z)) b :=
  ⟨(he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr h.1,
    (he.symm.integral_comp' f).trans_le h.2⟩

private theorem pull_decomposition {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {e : Ω ≃ᵐ Ω'} (he : MeasurePreserving e P Q)
    {Y : Ω' → ℝ} {B L T : ℝ} (h : Decomposition P (Y ∘ e) B L T) :
    Decomposition Q Y B L T := by
  obtain ⟨U, V, hU, hV, hsum, hu2, hu4, hv2⟩ := h
  refine ⟨U ∘ e.symm, V ∘ e.symm, hU.comp e.symm.measurable, hV.comp e.symm.measurable,
    fun z => ?_, pull_bound he hu2, pull_bound he hu4, pull_bound he hv2⟩
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply,
    he.integral_comp' Y] using hsum (e.symm z)

private theorem integrable_shifted_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) : Integrable (fun x : ℝ => (|x| + 1) ^ 2) ν := by
  refine ((h2.const_mul 2).add (integrable_const 2)).mono' (by fun_prop)
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (|x| + 1) ^ 2 ≤ 2 * x ^ 2 + 2
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

private theorem integrable_of_square {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f)
    (h2 : Integrable (fun x => f x ^ 2) P) : Integrable f P := by
  refine (h2.add (integrable_const 1)).mono' hf.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  change |f x| ≤ f x ^ 2 + 1
  nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x), abs_nonneg (f x)]

private theorem decompose {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {K : ℝ} (hK : 0 < K)
    (Y : (Fin m → ℝ) → ℝ) (hY : Measurable Y) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hlip : ∀ (g : Fin m → ℝ) (i : Fin m) (x : ℝ),
      |Y (Function.update g i x) - Y g| ≤ c i * |x - g i|) :
    Decomposition (Measure.pi fun _ : Fin m => ν) Y (∑ i, c i ^ 2) (K + 1)
      (∫ x in {x : ℝ | K < |x|}, (|x| + 1) ^ 2 ∂ν) := by
  induction m with
  | zero =>
    have he : Y = fun _ => Y 0 := funext fun g => congrArg Y (Subsingleton.elim g 0)
    rw [he]
    refine ⟨fun _ => 0, fun _ => 0, measurable_const, measurable_const, ?_, ?_, ?_, ?_⟩ <;>
      simp [Bound]
  | succ n ih =>
    let P := Measure.pi fun _ : Fin n => ν
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hem : MeasurePreserving e (ν.prod P) (Measure.pi fun _ : Fin (n+1) => ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
    have he (x : ℝ) (y : Fin n → ℝ) : e (x, y) = Fin.cons x y := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
    let F := Y ∘ e
    have hm : Measurable F := hY.comp e.measurable
    have hi : Integrable F (ν.prod P) :=
      (hem.integrable_comp_emb e.measurableEmbedding).mpr
        (integrable_of_square hY (field_second_moment ν h2 hvar Y hY c hlip).1)
    have hhead (x : ℝ) (y : Fin n → ℝ) : |F (x, y) - F (0, y)| ≤ c 0 * |x| := by
      simpa only [F, Function.comp_apply, he, Fin.update_cons_zero, Fin.cons_zero, sub_zero] using
        hlip (Fin.cons (0 : ℝ) y) 0 x
    have hsec (y : Fin n → ℝ) : Integrable (fun x => F (x, y)) ν := by
      have hx : Integrable (fun x : ℝ => x) ν := integrable_of_square measurable_id h2
      have hd : Integrable (fun x => F (x, y) - F (0, y)) ν := by
        refine (hx.abs.const_mul (c 0)).mono'
          ((hm.comp (measurable_id.prodMk measurable_const)).sub measurable_const).aestronglyMeasurable
          (.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]
        exact hhead x y
      have hsum : Integrable (fun x => F (x, y) - F (0, y) + F (0, y)) ν :=
        hd.add (integrable_const (F (0, y)))
      simpa only [sub_add_cancel] using hsum
    let G := fun y => ∫ x, F (x, y) ∂ν
    have hG : Measurable G := hm.stronglyMeasurable.integral_prod_left'.measurable
    have htail (g : Fin n → ℝ) (i : Fin n) (t : ℝ) :
        |G (Function.update g i t) - G g| ≤ c i.succ * |t - g i| := by
      unfold G
      rw [← integral_sub (hsec _) (hsec _), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h := integral_mono ((hsec (Function.update g i t)).sub (hsec g)).norm
        (integrable_const (c i.succ * |t - g i|)) (fun x => by
          simpa only [Real.norm_eq_abs, Pi.sub_apply, F, Function.comp_apply,
            he, Fin.cons_update, Fin.cons_succ] using hlip (Fin.cons x g) i.succ t)
      simpa using h
    rw [Fin.sum_univ_succ]
    exact pull_decomposition hem (split_coordinate hm hi hsec (hc 0)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hK hhead (integrable_shifted_sq h2)
      (ih G hG (fun i => c i.succ) (fun i => hc i.succ) htail))

private theorem tail_point {A t Y U V : ℝ} (hA : 0 < A) (ht : 0 < t)
    (hY : A < |Y|) (hs : Y = U + V) :
    Y ^ 2 ≤ (t * A)⁻¹ * (U ^ 4 + t ^ 2 * Y ^ 2) + 2 * V ^ 2 := by
  have hsq := pow_le_pow_left₀ hA.le hY.le 2
  rw [sq_abs] at hsq
  have hU : 2 * U ^ 2 ≤ (t * A)⁻¹ * (U ^ 4 + t ^ 2 * Y ^ 2) := by
    rw [le_inv_mul_iff₀ (mul_pos ht hA)]
    linarith [sq_nonneg (U ^ 2 - t * A), mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
  calc
    _ ≤ 2 * U ^ 2 + 2 * V ^ 2 := by rw [hs]; nlinarith [sq_nonneg (U - V)]
    _ ≤ _ := add_le_add_left hU _

private theorem tail_estimate {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (hmean : ∫ y, Y y ∂P = 0)
    {S A L T : ℝ} (hS : 0 ≤ S) (hA : 0 < A) (hL : 0 < L)
    (h2 : Bound P (fun y => Y y ^ 2) (S ^ 2))
    (hd : Decomposition P Y (S ^ 2) L T) :
    (∫ y in {y | A < |Y y|}, Y y ^ 2 ∂P) ≤ 16 * S ^ 3 * L ^ 2 / A + 2 * S ^ 2 * T := by
  let E := {y | A < |Y y|}
  have he : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp hY)
  rw [← integral_indicator he]
  rcases hS.eq_or_lt with hz | hS
  · have hm := integral_mono (h2.1.indicator he) h2.1
      (show E.indicator (fun y => Y y ^ 2) ≤ fun y => Y y ^ 2 from
        fun y => by
          by_cases hy : y ∈ E
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]; exact sq_nonneg _)
    exact (hm.trans h2.2).trans (by rw [← hz]; simp)
  obtain ⟨U, V, _, _, hsum, _, hu4, hv2⟩ := hd
  let t := 8 * S * L ^ 2
  have ht : 0 < t := by unfold t; positivity
  have hta : 0 < t * A := mul_pos ht hA
  have hi : Integrable (fun y => U y ^ 4 + t ^ 2 * Y y ^ 2) P :=
    hu4.1.add (h2.1.const_mul _)
  have hi' := (hi.const_mul (t * A)⁻¹).add (hv2.1.const_mul 2)
  calc
    _ ≤ ∫ y, (t * A)⁻¹ * (U y ^ 4 + t ^ 2 * Y y ^ 2) + 2 * V y ^ 2 ∂P := by
      refine integral_mono (h2.1.indicator he) hi' ?_
      intro y
      by_cases hy : y ∈ E
      · rw [Set.indicator_of_mem hy]
        exact tail_point hA ht hy (by simpa only [hmean, sub_zero] using hsum y)
      · rw [Set.indicator_of_notMem hy]
        positivity
    _ ≤ (t * A)⁻¹ * (64 * (S ^ 2) ^ 2 * L ^ 4 + t ^ 2 * S ^ 2) + 2 * (S ^ 2 * T) := by
      rw [integral_add (hi.const_mul _) (hv2.1.const_mul _), integral_const_mul,
        integral_add hu4.1 (h2.1.const_mul _), integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add hu4.2 (mul_le_mul_of_nonneg_left h2.2 (sq_nonneg t))) (by positivity))
          (mul_le_mul_of_nonneg_left hv2.2 (by norm_num))
    _ = _ := by unfold t; field_simp; ring

end Truncation

open Truncation

/-- **Lemma 5.1**, equation (28), with the constant `16`.  `Y` is a measurable function of `m` independent variables with a
law of second moment one.  It has mean zero and changes by at most `c i * |x - g i|` if the variable `g i` becomes `x`,
and `S² = ∑ c i²`. -/
theorem lemma_5_1_tail_proof {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (Y : (Fin m → ℝ) → ℝ) (hY : Measurable Y)
    (hmean : ∫ g, Y g ∂(Measure.pi fun _ : Fin m => ν) = 0) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hlip : ∀ (g : Fin m → ℝ) (i : Fin m) (x : ℝ),
      |Y (Function.update g i x) - Y g| ≤ c i * |x - g i|)
    {S A K : ℝ} (hS : 0 ≤ S) (hSq : S ^ 2 = ∑ i, c i ^ 2) (hA : 0 < A) (hK : 0 < K) :
    (∫ g in {g | A < |Y g|}, Y g ^ 2 ∂(Measure.pi fun _ : Fin m => ν)) ≤
      16 * S ^ 3 * (K + 1) ^ 2 / A +
        2 * S ^ 2 * ∫ x in {x : ℝ | K < |x|}, (|x| + 1) ^ 2 ∂ν := by
  have hd := decompose h2 hvar hK Y hY c hc hlip
  rw [← hSq] at hd
  obtain ⟨hi, hb⟩ := field_second_moment ν h2 hvar Y hY c hlip
  rw [← hSq, hmean, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hb
  exact tail_estimate hY hmean hS hA (by positivity) ⟨hi, hb⟩ hd

private theorem tail_tends_to_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) :
    Tendsto (fun K : ℝ => ∫ x in {x : ℝ | K < |x|}, (|x| + 1) ^ 2 ∂ν)
      atTop (𝓝 0) := by
  let f := fun x : ℝ => (|x| + 1) ^ 2
  let E := fun K : ℝ => {x : ℝ | K < |x|}
  have he (K : ℝ) : MeasurableSet (E K) := measurableSet_lt measurable_const continuous_abs.measurable
  have hi : Integrable f ν := integrable_shifted_sq h2
  have hlim : Tendsto (fun K => ∫ x, (E K).indicator f x ∂ν) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (.of_forall fun K => (hi.indicator (he K)).aestronglyMeasurable) ?_ hi ?_
    · refine .of_forall fun K => .of_forall fun x => ?_
      by_cases hx : x ∈ E K
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact sq_nonneg _
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |x|] with K hK
      exact (Set.indicator_of_notMem (show x ∉ E K from not_lt.mpr hK) f).symm
  simp only [integral_indicator (he _), integral_zero] at hlim
  exact hlim

/-- **Lemma 5.1**, last assertion.  For one law `ν` of second moment one, the squares of all such functions with
`∑ c i² ≤ B²` are uniformly integrable, also uniformly in the number `m` of variables. -/
theorem lemma_5_1_uniform_proof (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ M > (0 : ℝ), ∀ A ≥ M, ∀ (m : ℕ) (Y : (Fin m → ℝ) → ℝ), Measurable Y →
      (∫ g, Y g ∂(Measure.pi fun _ : Fin m => ν)) = 0 →
      ∀ c : Fin m → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i ^ 2) ≤ B ^ 2 →
      (∀ (g : Fin m → ℝ) (i : Fin m) (x : ℝ),
        |Y (Function.update g i x) - Y g| ≤ c i * |x - g i|) →
      (∫ g in {g | A < |Y g|}, Y g ^ 2 ∂(Measure.pi fun _ : Fin m => ν)) < δ := by
  let T := fun K : ℝ => ∫ x in {x : ℝ | K < |x|}, (|x| + 1) ^ 2 ∂ν
  have htail : Tendsto (fun K => 2 * B ^ 2 * T K) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tail_tends_to_zero h2).const_mul (2 * B ^ 2)
  obtain ⟨K, hK, ht⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail.eventually (gt_mem_nhds (half_pos hδ)))).exists
  have hlim : Tendsto (fun A : ℝ => 16 * B ^ 3 * (K + 1) ^ 2 / A) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds (half_pos hδ))))
  refine ⟨M, (hM M le_rfl).1, ?_⟩
  intro A hA m Y hY hmean c hc hb hlip
  let S := Real.sqrt (∑ i, c i ^ 2)
  have hSq : S ^ 2 = ∑ i, c i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSB : S ≤ B := (Real.sqrt_le_iff.mpr ⟨hB.le, hb⟩)
  have hT : 0 ≤ T K := integral_nonneg fun _ => sq_nonneg _
  refine (lemma_5_1_tail_proof ν h2 hvar Y hY hmean c hc hlip hS hSq (hM A hA).1 hK).trans_lt ?_
  change 16 * S ^ 3 * (K + 1) ^ 2 / A + 2 * S ^ 2 * T K < δ
  have hp := (hM A hA).1
  have hl := (hM A hA).2
  calc
    _ ≤ 16 * B ^ 3 * (K + 1) ^ 2 / A + 2 * B ^ 2 * T K := by gcongr
    _ < _ := by linarith

end RandomFieldIsing
