-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Weak.Bounds
public import RandomFieldIsing.Weak.PinLimit
public import RandomFieldIsing.Weak.Variance
public import RandomFieldIsing.Weak.Mean

/-!
# The mean of a spin in a weak random field

For a symmetric law of variance one and `ε² χ_l ≤ Θ` the mean over the fields of `|E σ_i|` is at most a constant
times `√A_l`, if there is no pin within distance `l / 2` of `i` (proof of Lemma 2.2).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

/-! ### Pins as strong fields -/

/-- The pinned mean of a spin is a limit of means in strong fields on the pinned sites. -/
theorem tendsto_strong_boxMean (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (P : Finset Site)
    (η : Site → Bool) (i : Site) :
    Tendsto (fun t : ℝ => boxMean β Λ (fun y => g y + if y ∈ P then t * spin (η y) else 0) i) atTop
      (𝓝 (boxPin β Λ g P η fun σ => spin (σ i))) := by
  classical
  let p : Finset Λ := Finset.univ.filter fun v => (v : Site) ∈ P
  have hps : (p : Set Λ) = Subtype.val ⁻¹' (P : Set Site) := by
    ext v
    simp [p]
  have hfield (t : ℝ) : (fun v : Λ => g v + if v ∈ p then t * spin (η v) else 0) =
      fun v : Λ => g v + if (v : Site) ∈ P then t * spin (η v) else 0 := by
    funext v
    simp [p]
  have ht := tendsto_strong_field (fun u v : Λ => coupling β u v) (fun v : Λ => g v)
    p (fun v : Λ => η v) (fun σ : Λ → Bool => spin (extend Λ σ i))
  simpa only [hfield, hps, boxMean, boxExpect, boxPin] using ht

/-- Without pins near `i` the mean of the spin at `i` is close to the one in the free cube of radius `r`. -/
theorem abs_boxPin_spin_sub_boxMean_le (hβ : 0 ≤ β) {Λ P : Finset Site} {i : Site} {r : ℕ}
    (hΛ : openCube i r ⊆ Λ) (hP : Disjoint P (openCube i r)) (g k : Site → ℝ)
    (hgk : ∀ y ∈ openCube i r, g y = k y) (η : Site → Bool) :
    |boxPin β Λ g P η (fun σ => spin (σ i)) - boxMean β (openCube i r) k i| ≤ 2 * plusMean β r := by
  refine le_of_tendsto (((tendsto_strong_boxMean β Λ g P η i).sub tendsto_const_nhds).abs)
    (Eventually.of_forall fun t => ?_)
  refine abs_boxMean_sub_boxMean_le dingSongSunComparison hβ r hΛ Finset.Subset.rfl _ k fun y hy => ?_
  have hy' : i + y ∈ openCube i r := mem_openCube_shift.mpr (by rwa [add_sub_cancel_left])
  have hyP : i + y ∉ P := fun h => Finset.disjoint_left.mp hP h hy'
  rw [if_neg hyP, add_zero, hgk _ hy']

/-- A bound below one for the mean of an unpinned spin in a bounded field. -/
theorem abs_boxPin_spin_le_tanh (hβ : 0 ≤ β) {Λ P : Finset Site} {i : Site} (hi : i ∈ Λ) (hiP : i ∉ P)
    (g : Site → ℝ) (η : Site → Bool) :
    |boxPin β Λ g P η fun σ => spin (σ i)| ≤ Real.tanh (6 * β + |g i|) := by
  refine le_of_tendsto (tendsto_strong_boxMean β Λ g P η i).abs (Eventually.of_forall fun t => ?_)
  have h := abs_boxMean_le_tanh_add hβ hi fun y => g y + if y ∈ P then t * spin (η y) else 0
  rwa [if_neg hiP, add_zero] at h

/-! ### Changing the field -/

/-- The covariance with a linear combination of spins. -/
theorem pinCov_linearSpin {V : Type*} [Fintype V] [DecidableEq V] (w : (V → Bool) → ℝ) (P : Set V)
    (η : V → Bool) (F : (V → Bool) → ℝ) (φ : V → ℝ) :
    pinCov w P η F (linearSpin φ) = ∑ v, φ v * pinCov w P η F fun σ => spin (σ v) := by
  have h1 : (fun σ => F σ * linearSpin φ σ) = fun σ => ∑ v, φ v * (F σ * spin (σ v)) := by
    funext σ
    rw [linearSpin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : pinMean w P η (linearSpin φ) = ∑ v, φ v * pinMean w P η fun σ => spin (σ v) := by
    change pinMean w P η (fun σ => ∑ v, φ v * spin (σ v)) = _
    rw [pinMean_sum]
    exact Finset.sum_congr rfl fun v _ => pinMean_const_mul _ _ _ _
  rw [pinCov, h1, h2, pinMean_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pinMean_const_mul, pinCov]
  ring

/-- Two fields give means of a spin that differ at most by the difference of the fields, weighted with the
pair function. -/
theorem abs_boxMean_sub_le_sum (hβ : 0 ≤ β) (Λ : Finset Site) (g k : Site → ℝ) (i : Site) :
    |boxMean β Λ g i - boxMean β Λ k i| ≤ ∑ j ∈ Λ, |g j - k j| * stateCorr β 2 ![i, j] := by
  classical
  set J : Λ → Λ → ℝ := fun u v => coupling β u v with hJdef
  have hJ : ∀ u v, 0 ≤ J u v := fun u v => coupling_nonneg hβ _ _
  set φ : Λ → ℝ := fun v => g v - k v with hφ
  set X : (Λ → Bool) → ℝ := fun σ => spin (extend Λ σ i) with hX
  let η : Λ → Bool := fun _ => true
  let f : ℝ → ℝ := fun s => pinMean (weight J fun v => k v + s * φ v) ∅ η X
  have hf1 : f 1 = boxMean β Λ g i := by
    have : (fun v : Λ => k v + 1 * φ v) = fun v : Λ => g v := funext fun v => by simp only [hφ]; ring
    simp only [f, this, pinMean_empty]
    rfl
  have hf0 : f 0 = boxMean β Λ k i := by
    have : (fun v : Λ => k v + 0 * φ v) = fun v : Λ => k v := funext fun v => by ring
    simp only [f, this, pinMean_empty]
    rfl
  rw [← hf1, ← hf0]
  have hbound : ∀ s : ℝ, |pinCov (weight J fun v => k v + s * φ v) ∅ η X (linearSpin φ)|
      ≤ ∑ j ∈ Λ, |g j - k j| * stateCorr β 2 ![i, j] := by
    intro s
    have hw := isSpinWeight_weight J hJ fun v => k v + s * φ v
    rw [pinCov_linearSpin, ← Finset.sum_coe_sort Λ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hXm : Monotone X := fun _ _ h => spin_mono (extend_mono Λ h i)
    have hvm : Monotone fun σ : Λ → Bool => spin (σ v) := fun _ _ h => spin_mono (h v)
    rw [abs_of_nonneg (pinCov_nonneg hw ∅ η hXm hvm)]
    have h := boxCov_spin_le hβ Λ (fun y => k y + s * (g y - k y)) i v
    rw [boxCov_eq_pinCov β Λ _ η] at h
    have hext : (fun σ : Λ → Bool => spin (extend Λ σ v)) = fun σ => spin (σ v) := funext fun σ => by
      simp only [extend, dif_pos v.2]
    rw [hext] at h
    exact h
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (fun s _ => (hasDerivAt_pinMean J hJ (fun v : Λ => k v) φ ∅ η X s).hasDerivWithinAt)
    (fun s _ => by rw [Real.norm_eq_abs]; exact hbound s) (Set.mem_univ 0) (Set.mem_univ 1)
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

/-- Changing one field changes the mean of a spin at most by the pair function times the change. -/
theorem abs_boxMean_update_sub_le (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site → ℝ) (i j : Site) (t : ℝ) :
    |boxMean β Λ (Function.update g j t) i - boxMean β Λ g i| ≤ |t - g j| * stateCorr β 2 ![i, j] := by
  refine (abs_boxMean_sub_le_sum hβ Λ _ _ i).trans ?_
  have hnn : 0 ≤ |t - g j| * stateCorr β 2 ![i, j] :=
    mul_nonneg (abs_nonneg _) (stateCorr_nonneg hβ _)
  by_cases hj : j ∈ Λ
  · rw [Finset.sum_eq_single j (fun x _ hx => by rw [Function.update_of_ne hx, sub_self, abs_zero, zero_mul])
      fun h => (h hj).elim, Function.update_self]
  · refine (Finset.sum_eq_zero fun x hx => ?_).trans_le hnn
    have hxj : x ≠ j := fun h => hj (h ▸ hx)
    rw [Function.update_of_ne hxj, sub_self, abs_zero, zero_mul]

/-! ### A symmetric law -/

/-- The law of the fields is symmetric if the law of one field is. -/
theorem measurePreserving_neg_field (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) :
    MeasurePreserving (fun g : Site → ℝ => fun x => -g x) (fieldLaw ν) (fieldLaw ν) := by
  have hmeas : Measurable fun g : Site → ℝ => fun x => -g x :=
    measurable_pi_iff.mpr fun x => (measurable_pi_apply x).neg
  refine ⟨hmeas, Measure.eq_infinitePi (μ := fun _ : Site => ν) fun s t ht => ?_⟩
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
  have hpre : (fun g : Site → ℝ => fun x => -g x) ⁻¹' (Set.pi s t)
      = Set.pi s fun x => (fun y : ℝ => -y) ⁻¹' t x := rfl
  rw [hpre, fieldLaw, Measure.infinitePi_pi _ fun j _ => measurable_neg (ht j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Measure.map_apply measurable_neg (ht j), hsymm]

/-- In a symmetric random field the mean over the fields of the mean of a spin is zero. -/
theorem integral_boxMean_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (Λ : Finset Site) (a : Site → ℝ) {i : Site} (hi : i ∈ Λ) :
    ∫ g, boxMean β Λ (mixedField 0 a g) i ∂fieldLaw ν = 0 := by
  have hmp := measurePreserving_neg_field ν hsymm
  have hcont : Continuous fun g : Site → ℝ => boxMean β Λ (mixedField 0 a g) i :=
    (continuous_boxExpect β Λ _).comp (continuous_mixedField 0 a)
  have h1 : ∫ g, boxMean β Λ (mixedField 0 a fun x => -g x) i ∂fieldLaw ν
      = ∫ g, boxMean β Λ (mixedField 0 a g) i ∂fieldLaw ν := by
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable (by
      rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)).symm
  have h2 : ∀ g : Site → ℝ, boxMean β Λ (mixedField 0 a fun x => -g x) i
      = -boxMean β Λ (mixedField 0 a g) i := fun g => by
    rw [boxMean_of_mem _ _ hi, boxMean_of_mem _ _ hi, ← spinMean_neg]
    congr 1
    funext u
    simp only [mixedField, Pi.zero_apply]
    ring
  simp only [h2, integral_neg] at h1
  linarith

/-- The mean square over the fields of the mean of a spin in a free box. -/
theorem integral_sq_boxMean_le (hβ : 0 ≤ β) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) (Λ : Finset Site) (a : Site → ℝ) {i : Site} (hi : i ∈ Λ) :
    ∫ g, boxMean β Λ (mixedField 0 a g) i ^ 2 ∂fieldLaw ν
      ≤ ∑ j ∈ Λ, (|a j| * stateCorr β 2 ![i, j]) ^ 2 := by
  have hcont : Continuous fun g : Site → ℝ => boxMean β Λ (mixedField 0 a g) i :=
    (continuous_boxExpect β Λ _).comp (continuous_mixedField 0 a)
  have hdep : DependsOn (fun g : Site → ℝ => boxMean β Λ (mixedField 0 a g) i) (Λ : Set Site) := by
    intro g g' h
    change boxMean β Λ _ i = boxMean β Λ _ i
    rw [boxMean_of_mem _ _ hi, boxMean_of_mem _ _ hi]
    congr 1
    funext u
    simp only [mixedField, h u u.2]
  have h := variance_le_sum_sq ν hint hvar Λ hcont.measurable (M := 1)
    (fun g => abs_boxMean_le_one β Λ _ i) hdep (fun j => |a j| * stateCorr β 2 ![i, j])
    fun j _ g t => by
      have hup : mixedField 0 a (Function.update g j t)
          = Function.update (mixedField 0 a g) j (a j * t) := by
        funext x
        by_cases hx : x = j
        · subst hx; simp [mixedField]
        · simp [mixedField, Function.update_of_ne hx]
      rw [hup]
      refine (abs_boxMean_update_sub_le hβ Λ _ i j _).trans (le_of_eq ?_)
      have : a j * t - mixedField 0 a g j = a j * (t - g j) := by
        simp only [mixedField, Pi.zero_apply]; ring
      rw [this, abs_mul]
      ring
  rw [integral_boxMean_eq_zero ν hsymm Λ a hi] at h
  simpa using h

/-! ### The estimate -/

/-- A sum over a cube about `i` in terms of the cube about the origin. -/
theorem sum_openCube_le {r l : ℕ} (hrl : r ≤ l) (i : Site) {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ j ∈ openCube i r, f (j - i) ≤ ∑ x ∈ cube l, f x := by
  classical
  have hinj : Set.InjOn (fun j : Site => j - i) (openCube i r) := fun a _ b _ h => by simpa using h
  rw [← Finset.sum_image (f := f) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hf x
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  exact openCube_subset_cube hrl (mem_openCube_shift.mp hj)

/-- The mean of `|Y|` is at most the root of the mean of `Y²`. -/
theorem integral_abs_le_of_sq (ν : Measure ℝ) [IsProbabilityMeasure ν] {Y : (Site → ℝ) → ℝ}
    (hY : Continuous Y) (hY1 : ∀ g, |Y g| ≤ 1) {s : ℝ} (hs : 0 < s)
    (h : ∫ g, Y g ^ 2 ∂fieldLaw ν ≤ s ^ 2) : ∫ g, |Y g| ∂fieldLaw ν ≤ s := by
  have hY2int : Integrable (fun g => Y g ^ 2) (fieldLaw ν) :=
    integrable_of_continuous_bounded ν (hY.pow 2) (M := 1) fun g => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hY1 g)
  have hYint : Integrable (fun g => |Y g|) (fieldLaw ν) := (integrable_of_continuous_bounded ν hY hY1).abs
  have hpt : ∀ g, |Y g| ≤ (2 * s)⁻¹ * Y g ^ 2 + s / 2 := fun g => by
    rw [← sq_abs (Y g)]
    have h4 : (2 * s)⁻¹ * |Y g| ^ 2 + s / 2 - |Y g| = (2 * s)⁻¹ * (|Y g| - s) ^ 2 := by field_simp; ring
    have h5 : 0 ≤ (2 * s)⁻¹ * (|Y g| - s) ^ 2 := by positivity
    linarith
  have h6 := integral_mono hYint ((hY2int.const_mul (2 * s)⁻¹).add (integrable_const (s / 2))) hpt
  have h7 : ∫ g, ((2 * s)⁻¹ * Y g ^ 2 + s / 2) ∂fieldLaw ν
      = (2 * s)⁻¹ * ∫ g, Y g ^ 2 ∂fieldLaw ν + s / 2 := by
    rw [integral_add (hY2int.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  refine h6.trans (h7.trans_le ?_)
  have h8 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 * s)⁻¹)
  have h9 : (2 * s)⁻¹ * s ^ 2 = s / 2 := by field_simp
  linarith

section Estimate

variable {e K : ℝ} (hA : CriticalBounds β e K)

include hA

/-- The pinned mean of a spin against the mean in a free cube in which the fixed part of the field is removed. -/
private theorem abs_boxPin_spin_le_free {l r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) (hl3 : l ≤ 3 * r)
    {Λ P : Finset Site} {i : Site} (hΛ : openCube i r ⊆ Λ) (hP : Disjoint P (openCube i r))
    (a m : Site → ℝ) (η : Site → Bool) {τ : ℝ} (hm : ∀ x ∈ openCube i r, |m x| ≤ τ)
    (hτ : τ * chi β l ≤ √(avg β l)) (g : Site → ℝ) :
    |boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i)|
      ≤ (2 * K * (K * 3) + 1) * √(avg β l) + |boxMean β (openCube i r) (mixedField 0 a g) i| := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hiB : i ∈ openCube i r := self_mem_openCube i hr
  have h2 := abs_boxPin_spin_sub_boxMean_le hβ hΛ hP (mixedField m a g) (mixedField m a g)
    (fun _ _ => rfl) η
  have h3 := abs_boxMean_sub_le_sum hβ (openCube i r) (mixedField m a g) (mixedField 0 a g) i
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans (hm i hiB)
  have h4 : ∑ j ∈ openCube i r, |mixedField m a g j - mixedField 0 a g j| * stateCorr β 2 ![i, j]
      ≤ √(avg β l) := by
    calc ∑ j ∈ openCube i r, |mixedField m a g j - mixedField 0 a g j| * stateCorr β 2 ![i, j]
        ≤ ∑ j ∈ openCube i r, τ * stateCorr β 2 ![0, j - i] := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [pair_eq_sub hβ i j]
          refine mul_le_mul_of_nonneg_right ?_ (stateCorr_nonneg hβ _)
          have : mixedField m a g j - mixedField 0 a g j = m j := by
            simp only [mixedField, Pi.zero_apply]; ring
          rw [this]
          exact hm j hj
      _ = τ * ∑ j ∈ openCube i r, stateCorr β 2 ![0, j - i] := (Finset.mul_sum _ _ _).symm
      _ ≤ τ * chi β l := mul_le_mul_of_nonneg_left
          (sum_openCube_le hrl i (f := fun x => stateCorr β 2 ![0, x]) fun x => stateCorr_nonneg hβ _) hτ0
      _ ≤ √(avg β l) := hτ
  have h5 : 2 * plusMean β r ≤ 2 * K * (K * 3) * √(avg β l) := by
    have h6 := hA.plus_le r hr
    have h7 := hA.sqrt_avg_le hr hrl hl3
    push_cast at h7
    have h8 := mul_le_mul_of_nonneg_left h7 hK.le
    linarith
  have h9 := (abs_sub_abs_le_abs_sub _ _).trans h2
  have h10 := (abs_sub_abs_le_abs_sub _ _).trans (h3.trans h4)
  linarith

/-- The mean square of the mean of a spin in a free cube. -/
private theorem integral_sq_free_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {ε Θ : ℝ} {l r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l)
    (hε : ε ^ 2 * ((l : ℝ) ^ 3 * avg β l) ≤ Θ) {a : Site → ℝ} (ha : ∀ x, |a x| ≤ |ε|) (i : Site) :
    ∫ g, boxMean β (openCube i r) (mixedField 0 a g) i ^ 2 ∂fieldLaw ν ≤ K * Θ * avg β l := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  have hl := hr.trans hrl
  have hAl := avg_pos hβ hl
  refine (integral_sq_boxMean_le hβ ν hsymm hint hvar (openCube i r) a (self_mem_openCube i hr)).trans ?_
  calc ∑ j ∈ openCube i r, (|a j| * stateCorr β 2 ![i, j]) ^ 2
      ≤ ∑ j ∈ openCube i r, ε ^ 2 * stateCorr β 2 ![0, j - i] ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_pow, pair_eq_sub hβ i j, ← sq_abs ε]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha j) 2) (sq_nonneg _)
    _ = ε ^ 2 * ∑ j ∈ openCube i r, stateCorr β 2 ![0, j - i] ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ ε ^ 2 * ∑ x ∈ cube l, stateCorr β 2 ![0, x] ^ 2 := mul_le_mul_of_nonneg_left
        (sum_openCube_le hrl i (f := fun x => stateCorr β 2 ![0, x] ^ 2) fun x => sq_nonneg _) (sq_nonneg _)
    _ ≤ ε ^ 2 * (K * ((l : ℝ) ^ 3 * avg β l ^ 2)) := mul_le_mul_of_nonneg_left (hA.sq_le l hl) (sq_nonneg _)
    _ = K * avg β l * (ε ^ 2 * ((l : ℝ) ^ 3 * avg β l)) := by ring
    _ ≤ K * avg β l * Θ := mul_le_mul_of_nonneg_left hε (by positivity)
    _ = K * Θ * avg β l := by ring

/-- **The mean of a spin in a weak random field.**  The field is `m x + a x * g x` with `|a x| ≤ |ε|`, and near `i`
the fixed part `m` is so small that `τ χ_l ≤ √A_l`. -/
theorem exists_small_mean {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (l : ℕ), 1 ≤ l →
      ε ^ 2 * ((l : ℝ) ^ 3 * avg β l) ≤ Θ → ∀ (Λ P : Finset Site) (a m : Site → ℝ) (i : Site)
      (η : Site → Bool) (τ : ℝ), openCube i (l / 2) ⊆ Λ → Disjoint P (openCube i (l / 2)) →
      (∀ x, |a x| ≤ |ε|) → (∀ x ∈ openCube i (l / 2), |m x| ≤ τ) → τ * chi β l ≤ √(avg β l) →
      ∫ g, |boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i)| ∂fieldLaw ν ≤ C * √(avg β l) := by
  have hβ := hA.nonneg
  have hK := hA.K_pos hβ
  refine ⟨2 * K * (K * 3) + 1 + √(K * Θ), by positivity, ?_⟩
  intro ν _ hsymm hint hvar ε l hl hε Λ P a m i η τ hΛ hP ha hm hτ
  have hAl := avg_pos hβ hl
  have hsA : 0 < √(avg β l) := Real.sqrt_pos.mpr hAl
  have hcontX : Continuous fun g : Site → ℝ => boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i) :=
    (continuous_boxPin β Λ P η fun σ => spin (σ i)).comp (continuous_mixedField m a)
  have hX1 : ∀ g : Site → ℝ, |boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i)| ≤ 1 := fun g =>
    abs_boxPin_le hβ Λ _ _ η fun σ => (abs_spin _).le
  have hXint : Integrable (fun g => |boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i)|) (fieldLaw ν) :=
    (integrable_of_continuous_bounded ν hcontX hX1).abs
  rcases Nat.eq_zero_or_pos (l / 2) with hr | hr
  · -- `l = 1`
    have hl1 : l = 1 := by omega
    subst hl1
    have hA1 : 1 ≤ avg β 1 := by
      have := one_le_chi hβ 1
      rwa [chi_eq β le_rfl, Nat.cast_one, one_pow, one_mul] at this
    have h1 : 1 ≤ √(avg β 1) := Real.one_le_sqrt.mpr hA1
    have h2 : ∫ g, |boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i)| ∂fieldLaw ν ≤ 1 := by
      have := integral_mono hXint (integrable_const (1 : ℝ)) hX1
      rwa [integral_const, probReal_univ, one_smul] at this
    refine h2.trans (h1.trans (le_mul_of_one_le_left hsA.le ?_))
    have : 0 ≤ 2 * K * (K * 3) + √(K * Θ) := by positivity
    linarith
  · have hrl : l / 2 ≤ l := Nat.div_le_self l 2
    have hl3 : l ≤ 3 * (l / 2) := by omega
    have hcontY : Continuous fun g : Site → ℝ => boxMean β (openCube i (l / 2)) (mixedField 0 a g) i :=
      (continuous_boxExpect β (openCube i (l / 2)) fun σ => spin (σ i)).comp (continuous_mixedField 0 a)
    have hY1 : ∀ g : Site → ℝ, |boxMean β (openCube i (l / 2)) (mixedField 0 a g) i| ≤ 1 := fun g =>
      abs_boxMean_le_one β _ _ i
    have hs0 : 0 < √(K * Θ) * √(avg β l) := by positivity
    have h3 := integral_abs_le_of_sq ν hcontY hY1 hs0 (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hAl.le]
      exact integral_sq_free_le hA ν hsymm hint hvar hr hrl hε ha i)
    have hYint := (integrable_of_continuous_bounded ν hcontY hY1).abs
    have h4 := integral_mono hXint ((integrable_const ((2 * K * (K * 3) + 1) * √(avg β l))).add hYint)
      (abs_boxPin_spin_le_free hA hr hrl hl3 hΛ hP a m η hm hτ)
    refine h4.trans ?_
    have h5 : ∫ g, ((2 * K * (K * 3) + 1) * √(avg β l)
          + |boxMean β (openCube i (l / 2)) (mixedField 0 a g) i|) ∂fieldLaw ν
        = (2 * K * (K * 3) + 1) * √(avg β l)
          + ∫ g, |boxMean β (openCube i (l / 2)) (mixedField 0 a g) i| ∂fieldLaw ν := by
      rw [integral_add (integrable_const _) hYint, integral_const, probReal_univ, one_smul]
    refine h5.trans_le ?_
    rw [add_mul _ (√(K * Θ))]
    exact add_le_add le_rfl h3

end Estimate

end RandomFieldIsing
