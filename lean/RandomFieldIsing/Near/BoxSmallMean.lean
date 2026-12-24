-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Near.NearBounds
public import RandomFieldIsing.Weak.SmallMean

/-!
# A weak random field gives small means, at a coupling near `β₀`

The estimate of `Weak/SmallMean.lean` at a coupling `β` that enters only through `NearBounds β₀ β K' M`, at all scales up
to `M`.  All averages are the critical ones.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β : ℝ}

/-- Two fields give means of a spin that differ at most by the difference of the fields, weighted with a bound for the
covariances. -/
theorem abs_boxMean_sub_le_sum_of_cov (hβ : 0 ≤ β) (Λ : Finset Site) (g k : Site → ℝ) (i : Site) {c : Site → ℝ}
    (hc : ∀ (h : Site → ℝ), ∀ j ∈ Λ, boxCov β Λ h (fun σ => spin (σ i)) (fun σ => spin (σ j)) ≤ c j) :
    |boxMean β Λ g i - boxMean β Λ k i| ≤ ∑ j ∈ Λ, |g j - k j| * c j := by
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
      ≤ ∑ j ∈ Λ, |g j - k j| * c j := by
    intro s
    have hw := isSpinWeight_weight J hJ fun v => k v + s * φ v
    rw [pinCov_linearSpin, ← Finset.sum_coe_sort Λ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hXm : Monotone X := fun _ _ h => spin_mono (extend_mono Λ h i)
    have hvm : Monotone fun σ : Λ → Bool => spin (σ v) := fun _ _ h => spin_mono (h v)
    rw [abs_of_nonneg (pinCov_nonneg hw ∅ η hXm hvm)]
    have h := hc (fun y => k y + s * (g y - k y)) v v.2
    rw [boxCov_eq_pinCov β Λ _ η] at h
    have hext : (fun σ : Λ → Bool => spin (extend Λ σ v)) = fun σ => spin (σ v) := funext fun σ => by
      simp only [extend, dif_pos v.2]
    rw [hext] at h
    exact h
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (fun s _ => (hasDerivAt_pinMean J hJ (fun v : Λ => k v) φ ∅ η X s).hasDerivWithinAt)
    (fun s _ => by rw [Real.norm_eq_abs]; exact hbound s) (Set.mem_univ 0) (Set.mem_univ 1)
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

/-- The mean square over the fields of the mean of a spin in a free box. -/
theorem integral_sq_boxMean_le_of_cov (hβ : 0 ≤ β) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (Λ : Finset Site) (a : Site → ℝ) {i : Site} (hi : i ∈ Λ) {c : Site → ℝ}
    (hc : ∀ (h : Site → ℝ), ∀ j ∈ Λ, boxCov β Λ h (fun σ => spin (σ i)) (fun σ => spin (σ j)) ≤ c j) :
    ∫ g, boxMean β Λ (mixedField 0 a g) i ^ 2 ∂fieldLaw ν ≤ ∑ j ∈ Λ, (|a j| * c j) ^ 2 := by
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
    (fun g => abs_boxMean_le_one β Λ _ i) hdep (fun j => |a j| * c j)
    fun j hj g t => by
      have hup : mixedField 0 a (Function.update g j t)
          = Function.update (mixedField 0 a g) j (a j * t) := by
        funext x
        by_cases hx : x = j
        · subst hx; simp [mixedField]
        · simp [mixedField, Function.update_of_ne hx]
      rw [hup]
      refine (abs_boxMean_sub_le_sum_of_cov hβ Λ _ _ i hc).trans (le_of_eq ?_)
      rw [Finset.sum_eq_single j (fun x _ hx => by rw [Function.update_of_ne hx, sub_self, abs_zero, zero_mul])
        fun h => (h hj).elim, Function.update_self]
      have h1 : a j * t - mixedField 0 a g j = a j * (t - g j) := by
        simp only [mixedField, Pi.zero_apply]; ring
      rw [h1, abs_mul]
      ring
  rw [integral_boxMean_eq_zero ν hsymm Λ a hi] at h
  simpa using h

variable {β₀ e K K' : ℝ} {M : ℕ}

/-- The covariances inside a cube of radius at most `M`. -/
private theorem NearBounds.cov_openCube_le (hN : NearBounds β₀ β K' M) {r : ℕ} (hrM : r ≤ M) (i : Site)
    (h : Site → ℝ) (j : Site) (hj : j ∈ openCube i r) :
    boxCov β (openCube i r) h (fun σ => spin (σ i)) (fun σ => spin (σ j)) ≤ K' * stateCorr β₀ 2 ![i, j] := by
  refine hN.cov_le _ h i j ?_
  rw [dist_comm]
  exact (dist_lt_of_mem_openCube hj).le.trans (by exact_mod_cast hrM)

private theorem NearBounds.abs_boxPin_spin_le_free (hA : CriticalBounds β₀ e K) (hN : NearBounds β₀ β K' M) {l r : ℕ}
    (hr : 1 ≤ r) (hrl : r ≤ l) (hl3 : l ≤ 3 * r) (hlM : l ≤ M) {Λ P : Finset Site} {i : Site}
    (hΛ : openCube i r ⊆ Λ) (hP : Disjoint P (openCube i r)) (a m : Site → ℝ) (η : Site → Bool) {τ : ℝ}
    (hm : ∀ x ∈ openCube i r, |m x| ≤ τ) (hτ : τ * chi β₀ l ≤ √(avg β₀ l)) (g : Site → ℝ) :
    |boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i)|
      ≤ (2 * K' * (K * 3) + K') * √(avg β₀ l) + |boxMean β (openCube i r) (mixedField 0 a g) i| := by
  have hβ₀ := hA.nonneg
  have hβ := hN.nonneg
  have hK := hA.K_pos hβ₀
  have hK' : 0 < K' := by linarith [hN.one_le]
  have hiB : i ∈ openCube i r := self_mem_openCube i hr
  have h2 := abs_boxPin_spin_sub_boxMean_le hβ hΛ hP (mixedField m a g) (mixedField m a g)
    (fun _ _ => rfl) η
  have h3 := abs_boxMean_sub_le_sum_of_cov hβ (openCube i r) (mixedField m a g) (mixedField 0 a g) i
    (hN.cov_openCube_le (hrl.trans hlM) i)
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans (hm i hiB)
  have h4 : ∑ j ∈ openCube i r, |mixedField m a g j - mixedField 0 a g j| * (K' * stateCorr β₀ 2 ![i, j])
      ≤ K' * √(avg β₀ l) := by
    calc ∑ j ∈ openCube i r, |mixedField m a g j - mixedField 0 a g j| * (K' * stateCorr β₀ 2 ![i, j])
        ≤ ∑ j ∈ openCube i r, K' * τ * stateCorr β₀ 2 ![0, j - i] := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [pair_eq_sub hβ₀ i j]
          have h5 : mixedField m a g j - mixedField 0 a g j = m j := by
            simp only [mixedField, Pi.zero_apply]; ring
          rw [h5]
          have h6 := mul_le_mul_of_nonneg_right (hm j hj)
            (mul_nonneg hK'.le (stateCorr_nonneg hβ₀ ![0, j - i]))
          calc _ ≤ _ := h6
            _ = _ := by ring
      _ = K' * τ * ∑ j ∈ openCube i r, stateCorr β₀ 2 ![0, j - i] := (Finset.mul_sum _ _ _).symm
      _ ≤ K' * τ * chi β₀ l := mul_le_mul_of_nonneg_left
          (sum_openCube_le hrl i (f := fun x => stateCorr β₀ 2 ![0, x]) fun x => stateCorr_nonneg hβ₀ _)
          (mul_nonneg hK'.le hτ0)
      _ = K' * (τ * chi β₀ l) := mul_assoc _ _ _
      _ ≤ K' * √(avg β₀ l) := mul_le_mul_of_nonneg_left hτ hK'.le
  have h5 : 2 * plusMean β r ≤ 2 * K' * (K * 3) * √(avg β₀ l) := by
    have h6 := hN.plus_le r hr (hrl.trans hlM)
    have h7 := hA.sqrt_avg_le hr hrl hl3
    push_cast at h7
    have h8 := mul_le_mul_of_nonneg_left h7 hK'.le
    linarith
  have h9 := (abs_sub_abs_le_abs_sub _ _).trans h2
  have h10 := (abs_sub_abs_le_abs_sub _ _).trans (h3.trans h4)
  linarith

private theorem NearBounds.integral_sq_free_le (hA : CriticalBounds β₀ e K) (hN : NearBounds β₀ β K' M) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν) (hint : Integrable (fun x => x ^ 2) ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) {ε Θ : ℝ} {l r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) (hlM : l ≤ M)
    (hε : ε ^ 2 * ((l : ℝ) ^ 3 * avg β₀ l) ≤ Θ) {a : Site → ℝ} (ha : ∀ x, |a x| ≤ |ε|) (i : Site) :
    ∫ g, boxMean β (openCube i r) (mixedField 0 a g) i ^ 2 ∂fieldLaw ν ≤ K' ^ 2 * K * Θ * avg β₀ l := by
  have hβ₀ := hA.nonneg
  have hK := hA.K_pos hβ₀
  have hK' : 0 < K' := by linarith [hN.one_le]
  have hl := hr.trans hrl
  have hAl := avg_pos hβ₀ hl
  refine (integral_sq_boxMean_le_of_cov hN.nonneg ν hsymm hint hvar (openCube i r) a (self_mem_openCube i hr)
    (hN.cov_openCube_le (hrl.trans hlM) i)).trans ?_
  calc ∑ j ∈ openCube i r, (|a j| * (K' * stateCorr β₀ 2 ![i, j])) ^ 2
      ≤ ∑ j ∈ openCube i r, K' ^ 2 * ε ^ 2 * stateCorr β₀ 2 ![0, j - i] ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_pow, mul_pow, pair_eq_sub hβ₀ i j, ← sq_abs ε]
        have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha j) 2)
          (by positivity : 0 ≤ K' ^ 2 * stateCorr β₀ 2 ![0, j - i] ^ 2)
        calc _ ≤ _ := h1
          _ = _ := by ring
    _ = K' ^ 2 * ε ^ 2 * ∑ j ∈ openCube i r, stateCorr β₀ 2 ![0, j - i] ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ K' ^ 2 * ε ^ 2 * ∑ x ∈ cube l, stateCorr β₀ 2 ![0, x] ^ 2 := mul_le_mul_of_nonneg_left
        (sum_openCube_le hrl i (f := fun x => stateCorr β₀ 2 ![0, x] ^ 2) fun x => sq_nonneg _) (by positivity)
    _ ≤ K' ^ 2 * ε ^ 2 * (K * ((l : ℝ) ^ 3 * avg β₀ l ^ 2)) :=
        mul_le_mul_of_nonneg_left (hA.sq_le l hl) (by positivity)
    _ = K' ^ 2 * K * avg β₀ l * (ε ^ 2 * ((l : ℝ) ^ 3 * avg β₀ l)) := by ring
    _ ≤ K' ^ 2 * K * avg β₀ l * Θ := mul_le_mul_of_nonneg_left hε (by positivity)
    _ = K' ^ 2 * K * Θ * avg β₀ l := by ring

/-- **Small means at all scales up to `M`.**  The statement of `CriticalBounds.exists_small_mean` at a coupling with near
bounds.  The constant depends only on `K`, `K'` and `Θ`. -/
theorem exists_small_mean_near (hA : CriticalBounds β₀ e K) (hK' : 1 ≤ K') {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (M : ℕ), NearBounds β₀ β K' M →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν.map (fun x => -x) = ν →
      Integrable (fun x => x ^ 2) ν → ∫ x, x ^ 2 ∂ν = 1 → ∀ (ε : ℝ) (l : ℕ), 1 ≤ l → l ≤ M →
      ε ^ 2 * ((l : ℝ) ^ 3 * avg β₀ l) ≤ Θ → ∀ (Λ P : Finset Site) (a m : Site → ℝ) (i : Site)
      (η : Site → Bool) (τ : ℝ), openCube i (l / 2) ⊆ Λ → Disjoint P (openCube i (l / 2)) →
      (∀ x, |a x| ≤ |ε|) → (∀ x ∈ openCube i (l / 2), |m x| ≤ τ) → τ * chi β₀ l ≤ √(avg β₀ l) →
      ∫ g, |boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i)| ∂fieldLaw ν ≤ C * √(avg β₀ l) := by
  have hβ₀ := hA.nonneg
  have hK := hA.K_pos hβ₀
  have hK'0 : 0 < K' := by linarith
  refine ⟨2 * K' * (K * 3) + K' + √(K' ^ 2 * K * Θ), by positivity, ?_⟩
  intro β M hN ν _ hsymm hint hvar ε l hl hlM hε Λ P a m i η τ hΛ hP ha hm hτ
  have hβ := hN.nonneg
  have hAl := avg_pos hβ₀ hl
  have hsA : 0 < √(avg β₀ l) := Real.sqrt_pos.mpr hAl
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
    have h1 := hA.one_le_sqrt_avg_one
    have h2 : ∫ g, |boxPin β Λ (mixedField m a g) P η fun σ => spin (σ i)| ∂fieldLaw ν ≤ 1 := by
      have := integral_mono hXint (integrable_const (1 : ℝ)) hX1
      rwa [integral_const, probReal_univ, one_smul] at this
    refine h2.trans (h1.trans (le_mul_of_one_le_left hsA.le ?_))
    have : 0 ≤ 2 * K' * (K * 3) + √(K' ^ 2 * K * Θ) := by positivity
    linarith
  · have hrl : l / 2 ≤ l := Nat.div_le_self l 2
    have hl3 : l ≤ 3 * (l / 2) := by omega
    have hcontY : Continuous fun g : Site → ℝ => boxMean β (openCube i (l / 2)) (mixedField 0 a g) i :=
      (continuous_boxExpect β (openCube i (l / 2)) fun σ => spin (σ i)).comp (continuous_mixedField 0 a)
    have hY1 : ∀ g : Site → ℝ, |boxMean β (openCube i (l / 2)) (mixedField 0 a g) i| ≤ 1 := fun g =>
      abs_boxMean_le_one β _ _ i
    have hs0 : 0 < √(K' ^ 2 * K * Θ) * √(avg β₀ l) := by positivity
    have h3 := integral_abs_le_of_sq ν hcontY hY1 hs0 (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hAl.le]
      exact hN.integral_sq_free_le hA ν hsymm hint hvar hr hrl hlM hε ha i)
    have hYint := (integrable_of_continuous_bounded ν hcontY hY1).abs
    have h4 := integral_mono hXint ((integrable_const ((2 * K' * (K * 3) + K') * √(avg β₀ l))).add hYint)
      (hN.abs_boxPin_spin_le_free hA hr hrl hl3 hlM hΛ hP a m η hm hτ)
    refine h4.trans ?_
    have h5 : ∫ g, ((2 * K' * (K * 3) + K') * √(avg β₀ l)
          + |boxMean β (openCube i (l / 2)) (mixedField 0 a g) i|) ∂fieldLaw ν
        = (2 * K' * (K * 3) + K') * √(avg β₀ l)
          + ∫ g, |boxMean β (openCube i (l / 2)) (mixedField 0 a g) i| ∂fieldLaw ν := by
      rw [integral_add (integrable_const _) hYint, integral_const, probReal_univ, one_smul]
    refine h5.trans_le ?_
    rw [add_mul _ (√(K' ^ 2 * K * Θ))]
    exact add_le_add le_rfl h3

end RandomFieldIsing
