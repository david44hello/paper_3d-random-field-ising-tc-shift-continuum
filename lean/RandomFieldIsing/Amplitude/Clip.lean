-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Clipped quotients

`clip M x` is `x` cut off at `-M` and `M`.  The clipped quotient `clip M (n / max z δ)` is a bounded Lipschitz function of the
numerator and the denominator.
-/

@[expose] public section

namespace RandomFieldIsing

/-- The number `x`, cut off at `-M` and `M`. -/
noncomputable def clip (M x : ℝ) : ℝ := max (-M) (min M x)

theorem abs_clip_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clip M x| ≤ M := by
  rw [clip, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_of_abs_le {M x : ℝ} (h : |x| ≤ M) : clip M x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [clip, min_eq_right h2, max_eq_right h1]

theorem abs_clip_le_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clip M x| ≤ |x| := by
  rcases le_total |x| M with h | h
  · rw [clip_of_abs_le h]
  · exact (abs_clip_le hM x).trans h

/-- A quotient with a denominator of at least `δ`, clipped at `M`, moves by at most `(|n - n'| + M |z - z'|) / δ`. -/
theorem abs_clip_div_sub_le {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) {n n' z z' : ℝ} (hz : δ ≤ z) (hz' : δ ≤ z') :
    |clip M (n / z) - clip M (n' / z')| ≤ (|n - n'| + M * |z - z'|) / δ := by
  have key : ∀ {n n' z z' : ℝ}, δ ≤ z → δ ≤ z' → clip M (n' / z') < clip M (n / z) →
      clip M (n / z) - clip M (n' / z') ≤ (|n - n'| + M * |z - z'|) / δ := by
    intro n n' z z' hz hz' hlt
    have hz0 : 0 < z := hδ.trans_le hz
    have hz0' : 0 < z' := hδ.trans_le hz'
    set a := clip M (n / z) with ha
    set a' := clip M (n' / z') with ha'
    have haM := abs_le.mp (abs_clip_le hM (n / z))
    have haM' := abs_le.mp (abs_clip_le hM (n' / z'))
    -- the larger value is not cut off from below, the smaller one not from above
    have h1 : a ≤ n / z := by
      have h2 : a = min M (n / z) := by
        rcases le_total (-M) (min M (n / z)) with h | h
        · rw [ha, clip, max_eq_right h]
        · have h3 : a = -M := by rw [ha, clip, max_eq_left h]
          linarith [haM'.1]
      rw [h2]
      exact min_le_right _ _
    have h2 : n' / z' ≤ a' := by
      rcases le_total M (n' / z') with h | h
      · have h3 : a' = M := by rw [ha', clip, min_eq_left h, max_eq_right (by linarith)]
        linarith [haM.2]
      · rw [ha', clip, min_eq_right h]
        exact le_max_right _ _
    rw [le_div_iff₀ hz0] at h1
    rw [div_le_iff₀ hz0'] at h2
    rw [le_div_iff₀ hδ]
    have h3 : |a' * (z - z')| ≤ M * |z - z'| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_clip_le hM _) (abs_nonneg _)
    have h4 := (abs_le.mp h3).1
    have h5 := le_abs_self (n - n')
    nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ a - a' by linarith)]
  rcases lt_trichotomy (clip M (n / z)) (clip M (n' / z')) with h | h | h
  · rw [abs_sub_comm, abs_of_pos (by linarith)]
    have h1 := key hz' hz h
    rwa [abs_sub_comm n' n, abs_sub_comm z' z] at h1
  · rw [h, sub_self, abs_zero]
    positivity
  · rw [abs_of_pos (by linarith)]
    exact key hz hz' h

/-- The clipped quotient with the denominator bounded below by `δ`. -/
noncomputable def clipQuot (M δ n z : ℝ) : ℝ := clip M (n / max z δ)

theorem abs_clipQuot_le {M : ℝ} (hM : 0 ≤ M) (δ n z : ℝ) : |clipQuot M δ n z| ≤ M := abs_clip_le hM _

theorem abs_clipQuot_sub_le {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (n n' z z' : ℝ) :
    |clipQuot M δ n z - clipQuot M δ n' z'| ≤ (1 + M) / δ * (|n - n'| + |z - z'|) := by
  have h1 := abs_clip_div_sub_le (n := n) (n' := n') hM hδ (le_max_right z δ) (le_max_right z' δ)
  have h2 : |max z δ - max z' δ| ≤ |z - z'| := by
    have := abs_max_sub_max_le_max z δ z' δ
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg (z - z'))] at this
  refine h1.trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hδ.le
  nlinarith [mul_le_mul_of_nonneg_left h2 hM, abs_nonneg (n - n'), abs_nonneg (z - z'), mul_nonneg hM (abs_nonneg (n - n'))]

/-- The product of two clipped quotients. -/
theorem abs_clipQuot_mul_sub_le {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (n₁ n₂ n₁' n₂' z z' : ℝ) :
    |clipQuot M δ n₁ z * clipQuot M δ n₂ z - clipQuot M δ n₁' z' * clipQuot M δ n₂' z'|
      ≤ 2 * M * ((1 + M) / δ) * (|n₁ - n₁'| + |n₂ - n₂'| + |z - z'|) := by
  have h1 := abs_clipQuot_sub_le hM hδ n₁ n₁' z z'
  have h2 := abs_clipQuot_sub_le hM hδ n₂ n₂' z z'
  have h3 := abs_clipQuot_le hM δ n₁ z
  have h4 := abs_clipQuot_le hM δ n₂' z'
  have hc : 0 ≤ (1 + M) / δ := by positivity
  calc |clipQuot M δ n₁ z * clipQuot M δ n₂ z - clipQuot M δ n₁' z' * clipQuot M δ n₂' z'|
      = |clipQuot M δ n₁ z * (clipQuot M δ n₂ z - clipQuot M δ n₂' z')
          + (clipQuot M δ n₁ z - clipQuot M δ n₁' z') * clipQuot M δ n₂' z'| := by congr 1; ring
    _ ≤ |clipQuot M δ n₁ z| * |clipQuot M δ n₂ z - clipQuot M δ n₂' z'|
          + |clipQuot M δ n₁ z - clipQuot M δ n₁' z'| * |clipQuot M δ n₂' z'| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ M * ((1 + M) / δ * (|n₂ - n₂'| + |z - z'|)) + (1 + M) / δ * (|n₁ - n₁'| + |z - z'|) * M :=
        add_le_add (mul_le_mul h3 h2 (abs_nonneg _) hM) (mul_le_mul h1 h4 (abs_nonneg _) (by positivity))
    _ ≤ _ := by
        have h5 : 0 ≤ M * ((1 + M) / δ) := mul_nonneg hM hc
        nlinarith [mul_nonneg h5 (abs_nonneg (n₁ - n₁')), mul_nonneg h5 (abs_nonneg (n₂ - n₂')),
          mul_nonneg h5 (abs_nonneg (z - z'))]

end RandomFieldIsing
