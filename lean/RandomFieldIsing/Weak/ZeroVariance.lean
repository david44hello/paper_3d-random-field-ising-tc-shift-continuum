-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RandomFieldIsing.Field.SingleSite
public import RandomFieldIsing.Lattice.Averages

/-!
# The variance of the normalized block spin without a field
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace RandomFieldIsing

variable {β ε K : ℝ}

private theorem zeroVariance_cube_quadForm_lower (hβ : 0 ≤ β) {q d : ℕ}
    (hqd : 2 * q ≤ d) :
    ((cube q).card : ℝ) * chi β q ≤
      quadForm β (cube d) (fun _ => 1) := by
  classical
  have hsub : cube q ⊆ cube d := cube_mono (by omega)
  have hrow (x : Site) (hx : x ∈ cube q) :
      chi β q ≤ ∑ y ∈ cube d, stateCorr β 2 ![x, y] := by
    have hshift : (cube q).image (fun z : Site => x + z) ⊆ cube d := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      apply mem_cube_iff_norm.mpr
      calc
        ‖x + z‖ ≤ ‖x‖ + ‖z‖ := norm_add_le _ _
        _ ≤ (q : ℝ) + (q : ℝ) :=
          add_le_add (mem_cube_iff_norm.mp hx) (mem_cube_iff_norm.mp hz)
        _ ≤ (d : ℝ) := by
          exact_mod_cast (show q + q ≤ d by omega)
    have hinj : Set.InjOn (fun z : Site => x + z) (cube q : Set Site) := by
      intro a ha b hb hab
      exact add_left_cancel hab
    calc
      chi β q =
          ∑ y ∈ (cube q).image (fun z : Site => x + z),
            stateCorr β 2 ![x, y] := by
        rw [Finset.sum_image hinj]
        unfold chi
        apply Finset.sum_congr rfl
        intro z hz
        rw [pair_eq_sub hβ x (x + z)]
        simp
      _ ≤ ∑ y ∈ cube d, stateCorr β 2 ![x, y] :=
        Finset.sum_le_sum_of_subset_of_nonneg hshift (by
          intro y hy hyn
          exact stateCorr_nonneg hβ ![x, y])
  calc
    ((cube q).card : ℝ) * chi β q = ∑ x ∈ cube q, chi β q := by simp
    _ ≤ ∑ x ∈ cube q, ∑ y ∈ cube d, stateCorr β 2 ![x, y] :=
      Finset.sum_le_sum fun x hx => hrow x hx
    _ ≤ ∑ x ∈ cube d, ∑ y ∈ cube d, stateCorr β 2 ![x, y] :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro x hx hxn
        exact Finset.sum_nonneg fun y hy => stateCorr_nonneg hβ ![x, y])
    _ = quadForm β (cube d) (fun _ => 1) := by
      simp only [quadForm, one_mul]

/-- The variance of the normalized block spin without a field is bounded from below. -/
theorem exists_le_quadForm_blockSpin (hβ : 0 ≤ β) (hA : AvgBounds β ε K) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d →
      c ≤ quadForm β (cube d) fun _ => ((cube d).card * √(avg β d))⁻¹ := by
  classical
  have hK : 0 < K := hA.K_pos hβ
  have hA1 : 0 < avg β 1 := avg_pos hβ (by omega)
  let c₁ : ℝ := min (1 / (27 * K)) (1 / avg β 1)
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    exact lt_min (by positivity) (by positivity)
  have hcK : c₁ * (27 * K) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 27 * K)).mp (min_le_left _ _)
  have hcA1 : c₁ * avg β 1 ≤ 1 :=
    (le_div_iff₀ hA1).mp (min_le_right _ _)
  refine ⟨c₁ / 729, by positivity, ?_⟩
  intro d hd
  let q : ℕ := d / 2
  have h2q : 2 * q ≤ d := by
    dsimp only [q]
    omega
  have hdq : d ≤ 2 * q + 1 := by
    dsimp only [q]
    omega
  have hqd : q ≤ d := by omega
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hAd : 0 < avg β d := avg_pos hβ hd
  have hchi : c₁ * (d : ℝ) ^ 3 * avg β d ≤ chi β q := by
    by_cases hq : 1 ≤ q
    · have hAq : 0 < avg β q := avg_pos hβ hq
      have hcomp : avg β d ≤ K * avg β q := hA.avg_le hβ hq hqd
      have hd3 : (d : ℝ) ≤ 3 * (q : ℝ) := by
        exact_mod_cast (show d ≤ 3 * q by omega)
      have hpow : (d : ℝ) ^ 3 ≤ 27 * (q : ℝ) ^ 3 := by
        calc
          (d : ℝ) ^ 3 ≤ (3 * (q : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hd3 3
          _ = 27 * (q : ℝ) ^ 3 := by ring
      rw [chi_eq β hq]
      calc
        c₁ * (d : ℝ) ^ 3 * avg β d
            ≤ (c₁ * (27 * (q : ℝ) ^ 3)) * (K * avg β q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hc₁.le)
            hcomp hAd.le (by positivity)
        _ = (c₁ * (27 * K)) * ((q : ℝ) ^ 3 * avg β q) := by ring
        _ ≤ 1 * ((q : ℝ) ^ 3 * avg β q) :=
          mul_le_mul_of_nonneg_right hcK (by positivity)
        _ = (q : ℝ) ^ 3 * avg β q := one_mul _
    · have hd1 : d = 1 := by omega
      calc
        c₁ * (d : ℝ) ^ 3 * avg β d = c₁ * avg β 1 := by simp [hd1]
        _ ≤ 1 := hcA1
        _ ≤ chi β q := one_le_chi hβ q
  have hcard : (d : ℝ) ^ 3 ≤ ((cube q).card : ℝ) := by
    rw [card_cube]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdq) 3
  have hchi0 : 0 ≤ chi β q := le_trans (by norm_num) (one_le_chi hβ q)
  have hraw :
      c₁ * ((d : ℝ) ^ 6 * avg β d) ≤
        quadForm β (cube d) (fun _ => 1) := by
    calc
      c₁ * ((d : ℝ) ^ 6 * avg β d)
          = (d : ℝ) ^ 3 * (c₁ * (d : ℝ) ^ 3 * avg β d) := by ring
      _ ≤ (d : ℝ) ^ 3 * chi β q :=
        mul_le_mul_of_nonneg_left hchi (by positivity)
      _ ≤ ((cube q).card : ℝ) * chi β q :=
        mul_le_mul_of_nonneg_right hcard hchi0
      _ ≤ quadForm β (cube d) (fun _ => 1) :=
        zeroVariance_cube_quadForm_lower hβ h2q
  have hNpos : 0 < ((cube d).card : ℝ) := by
    rw [card_cube]
    positivity
  have hNupper : ((cube d).card : ℝ) ≤ 27 * (d : ℝ) ^ 3 := by
    rw [card_cube]
    push_cast
    calc
      (2 * (d : ℝ) + 1) ^ 3 ≤ (3 * (d : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 27 * (d : ℝ) ^ 3 := by ring
  have hN2 : ((cube d).card : ℝ) ^ 2 ≤ 729 * (d : ℝ) ^ 6 := by
    calc
      ((cube d).card : ℝ) ^ 2 ≤ (27 * (d : ℝ) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hNupper 2
      _ = 729 * (d : ℝ) ^ 6 := by ring
  have hden :
      ((cube d).card : ℝ) ^ 2 * avg β d ≤
        729 * ((d : ℝ) ^ 6 * avg β d) := by
    calc
      ((cube d).card : ℝ) ^ 2 * avg β d
          ≤ (729 * (d : ℝ) ^ 6) * avg β d :=
        mul_le_mul_of_nonneg_right hN2 hAd.le
      _ = 729 * ((d : ℝ) ^ 6 * avg β d) := by ring
  have hdenpos : 0 < ((cube d).card : ℝ) ^ 2 * avg β d := by positivity
  calc
    c₁ / 729 ≤
        quadForm β (cube d) (fun _ => 1) /
          (((cube d).card : ℝ) ^ 2 * avg β d) := by
      apply (le_div_iff₀ hdenpos).mpr
      calc
        c₁ / 729 * (((cube d).card : ℝ) ^ 2 * avg β d)
            ≤ c₁ / 729 * (729 * ((d : ℝ) ^ 6 * avg β d)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ = c₁ * ((d : ℝ) ^ 6 * avg β d) := by ring
        _ ≤ quadForm β (cube d) (fun _ => 1) := hraw
    _ = quadForm β (cube d)
        (fun _ => ((cube d).card * √(avg β d))⁻¹) := by
      rw [quadForm_const_mul β (cube d)
        ((((cube d).card : ℝ) * √(avg β d))⁻¹)]
      have hs :
          (((cube d).card : ℝ) * √(avg β d)) ^ 2 =
            ((cube d).card : ℝ) ^ 2 * avg β d := by
        rw [mul_pow, Real.sq_sqrt hAd.le]
      rw [← hs]
      simp only [div_eq_mul_inv, inv_pow]
      ring

/-- Without a field the variance of a linear combination of spins in large cubes tends to its value in the
infinite-volume state, the quadratic form of the pair function. -/
theorem tendsto_boxCov_zero_field (hβ : 0 ≤ β) (Q : Finset Site) (d : Site → ℝ) :
    Tendsto (fun n => boxCov β (cube n) (fun _ => 0) (linearSum Q d) (linearSum Q d)) atTop
      (𝓝 (quadForm β Q d)) := by
  classical
  have hzero (Λ : Finset Site) (x : Site) (hx : x ∈ Λ) :
      boxMean β Λ (fun _ => 0) x = 0 := by
    rw [boxMean_of_mem β (fun _ => 0) hx]
    have hh := spinMean_neg (fun u v : Λ => coupling β u v)
      (fun _ => 0) (⟨x, hx⟩ : Λ)
    simp only [neg_zero] at hh
    linarith
  have hprod :
      (fun σ : Site → Bool => linearSum Q d σ * linearSum Q d σ) =
        (fun σ : Site → Bool =>
          ∑ x ∈ Q, ∑ y ∈ Q, (d x * d y) * (spin (σ x) * spin (σ y))) := by
    funext σ
    simp only [linearSum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring
  have hexpand (Λ : Finset Site) :
      boxExpect β Λ (fun _ => 0)
          (fun σ => linearSum Q d σ * linearSum Q d σ) =
        ∑ x ∈ Q, ∑ y ∈ Q, d x * d y * boxCorr β Λ ![x, y] := by
    rw [hprod, boxExpect_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [boxExpect_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [boxExpect_const_mul]
    simp only [boxCorr, Fin.prod_univ_two] <;> rfl
  have hlim :
      Tendsto
        (fun n : ℕ =>
          ∑ x ∈ Q, ∑ y ∈ Q, d x * d y * boxCorr β (cube n) ![x, y])
        atTop (𝓝 (quadForm β Q d)) := by
    unfold quadForm
    exact tendsto_finsetSum Q fun x hx =>
      tendsto_finsetSum Q fun y hy =>
        (tendsto_boxCorr hβ ![x, y]).const_mul (d x * d y)
  obtain ⟨N, hN⟩ := exists_cube_superset Q
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hm :
      boxExpect β (cube n) (fun _ => 0) (linearSum Q d) = 0 := by
    rw [boxExpect_linearSum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [hzero (cube n) x (hN n hn hx), mul_zero]
  have heq :
      boxCov β (cube n) (fun _ => 0) (linearSum Q d) (linearSum Q d) =
        ∑ x ∈ Q, ∑ y ∈ Q, d x * d y * boxCorr β (cube n) ![x, y] := by
    unfold boxCov
    rw [hm, mul_zero, sub_zero]
    exact hexpand (cube n)
  first
  | exact heq
  | exact heq.symm

end RandomFieldIsing
