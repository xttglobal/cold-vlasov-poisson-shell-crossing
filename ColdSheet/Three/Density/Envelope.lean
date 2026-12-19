/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Dyadic

/-! # Summing the dyadic majorant of Section 12

Dominate the square root of the ratio by (3/4) to the distance in scale
indices. Its columns have sum at most eight, including the endpoint index.
-/
noncomputable section
open Finset
namespace ColdSheet.Three.Density

def blur (i j : ℕ) : ℝ := ((3:ℝ)/4)^((i-j)+(j-i))

lemma blur_nonneg (i j : ℕ) : 0 ≤ blur i j := pow_nonneg (by norm_num) _

lemma blur_le_one (i j : ℕ) : blur i j ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)

lemma blur_bound (i j : ℕ) :
    Real.sqrt (min (scale i / scale j) (scale j / scale i)) ≤ blur i j := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨blur_nonneg i j, ?_⟩
  rw [blur, ← pow_mul, mul_comm _ 2, pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ ≤ (3/4)^2) _)
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, pow_sub₀ _ (by norm_num) h]
    simpa only [scale, div_eq_mul_inv] using
      min_le_right (scale i / scale j) (scale j / scale i)
  · rw [Nat.sub_eq_zero_of_le h, add_zero, pow_sub₀ _ (by norm_num) h]
    simpa only [scale, div_eq_mul_inv] using
      min_le_left (scale i / scale j) (scale j / scale i)

lemma geom_le_four (n : ℕ) : ∑ i ∈ range n, ((3:ℝ)/4)^i ≤ 4 := by
  have h : (0:ℝ) ≤ 3/4 := by norm_num
  have h' : (3:ℝ)/4 < 1 := by norm_num
  refine ((summable_geometric_of_lt_one h h').sum_le_tsum _ (fun i _ => pow_nonneg h i)).trans ?_
  rw [tsum_geometric_of_lt_one h h']
  norm_num

lemma blur_sum (n j : ℕ) : ∑ i ∈ range n, blur i j ≤ 8 := by
  suffices h : ∑ i ∈ range n, blur i j ≤ 4 + ∑ k ∈ range (j+1), ((3:ℝ)/4)^k by
    linarith only [h, geom_le_four (j+1)]
  induction j generalizing n with
  | zero =>
    simp only [blur, Nat.sub_zero, Nat.zero_sub, add_zero]
    exact (geom_le_four n).trans (le_add_of_nonneg_right
      (sum_nonneg fun i _ => pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) i))
  | succ j ih =>
    cases n with
    | zero =>
      rw [range_zero,sum_empty]
      exact add_nonneg (by norm_num) (sum_nonneg fun i _ => pow_nonneg (by norm_num) i)
    | succ n =>
      rw [sum_range_succ' (fun i => blur i (j+1)) n,
        sum_range_succ (fun i => ((3:ℝ)/4)^i) (j+1), ← add_assoc]
      have hb (i : ℕ) : blur (i+1) (j+1) = blur i j := by
        simp only [blur, Nat.add_sub_add_right]
      simp_rw [hb]
      exact add_le_add (ih n) (by simp [blur])

lemma envelope_nonneg (Y : Field) (i : ℕ) : 0 ≤ envelope Y (scale i) :=
  Real.iSup_nonneg fun j => mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (modulus_nonneg _ (scale_pos j).le) (scale_pos j).le)

theorem envelope_sum (Y : Field) (hs : Summable fun j : ℕ => modulus Y (scale j)) (n : ℕ) :
    ∑ i ∈ range n, envelope Y (scale i) ≤ 8 * (2 + seminorm Y) := by
  let a := fun j => modulus Y (scale j) + scale j
  have ha (j) : 0 ≤ a j := add_nonneg (modulus_nonneg _ (scale_pos j).le) (scale_pos j).le
  have hscale : HasSum scale 2 := by unfold scale; simpa only [one_div] using hasSum_geometric_two
  have hsum : HasSum a (2 + seminorm Y) := by
    rw [add_comm]
    exact hs.hasSum.add hscale
  let g := fun i j => blur i j * a j
  have hg (i : ℕ) : Summable (g i) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (blur_nonneg i j) (ha j))
      (fun j => mul_le_of_le_one_left (ha j) (blur_le_one i j)) hsum.summable
  have he (i : ℕ) : envelope Y (scale i) ≤ ∑' j, g i j := by
    apply ciSup_le
    intro j
    exact (mul_le_mul_of_nonneg_right (blur_bound i j) (ha j)).trans
      ((hg i).le_tsum j (fun k _ => mul_nonneg (blur_nonneg i k) (ha k)))
  calc
    _ ≤ ∑ i ∈ range n, ∑' j, g i j := sum_le_sum fun i _ => he i
    _ = ∑' j, ∑ i ∈ range n, g i j := (Summable.tsum_finsetSum (fun i _ => hg i)).symm
    _ ≤ ∑' j, 8 * a j := by
      apply Summable.tsum_le_tsum _ (summable_sum (fun i _ => hg i)) (hsum.summable.mul_left 8)
      intro j
      simp only [g, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (blur_sum n j) (ha j)
    _ = _ := (hsum.mul_left 8).tsum_eq

theorem envelope_summable (Y : Field) (hs : Summable fun j : ℕ => modulus Y (scale j)) :
    Summable fun j => envelope Y (scale j) :=
  summable_of_sum_range_le (envelope_nonneg Y) (envelope_sum Y hs)

end ColdSheet.Three.Density
