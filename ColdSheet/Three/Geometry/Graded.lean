/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Annuli
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Dyadic summation for the tangential cancellation

A positive power of the ratio of the smaller to the larger scale
leaves exactly one logarithm after the space-time count.
-/
noncomputable section
open Finset MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (scale_pos scale_succ)

def graded (β d r : ℝ) := (min (r/d) (d/r))^β / r^3

def geomCost (t : ℝ) (m : ℤ) := ((m.natAbs : ℝ)+1) * t^m.natAbs

lemma geom_summable {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : Summable (geomCost t) := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos ht]
  have h : Summable (fun n : ℕ => ((n:ℝ)+1)*t^n) := by
    simpa only [add_mul,one_mul,pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).add
        (summable_geometric_of_norm_lt_one hnorm)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [geomCost] using h

lemma geom_bound {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (n m : ℕ) :
    ∑ j ∈ range m, ((j:ℝ)+1)*t^((j:ℤ)-n).natAbs ≤
      ((n:ℝ)+1) * ∑' k : ℤ, geomCost t k := by
  let f := fun j : ℕ => (j:ℤ)-n
  have hf : Function.Injective f := fun i j h => by unfold f at h; omega
  have h₁ : ∑ j ∈ range m, geomCost t (f j) ≤ ∑' k : ℤ, geomCost t k := by
    rw [← Finset.sum_image (f := geomCost t) (hf.injOn (s := ↑(range m)))]
    exact (geom_summable ht ht1).sum_le_tsum _ (fun k _ => by unfold geomCost; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change ((j:ℝ)+1)*t^(f j).natAbs ≤ ((n:ℝ)+1)*((((f j).natAbs:ℝ)+1) * t^(f j).natAbs)
  rw [← mul_assoc]
  have h : j ≤ n + (f j).natAbs := by unfold f; omega
  have hh : (j:ℝ) ≤ n + ((f j).natAbs:ℝ) := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (by linarith only [hh,
    show (0:ℝ) ≤ n * ((f j).natAbs:ℝ) from by positivity]) (by positivity)

lemma scale_ratio {j n : ℕ} (h : n ≤ j) :
    scale j / scale n = scale ((j:ℤ)-n).natAbs := by
  have he : ((j:ℤ)-n).natAbs = j-n := by omega
  rw [he,scale,scale,scale,pow_sub₀ _ (by norm_num) h,div_eq_mul_inv]

lemma graded_shell {β d r : ℝ} {j n : ℕ} (hb : 0 < β) (hb1 : β ≤ 1)
    (hd : d ∈ Icc (scale n/2) (scale n)) (hr : r ∈ Icc (scale j/2) (scale j)) :
    graded β d r ≤ 2 * (((2:ℝ)⁻¹)^β)^((j:ℤ)-n).natAbs / (scale j/2)^3 := by
  have hd0 := (half_pos (scale_pos n)).trans_le hd.1
  have hr0 := (half_pos (scale_pos j)).trans_le hr.1
  have hratio : min (r/d) (d/r) ≤ 2 * scale ((j:ℤ)-n).natAbs := by
    rcases le_total n j with h|h
    · rw [← scale_ratio h]
      exact (min_le_left _ _).trans ((div_le_div₀ (scale_pos j).le hr.2
        (half_pos (scale_pos n)) hd.1).trans_eq (by ring))
    · rw [← Int.natAbs_neg ((j:ℤ)-n),neg_sub,← scale_ratio h]
      exact (min_le_right _ _).trans ((div_le_div₀ (scale_pos n).le hd.2
        (half_pos (scale_pos j)) hr.1).trans_eq (by ring))
  have he := Real.rpow_le_rpow (by positivity) hratio hb.le
  have hn (k : ℕ) : scale k ^ β = (((2:ℝ)⁻¹)^β)^k := by
    rw [scale,← Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),Real.rpow_mul_natCast (by norm_num)]
  rw [Real.mul_rpow (by norm_num) (scale_pos _).le, hn] at he
  have h2 : (2:ℝ)^β ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hb1
  exact div_le_div₀ (by positivity) (he.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
    (pow_pos (half_pos (scale_pos j)) _) (pow_le_pow_left₀ (half_pos (scale_pos j)).le hr.1 _)

end ColdSheet.Three.Geometry
