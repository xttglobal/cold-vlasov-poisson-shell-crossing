/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Annuli

/-! # A quadratic estimate for dyadic shells

In each product of two shells integrate the finer one and bound the
coarser one by its maximum. This keeps the summable small-scale gain. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ColdSheet.Three.Weak

private def lowerPart (g b : ℕ → ℝ≥0∞) (n j : ℕ) :=
  if j ≤ n then b n * g n else 0

private theorem lower_sum (g b : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' j, lowerPart g b n j) = ((n+1 : ℕ) : ℝ≥0∞) * b n * g n := by
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · have he : ∀ j ∈ Finset.range (n+1), lowerPart g b n j = b n * g n :=
      fun j hj => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  · intro j hj
    exact if_neg fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem series_square (g b : ℕ → ℝ≥0∞) (hb : Monotone b) (h : g ≤ b) :
    (∑' n, g n)^2 ≤ ∑' n, 2 * (((n+1 : ℕ) : ℝ≥0∞) * b n) * g n := by
  have hp (n j : ℕ) : g n * g j ≤ lowerPart g b n j + lowerPart g b j n := by
    rcases le_total j n with h' | h'
    · refine le_add_right ?_
      rw [lowerPart, if_pos h', mul_comm]
      exact mul_le_mul_left ((h j).trans (hb h')) _
    · refine le_add_left ?_
      rw [lowerPart, if_pos h']
      exact mul_le_mul_left ((h n).trans (hb h')) _
  have hsum := ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum (hp n)
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_add] at hsum
  rw [ENNReal.tsum_comm (f := fun j n => lowerPart g b n j)] at hsum
  rw [sq]
  refine hsum.trans_eq ?_
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [lower_sum, ← two_mul, mul_assoc 2]

def geometricCost (B D : ℝ) (n : ℕ) :=
  2 * B * D * ((n:ℝ)+1)^3 * (5/6:ℝ)^n

theorem cost_summable (B D : ℝ) : Summable (geometricCost B D) := by
  have hq : ‖(5/6:ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; norm_num
  have hbase : Summable (fun n : ℕ => (n:ℝ)^3 * (5/6:ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one (r := (5/6:ℝ)) 3 hq
  have hs := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^3 * (5/6:ℝ)^n) 1).mpr hbase
  apply (hs.mul_left (2*B*D*(6/5:ℝ))).congr
  intro n
  rw [geometricCost,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

def geometricTotal (B D : ℝ) := ∑' n, ENNReal.ofReal (geometricCost B D n)

theorem geometric_finite (B D : ℝ) : geometricTotal B D < ∞ :=
  (cost_summable B D).tsum_ofReal_lt_top

theorem dyadic_square {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (k : ℕ) (g : ℕ → α → ℝ≥0∞)
    (hm : ∀ n, Measurable (g n))
    (h0 : ∀ n < k, ∀ t, g n t = 0)
    (hmax : ∀ t, ∀ n, g n t ≤ ENNReal.ofReal (B * ((n:ℝ)+1)))
    (havg : ∀ n, (∫⁻ t, g n t ∂μ) ≤ ENNReal.ofReal (D * ((n:ℝ)+1) * scale n)) :
    (∫⁻ t, (∑' n, g n t)^2 ∂μ) ≤ ENNReal.ofReal ((3/5:ℝ)^k) * geometricTotal B D := by
  let b (n : ℕ) := ENNReal.ofReal (B * ((n:ℝ)+1))
  have hb : Monotone b := fun _ _ h => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr h) 1) hB)
  let c (n : ℕ) := 2 * (((n+1 : ℕ) : ℝ≥0∞) * b n)
  refine (lintegral_mono (μ := μ) (fun t => series_square (fun n => g n t) b hb (hmax t))).trans ?_
  rw [lintegral_tsum (f := fun n t => c n * g n t)
    (fun n => (measurable_const.mul (hm n)).aemeasurable), geometricTotal, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [lintegral_const_mul _ (hm n)]
  by_cases hn : k ≤ n
  · refine (mul_le_mul_right (havg n) (c n)).trans ?_
    have hc : c n = ENNReal.ofReal (2 * (((n+1 : ℕ) : ℝ) * (B * ((n:ℝ)+1)))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    rw [hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hw := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num) hn
    have hnn : 0 ≤ geometricCost B D n := by unfold geometricCost; positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw hnn)
    rw [Nat.cast_add,Nat.cast_one,geometricCost,scale]
    rw [show (2:ℝ)⁻¹ = 3/5 * (5/6) by norm_num, mul_pow]
    ring
  · simp only [h0 n (lt_of_not_ge hn), lintegral_zero, mul_zero, zero_le]

end ColdSheet.Three.Weak
