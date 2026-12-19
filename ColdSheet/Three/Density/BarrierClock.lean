/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Barrier
import ColdSheet.Three.Before.Quadrature
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # An integrable change of time for a logarithmic Hölder inequality -/
noncomputable section
open Set MeasureTheory Real ColdSheet.Three.BeforeTime
namespace ColdSheet.Three.Density

variable {T U α b k s t : ℝ}

def clockCost (U b : ℝ) := (1 + |log U|) * U ^ b + 1/b

lemma clockCost_pos (hU : 0 < U) (hb : 0 < b) : 0 < clockCost U b := by
  unfold clockCost
  positivity

lemma log_clock {τ : ℝ} (hτ : 0 < τ) (hU : τ ≤ U) (hb : 0 < b) :
    (1+|log τ|) * τ^b ≤ clockCost U b := by
  have hU' := hτ.trans_le hU
  have hm := rpow_le_rpow hτ.le hU hb.le
  unfold clockCost
  rcases le_total 0 (log τ) with h|h
  · rw [abs_of_nonneg h]
    exact (mul_le_mul (add_le_add le_rfl ((log_le_log hτ hU).trans (le_abs_self _))) hm
      (rpow_nonneg hτ.le _) (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rw [abs_of_nonpos h,add_mul,one_mul]
  refine add_le_add (hm.trans (le_mul_of_one_le_left (by positivity) (by simp))) ?_
  have hl := (log_le_sub_one_of_pos (rpow_pos_of_pos hτ (-b))).trans (sub_le_self _ zero_le_one)
  rw [log_rpow hτ,rpow_neg hτ.le] at hl
  have hp := rpow_pos_of_pos hτ b
  rw [← one_div,le_div_iff₀ hp] at hl
  rw [le_div_iff₀ hb]
  linarith only [hl]

def clock (T b t : ℝ) := (T^b - (T-t)^b)/b
def clockRate (T b t : ℝ) := (T-t)^(b-1)

lemma clock_zero (T b : ℝ) : clock T b 0 = 0 := by simp [clock]

lemma clock_mono (hb : 0 < b) (ht : t ≤ T) (hs : s ≤ t) :
    clock T b s ≤ clock T b t :=
  div_le_div_of_nonneg_right (sub_le_sub_left
    (rpow_le_rpow (sub_nonneg.mpr ht) (sub_le_sub_left hs _) hb.le) _) hb.le

lemma clock_bounds (hb : 0 < b) (ht : t ∈ Ico 0 T) (hU : T ≤ U) :
    0 ≤ clock T b t ∧ clock T b t ≤ U^b/b := by
  exact ⟨(clock_zero T b).ge.trans (clock_mono hb ht.2.le ht.1),
    div_le_div_of_nonneg_right ((sub_le_self _ (rpow_nonneg (sub_nonneg.mpr ht.2.le) b)).trans
      (rpow_le_rpow (ht.1.trans ht.2.le) hU hb.le)) hb.le⟩

lemma clock_deriv (hb : 0 < b) (ht : t < T) :
    HasDerivAt (clock T b) (clockRate T b t) t := by
  have h := ((hasDerivAt_id' t).const_sub T).rpow_const (p := b)
    (Or.inl (sub_pos.mpr ht).ne')
  refine ((h.const_sub (T^b)).div_const b).congr_deriv ?_
  unfold clockRate
  field_simp

lemma clock_majorant (hU : T ≤ U) (ht : t ∈ Ico 0 T) (hs : s ∈ Ico 0 t)
    (hb : 0 < b) (he : 2*b = 1-α) :
    (t-s) * ((1+|log (T-s)|)*(T-s)^(-1-α)) ≤ clockCost U b * clockRate T b s := by
  have hτ := sub_pos.mpr (hs.2.trans ht.2)
  have hl := log_clock hτ ((sub_le_self T hs.1).trans hU) hb
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2.le s) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (rpow_nonneg hτ.le (b-1)))
  rw [clockRate,mul_assoc (1+|log (T-s)|),← rpow_add hτ,mul_left_comm, mul_comm (T-s),← rpow_add_one hτ.ne']
  rw [show -1-α+1 = b+(b-1) by linarith only [he]]

end ColdSheet.Three.Density
