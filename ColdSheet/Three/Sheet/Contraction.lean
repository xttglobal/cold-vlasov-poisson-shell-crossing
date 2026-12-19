/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import ColdSheet.Three.Torus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Simultaneous spatial and mixed contraction for Section 7

The position error is measured by all its time increments, including the
increment from the instant of agreement. A single minimum enforces both
bounds. At small distances the extra time factor from the equation for
position suffices, without spatial interpolation. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

def pair (X Y : Sheet) (t : ℝ) (p q : E) : E :=
  (Y.x t p - Y.x t q) - (X.x t p - X.x t q)

def gain (a h d : ℝ) : ℝ :=
  d ^ a * min 1 (Real.sqrt h * (1 - Real.log d))

def Control (X Y : Sheet) (α : ℝ → ℝ) (s u b : ℝ) : Prop :=
  ∀ t ∈ Icc s u, ∀ r ∈ Icc s t, ∀ p q,
    ‖pair X Y t p q - pair X Y r p q‖ ≤ b * gain (α t) (t-r) (td p q)

/-- Only the pairs above the scale set by the current control require
a force estimate. The interval and exponent are unchanged when b decreases. -/
def Far (X Y : Sheet) (α : ℝ → ℝ) (s u : ℝ) : Prop :=
  ∀ b ∈ Ioc (0 : ℝ) 1, Control X Y α s u b →
    ∀ t ∈ Icc s u, ∀ r ∈ Icc s t, ∀ p q, 0 < td p q → b ≤ td p q ^ (1 - α t) →
      ‖pair X Y t p q - pair X Y r p q‖ ≤ b/2 * gain (α t) (t-r) (td p q)

theorem gain_nonneg {a h d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) : 0 ≤ gain a h d :=
  mul_nonneg (Real.rpow_nonneg hd _) (le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ((Real.log_nonpos hd hd1).trans zero_le_one))))

private lemma short_increment {C a h d b : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hsmall : C * Real.sqrt h ≤ 1 / 2) (hnear : d ≤ b * d ^ a) :
    C * d * h ≤ b/2 * gain a h d := by
  have hs := Real.sqrt_nonneg h
  have hmin : Real.sqrt h ≤ min 1 (Real.sqrt h * (1 - Real.log d)) :=
    le_min (Real.sqrt_le_one.mpr hh1) (le_mul_of_one_le_right hs
      (by linarith [Real.log_nonpos hd hd1]))
  calc
    C * d * h = (C * Real.sqrt h * d) * Real.sqrt h := by
      rw [mul_right_comm C _ d, mul_assoc (C*d), Real.mul_self_sqrt hh]
    _ ≤ (1 / 2 * (b * d ^ a)) * min 1 (Real.sqrt h * (1 - Real.log d)) :=
      mul_le_mul (mul_le_mul hsmall hnear hd (by norm_num)) hmin hs
        (mul_nonneg (by norm_num) (hd.trans hnear))
    _ = _ := by unfold gain; ring

theorem pair_increment {X Y : Sheet} {T U : ℝ}
    (hX : Regularity X (Icc 0 T)) (hY : Regularity Y (Icc 0 U)) (hUT : U ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ r ∈ Icc 0 t, ∀ p q,
      ‖pair X Y t p q - pair X Y r p q‖ ≤ C * td p q * (t-r) := by
  obtain ⟨L,hL,hl⟩ := hX.2.2.2
  obtain ⟨M,hM,hm⟩ := hY.2.2.2
  refine ⟨M + L, add_nonneg hM hL, ?_⟩
  intro t ht r hr p q
  let v (z : ℝ) := (Y.v z p - Y.v z q) - (X.v z p - X.v z q)
  have hsub : Icc 0 U ⊆ Icc 0 T := Icc_subset_Icc_right hUT
  have hd : ∀ z ∈ Icc 0 U, HasDerivWithinAt (fun i => pair X Y i p q) (v z) (Icc 0 U) z := by
    intro z hz
    have dx := (hX.1 z (hsub hz)).2.2
    have dy := (hY.1 z hz).2.2
    exact ((dy p).sub (dy q)).sub (((dx p).sub (dx q)).mono hsub)
  have hv : ∀ z ∈ Icc 0 U, ‖v z‖ ≤ (M + L) * td p q := by
    intro z hz
    have hy := hm z hz z hz p q
    have hx := hl z (hsub hz) z (hsub hz) p q
    simp only [sub_self, abs_zero, zero_add] at hy hx
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hy hx)
  have h := (convex_Icc (0 : ℝ) U).norm_image_sub_le_of_norm_hasDerivWithin_le hd hv
    (show r ∈ Icc 0 U from ⟨hr.1, hr.2.trans ht.2⟩) ht
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)] at h

/-- Halve a simultaneous bound on a fixed comparison interval. -/
theorem pair_zero_of_far {X Y : Sheet} {α : ℝ → ℝ} {s u C : ℝ}
    (hstart : Y.x s = X.x s) (hα : ∀ t ∈ Icc s u, α t ∈ Icc (0 : ℝ) 1)
    (hC : 0 ≤ C) (hs : u-s ≤ 1) (hsmall : C * Real.sqrt (u-s) ≤ 1/2)
    (hinc : ∀ t ∈ Icc s u, ∀ r ∈ Icc s t, ∀ p q,
      ‖pair X Y t p q - pair X Y r p q‖ ≤ C * td p q * (t-r))
    (hfar : Far X Y α s u) :
    ∀ t ∈ Icc s u, ∀ p q, pair X Y t p q = 0 := by
  have near : ∀ b : ℝ, ∀ t ∈ Icc s u, ∀ r ∈ Icc s t, ∀ p q,
      td p q ≤ b * td p q ^ α t →
      ‖pair X Y t p q - pair X Y r p q‖ ≤ b/2 * gain (α t) (t-r) (td p q) := by
    intro b t ht r hr p q hd
    have hh := sub_le_sub ht.2 hr.1
    exact (hinc t ht r hr p q).trans (short_increment (td_nonneg p q) (td_le_one p q)
      (sub_nonneg.mpr hr.2) (hh.trans hs)
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) hC).trans hsmall) hd)
  have hc : ∀ n : ℕ, Control X Y α s u ((1/2 : ℝ)^n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      intro t ht r hr p q
      have hd := td_nonneg p q
      have hd1 := td_le_one p q
      have hpow := Real.rpow_le_rpow_of_exponent_ge' hd hd1 (hα t ht).1 (hα t ht).2
      rw [Real.rpow_one] at hpow
      exact (near 1 t ht r hr p q (by rwa [one_mul])).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (gain_nonneg hd hd1))
    | succ n ih =>
      rw [pow_succ, ← div_eq_mul_one_div]
      intro t ht r hr p q
      have hb : (1/2 : ℝ)^n ∈ Ioc (0 : ℝ) 1 :=
        ⟨pow_pos (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
      by_cases hd : 0 < td p q
      · rcases le_total ((1/2 : ℝ)^n) (td p q ^ (1 - α t)) with h | h
        · exact hfar _ hb ih t ht r hr p q hd h
        · rw [Real.rpow_sub hd, Real.rpow_one] at h
          exact near _ t ht r hr p q ((div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp h)
      · refine near _ t ht r hr p q ?_
        exact (le_of_not_gt hd).trans (mul_nonneg hb.1.le (Real.rpow_nonneg (td_nonneg p q) _))
  intro t ht p q
  have hz : pair X Y s p q = 0 := by rw [pair, hstart, sub_self]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (gain (α t) (t-s) (td p q))
  have he := ge_of_tendsto' hlim (fun n => hc n t ht s ⟨le_rfl,ht.1⟩ p q)
  rw [zero_mul, hz, sub_zero] at he
  exact norm_le_zero_iff.mp he

end ColdSheet.Three.Sheet
