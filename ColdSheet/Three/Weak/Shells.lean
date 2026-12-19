/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Persistence
import ColdSheet.Three.Weak.Series
import ColdSheet.Three.Limit.CountForce

/-! # Integrating the dyadic majorant in time at a fixed observation label -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Limit

def shellCost (k n : ℕ) : ℝ≥0∞ :=
  if k ≤ n then ENNReal.ofReal (16 / scale n ^ 2) else 0

def shell (X : Sheet) (T : ℝ) (k : ℕ) (q : E) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  shellCost k n * dq (ballLabels X (clampTime T t) q (n+1))

theorem cost_le (k n : ℕ) : shellCost k n ≤ ENNReal.ofReal (16 / scale n ^ 2) := by
  unfold shellCost
  split
  · exact le_rfl
  · exact zero_le

theorem dyadic_index {d : ℝ} {k : ℕ} (hd : 0 < d) (hk : d ≤ scale (k+1)) :
    ∃ n : ℕ, k ≤ n ∧ d ≤ scale (n+1) ∧ (d^2)⁻¹ ≤ 16 / scale n ^ 2 := by
  rw [scale_succ] at hk
  have h₂ : 2*d ≤ scale k := by linarith only [hk]
  have h₁ : scale k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one (mul_pos zero_lt_two hd)
    (h₂.trans h₁) (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
  change scale (n+1) < 2*d at hlo
  change 2*d ≤ scale n at hhi
  have hn : k ≤ n := by
    by_contra! h
    have hle : scale k ≤ scale (n+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    exact (lt_irrefl _) (hlo.trans_le (h₂.trans hle))
  refine ⟨n,hn, by rw [scale_succ]; linarith only [hhi], ?_⟩
  rw [scale_succ] at hlo
  have hs := scale_pos n
  have hu := pow_le_pow_left₀ hs.le (by linarith only [hlo] : scale n ≤ 4*d) 2
  rw [← one_div, div_le_div_iff₀ (pow_pos hd 2) (pow_pos hs 2)]
  simpa only [one_mul, mul_pow, show (4:ℝ)^2 = 16 by norm_num] using hu

variable {X : Sheet} {T D c : ℝ}

theorem shell_measurable (hr : Regularity X (Icc 0 T)) (hT : 0 ≤ T)
    (k : ℕ) (q : E) (n : ℕ) : Measurable (shell X T k q n) := by
  have hm := region_meas (separation_continuous hT hr q).measurable (n+1)
  exact (measurable_measure_prodMk_left (ν := dq) hm).const_mul _

theorem shell_time (hr : Regularity X (Icc 0 T)) (hT : 0 ≤ T)
    (hc : BallCount X (Icc 0 T) D) (k : ℕ) (q : E) (n : ℕ) :
    (∫⁻ t in Icc 0 T, shell X T k q n t) ≤
      ENNReal.ofReal (16*D * ((n:ℝ)+1) * scale n) := by
  let s := region (separation X T q) (n+1)
  have hm : MeasurableSet s := region_meas (separation_continuous hT hr q).measurable (n+1)
  have h : (labelsTime T).real s ≤ D * ((n:ℝ)+1) * scale n ^ 3 :=
    (measureReal_mono (region_sub _ _)).trans (separation_count hc q n)
  change (∫⁻ t in Icc 0 T, shellCost k n * dq (Prod.mk t ⁻¹' s)) ≤ _
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hm), ← Measure.prod_apply hm]
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ofReal_measureReal] at hh
  refine (mul_le_mul' (cost_le k n) hh).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := scale_pos n
  field_simp

theorem shell_pointwise (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ q n, dq.real (ballLabels X t q (n+1)) ≤
      D/c * ((n:ℝ)+1) * scale n ^ 2) (k : ℕ) (q : E) (t : ℝ) (n : ℕ) :
    shell X T k q n t ≤ ENNReal.ofReal (16*(D/c) * ((n:ℝ)+1)) := by
  have hm := ENNReal.ofReal_le_ofReal (hs _ (clamp_mem hT t) q n)
  rw [ofReal_measureReal] at hm
  refine (mul_le_mul' (cost_le k n) hm).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := scale_pos n
  field_simp

theorem shell_bound (hr : Regularity X (Icc 0 T)) (hT : 0 < T)
    (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ k q,
    (∫⁻ t in Icc 0 T, (∑' n, shell X T k q n t)^2) ≤ ENNReal.ofReal ((3/5:ℝ)^k) * C := by
  obtain ⟨c,hc₀,hs⟩ := ball_persistence hT hr hc
  refine ⟨_,geometric_finite (16*(D/c)) (16*D),fun k q => ?_⟩
  refine dyadic_square (by positivity) (by positivity) k (shell X T k q)
    (shell_measurable hr hT.le k q) ?_ (shell_pointwise hT.le hs k q) (shell_time hr hT.le hc k q)
  intro n hn t
  rw [shell, shellCost, if_neg (not_le.mpr hn), zero_mul]

end ColdSheet.Three.Weak
