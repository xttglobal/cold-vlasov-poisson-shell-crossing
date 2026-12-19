/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.ForceHolder

/-! # Powers of the remaining time

Take a single small spatial exponent 1/32. Stretching costs 3/8,
the inverse costs 7/4, and the Hölder estimate costs 817/256.
The latter lies below the exponent 16/5 available from the barrier. -/
noncomputable section
open Real Set
namespace ColdSheet.Three.BeforeTime
variable {τ T l M c B C D a : ℝ}

lemma compare_power (hτ : 0 < τ) (hT : τ ≤ T) {a b : ℝ} (h : a ≤ b) :
    τ^b ≤ T^(b-a) * τ^a := by
  have hh := mul_le_mul_of_nonneg_right (rpow_le_rpow hτ.le hT (sub_nonneg.mpr h))
    (rpow_nonneg hτ.le a)
  rwa [← rpow_add hτ,sub_add_cancel] at hh

lemma cost_scale (hτ : 0 < τ) (hc : 0 < c) (hD : 0 < D) (hM : 0 < M) (C : ℝ) :
    densityCost C D (M*τ^(-(3:ℝ)/8)) (c*τ) (1/32) =
    densityCost C D M c (1/32) * τ^(-(359:ℝ)/128) := by
  have h₂ : (M*τ^(-(3:ℝ)/8))^2 = M^2*τ^(-(3:ℝ)/4) := by
    rw [mul_pow, sq (τ ^ _),← rpow_add hτ]
    norm_num
  have h₁ : D * (M * τ ^ (-(3:ℝ)/8)) ^ 2 / (c*τ) = (D*M^2/c)*τ^(-(7:ℝ)/4) := by
    rw [h₂,show -(7:ℝ)/4 = -3/4-1 by norm_num,rpow_sub_one hτ.ne']
    ring
  have he : C * (M * τ ^ (-(3:ℝ)/8)) ^ 2 / (c*τ)^2 = (C*M^2/c^2)*τ^(-(11:ℝ)/4) := by
    rw [h₂,show -(11:ℝ)/4 = -3/4-1-1 by norm_num,rpow_sub_one hτ.ne',rpow_sub_one hτ.ne']
    ring
  rw [densityCost,densityCost,h₁,he,mul_rpow (by positivity) (by positivity),
    ← rpow_mul hτ.le, mul_mul_mul_comm,← rpow_add hτ]
  norm_num

lemma cost_tangent (hτ : 0 < τ) (hM : 0 < M) (a B : ℝ) :
    B*(a*τ^(-(359:ℝ)/128))*(M*τ^(-(3:ℝ)/8))^((1:ℝ)/32)*(M*τ^(-(3:ℝ)/8)) =
      B*a*M^((1:ℝ)/32)*M*τ^(-(817:ℝ)/256) := by
  rw [mul_rpow hM.le (rpow_nonneg hτ.le _),← rpow_mul hτ.le,
    show -(817:ℝ)/256 = -359/128 + (-3/8)*(1/32) + -3/8 by norm_num,
    rpow_add hτ, rpow_add hτ]
  ring

def logBudget (a c : ℝ) := 1 + |log (a*c)|
def logScale (a c τ l : ℝ) := |log (a*c)| + (4+l)*τ^(-(3:ℝ)/5)

lemma log_fit (hτ : 0 < τ) (ha : 0 < a) (hc : 0 < c) (l : ℝ) :
    a * τ^(-(359:ℝ)/128) * exp (l*τ^(-(3:ℝ)/5)) ≤ (c*τ)⁻¹ * exp (logScale a c τ l) := by
  rw [le_inv_mul_iff₀ (mul_pos hc hτ),← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_mul ha.ne' (by positivity),log_rpow hτ]
  have hl := log_le_sub_one_of_pos (rpow_pos_of_pos hτ (-(3:ℝ)/5))
  rw [log_rpow hτ] at hl
  have he := le_abs_self (log (a*c))
  rw [log_mul ha.ne' hc.ne'] at he
  rw [logScale,log_mul ha.ne' hc.ne']
  linarith only [hl,he,rpow_pos_of_pos hτ (-(3:ℝ)/5)]

lemma log_scale_bound (hτ : 0 < τ) (hT : τ ≤ T) (hl : 1 ≤ l) (a c : ℝ) :
    1+logScale a c τ l ≤ (logBudget a c*T^((3:ℝ)/5)+5)*l*τ^(-(3:ℝ)/5) := by
  have h0 := compare_power hτ hT (show -(3:ℝ)/5 ≤ 0 by norm_num)
  rw [rpow_zero,show (0:ℝ) - (-3/5) = 3/5 by norm_num] at h0
  have hp := hτ.trans_le hT
  have hh := mul_le_mul_of_nonneg_left h0 (show 0 ≤ logBudget a c by
    unfold logBudget; positivity)
  have h₁ := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (logBudget a c*T^((3:ℝ)/5))*τ^(-(3:ℝ)/5) by unfold logBudget; positivity)
  have h₂ := mul_le_mul_of_nonneg_right hl (rpow_nonneg hτ.le (-(3:ℝ)/5))
  unfold logBudget at *
  unfold logScale
  linarith only [hh,h₁,h₂]

end ColdSheet.Three.BeforeTime
