/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Term

/-! # The intermediate separation used for comparing velocities -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry
variable {d r a b : ℝ}

def midGap (d r : ℝ) := d^(2/3:ℝ)*r^(1/3:ℝ)

lemma midGap_eq (hd : 0 < d) (hr : 0 < r) :
    midGap d r = r * (d/r)^(2/3:ℝ) := by
  rw [midGap,Real.div_rpow hd.le hr.le,← mul_div_assoc,eq_div_iff (by positivity)]
  rw [mul_assoc,← Real.rpow_add hr,show (1/3:ℝ)+2/3 = 1 by norm_num, Real.rpow_one,mul_comm]

lemma midGap_range (hd : 0 < d) (hdr : d ≤ r) : midGap d r ∈ Icc d r := by
  have hr := hd.trans_le hdr
  rw [midGap_eq hd hr]
  have hl := (div_le_one hr).mpr hdr
  refine ⟨?_,mul_le_of_le_one_right hr.le (Real.rpow_le_one (by positivity) hl (by norm_num))⟩
  convert mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos hd hr) hl
    (by norm_num : (2/3:ℝ) ≤ 1)) hr.le using 1
  rw [Real.rpow_one,mul_div_cancel₀ _ hr.ne']

lemma midGap_holder (hd : 0 < d) (hdr : d ≤ r) (hr1 : r ≤ 1)
    (hba : b ≤ a) (ha : b ≤ 1/4) :
    d^(1-b)*r^a ≤ midGap d r := by
  have hr := hd.trans_le hdr
  have h2 := Real.rpow_le_rpow_of_exponent_ge (div_pos hd hr) ((div_le_one hr).mpr hdr)
    (by linarith only [ha] : (2/3:ℝ) ≤ 1-b)
  rw [midGap_eq hd hr]
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 hr.le)
  rw [Real.div_rpow hd.le hr.le,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_assoc,← Real.rpow_add hr,mul_comm r]
  have hq := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith only [hba] : (1:ℝ) ≤ a+(1-b))
  rw [Real.rpow_one] at hq
  exact mul_le_mul_of_nonneg_left hq (by positivity)

lemma speed_interpolate {x L A : ℝ} (hd : 0 < d) (hdr : d ≤ r) (hr1 : r ≤ 1)
    (hL : 0 < L) (hA : 0 < A) (hx : 0 ≤ x) (h₁ : x ≤ 2*L*r)
    (h₂ : x ≤ A * midGap d r * (1-Real.log (midGap d r))^2) :
    x ≤ (2*L+A)*r*(d/r)^(1/3:ℝ)*(1-Real.log d) := by
  have hr := hd.trans_le hdr
  have hj := midGap_range hd hdr
  have hp := hd.trans_le hj.1
  have hl := Real.log_nonpos hp.le (hj.2.trans hr1)
  have hl' := Real.log_le_log hd hj.1
  have hn : 0 ≤ 1 - Real.log d := by linarith only [hl,hl']
  have hb := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith only [hl]) (sub_le_sub_left hl' 1) 2) (by positivity))
  have hc : 2*L*A ≤ (2*L+A)^2 := by nlinarith [sq_nonneg (2*L),sq_nonneg A]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq x]
  refine (mul_le_mul h₁ hb hx (by positivity)).trans ?_
  rw [midGap_eq hd hr,mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ d/r),
    show (1/3:ℝ)*(↑(2:ℕ):ℝ) = 2/3 by norm_num]
  convert mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ r^2 * (d/r)^(2/3:ℝ) * (1-Real.log d)^2) using 1 <;> ring

end ColdSheet.Three.Geometry
