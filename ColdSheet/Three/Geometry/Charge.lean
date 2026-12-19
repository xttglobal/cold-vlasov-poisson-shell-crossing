/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.GradedIntegral
import ColdSheet.Three.Geometry.IBP

/-! # Paying for the derivative of a Hölder coefficient
Use the variable integration scale at the smaller of the two image
distances. Its gain converts the cutoff difference into a geometric
weight on both sides of the observation scale.
-/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

variable {r d a β ε M B C : ℝ}

lemma gain_scale (hr : 0 < r) (hd : 0 < d) (hba : β ≤ a) (ha : a ≤ 1/2) :
    r^a * min 1 (d/r) ≤ d^a * (min (r/d) (d/r))^β := by
  rcases le_total r d with hl|hl
  · have h₁ := (div_le_one hd).mpr hl
    have h₂ := (one_le_div hr).mpr hl
    rw [min_eq_left h₂,min_eq_left (h₁.trans h₂),mul_one]
    have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hr hd) h₁ hba
    rw [Real.div_rpow hr.le hd.le] at h
    rw [mul_comm (d^a)]
    exact (div_le_iff₀ (by positivity : 0 < d^a)).mp h
  · have h₁ := (div_le_one hr).mpr hl
    have h₂ := (one_le_div hd).mpr hl
    rw [min_eq_right h₁,min_eq_right (h₁.trans h₂)]
    have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hd hr) h₁
      (by linarith only [hba,ha] : β ≤ 1-a)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [Real.rpow_sub (by positivity),Real.rpow_one,Real.div_rpow hd.le hr.le]
    exact le_of_eq (by field_simp)

lemma charge_point {u v : ℝ} (hr : 0 < r) (hd : 0 < d) (hba : β ≤ a) (ha : a ≤ 1/2)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : u ≤ C * min 1 (d/r) / r^3) (hv : v ≤ C * min 1 (d/r) / r^2) :
    B * r^a * u + 2 * B * (1+M) * r^(a-1) * v ≤
      ((1+2*(1+M))*C * B) * d^a * graded β d r := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))) ?_
  rw [Real.rpow_sub hr,Real.rpow_one]
  let A := (1+2*(1+M))*C*B
  calc
    _ = A * (r^a * min 1 (d/r)) / r^3 := by unfold A; ring
    _ ≤ A * (d^a * (min (r/d) (d/r))^β) / r^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (gain_scale hr hd hba ha)
        (by unfold A; positivity)) (by positivity)
    _ = _ := by unfold A graded; ring

lemma charge_ibp {P g h : Potential} {e : E}
    (hp : Periodic3 P) (hP : ContDiff ℝ 1 P)
    (hg : HolderBound g a B) (hgc : Continuous g)
    (hB : 0 ≤ B) (hb : 0 < β) (hba : β ≤ a) (ha : a ≤ 1/2)
    (hε : 0 < ε) (hh : ∀ x, ε ≤ h x) (hc : Continuous h) (hper : Periodic3 h)
    (hM : 0 ≤ M) (hl : ∀ x y, |h x-h y| ≤ M * ‖x-y‖) (he : ‖e‖ = 1)
    (hd : 0 < d) (hC : 0 ≤ C)
    (hder : ∀ x, |fderiv ℝ P x e| ≤ C * min 1 (d/h x) / h x^3)
    (hval : ∀ x, |P x| ≤ C * min 1 (d/h x) / h x^2) :
    |∫ x, g x * fderiv ℝ P x e ∂dq| ≤
      ((1+2*(1+M))*C * B) * d^a * ∫ x, graded β d (h x) ∂dq := by
  have hh' (x) := hε.trans_le (hh x)
  have hco (b : ℝ) : Continuous (fun x => h x ^ b) :=
    hc.rpow_const (fun x => Or.inl (hh' x).ne')
  have h₁ : Continuous (fun x => B * h x ^ a * |fderiv ℝ P x e|) :=
    (continuous_const.mul (hco a)).mul
      (((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs)
  have h₂ : Continuous (fun x => 2 * B * (1+M) * h x ^ (a-1) * |P x|) :=
    (continuous_const.mul (hco (a-1))).mul hP.continuous.abs
  refine (variable_ibp hp hP hg hgc hB (hb.trans_le hba)
    (ha.trans (by norm_num)) hε hh hc hper hM hl he).trans ?_
  rw [← integral_add (integrable_dq_cont h₁) (integrable_dq_cont h₂),← integral_const_mul]
  exact integral_mono (integrable_dq_cont (h₁.add h₂))
    ((graded_integrable hb hd hε hc.measurable hh).const_mul _)
      (fun x => charge_point (hh' x) hd hba ha hM hB hC (hder x) (hval x))

end ColdSheet.Three.Geometry
