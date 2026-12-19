/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.LinearSoft
import ColdSheet.Three.Limit.CountForce
import ColdSheet.Three.Stability.Initial
import ColdSheet.Three.Early.Log

/-! # First variation on a compact pre-crossing interval -/
noncomputable section
open Set Metric
namespace ColdSheet.Three.Early
open Geometry
variable {ε k C D d M : ℝ} {K : Field} {x y : E}

lemma segment (hk : k ∈ Ioc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) (he : 0 < ε)
    (hl : 2*k*d ≤ td x 0) (hDn : 0 ≤ D) (hD : D ≤ k) (hy : ‖y-x‖ ≤ D*d)
    (hK : Differentiable ℝ K) (hK' : Differentiable ℝ (fderiv ℝ K))
    (hb : ScaleBounds (fderiv ℝ K) ε C) (hC : 0 < C) :
    ‖K y - K x‖ ≤ C/k^3 * D * (1/(ε+d)^3) ∧
    ‖fderiv ℝ K y‖ ≤ C/k^3 * (1/(ε+d)^3) ∧
    ‖fderiv ℝ K y - fderiv ℝ K x‖ ≤ C/k^4 * D * (1/(ε+d)^3) := by
  have hr := mul_pos hk.1 (add_pos_of_pos_of_nonneg he hd.1)
  have hr' := mul_nonneg hk.1.le hd.1
  have hy' : y ∈ closedBall x (k*d) :=
    mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy.trans (mul_le_mul_of_nonneg_right hD hd.1))
  have ht (w) (hw : w ∈ closedBall x (k*d)) : k*(ε+d) ≤ ε+td w 0 := by
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
    linarith only [td_triangle x w 0,hl,(td_le_norm_sub x w).trans hw,
      mul_le_of_le_one_left he.le hk.2]
  have h₁ (w) (hw : w ∈ closedBall x (k*d)) := (hb w _ hr (ht w hw)).1
  have h₂ (w) (hw : w ∈ closedBall x (k*d)) := (hb w _ hr (ht w hw)).2
  have hp := hk.1
  have hεd := add_pos_of_pos_of_nonneg he hd.1
  refine ⟨?_,(h₁ y hy').trans_eq ?_,?_⟩
  · refine ((convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hK z) h₁ (mem_closedBall_self hr') hy').trans ?_
    exact (mul_le_mul_of_nonneg_left
      (hy.trans (mul_le_of_le_one_right hDn hd.2)) (by positivity)).trans_eq (by
        rw [mul_pow]; field_simp)
  · rw [mul_pow]; field_simp
  · refine ((convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hK' z) h₂ (mem_closedBall_self hr') hy').trans ?_
    refine (mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left he.le) hDn)) (by positivity)).trans_eq ?_
    rw [mul_pow]
    field_simp

lemma compose_change {P Q A B : Mat} {a b : ℝ} (hQ : ‖Q‖ ≤ a) (hpq : ‖Q-P‖ ≤ b)
    (hA : ‖A‖ ≤ M) (hD : ‖B-A‖ ≤ D) :
    ‖Q.comp B - P.comp A‖ ≤ a*D + b*M := by
  have he : Q.comp B - P.comp A = Q.comp (B-A) + (Q-P).comp A := by
    ext v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hQ hD (norm_nonneg _) ((norm_nonneg _).trans hQ)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hpq hA (norm_nonneg _) ((norm_nonneg _).trans hpq))))

end ColdSheet.Three.Early
