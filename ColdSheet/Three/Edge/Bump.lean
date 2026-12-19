/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.SoftTensor
import ColdSheet.Three.Geometry.Distance

/-! The radial mollifier is a function of the quotient distance alone. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Kernel

variable {χ : Potential}

lemma mollifier_lip (hχ : Mollifier χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, |χ x - χ y| ≤ C * ‖x-y‖ := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (hχ.1.continuous_fderiv (by simp)).continuousOn
  have hb (z : E) : ‖fderiv ℝ χ z‖ ≤ max D 1 := by
    rcases le_or_gt ‖z‖ 1 with h|h
    · exact (hD z (mem_closedBall_zero_iff.mpr h)).trans (le_max_left _ _)
    have he : χ =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with x hx
      exact hχ.2.2.2.1 x hx
    rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
    exact zero_le_one.trans (le_max_right _ _)
  refine ⟨max D 1,lt_max_of_lt_right one_pos,fun x y => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hχ.1.differentiable (by simp) z) (fun z _ => hb z) (mem_univ y) (mem_univ x)

lemma radial_bump (hχ : Mollifier χ) {ε : ℝ} (he : 0 < ε) (x : E) :
    bump χ ε x = (ε^3)⁻¹ * χ ((td x 0 / ε) • axes 0) := by
  unfold bump per scaled
  apply congrArg ((ε^3)⁻¹ * ·)
  apply hχ.2.2.1
  rw [norm_smul,norm_smul,axes.norm_eq_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr he),abs_of_nonneg (div_nonneg (td_nonneg _ _) he.le),
    center_norm,inv_mul_eq_div]

lemma bump_lip (hχ : Mollifier χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioo (0:ℝ) (1/4), ∀ x y,
      |bump χ ε x - bump χ ε y| ≤ C/ε^4 * td x y := by
  obtain ⟨C,hC,h⟩ := mollifier_lip hχ
  refine ⟨C,hC,fun ε he x y => ?_⟩
  have hep := he.1
  have hd : |td x 0 - td y 0| ≤ td x y := by
    have h₁ := td_triangle x y 0
    have h₂ := td_triangle y x 0
    rw [td_comm y x] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  rw [radial_bump hχ hep,radial_bump hχ hep,← mul_sub,abs_mul,
    abs_of_pos (show 0 < (ε^3)⁻¹ by positivity)]
  refine (mul_le_mul_of_nonneg_left (h _ _) (by positivity : 0 ≤ (ε^3)⁻¹)).trans ?_
  rw [← sub_smul, norm_smul, axes.norm_eq_one, mul_one, Real.norm_eq_abs,
    ← sub_div, abs_div, abs_of_pos hep]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hd hep.le) hC.le) (by positivity : 0 ≤ (ε^3)⁻¹)).trans_eq ?_
  field_simp

end ColdSheet.Three.Geometry
