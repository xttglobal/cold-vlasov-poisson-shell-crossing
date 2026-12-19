/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Radial

/-! # A quadratic difference estimate away from the pole -/
noncomputable section
open Set Metric ColdSheet.Three.Geometry
open scoped ContDiff
namespace ColdSheet.Three.Density

theorem second_kernel {Γ : Potential} {K : Field} (hg : IsGreen Γ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : E, 2 * ‖h‖ < td z 0 →
      ‖secondDiff K z h‖ ≤ C * ‖h‖^2 / td z 0 ^ 4 := by
  obtain ⟨M,hM,hb⟩ := hg.2.2.2.2.2.2.2.2.2.2 2
  have hd (y) (hy : proj y ≠ 0) :
      ‖fderiv ℝ (fderiv ℝ K) y‖ ≤ M / td y 0 ^ 4 := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb y hy
  refine ⟨32*M,by positivity,?_⟩
  intro z h hh
  have hz : 0 < td z 0 := (mul_nonneg zero_le_two (norm_nonneg _)).trans_lt hh
  have hl {y} (hy : y ∈ closedBall z ‖h‖) : td z 0 / 2 ≤ td y 0 := by
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
    linarith only [td_triangle z y 0,(td_le_norm_sub z y).trans hy,hh]
  have hp {y} (hy : y ∈ closedBall z ‖h‖) : proj y ≠ 0 :=
    fun he => ((half_pos hz).trans_le (hl hy)).ne'
      ((td_zero_iff y 0).mpr (he.trans proj_zero.symm))
  let g := fun y => K y - fderiv ℝ K z y
  have hdg {y} (hy : y ∈ closedBall z ‖h‖) :
      HasFDerivAt g (fderiv ℝ K y - fderiv ℝ K z) y :=
    ((Kernel.smooth_off hg (hp hy)).differentiableAt (by simp)).hasFDerivAt.sub
      (fderiv ℝ K z).hasFDerivAt
  let L := M / (td z 0 / 2)^4
  have hL : 0 ≤ L := by unfold L; positivity
  have hb' (y) (hy : y ∈ closedBall z ‖h‖) : ‖fderiv ℝ g y‖ ≤ L * ‖h‖ := by
    rw [(hdg hy).fderiv]
    refine ((convex_closedBall z ‖h‖).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ K) (C := L)
      (fun w hw => ((Kernel.smooth_off hg (hp hw)).fderiv_right
        (m := ∞) (by simp)).differentiableAt (by simp))
      (fun w hw => (hd w (hp hw)).trans (div_le_div_of_nonneg_left hM.le
        (pow_pos (half_pos hz) _) (pow_le_pow_left₀ (half_pos hz).le (hl hw) _)))
      (mem_closedBall_self (norm_nonneg _)) hy).trans ?_
    rw [mem_closedBall,dist_eq_norm] at hy
    exact mul_le_mul_of_nonneg_left hy hL
  have hstep (y) (hy : ‖y-z‖ = ‖h‖) : ‖g y - g z‖ ≤ L * ‖h‖ * ‖h‖ := by
    have hh' := (convex_closedBall z ‖h‖).norm_image_sub_le_of_norm_fderiv_le
      (fun _ hw => (hdg hw).differentiableAt) hb'
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (by rw [dist_eq_norm,hy]))
    rwa [hy] at hh'
  have he : secondDiff K z h = (g (z+h)-g z) + (g (z-h)-g z) := by
    simp only [g,secondDiff,two_smul,map_add,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (hstep (z+h) (by rw [add_sub_cancel_left]))
    (hstep (z-h) (by rw [sub_right_comm,sub_self,zero_sub,norm_neg]))).trans_eq ?_)
  unfold L
  field_simp
  ring

end ColdSheet.Three.Density
