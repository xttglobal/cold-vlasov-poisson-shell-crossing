/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Periodic
import ColdSheet.Three.Before.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! On the torus, derivatives of a periodic function are bounded by its next
derivative. This uses cancellation over the three unit coordinate segments. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ColdSheet.Three.Kernel

abbrev frame := EuclideanSpace.basisFun (Fin 3) ℝ

theorem frame_period (i : Fin 3) : proj (frame i) = 0 := by
  funext j
  by_cases he : j = i
  · subst j
    simp [proj, frame, AddCircle.coe_period]
  simp [proj, frame, he]

theorem norm_le_from_frame {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E →L[ℝ] V) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖A (frame i)‖ ≤ C) : ‖A‖ ≤ 3 * C := by
  refine A.opNorm_le_bound (mul_nonneg (by norm_num) hC) fun v => ?_
  have hv : (∑ i, v i • frame i) = v := frame.sum_repr v
  calc
    ‖A v‖ = ‖∑ i, v i • A (frame i)‖ := by
      have he := congrArg A hv
      simp only [map_sum, map_smul] at he
      rw [he]
    _ ≤ ∑ _ : Fin 3, ‖v‖ * C := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (ha i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem periodic_gradient {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) (x : E) :
    ‖fderiv ℝ f x‖ ≤ 3 * C := by
  apply norm_le_from_frame _ hC
  intro i
  have hu (y : E) (hy : y ∈ closedBall x 1) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C := by
    have hd : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    have hl := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => hb z) (mem_univ x) (mem_univ y)
    have hv : ‖y-x‖ ≤ 1 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hy
    exact hl.trans (mul_le_of_le_one_right hC hv)
  have hi : x + frame i ∈ closedBall x 1 := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, frame.norm_eq_one]
  have hs := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by simp) z) hu (mem_closedBall_self zero_le_one) hi
  have he : f (x + frame i) = f x := hp _ _ (by rw [proj_add, frame_period, add_zero])
  simpa only [he, sub_self, zero_sub, norm_neg, add_sub_cancel_left, frame.norm_eq_one, mul_one] using hs

theorem periodic_diff_bound {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖iteratedFDeriv ℝ 1 f z‖ ≤ C) (x : E) :
    ‖f x - f 0‖ ≤ C := by
  obtain ⟨y,hy,he⟩ := centered_rep x
  have hny : ‖y‖ ≤ 1 := (show td y 0 = ‖y‖ from hy).symm.le.trans (td_le_one _ _)
  have hu (z : E) : ‖fderiv ℝ f z‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_one] using hb z
  have hl := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => hu z) (mem_univ 0) (mem_univ y)
  rw [hp y x he, sub_zero] at hl
  exact hl.trans (mul_le_of_le_one_right hC hny)

theorem lower_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
    (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f) {C : ℝ} (hC : 0 ≤ C)
    {j : ℕ} (hb : ∀ z, ‖iteratedFDeriv ℝ (j+2) f z‖ ≤ C) (x : E) :
    ‖iteratedFDeriv ℝ (j+1) f x‖ ≤ 3 * C := by
  induction j generalizing V with
  | zero =>
    rw [Nat.zero_add, norm_iteratedFDeriv_one]
    apply periodic_gradient hp hf hC
    intro z
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb z
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    refine ih hp.derivative (hf.fderiv_right (by simp)) ?_
    intro z
    rw [norm_iteratedFDeriv_fderiv]
    exact hb z

end ColdSheet.Three.Kernel
