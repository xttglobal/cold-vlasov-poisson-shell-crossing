/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Cut
import ColdSheet.Three.Before.Potential

/-! The compact annulus of the Newton force is a smooth negative gradient.
Its divergence is the difference of two scaled densities. -/
noncomputable section
open Set Real MeasureTheory Filter Laplacian
open scoped ContDiff Topology Matrix
namespace ColdSheet.Three.Scale
open Kernel

def shape : Field := cut 2 (1/2) W

lemma shape_eq : shape = -(u₀ (cut 1 (1/2) U)) := by
  funext x
  by_cases hx : x = 0
  · subst x
    have he := (cut_zero (show (0:ℝ) < 1/2 by norm_num)).fderiv_eq (𝕜 := ℝ)
    rw [Pi.neg_apply,u₀,gradient,he]
    simp [shape,cut,W]
  exact (cut_gradient (by norm_num : (0:ℝ) < 1/2) hx).symm

lemma shape_smooth : ContDiff ℝ ∞ shape := by
  rw [shape_eq]
  exact (u₀_smooth (cut_smooth (by norm_num))).neg

lemma shape_out (x : E) (h : 1/4 < ‖x‖) : shape x = 0 := by
  have h' : 1/4 < ‖((1/2:ℝ)⁻¹) • x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    norm_num
    linarith only [h]
  simp only [shape,cut,Pi.sub_apply,Pi.smul_apply,W_outside h,W_outside h',smul_zero,sub_zero]

lemma shape_odd (x : E) : shape (-x) = -shape x := by
  simp only [shape,cut,Pi.sub_apply,Pi.smul_apply,W_odd,smul_neg]
  abel

lemma coords_scalar (a : ℝ) (L : Mat) : coords (a • L) = a • coords L := by
  ext i j
  simp [coords_apply]

lemma shape_sym (x : E) :
    (coords (fderiv ℝ shape x))ᵀ = coords (fderiv ℝ shape x) := by
  rw [shape_eq,fderiv_neg,←neg_one_smul ℝ,coords_scalar,Matrix.transpose_smul,
    hess_symmetric (cut_smooth (by norm_num))]

lemma shape_trace (x : E) :
    (coords (fderiv ℝ shape x)).trace = -(cut 3 (1/2) R x) := by
  have ha : EqOn (laplacian (cut 1 (1/2) U)) (cut 3 (1/2) R) ({0}ᶜ : Set E) :=
    fun _ hx => cut_lap (by norm_num) hx
  have hb : Continuous (cut 3 (1/2) R) := by
    unfold cut
    have hr := R_smooth.continuous
    fun_prop
  have he := ha.closure (lap_cont (cut_smooth (by norm_num))) hb (dense_compl_singleton 0 x)
  rw [shape_eq,fderiv_neg,←neg_one_smul ℝ,coords_scalar,Matrix.trace_smul,
    trace_hess (cut_smooth (by norm_num)),he,neg_one_smul]

private lemma bounded_d {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} (hf : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ C :=
  (hf.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by simp))

lemma shape_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : E,
    ‖R x‖ ≤ C ∧ ‖fderiv ℝ shape x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ shape) x‖ ≤ C := by
  have hd := shape_smooth.fderiv_right (m := ∞) (by simp)
  have hs := (compact_ball shape_out).fderiv ℝ
  obtain ⟨a,ha⟩ := (compact_ball (fun _ => R_outside)).exists_bound_of_continuous R_smooth.continuous
  obtain ⟨b,hb⟩ := bounded_d (compact_ball shape_out) shape_smooth
  obtain ⟨c,hc⟩ := bounded_d hs hd
  exact ⟨max 1 (max a (max b c)),le_max_left _ _,fun x =>
    ⟨(ha x).trans (by exact le_max_of_le_right (le_max_left _ _)),
      (hb x).trans (by exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      (hc x).trans (by exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩⟩

end ColdSheet.Three.Scale
