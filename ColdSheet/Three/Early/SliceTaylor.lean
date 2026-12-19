/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.SliceReflection
import ColdSheet.Three.Before.Compact

/-! # Taylor remainder of a diametrically opposite pair of labels -/
noncomputable section
open Set MeasureTheory Metric
namespace ColdSheet.Three.Early
open Geometry

variable {Y : Field} {Q β : ℝ}

lemma slice_taylor (hy : Differentiable ℝ Y) (hQ : 0 ≤ Q) (hβ : 0 ≤ β)
    (hA : HolderBound (fderiv ℝ Y) β Q) (y v : E) :
    ‖Y (y+v) - Y y - fderiv ℝ Y y v‖ ≤ Q * ‖v‖ ^ β * ‖v‖ := by
  let L := fderiv ℝ Y y
  have hd (x : E) : HasFDerivAt (Y-⇑L) (fderiv ℝ Y x - L) x :=
    (hy x).hasFDerivAt.sub L.hasFDerivAt
  have hb (x) (hx : x ∈ closedBall y ‖v‖) : ‖fderiv ℝ Y x - L‖ ≤ Q * ‖v‖ ^ β := by
    rw [mem_closedBall,dist_eq_norm] at hx
    exact (hA x y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (td_nonneg x y) ((td_le_norm_sub _ _).trans hx) hβ) hQ)
  have h := (convex_closedBall y ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hd x).hasFDerivWithinAt) hb (mem_closedBall_self (norm_nonneg _))
    (show y+v ∈ closedBall y ‖v‖ by simp [mem_closedBall,dist_eq_norm])
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,← map_sub,add_sub_cancel_left] at h
  exact h

lemma neg_proj (x : E) : proj (-x) = -proj x := by rw [← zero_sub,proj_sub,proj_zero,zero_sub]

lemma reflected_taylor (hl : Lift Y) (hy : Differentiable ℝ Y)
    (hQ : 0 ≤ Q) (hβ : 0 ≤ β) (hA : HolderBound (fderiv ℝ Y) β Q) (x y v : E) :
    td (x-Y (y+v)) (-(x-Y (y-v))) ≤
      2 * td x (Y y) + 2 * Q * (td v 0 * td v 0 ^ β) := by
  obtain ⟨u,hu,hd⟩ := nearest v 0
  rw [sub_zero] at hd
  obtain ⟨z,hz,hz'⟩ := nearest x (Y y)
  have he : td (x-Y (y+v)) (-(x-Y (y-v))) = td (z-Y (y+u)) (-(z-Y (y-u))) := by
    have hp := hl.proj_eq (show proj (y+u) = proj (y+v) by rw [proj_add,proj_add,hu])
    have hm := hl.proj_eq (show proj (y-u) = proj (y-v) by rw [proj_sub,proj_sub,hu])
    simp only [td,neg_proj,proj_sub,hp,hm,hz]
  let r := fun a => Y (y+a) - Y y - fderiv ℝ Y y a
  have he' : (z-Y (y+u)) - -(z-Y (y-u)) = ((z-Y y)+(z-Y y)) - (r u + r (-u)) := by
    simp only [r,map_neg,sub_eq_add_neg]
    abel
  have hp := slice_taylor hy hQ hβ hA y u
  have hm := slice_taylor hy hQ hβ hA y (-u)
  rw [norm_neg] at hm
  rw [he]
  refine (td_le_norm_sub _ _).trans ?_
  rw [he']
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _)
    ((norm_add_le _ _).trans (add_le_add hp hm))).trans_eq ?_)
  rw [hz',hd]
  ring

end ColdSheet.Three.Early
