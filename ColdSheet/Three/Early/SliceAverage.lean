/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.ConvolutionLog
import Mathlib.MeasureTheory.Integral.Prod

/-! # Average first on an affine slice, then over its translates -/
noncomputable section
open Set MeasureTheory Function Filter
namespace ColdSheet.Three.Early

theorem slice_average {f : Field} (hc : Continuous f) (hp : Periodic3 f)
    (P : Mat) (hP : ∀ x y, proj x = proj y → proj (P x) = proj (P y))
    {G : ℝ} (h : ∀ p, ∃ c : E, ‖∫ z, f (p + P c + P z) ∂dq‖ ≤ G) :
    ‖∫ z, f z ∂dq‖ ≤ G := by
  let g := fun p z => f (p + P z)
  have hgi : Integrable (uncurry g) (dq.prod dq) := by
    have hm : Continuous (uncurry g) := hc.comp (continuous_fst.add (P.continuous.comp continuous_snd))
    obtain ⟨B,hB⟩ := hp.bounded hc
    exact Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun _ => hB _)
  have he (z) : (∫ p, g p z ∂dq) = ∫ p, f p ∂dq :=
    Density.integral_add_vector hp hc.measurable (P z)
  have heq : (∫ p, ∫ z, g p z ∂dq ∂dq) = ∫ p, f p ∂dq := by
    rw [integral_integral_swap hgi]
    simp only [he,integral_const,probReal_univ,one_smul]
  rw [← heq]
  refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ,mul_one])
  refine Eventually.of_forall fun p => ?_
  obtain ⟨c,hc'⟩ := h p
  have hp' : Periodic3 (g p) := fun x y hxy =>
    hp _ _ (by rw [proj_add,proj_add,hP x y hxy])
  have hm : Continuous (g p) := hc.comp (continuous_const.add P.continuous)
  rw [← Density.integral_add_vector hp' hm.measurable c]
  simpa only [g,map_add,← add_assoc,add_right_comm p _ (P c)] using hc'

end ColdSheet.Three.Early
