/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Derivative
import ColdSheet.Three.Before.Compact

/-! # Translation invariance of the differentiated force

The source-label derivative integrates to zero. This converts the
derivative of the force into the difference required by the linear
estimate, preserving cancellation at coincident labels. -/
noncomputable section
open Set Function MeasureTheory Filter
open scoped ContDiff
namespace ColdSheet.Three.Early
open Geometry

variable {K Y : Field} {ε C : ℝ}

lemma periodic_derivative_zero (hp : Periodic3 Y) (hs : ContDiff ℝ ∞ Y) (v : E) :
    (∫ p, fderiv ℝ Y p v ∂dq) = 0 := by
  have hi : Integrable (fun p => fderiv ℝ Y p v) dq :=
    integrable_dq_cont ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
  ext i
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ p, fderiv ℝ Y p v ∂dq) = L 0
  rw [← L.integral_comp_comm hi,map_zero]
  have h : Periodic3 (L ∘ Y) := fun p q h => congrArg L (hp p q h)
  refine Eq.trans ?_ (integral_direction_dq h (L.contDiff.comp hs) v)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [fderiv_comp p L.differentiableAt (hs.differentiable (by simp) p),L.fderiv]
  rfl

lemma source_zero (hk : ContDiff ℝ ∞ K) (hp : Periodic3 K)
    (hy : ContDiff ℝ ∞ Y) (hl : Lift Y) (x v : E) :
    (∫ p, fderiv ℝ K (x - Y p) (fderiv ℝ Y p v) ∂dq) = 0 := by
  let g := fun p => x - Y p
  have hg : ContDiff ℝ ∞ g := contDiff_const.sub hy
  have hper : Periodic3 (K ∘ g) := by
    intro p q h
    apply hp
    unfold g
    rw [proj_sub,proj_sub,hl.proj_eq h]
  have hz := periodic_derivative_zero hper (hk.comp hg) v
  have he (p) : fderiv ℝ (K ∘ g) p v = -fderiv ℝ K (x - Y p) (fderiv ℝ Y p v) := by
    have hd : HasFDerivAt g (-fderiv ℝ Y p) p :=
      (hy.differentiable (by simp) p).hasFDerivAt.const_sub x
    rw [fderiv_comp p (hk.differentiable (by simp) _) hd.differentiableAt,hd.fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,map_neg]
  simp_rw [he,integral_neg,neg_eq_zero] at hz
  exact hz

theorem translated_gradient (hk : ContDiff ℝ ∞ K) (hp : Periodic3 K)
    (hk' : Differentiable ℝ (fderiv ℝ K)) (hb : ScaleBounds (fderiv ℝ K) ε C)
    (he : 0 < ε) (hy : ContDiff ℝ ∞ Y) (hl : Lift Y) (q v : E) :
    (∫ p, fderiv ℝ K (Y q - Y p) (fderiv ℝ Y q v - fderiv ℝ Y p v) ∂dq) =
      fderiv ℝ (F K Y) q v := by
  have hc : Continuous (fun p => fderiv ℝ K (Y q - Y p)) :=
    hk'.continuous.comp (continuous_const.sub hy.continuous)
  have hm : Continuous (fun p => fderiv ℝ Y p v) :=
    (hy.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun p => fderiv ℝ K (Y q - Y p) (fderiv ℝ Y q v)) dq :=
    integrable_dq_cont (hc.clm_apply continuous_const)
  have hi' := integrable_dq_cont (hc.clm_apply hm)
  simp_rw [map_sub]
  rw [integral_sub hi hi',source_zero hk hp hy hl,sub_zero,
    force_derivative (hk.differentiable (by simp)) hk' hb he (hy.of_le (by simp))]
  let L : Mat →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  exact (L.integral_comp_comm (derivPair_integrable hk' hy.continuous q))

end ColdSheet.Three.Early
