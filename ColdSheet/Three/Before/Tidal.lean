/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Flow
import ColdSheet.Three.Before.Density
import ColdSheet.Three.Before.Lines
import ColdSheet.Three.Before.Convolution

/-! # Symmetric tidal tensor and the Poisson trace on the torus -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Matrix
namespace ColdSheet.Three
variable {Γ r : Potential} {K Y : Field}

/-- Unlike the singular K, the density can be differentiated under the integral.
Integration by parts gives a symmetric Hessian in the resulting formula. -/
theorem convolution_symmetric (hg : IsGreen Γ K) (hr : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (x : E) : (coords (fderiv ℝ (convolution K r) x))ᵀ =
      coords (fderiv ℝ (convolution K r) x) := by
  let ψ := fun (i : Fin 3) (z : E) => fderiv ℝ r (x-z) (axes i)
  have hp (i : Fin 3) : Periodic3 (ψ i) :=
    fun p q h => congrArg (fun l : E →L[ℝ] ℝ => l (axes i))
      (hr.derivative (x-p) (x-q) (by rw [proj_sub,proj_sub,h]))
  have hdc : ContDiff ℝ ∞ (fderiv ℝ r) := hc.fderiv_right (by simp)
  have hc' (i : Fin 3) : ContDiff ℝ ∞ (ψ i) :=
    (hdc.comp (contDiff_const.sub contDiff_id)).clm_apply contDiff_const
  have hd (i j : Fin 3) (z : E) : fderiv ℝ (ψ i) z (axes j) =
      -fderiv ℝ (fderiv ℝ r) (x-z) (axes j) (axes i) := by
    have h := (hdc.differentiable (by simp) (x-z)).hasFDerivAt.comp
      (f := fun w => x-w) z ((hasFDerivAt_id z).const_sub x)
    have he : fderiv ℝ (ψ i) z = _ := (h.clm_apply (hasFDerivAt_const (axes i) z)).fderiv
    rw [he]
    simp
  ext i j
  rw [Matrix.transpose_apply,(derivativeKernel_entry hg hr hc x j i).2,
    (derivativeKernel_entry hg hr hc x i j).2]
  refine (hg.ibp (hp i) (hc' i) j).trans (Eq.trans ?_ (hg.ibp (hp j) (hc' j) i).symm)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hs : fderiv ℝ (fderiv ℝ r) (x-z) (axes j) (axes i) =
      fderiv ℝ (fderiv ℝ r) (x-z) (axes i) (axes j) :=
    (contDiffAt_infty.mp hc.contDiffAt 2).isSymmSndFDerivAt (by simp) _ _
  simp only [hd,hs]

theorem force_convolution (hg : IsGreen Γ K) (hl : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hp : ∀ q, 0 < jac Y q) (hb : Function.Bijective Y) :
    F K Y = (convolution K (rho Y)) ∘ Y := by
  funext q
  let g := fun z => K (Y q-z)
  have hgp : Periodic3 g := fun p r h => hg.2.1 _ _ (by rw [proj_sub,proj_sub,h])
  have hgm : Measurable g := hg.measurable.comp (measurable_const.sub measurable_id)
  have hsp : Periodic3 (fun z => rho Y z • g z) := by
    intro p r h
    dsimp only
    rw [hl.rho_periodic hb p r h,hgp p r h]
  have hsm := (rho_smooth hc hp hb).continuous.measurable.smul hgm
  refine (integral_rho hl (hc.differentiable (by simp)) hb hp hgp).trans ?_
  rw [← integral_sub_dq hsp hsm (Y q)]
  simp only [g,sub_sub_cancel,Function.comp_apply,convolution]

/-- The trace and symmetry needed for the label ODE follow from the Green
function hypotheses alone. -/
theorem tidalIdentity (hg : IsGreen Γ K) : TidalIdentity K := by
  intro Y hl hc hp q
  have hb := hl.bijective hc hp
  have hr := hl.rho_periodic hb
  have hd := rho_smooth hc hp hb
  refine ⟨-coords (fderiv ℝ (convolution K (rho Y)) (Y q)), ?_, ?_, ?_⟩
  · rw [Matrix.transpose_neg,convolution_symmetric hg hr hd]
  · rw [Matrix.trace_neg,convolution_trace hg hr hd,rho_mass hl (hc.differentiable (by simp)) hb hp,
      rho_image hb,neg_sub,one_div]
    rfl
  · have h := (convolution_hasFDeriv hg hr hd (Y q)).differentiableAt
    rw [force_convolution hg hl hc hp hb, fderiv_comp q h (hc.differentiable (by simp) q),
      coords_comp,neg_mul,neg_neg]

end ColdSheet.Three
