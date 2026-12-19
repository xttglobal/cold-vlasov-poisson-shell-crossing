/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Quadrature
import ColdSheet.Three.Geometry.KernelPrimitive

/-! # Differentiating the regularized force without differentiating the singular kernel -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.BeforeTime
open Geometry
variable {G Y : Field} {r : Potential}

lemma vector_mean (hp : Periodic3 G) (hc : ContDiff ℝ ∞ G) (v : E) :
    (∫ z, fderiv ℝ G z v ∂dq) = 0 := by
  have hi : Integrable (fun z => fderiv ℝ G z v) dq :=
    integrable_dq_cont ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
  ext i
  let p : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change p (∫ z, fderiv ℝ G z v ∂dq) = p 0
  rw [← p.integral_comp_comm hi,map_zero]
  have he (z) : p (fderiv ℝ G z v) = fderiv ℝ (p ∘ G) z v := by
    rw [fderiv_comp z p.differentiableAt (hc.differentiable (by simp) _), p.hasFDerivAt.fderiv]
    rfl
  simp_rw [he]
  exact integral_direction_dq (fun x y h => congrArg p (hp x y h)) (p.contDiff.comp hc) v

lemma transfer_deriv (hp : Periodic3 G) (hc : ContDiff ℝ ∞ G)
    (hr : Periodic3 r) (hs : ContDiff ℝ ∞ r) (x w : E) :
    (∫ z, r (x-z) • fderiv ℝ G z w ∂dq) = ∫ z, fderiv ℝ r (x-z) w • G z ∂dq := by
  let g := fun z => r (x-z)
  have hgp : Periodic3 g := fun p q he => hr _ _ (by rw [proj_sub,proj_sub,he])
  have hgc : ContDiff ℝ ∞ g := hs.comp (contDiff_const.sub contDiff_id)
  have hper : Periodic3 (g • G) := fun p q he => by
    exact congrArg₂ (· • ·) (hgp _ _ he) (hp _ _ he)
  have h := vector_mean hper (hgc.smul hc) w
  have he (z) : fderiv ℝ (g • G) z w = r (x-z) • fderiv ℝ G z w -
      fderiv ℝ r (x-z) w • G z := by
    have hd : fderiv ℝ g z = _ := ((hs.differentiable (by simp) _).hasFDerivAt.comp
      (f := fun u => x-u) z ((hasFDerivAt_id z).const_sub x)).fderiv
    rw [fderiv_smul (hgc.differentiable (by simp) _) (hc.differentiable (by simp) _),hd]
    change r (x-z) • fderiv ℝ G z w + fderiv ℝ r (x-z) (-w) • G z = _
    simp only [map_neg,neg_smul,sub_eq_add_neg]
  simp_rw [he] at h
  have h₁ : Integrable (fun z => r (x-z) • fderiv ℝ G z w) dq :=
    integrable_dq_cont (hgc.continuous.smul
      ((hc.continuous_fderiv (by simp)).clm_apply continuous_const))
  have h₂ : Integrable (fun z => fderiv ℝ r (x-z) w • G z) dq :=
    integrable_dq_cont ((((hs.continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const).smul hc.continuous)
  rw [integral_sub h₁ h₂] at h
  exact sub_eq_zero.mp h

def U (Y : Field) (v : E) : Field := fun p => fderiv ℝ Y p v

def raw (G Y : Field) (v p : E) :=
  ∫ u, fderiv ℝ G (Y p-Y u) (U Y v p-U Y v u) ∂dq

lemma raw_transfer (hp : Periodic3 G) (hc : ContDiff ℝ ∞ G)
    (hy : Lift Y) (hs : ContDiff ℝ ∞ Y) (hj : ∀ u, 0 < jac Y u) (v p : E) :
    raw G Y v p = ∫ z, fderiv ℝ (rho Y) (Y p-z) (U Y v p) • G z ∂dq := by
  have hb := hy.bijective hs hj
  have hpc : ContDiff ℝ ∞ (prim G Y p) := (hc.comp (contDiff_const.sub hs)).neg
  have hv := vector_mean (prim_periodic hp hy p) hpc v
  have hder (u) : fderiv ℝ (prim G Y p) u v =
      fderiv ℝ G (Y p-Y u) (U Y v u) := by
    rw [(prim_deriv (hc.of_le (by simp)) (hs.of_le (by simp)) p u).fderiv]
    rfl
  simp_rw [hder] at hv
  have hd := (hc.continuous_fderiv (by simp)).comp ((continuous_const (y := Y p)).sub hs.continuous)
  have hu : Continuous (U Y v) := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun u => fderiv ℝ G (Y p-Y u) (U Y v p)) dq :=
    integrable_dq_cont (hd.clm_apply continuous_const)
  have hi' : Integrable (fun u => fderiv ℝ G (Y p-Y u) (U Y v u)) dq :=
    integrable_dq_cont (hd.clm_apply hu)
  unfold raw
  simp_rw [map_sub]
  rw [integral_sub hi hi',hv,sub_zero]
  let f := fun u => fderiv ℝ G (Y p-u) (U Y v p)
  have hf : Periodic3 f := fun x y h => congrArg (fun D : Mat => D (U Y v p))
    (hp.derivative _ _ (by rw [proj_sub,proj_sub,h]))
  have hper : Periodic3 (fun z => rho Y z • f z) := fun x y h =>
    congrArg₂ (· • ·) (hy.rho_periodic hb _ _ h) (hf _ _ h)
  have hfm : Measurable f := (((hc.continuous_fderiv (by simp)).comp
    (continuous_const.sub continuous_id)).clm_apply continuous_const).measurable
  rw [integral_rho hy (hs.differentiable (by simp)) hb hj hf,
    ← integral_sub_dq hper ((rho_smooth hs hj hb).continuous.measurable.smul hfm) (Y p),
    ← transfer_deriv hp hc (hy.rho_periodic hb) (rho_smooth hs hj hb)]
  simp only [f,sub_sub_cancel]

end ColdSheet.Three.BeforeTime
