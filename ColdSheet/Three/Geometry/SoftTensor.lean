/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Split
import ColdSheet.Three.Kernel.Chart
import ColdSheet.Three.Kernel.Average
import ColdSheet.Three.Before.Tidal

/-! # The scalar trace left after tangential cancellation
The only concentrated coefficient in the reconstruction is the
periodised Euclidean mollifier, with mass one.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Matrix Convolution
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Kernel

variable {Γ χ : Potential} {K : Field} {ε : ℝ}

def bump (χ : Potential) (ε : ℝ) := per (scaled χ ε)

lemma scaled_cut (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4)) :
    ∀ z, 1/4 < ‖z‖ → scaled χ ε z = 0 :=
  fun _ hz => scaled_support hε.1 hε.2 hχ (mt mem_closedBall_zero_iff.mp (not_le.mpr hz))

lemma scaled_diff (hχ : Mollifier χ) (ε : ℝ) : ContDiff ℝ ∞ (scaled χ ε) :=
  contDiff_const.mul (hχ.1.comp (show ContDiff ℝ ∞ (fun z : E => ε⁻¹ • z) by fun_prop))

lemma bump_smooth (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4)) :
    ContDiff ℝ ∞ (bump χ ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨y,hy,he⟩ := centered_rep x
  have hc : ContDiff ℝ ∞ (fun z => scaled χ ε (z+(y-x))) :=
    (scaled_diff hχ ε).comp (contDiff_id.add contDiff_const)
  exact hc.contDiffAt.congr_of_eventuallyEq (per_translate (scaled_cut hχ hε) hy he)

lemma bump_mass (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4)) :
    (∫ z, bump χ ε z ∂dq) = 1 := by
  rw [bump,per_integral (scaled_diff hχ ε).continuous.measurable (scaled_cut hχ hε)]
  simp only [scaled,integral_const_mul,Measure.integral_comp_smul_of_nonneg volume χ
    ε⁻¹ (hR := (inv_pos.mpr hε.1).le),finrank_euclideanSpace_fin,smul_eq_mul,hχ.2.2.2.2]
  field_simp [hε.1.ne']

lemma soft_convolution (hg : IsGreen Γ K) (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4)) :
    softened K χ ε = convolution K (bump χ ε) := by
  funext x
  let g (u : E) := scaled χ ε u • K (x-u)
  let f (u : E) := bump χ ε u • K (x-u)
  have hkm : Measurable (fun u => K (x-u)) := hg.measurable.comp (measurable_const.sub measurable_id)
  have hm : Measurable g := (scaled_diff hχ ε).continuous.measurable.smul hkm
  have hfm : Measurable f := (bump_smooth hχ hε).continuous.measurable.smul hkm
  have hfp : Periodic3 f := fun p q hp => congrArg₂ (· • ·)
    (periodic_per (scaled χ ε) p q hp) (hg.2.1 (x-p) (x-q) (by rw [proj_sub,proj_sub,hp]))
  have hcut (u) (hu : 1/4 < ‖u‖) : g u = 0 := by simp only [g,scaled_cut hχ hε u hu,zero_smul]
  have he : per g = f := by
    funext u
    have hk : K (x-center (proj u)) = K (x-u) :=
      hg.2.1 _ _ (by rw [proj_sub,proj_center,proj_sub])
    simp only [per,g,f,bump,hk]
  rw [avg_pos hε.1,avg_eq hε.1,convolution_lsmul]
  change (∫ u, g u) = _
  rw [← per_integral hm hcut,he,← integral_sub_dq hfp hfm x]
  simp only [f,sub_sub_cancel,convolution]

lemma dual_of_coords {D : Mat} (h : (coords D)ᵀ = coords D) : D = dualOp D := by
  have hd : D.toLinearMap = D.toLinearMap.adjoint := by
    apply (LinearMap.toMatrix axes.toBasis axes.toBasis).injective
    rw [LinearMap.toMatrix_adjoint]
    change coords D = (coords D)ᴴ
    rw [show (coords D)ᴴ = (coords D)ᵀ by ext i j; simp,h]
  apply ContinuousLinearMap.ext
  intro x
  exact DFunLike.congr_fun hd x

lemma trace_coords (D : Mat) : tr D = (coords D).trace :=
  LinearMap.trace_eq_matrix_trace ℝ axes.toBasis D.toLinearMap

theorem soft_tensor (hg : IsGreen Γ K) (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    {L : Mat} (hj : jac L = 0 → fderiv ℝ jac L ≠ 0) (x : E) :
    let D := fderiv ℝ (softened K χ ε) x
    D = tangent L (D.comp L) + (1-bump χ ε x) • contact L := by
  have hr : Periodic3 (bump χ ε) := periodic_per _
  have hc := bump_smooth hχ hε
  have ht := convolution_trace hg hr hc x
  rw [bump_mass hχ hε] at ht
  have hs := split_tensor hj (dual_of_coords (convolution_symmetric hg hr hc x))
  rw [trace_coords,ht] at hs
  rw [soft_convolution hg hχ hε]
  exact hs

end ColdSheet.Three.Geometry
