/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Raw
import ColdSheet.Three.Before.Moment
import ColdSheet.Three.Sheet.Consistency
import ColdSheet.Three.Kernel.Bounds
import ColdSheet.Three.Density.ConvolutionLog

/-! # Convergence of the regularized deformation derivative -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff Topology
namespace ColdSheet.Three.BeforeTime
variable {K Y : Field} {Γ χ : Potential}

theorem raw_limit (hg : IsGreen Γ K) (hχ : Mollifier χ) (hy : Lift Y)
    (hc : ContDiff ℝ ∞ Y) (hj : ∀ u, 0 < jac Y u) (v p : E) :
    Tendsto (fun ε => raw (softened K χ ε) Y v p) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (F K Y) p v)) := by
  have hs := softBounds hg hχ
  have hb := hy.bijective hc hj
  have hr := hy.rho_periodic hb
  have hρ := rho_smooth hc hj hb
  let x := Y p
  let w := U Y v p
  let f := fun z => fderiv ℝ (rho Y) (x-z) w
  have hfc : Continuous f := ((hρ.continuous_fderiv (by simp)).comp
    (continuous_const.sub continuous_id)).clm_apply continuous_const
  have hfp : Periodic3 f := fun a b he => congrArg (fun L : E →L[ℝ] ℝ => L w)
    (hr.derivative _ _ (by rw [proj_sub,proj_sub,he]))
  obtain ⟨D,hD⟩ := hfp.bounded hfc
  have hD' := (norm_nonneg _).trans (hD 0)
  obtain ⟨C,hC,hbound⟩ := Sheet.softened_majorant hg hχ hs
  let g := fun z => D * (C * (td z 0 ^ 2)⁻¹)
  have hi : Integrable g dq := by
    have hi' := (negative_moment (a := -2) (by norm_num)).1
    simp_rw [show ∀ z : E, td z 0 ^ (-(2:ℝ)) = (td z 0 ^ 2)⁻¹ from fun z => by
      rw [rpow_neg (td_nonneg _ _),rpow_two]] at hi'
    exact (hi'.const_mul C).const_mul D
  have he : (fun ε => raw (softened K χ ε) Y v p) =ᶠ[𝓝[>] 0]
      fun ε => ∫ z, f z • softened K χ ε z ∂dq := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact raw_transfer (Geometry.softened_periodic hg.2.1 χ ε) (hs.1 _ hε) hy hc hj v p
  rw [force_convolution hg hy hc hj hb,fderiv_comp p
    (convolution_hasFDeriv hg hr hρ _).differentiableAt (hc.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,Density.convolution_direction hg hr hρ]
  refine Tendsto.congr' he.symm ?_
  change Tendsto _ _ (𝓝 (∫ z, f z • K z ∂dq))
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hi
    (Eventually.of_forall fun z => tendsto_const_nhds.smul (Sheet.softened_converges hg hχ z))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hfc.smul (hs.1 _ hε).continuous).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with ε hε
    exact Eventually.of_forall fun z => by
      rw [norm_smul]
      exact mul_le_mul (hD z) (hbound ε hε z) (norm_nonneg _) hD'

end ColdSheet.Three.BeforeTime
