/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Dilation
import ColdSheet.Three.Kernel.ByParts

/-! The rescaled difference is smooth everywhere, including at zero.
The equations on the two punctured copies suffice for integration. -/
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace
namespace ColdSheet.Three.Kernel

theorem scaled_lap (f : Potential) (s : ℝ) (x : E) :
    laplacian (fun z => f (s • z)) x = s^2 * laplacian f (s • x) := by
  have he : fderiv ℝ (fun z => f (s • z)) = s • (fun z => fderiv ℝ f (s • z)) :=
    funext fun _ => fderiv_comp_smul s
  rw [lap_frame, lap_frame, he]
  erw [fderiv_const_smul_field (𝕜 := ℝ) (f := fun z : E => fderiv ℝ f (s • z)) s, Pi.smul_apply,
    fderiv_comp_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, smul_eq_mul, sq, mul_assoc]

theorem cut_compact {s : ℝ} (hs : 0 < s) : HasCompactSupport (cut 1 s U) := by
  have hc : HasCompactSupport U := compact_ball fun _ => U_outside
  exact hc.sub ((hc.comp_smul (inv_ne_zero hs.ne')).smul_left (f := fun _ => (s⁻¹)^1))

theorem cut_zero {s : ℝ} (hs : 0 < s) : cut 1 s U =ᶠ[𝓝 0] (fun _ => 0) := by
  have h : ∀ᶠ z in 𝓝 (0:E), ‖z‖ < 1/8 :=
    by filter_upwards [ball_mem_nhds (0:E) (show (0:ℝ) < 1/8 by norm_num)] with z hz
       exact mem_ball_zero_iff.mp hz
  have ht : Tendsto (fun z : E => s⁻¹ • z) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using
      (show ContinuousAt (fun z : E => s⁻¹ • z) 0 by fun_prop).tendsto
  filter_upwards [h, ht.eventually h] with z hz hsz
  rw [cut, Pi.sub_apply, Pi.smul_apply, U_inside hz, U_inside hsz, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), pow_one, smul_eq_mul,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  field_simp
  ring

theorem cut_smooth_at {s : ℝ} (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : E => U (s⁻¹ • z)) x :=
  (U_smooth (smul_ne_zero (inv_ne_zero hs.ne') hx)).comp x
    (show ContDiffAt ℝ ∞ (fun z : E => s⁻¹ • z) x by fun_prop)

theorem cut_smooth {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (cut 1 s U) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (cut_zero hs)
  exact (U_smooth hx).sub ((cut_smooth_at hs hx).const_smul ((s⁻¹)^1))

theorem cut_lap {s : ℝ} (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    laplacian (cut 1 s U) x = cut 3 s R x := by
  have hu : ContDiffAt ℝ 2 U x := contDiffAt_infty.mp (U_smooth hx) 2
  have hv : ContDiffAt ℝ 2 (fun z : E => U (s⁻¹ • z)) x :=
    contDiffAt_infty.mp (cut_smooth_at hs hx) 2
  have hw : ContDiffAt ℝ 2 ((s⁻¹)^1 • (fun z : E => U (s⁻¹ • z))) x :=
    hv.const_smul ((s⁻¹)^1)
  rw [cut, hu.laplacian_sub hw, laplacian_smul _ hv,
    scaled_lap, U_laplacian hx, U_laplacian (smul_ne_zero (inv_ne_zero hs.ne') hx),
    cut, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem cut_gradient {s : ℝ} (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    -gradient (cut 1 s U) x = cut 2 s W x := by
  have hu := (U_smooth hx).differentiableAt (by simp)
  have hv := (cut_smooth_at hs hx).differentiableAt (by simp)
  rw [cut, cut, Pi.sub_apply, Pi.smul_apply, W_gradient hx,
    W_gradient (smul_ne_zero (inv_ne_zero hs.ne') hx)]
  unfold gradient
  rw [fderiv_sub hu (hv.const_smul _), fderiv_const_smul_field,
    Pi.smul_apply, fderiv_comp_smul, map_sub, map_smul, map_smul, smul_smul,
    pow_one, sq, smul_neg, neg_sub, neg_sub_neg]

theorem cut_green {s : ℝ} (hs : 0 < s) {ψ : Potential} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, cut 1 s U x * laplacian ψ x) = (∫ x, cut 3 s R x * ψ x) ∧
    (∫ x, ⟪cut 2 s W x, gradient ψ x⟫) = ∫ x, cut 3 s R x * ψ x := by
  have hn : ∀ᵐ x : E, x ≠ 0 := by rw [ae_iff]; simp
  have hv : (∫ x, laplacian (cut 1 s U) x * ψ x) = ∫ x, cut 3 s R x * ψ x := by
    exact integral_congr_ae (hn.mono fun x hx => by dsimp only; rw [cut_lap hs hx])
  have hw : (∫ x, ⟪-gradient (cut 1 s U) x, gradient ψ x⟫) =
      ∫ x, ⟪cut 2 s W x, gradient ψ x⟫ := by
    exact integral_congr_ae (hn.mono fun x hx => by dsimp only; rw [cut_gradient hs hx])
  rw [← hv, ← hw]
  exact compact_green (cut_compact hs) (cut_smooth hs) hψ

end ColdSheet.Three.Kernel
