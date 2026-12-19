/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Radial
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The flux computation fixes the normalisation, including its sign. -/
noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace
namespace ColdSheet.Three.Kernel

theorem lap_frame (f : Potential) (x : E) :
    laplacian f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (frame i) (frame i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f frame]
  apply Finset.sum_congr rfl
  intro i _
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  rfl

theorem U_second {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (fderiv ℝ U) x v v =
      a ‖x‖ * ⟪v,v⟫ + ((R x - 3 * a ‖x‖) / ‖x‖^2) * (⟪x,v⟫ * ⟪v,x⟫) := by
  have hn := norm_ne_zero_iff.mpr hx
  have ht : fderiv ℝ U =ᶠ[𝓝 x] fun z => a ‖z‖ • innerSL ℝ z := by
    filter_upwards [eventually_ne_nhds hx] with z hz using (U_derivative hz).fderiv
  have hd := (da hn).comp_hasFDerivAt x (norm_derivative hx)
  have hm := hd.smul (innerSL ℝ (E := E)).hasFDerivAt
  rw [ht.fderiv_eq]
  change fderiv ℝ ((a ∘ (norm : E → ℝ)) • ⇑(innerSL ℝ (E := E))) x v v = _
  rw [hm.fderiv]
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, R]
  have hsl (y z : E) : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y z = ⟪y,z⟫ := rfl
  simp only [hsl]
  rw [real_inner_comm v x]
  ring

theorem U_laplacian {x : E} (hx : x ≠ 0) : laplacian U x = R x := by
  rw [lap_frame]
  have hn : ∀ i, ⟪frame i, frame i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, frame.norm_eq_one, one_pow]
  simp_rw [U_second hx, hn, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, frame.sum_inner_mul_inner,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem R_mass : (∫ x, R x) = -1 := by
  have he : (∫ r in Ioi (0 : ℝ), r ^ (3-1 : ℕ) • (deriv b r / r^2)) = -κ := by
    rw [show (3-1 : ℕ) = 2 by norm_num]
    have hh : (∫ r in Ioi (0 : ℝ), r ^ 2 • (deriv b r / r^2)) =
        ∫ r in Ioi (0 : ℝ), deriv b r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [smul_eq_mul, mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hr))]
    rw [hh, b_compact.integral_Ioi_deriv_eq (contDiff_infty.mp b_smooth 1),
      b_inside (by norm_num)]
  unfold R
  rw [integral_fun_norm_addHaar (volume : Measure E) (fun r => deriv b r / r^2),
    finrank_euclideanSpace_fin, he, Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity :
    (0 : ℝ) ≤ Real.pi * 4 / 3), smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, κ]
  field_simp

end ColdSheet.Three.Kernel
