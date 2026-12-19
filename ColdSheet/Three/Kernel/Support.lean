/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Chart
import ColdSheet.Three.Kernel.Flux

/-! The compact radial functions are integrable across the pole. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

theorem compact_ball {V : Type} [Zero V] {f : E → V} (hf : ∀ x, 1/4 < ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨_, isCompact_closedBall (0 : E) (1/4), fun x hx => hf x ?_⟩
  exact lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)

theorem U_measurable : Measurable U := by
  unfold U u
  exact (measurable_const.mul (cutoff.continuous.measurable.comp measurable_norm)).div
    measurable_norm

theorem W_measurable : Measurable W := by
  unfold W a
  exact (((b_smooth.continuous.measurable.comp measurable_norm).div
    (measurable_norm.pow_const 3)).neg).smul measurable_id

theorem R_integrable : Integrable R :=
  R_smooth.continuous.integrable_of_hasCompactSupport (compact_ball (fun _ => R_outside))

theorem U_integrable : Integrable U := by
  have hc : HasCompactSupport U := compact_ball fun _ => U_outside
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport U)).mp
  refine LocallyIntegrable.integrableOn_isCompact ?_ hc
  apply locallyIntegrable_of_norm_le_rpow (by simp) (α := 1) (C := κ) (by norm_num)
  · refine Eventually.of_forall fun z => ?_
    have hk : 0 ≤ κ := by unfold κ; positivity
    rw [U, u, norm_div, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hk,
      Real.norm_eq_abs, abs_of_nonneg cutoff.nonneg, norm_norm, Real.rpow_neg (norm_nonneg _),
      Real.rpow_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk cutoff.le_one) (by positivity)
  · exact U_measurable.aestronglyMeasurable

theorem W_integrable : Integrable W := by
  let c := fun x : E => b ‖x‖ * (4 * Real.pi)
  have hc : Continuous c := (b_smooth.continuous.comp continuous_norm).mul continuous_const
  have hk : HasCompactSupport c := by
    apply compact_ball
    intro x hx
    dsimp only [c]
    rw [b_outside (by rwa [abs_norm]), zero_mul]
  have he : W = (fun x => c x • K₀ x) := by
    funext x
    rw [W, a, K₀, smul_smul, mul_inv, mul_neg, ← mul_assoc, show c x = b ‖x‖ * (4 * Real.pi)
      from rfl, mul_inv_cancel_right₀ (by positivity), div_eq_mul_inv]
  rw [he]
  exact local_K₀.integrable_smul_left_of_hasCompactSupport hc hk

theorem per_R_mass : (∫ x, per R x ∂dq) = -1 := by
  rw [per_integral R_smooth.continuous.measurable (fun _ => R_outside), R_mass]

end ColdSheet.Three.Kernel
