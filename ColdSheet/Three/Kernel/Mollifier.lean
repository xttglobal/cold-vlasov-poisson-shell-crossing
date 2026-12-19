/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Base
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A concrete smooth radial probability density on the Euclidean unit ball. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ColdSheet.Three.Kernel

theorem mollifier_exists : ∃ χ : Potential, Mollifier χ := by
  let φ : Potential := fun x => Real.smoothTransition (1 - ‖x‖ ^ 2)
  have hc : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hs : Function.support φ = ball (0 : E) 1 := by
    ext x
    simp only [φ, Function.mem_support, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le,
      sub_pos, mem_ball_zero_iff]
    exact sq_lt_one_iff₀ (norm_nonneg x)
  have hcs : HasCompactSupport φ := by
    apply exists_compact_iff_hasCompactSupport.mp
    exact ⟨_, isCompact_closedBall (0 : E) 1, fun x hx =>
      not_ne_iff.mp (fun hn => hx (ball_subset_closedBall (hs ▸ (show x ∈ Function.support φ from hn))))⟩
  have hi := hc.continuous.integrable_of_hasCompactSupport hcs (μ := volume)
  have hp : 0 < ∫ x, φ x := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => Real.smoothTransition.nonneg _) hi, hs]
    exact measure_ball_pos _ _ zero_lt_one
  refine ⟨fun x => φ x / (∫ y, φ y), hc.div_const _, fun x =>
    div_nonneg (Real.smoothTransition.nonneg _) hp.le, ?_, ?_, ?_⟩
  · intro x y h
    simp only [φ, h]
  · intro x hx
    have hn : x ∉ Function.support φ := by rw [hs, mem_ball_zero_iff]; exact not_lt.mpr hx.le
    dsimp only
    rw [Function.notMem_support.mp hn, zero_div]
  · rw [integral_div, div_self hp.ne']

end ColdSheet.Three.Kernel
