/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Periodic
import ColdSheet.Three.Geometry.LinearSoft
import ColdSheet.Three.Early.Log

/-! # Smooth force differentiated under the label integral -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Early
open Geometry
variable {K Y : Field} {ε C : ℝ}

def derivPair (K Y : Field) (q p : E) : Mat :=
  (fderiv ℝ K (Y q - Y p)).comp (fderiv ℝ Y q)

lemma derivPair_integrable (hk : Differentiable ℝ (fderiv ℝ K)) (hy : Continuous Y)
    (q : E) : Integrable (derivPair K Y q) dq := by
  have hc : Continuous (fun p => fderiv ℝ K (Y q - Y p)) :=
    hk.continuous.comp (continuous_const.sub hy)
  exact integrable_dq_cont (hc.clm_comp continuous_const)

theorem force_derivative (hk : Differentiable ℝ K) (hk' : Differentiable ℝ (fderiv ℝ K))
    (hb : ScaleBounds (fderiv ℝ K) ε C) (he : 0 < ε)
    (hy : ContDiff ℝ 1 Y) (q : E) :
    fderiv ℝ (F K Y) q = ∫ p, derivPair K Y q p ∂dq := by
  have hder (x p : E) : HasFDerivAt (fun z => K (Y z - Y p)) (derivPair K Y x p) x :=
    ((hasFDerivAt_comp_sub (Y p)).mpr (hk (Y x-Y p)).hasFDerivAt).comp x
      (hy.differentiable one_ne_zero x).hasFDerivAt
  have hi (x : E) : Integrable (fun p => K (Y x - Y p)) dq :=
    integrable_dq_cont (hk.continuous.comp (continuous_const.sub hy.continuous))
  obtain ⟨M,hM⟩ := (isCompact_closedBall q 1).exists_bound_of_continuousOn
    (hy.continuous_fderiv one_ne_zero).continuousOn
  have hh : HasFDerivAt (F K Y) (∫ p, derivPair K Y q p ∂dq) q := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x p => K (Y x - Y p)) (F' := derivPair K Y) (μ := dq)
      (bound := fun _ => C/ε^3*M) (Metric.closedBall_mem_nhds _ zero_lt_one)
      (Eventually.of_forall fun x => (hi x).aestronglyMeasurable) (hi q)
      (derivPair_integrable hk' hy.continuous q).aestronglyMeasurable
      (Eventually.of_forall fun p x hx => ?_) (integrable_const _)
      (Eventually.of_forall fun p x _ => hder x p)
    have hu := (hb (Y x - Y p) ε he (le_add_of_nonneg_right (td_nonneg _ _))).1
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hu (hM x hx) (norm_nonneg _) ((norm_nonneg _).trans hu))
  exact hh.fderiv

lemma integral_change {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {q : E}
    {f g : E → G} (he : ε ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) (hf : Integrable f dq)
    (hg : Integrable g dq) (hb : ∀ p, ‖f p - g p‖ ≤ C * row ε q p) :
    ‖(∫ p, f p ∂dq) - ∫ p, g p ∂dq‖ ≤
      C * (64 * (2 + (Real.log 2)⁻¹) * (1-Real.log ε)) := by
  rw [← integral_sub hf hg]
  refine (norm_integral_le_of_norm_le ((row_integrable he.1 q).const_mul C)
    (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (row_log he q) hC

end ColdSheet.Three.Early
