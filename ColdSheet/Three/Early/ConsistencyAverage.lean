/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.ConsistencyShift

/-! # First-order mollification error and the derivative of a smooth average -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped ContDiff
namespace ColdSheet.Three.Early
variable {χ : Potential} {M ε : ℝ}

lemma avg_error {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {W : E → G} (hχ : Mollifier χ) (he : 0 < ε) (hM : 0 ≤ M)
    (hc : Continuous W) (hl : ∀ p q, ‖W p - W q‖ ≤ M * ‖p-q‖) (x : E) :
    ‖(∫ z, χ z • W (x-ε • z)) - W x‖ ≤ M*ε := by
  let f := fun z => χ z • (W (x-ε • z) - W x)
  have hbound (z : E) : ‖f z‖ ≤ χ z * (M*ε) := by
    by_cases hz : 1 < ‖z‖
    · simp [f,hχ.2.2.2.1 z hz]
    have hy : ‖(x-ε • z)-x‖ ≤ ε := by
      rw [sub_right_comm, sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg he.le]
      exact mul_le_of_le_one_right he.le (le_of_not_gt hz)
    rw [show f z = _ from rfl, norm_smul, Real.norm_of_nonneg (hχ.2.1 z)]
    exact mul_le_mul_of_nonneg_left ((hl _ _).trans
      (mul_le_mul_of_nonneg_left hy hM)) (hχ.2.1 z)
  have hf : Integrable f := by
    have hshift : Continuous (fun z : E => x-ε • z) := by fun_prop
    have hmf : Continuous f := hχ.1.continuous.smul
      ((hc.comp hshift).sub (continuous_const (y := W x)))
    exact ((chi_integrable hχ).mul_const _).mono' hmf.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have heq : (∫ z, χ z • W (x-ε • z)) = (∫ z, f z) + W x := by
    rw [← show (∫ z, χ z • W x) = W x by
      rw [integral_smul_const,hχ.2.2.2.2,one_smul], ← integral_add hf ((chi_integrable hχ).smul_const _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp only [f,smul_sub,sub_add_cancel]
  rw [heq,add_sub_cancel_right]
  refine (norm_integral_le_of_norm_le ((chi_integrable hχ).mul_const _)
    (Eventually.of_forall hbound)).trans_eq ?_
  rw [integral_mul_const,hχ.2.2.2.2,one_mul]

lemma avg_derivative {W : Field} (hχ : Mollifier χ) (hp : Periodic3 W)
    (hd : Differentiable ℝ W) (hc : Continuous (fderiv ℝ W))
    (hb : ∀ p, ‖fderiv ℝ W p‖ ≤ M) (ε : ℝ) (x : E) :
    HasFDerivAt (Kernel.avg W χ ε) (∫ z, χ z • fderiv ℝ W (x-ε • z)) x := by
  have hi := chi_integrable hχ
  obtain ⟨B,hB⟩ := hp.bounded hd.continuous
  have hshift (y : E) : Continuous (fun z : E => y-ε • z) := by fun_prop
  have hw (y : E) : Integrable (fun z => χ z • W (y-ε • z)) :=
    hi.smul_bdd (f := fun z => W (y-ε • z)) B (hd.continuous.comp (hshift y)).aestronglyMeasurable
      (Eventually.of_forall fun _ => hB _)
  have hc' : Continuous (fun z => χ z • fderiv ℝ W (x-ε • z)) :=
    hχ.1.continuous.smul (hc.comp (hshift x))
  change HasFDerivAt (fun y => ∫ z, χ z • W (y-ε • z)) _ x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => χ z • W (y-ε • z)) (F' := fun y z => χ z • fderiv ℝ W (y-ε • z))
    (μ := volume) (bound := fun z => ‖χ z‖ * M) univ_mem
    (Eventually.of_forall fun y => (hw y).aestronglyMeasurable) (hw x)
    hc'.aestronglyMeasurable
    (Eventually.of_forall fun z y _ => ?_) (hi.norm.mul_const M) ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  refine Eventually.of_forall fun z y _ => ?_
  exact ((hasFDerivAt_comp_sub (ε • z)).mpr ((hd _).hasFDerivAt)).const_smul (χ z)

end ColdSheet.Three.Early
