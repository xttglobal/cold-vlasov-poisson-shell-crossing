/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # A lower bound for a three-dimensional derivative

On a bounded ball the determinant is Lipschitz. Subtract a rank-one map
sending v to L v to compare L with a singular matrix. No SVD is needed.
-/
noncomputable section
open Set Metric
open scoped Topology ContDiff NNReal
namespace ColdSheet.Three.Geometry

def jac (L : Mat) := L.toLinearMap.det

theorem jac_smooth : ContDiff ℝ ∞ jac := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h (i j : Fin 3) : ContDiff ℝ ∞ fun L : Mat =>
      LinearMap.toMatrix b b L.toLinearMap i j := by
    simp only [LinearMap.toMatrix_apply]
    exact ((b.coord i).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℝ E (b j))).contDiff
  unfold jac
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  exact (((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub
    (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add
    (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub
    (((h 0 2).mul (h 1 1)).mul (h 2 0))

theorem jac_lip (M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ L R : Mat, ‖L‖ ≤ M → ‖R‖ ≤ M →
    |jac L - jac R| ≤ C * ‖L - R‖ := by
  obtain ⟨C, hC⟩ := jac_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Mat) M) (isCompact_closedBall 0 M)
  refine ⟨C + 1, add_pos_of_nonneg_of_pos C.coe_nonneg one_pos, fun L R hl hr => ?_⟩
  have h := hC.dist_le_mul L (by rwa [mem_closedBall, dist_zero_right])
    R (by rwa [mem_closedBall, dist_zero_right])
  rw [Real.dist_eq, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

lemma rank_one_correction (L : Mat) {v : E} (hv : v ≠ 0) :
    ∃ S : Mat, jac (L-S) = 0 ∧ ‖S‖ * ‖v‖ = ‖L v‖ := by
  have hν := norm_ne_zero_iff.mpr hv
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector ℝ v hν
  let S : Mat := g.smulRight (‖v‖⁻¹ • L v)
  have hSv : S v = L v := by
    change g v • (‖v‖⁻¹ • L v) = L v
    rw [hgv, RCLike.ofReal_real_eq_id, id_eq, smul_inv_smul₀ hν]
  refine ⟨S, LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ?_, ?_⟩
  · exact (Submodule.ne_bot_iff _).mpr ⟨v, show L v - S v = 0 from sub_eq_zero.mpr hSv.symm, hv⟩
  · dsimp only [S]
    rw [ContinuousLinearMap.norm_smulRight_apply, hg, one_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_comm _ ‖L v‖, mul_assoc,
      inv_mul_cancel₀ hν, mul_one]

theorem det_lower_uniform (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Mat, ‖L‖ ≤ M → ∀ v, jac L * ‖v‖ ≤ C * ‖L v‖ := by
  obtain ⟨C, hC, hLip⟩ := jac_lip (M + M)
  refine ⟨C, hC, fun L hl v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨S, hdet, hS⟩ := rank_one_correction L hv
  have hsm : ‖S‖ ≤ M := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
    rw [hS]
    exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg v))
  have h := hLip L (L-S) (hl.trans (le_add_of_nonneg_right hM))
    ((norm_sub_le _ _).trans (add_le_add hl hsm))
  rw [hdet, sub_zero, sub_sub_cancel] at h
  calc
    _ ≤ C * ‖S‖ * ‖v‖ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) (norm_nonneg _)
    _ = _ := by rw [mul_assoc, hS]

end ColdSheet.Three.Geometry
