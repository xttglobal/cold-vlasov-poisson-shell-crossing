/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Base

/-! # The rank assumption in the coordinates used for the moving area

Use the first two eigenvectors of the Gram operator. This avoids a singular
value decomposition of the left-hand space and makes no simplicity assumption. -/

noncomputable section
open scoped RealInnerProductSpace
namespace ColdSheet.Three

abbrev axes : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ

def coords (L : Mat) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix axes.toBasis axes.toBasis L.toLinearMap

lemma coords_apply (L : Mat) (i j : Fin 3) : coords L i j = L (axes j) i := by
  rw [coords, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis]
  rfl

lemma coords_det (L : Mat) : (coords L).det = L.toLinearMap.det :=
  LinearMap.det_toMatrix axes.toBasis L.toLinearMap

lemma coords_mul (L : Mat) (x : E) (i : Fin 3) :
    (∑ j, coords L i j * x j) = L x i := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr axes.toBasis axes.toBasis L.toLinearMap x) i
  simp only [Matrix.mulVec, dotProduct, OrthonormalBasis.coe_toBasis_repr_apply] at h
  exact h

lemma coords_comp (L M : Mat) : coords (L.comp M) = coords L * coords M :=
  LinearMap.toMatrix_comp axes.toBasis axes.toBasis axes.toBasis _ _

lemma norm_sq_plane (x y : E) (hxy : ⟪x, y⟫ = 0) (a b : ℝ) :
    ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hxy,
    mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

lemma gram_pair (L : E →ₗ[ℝ] E) (n : Module.finrank ℝ E = 3) (i j : Fin 3) :
    let v := L.isSymmetric_adjoint_comp_self.eigenvectorBasis n
    ⟪L (v i), L (v j)⟫ = L.singularValues i.val ^ 2 * ⟪v i, v j⟫ := by
  intro v
  rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
    L.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis n, real_inner_smul_left,
    L.sq_singularValues_fin n i, RCLike.ofReal_real_eq_id]
  rfl

/-- The second singular value in Section 2 supplies the variational rank margin
of the material area estimate, at the same constant. -/
theorem rankTwo_of_σ₂ (L : Mat) {c : ℝ} (hc : 0 ≤ c) (h : c ≤ σ₂ L) :
    ∃ x y : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 ∧ ∑ i, y i ^ 2 = 1 ∧
      ∑ i, x i * y i = 0 ∧ ∀ a b : ℝ, c ^ 2 * (a ^ 2 + b ^ 2) ≤
        ∑ i, (∑ j, coords L i j * (a * x j + b * y j)) ^ 2 := by
  let n : Module.finrank ℝ E = 3 := by simp [E]
  let v := L.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis n
  have hoc : ⟪v 0, v 1⟫ = 0 := v.inner_eq_zero (by decide)
  have ho : ⟪L (v 0), L (v 1)⟫ = 0 := by
    exact (gram_pair L.toLinearMap n 0 1).trans (by rw [show ⟪v 0, v 1⟫ = 0 from hoc, mul_zero])
  have hs (i : Fin 3) : ‖L (v i)‖ ^ 2 = L.toLinearMap.singularValues i.val ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (gram_pair L.toLinearMap n i i).trans (by rw [v.inner_eq_one, mul_one])
  refine ⟨fun i => v 0 i, fun i => v 1 i, ?_, ?_, ?_, ?_⟩
  · rw [← EuclideanSpace.real_norm_sq_eq, v.norm_eq_one, one_pow]
  · rw [← EuclideanSpace.real_norm_sq_eq, v.norm_eq_one, one_pow]
  · simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using (real_inner_comm (v 0) (v 1)).trans hoc
  · intro a b
    have h0 : c ≤ L.toLinearMap.singularValues 0 :=
      h.trans (L.toLinearMap.singularValues_antitone (Nat.zero_le 1))
    have hh (i : Fin 3) :
        (∑ j, coords L i j * (a * v 0 j + b * v 1 j)) = L (a • v 0 + b • v 1) i :=
      coords_mul L (a • v 0 + b • v 1) i
    simp_rw [hh]
    rw [← EuclideanSpace.real_norm_sq_eq, map_add, map_smul, map_smul,
      norm_sq_plane _ _ ho, hs, hs, mul_add, mul_comm (c^2) (a^2), mul_comm (c^2) (b^2)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc h0 2) (sq_nonneg a))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc h 2) (sq_nonneg b))

end ColdSheet.Three
