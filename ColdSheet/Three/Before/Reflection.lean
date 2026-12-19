/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Tidal

/-! # Stretching and a reflection

Pair the Eulerian strain with the reflection in one material direction.
Its squared Frobenius norm is three, independently of the direction. -/
noncomputable section
open Set Real ColdSheet.Rank2 
open scoped RealInnerProductSpace Matrix
namespace ColdSheet.Three

private lemma row_estimate {Q : ℝ} (M : M3) (y : Fin 3 → ℝ) (τ : ℝ)
    (hq : ∑ i, y i ^ 2 = Q) (i : Fin 3) :
    0 ≤ (τ*Q)^2 * (∑ j, M i j ^ 2) - 2*τ*Q * (y i * ∑ j, M i j * y j) +
      τ*Q^2 * M i i + Q^2/4 := by
  have hh (j : Fin 3) :
      0 ≤ (τ*Q)^2 * (M i j)^2 - 2*τ*Q*(y i*(M i j*y j)) + y i^2 * (y j)^2 +
        (if i = j then τ*Q^2*M i i - Q*(y i)^2 + Q^2/4 else 0) := by
    split
    · subst j
      exact (sq_nonneg (τ*Q*M i i - y i*y i + Q/2)).trans_eq (by ring)
    · exact (sq_nonneg (τ*Q*M i j - y i*y j)).trans_eq (by ring)
  have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hh j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hq,
    Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  linarith only [h]

lemma strain_reflection {Q τ : ℝ} (M : M3) (y : Fin 3 → ℝ) (hq : ∑ i, y i ^ 2 = Q)
    (hQ : 0 < Q) (hτ : 0 < τ) :
    2 * (∑ i, y i * ∑ j, M i j * y j) / Q ≤ τ * LabelFlow.sq M + M.trace + 3/4 / τ := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => row_estimate M y τ hq i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < τ * Q^2 from mul_pos hτ (pow_pos hQ _))
  refine h.trans_eq ?_
  simp only [LabelFlow.sq, Matrix.trace, Matrix.diag]
  field_simp
  ring

lemma strain_direction (L V : Mat) (v : E) (hL : 0 < (coords L).det)
    (hQ : 0 < ‖L v‖^2) {τ : ℝ} (hτ : 0 < τ) :
    let M := coords V * (coords L)⁻¹
    2 * ⟪L v,V v⟫ / ‖L v‖^2 ≤ τ * LabelFlow.sq M + M.trace + 3/4 / τ := by
  intro M
  have hm : M * coords L = coords V := by
    unfold M
    rw [Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hL.ne'),Matrix.mul_one]
  have he : (coords L) *ᵥ (fun j => v j) = (fun j => L v j) := funext (coords_mul L v)
  have hs (i) : (∑ j, M i j * L v j) = V v i := by
    change (M *ᵥ (fun j => L v j)) i = _
    rw [← he,Matrix.mulVec_mulVec,hm]
    exact coords_mul V v i
  have h := strain_reflection M (fun j => L v j) (EuclideanSpace.real_norm_sq_eq _).symm hQ hτ
  simp_rw [hs] at h
  rw [real_inner_comm]
  simpa only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial] using h

end ColdSheet.Three
