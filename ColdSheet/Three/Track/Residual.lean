/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Hodge

/-! A polynomial residual for the Eulerian div-curl equations.
No differentiation of the inverse sheet enters the Lipschitz constant. -/
noncomputable section
open Set Metric Real
open scoped Matrix ContDiff
namespace ColdSheet.Three.Density.Track

def residual (A B : Mat) (i j : Fin 3) :=
  dc (coords B * (coords A).adjugate) i j - (if i = j then A.toLinearMap.det - 1 else 0)

lemma dc_smul (a : ℝ) (M : Matrix3) (i j : Fin 3) : dc (a • M) i j = a * dc M i j := by
  unfold dc
  rw [Matrix.trace_smul,Matrix.smul_apply,Matrix.smul_apply]
  by_cases h : i = j <;> simp only [h,if_true,if_false,smul_eq_mul] <;> ring

lemma dc_sub (M N : Matrix3) (i j : Fin 3) : dc (M-N) i j = dc M i j - dc N i j := by
  unfold dc
  rw [Matrix.trace_sub,Matrix.sub_apply,Matrix.sub_apply]
  by_cases h : i = j <;> simp only [h,if_true,if_false] <;> ring

lemma residual_zero {A B : Mat} {H : Matrix3} (he : coords B = H * coords A)
    (hs : Hᵀ = H) (ht : A.toLinearMap.det * H.trace = A.toLinearMap.det - 1) (i j : Fin 3) :
    residual A B i j = 0 := by
  have hsym : H j i = H i j := congrArg (fun S : Matrix3 => S i j) hs
  rw [residual,he,Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,
    coords_det,dc_smul,dc,hsym,sub_self,add_zero]
  split <;> simp only [ht,sub_self,mul_zero]

lemma physical_zero {Γ : Potential} {K Y : Field} (hg : IsGreen Γ K)
    (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hp : ∀ q, 0 < jac Y q) (q : E) (i j : Fin 3) :
    residual (fderiv ℝ Y q) (fderiv ℝ (F K Y) q) i j = 0 := by
  obtain ⟨H,hs,ht,he⟩ := tidalIdentity hg Y hy hc hp q
  refine residual_zero (H := -H) (he.trans (Matrix.neg_mul H _).symm) ?_ ?_ i j
  · rw [Matrix.transpose_neg,hs]
  unfold jac at hp
  rw [Matrix.trace_neg,ht,mul_neg,mul_sub,mul_one,mul_div_cancel₀ _ (hp _).ne']
  ring

lemma residual_pull {A B D : Mat} (hp : ∀ i j, residual A B i j = 0) (i j : Fin 3) :
    residual A (B-D.comp A) i j = -(A.toLinearMap.det * dc (coords D) i j) := by
  have hB : coords (B-D.comp A) = coords B - coords (D.comp A) := by
    ext a b
    rw [coords_apply,Matrix.sub_apply,coords_apply,coords_apply]
    rfl
  have h := hp i j
  rw [residual] at h
  rw [residual,hB,coords_comp,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_adjugate,
    Matrix.mul_smul,Matrix.mul_one,coords_det,dc_sub,dc_smul]
  linarith only [h]

private lemma det_smooth {f : Mat × Mat → Matrix3}
    (hf : ∀ i j, ContDiff ℝ ∞ fun p => f p i j) :
    ContDiff ℝ ∞ fun p => (f p).det := by
  simp only [Matrix.det_fin_three]
  repeat' first | exact hf _ _ | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | apply ContDiff.neg

private lemma coord_smooth {f : Mat × Mat → Mat} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    ContDiff ℝ ∞ fun p => coords (f p) i j := by
  simp_rw [coords_apply]
  exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp (hf.clm_apply contDiff_const)

private lemma adj_smooth (i j : Fin 3) :
    ContDiff ℝ ∞ fun p : Mat × Mat => (coords p.1).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  apply det_smooth
  intro k l
  by_cases h : k = j
  · simp only [h,Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne h]
    exact coord_smooth contDiff_fst _ _

theorem residual_smooth :
    ContDiff ℝ ∞ fun p : Mat × Mat => residual p.1 p.2 := by
  have h (i j : Fin 3) :
      ContDiff ℝ ∞ fun p : Mat × Mat => (coords p.2 * (coords p.1).adjugate) i j := by
    simp_rw [Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (coord_smooth contDiff_snd i k).mul (adj_smooth k j)
  have ht : ContDiff ℝ ∞ fun p : Mat × Mat =>
      (coords p.2 * (coords p.1).adjugate).trace := by
    simp only [Matrix.trace,Matrix.diag_apply]
    exact ContDiff.sum fun i _ => h i i
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  unfold residual dc
  by_cases he : i = j
  · simp only [if_pos he]
    exact (ht.add ((h i j).sub (h j i))).sub
      ((Geometry.jac_smooth.comp contDiff_fst).sub contDiff_const)
  · simp only [if_neg he,zero_add,sub_zero]
    exact (h i j).sub (h j i)

theorem residual_lip (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B A' B' : Mat, ‖A‖ ≤ M → ‖B‖ ≤ M → ‖A'‖ ≤ M → ‖B'‖ ≤ M →
      (∀ i j, residual A B i j = 0) → ∀ i j,
      ‖residual A' B' i j‖ ≤ C * max ‖A'-A‖ ‖B'-B‖ := by
  obtain ⟨C,hC⟩ := residual_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Mat × Mat) M) (isCompact_closedBall 0 M)
  refine ⟨C+1,add_pos_of_nonneg_of_pos C.coe_nonneg one_pos,?_⟩
  intro A B A' B' hA hB hA' hB' he i j
  have hh := hC.dist_le_mul (A',B') (by rw [mem_closedBall,dist_zero_right,Prod.norm_def]; exact max_le hA' hB')
    (A,B) (by rw [mem_closedBall,dist_zero_right,Prod.norm_def]; exact max_le hA hB)
  have hzero : residual A B = 0 := funext fun i => funext fun j => he i j
  simp only [dist_eq_norm,hzero,sub_zero,Prod.norm_def,Prod.fst_sub,Prod.snd_sub] at hh
  exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
    (hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (le_max_of_le_left (norm_nonneg _)))))

end ColdSheet.Three.Density.Track
