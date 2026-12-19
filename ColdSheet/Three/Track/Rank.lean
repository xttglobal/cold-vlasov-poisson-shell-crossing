/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The rank-one wave leaves an exact algebraic solution of Poisson's
trace and symmetry constraints after dropping the slow derivatives. -/
noncomputable section
open Set Real
open scoped RealInnerProductSpace Matrix
namespace ColdSheet.Three.Density.Track

def perturb (i : Fin 3) (r : ℝ) (M : Mat) (v : E) : Mat :=
  M + r • (EuclideanSpace.proj i : E →L[ℝ] ℝ).smulRight v

lemma perturb_apply (i : Fin 3) (r : ℝ) (M : Mat) (u v : E) :
    perturb i r M u v = M v + (r * v i) • u := by
  rw [perturb, add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,mul_smul]
  rfl

lemma perturb_norm {i : Fin 3} {r : ℝ} (hr : |r| ≤ 1) (M : Mat) (v : E) :
    ‖perturb i r M v‖ ≤ ‖M‖ + ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [perturb_apply,add_mul,mul_comm ‖v‖]
  refine (norm_add_le _ _).trans (add_le_add (M.le_opNorm _) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hr).trans
    (PiLp.norm_apply_le u i)) (norm_nonneg _)

lemma perturb_det (i : Fin 3) (r : ℝ) (M : Mat) (w : E) :
    (perturb i r M (M w)).toLinearMap.det = M.toLinearMap.det * (1 + r * w i) := by
  let U := perturb i r (ContinuousLinearMap.id ℝ E) w
  have he : perturb i r M (M w) = M.comp U := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [U,perturb_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_add,map_smul]
  let u : Fin 3 → ℝ := fun j => r * w j
  let e : Fin 3 → ℝ := Pi.single i 1
  have hm : coords U = 1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit e := by
    ext j k
    rw [coords_apply,show U = _ from rfl,perturb_apply,ContinuousLinearMap.id_apply]
    have hb (a b) : axes a b = if a = b then 1 else 0 := by
      simp [axes,EuclideanSpace.single_apply,eq_comm]
    by_cases h : i = k <;>
      simp [Matrix.one_apply,Matrix.mul_apply,PiLp.add_apply,PiLp.smul_apply,hb,
        u,e,Pi.single_apply,h,eq_comm,mul_assoc]
  rw [he,← coords_det,coords_comp,Matrix.det_mul,hm,Matrix.det_one_add_replicateCol_mul_replicateRow,
    coords_det]
  simp [e,u]

def normal (m : E) : Mat := (innerSL ℝ m).smulRight m

private lemma innerSL_apply (m v : E) : innerSL ℝ m v = ⟪m,v⟫ := rfl

lemma normal_coords (m : E) (i j : Fin 3) : coords (normal m) i j = m j * m i := by
  rw [coords_apply,normal,ContinuousLinearMap.smulRight_apply,innerSL_apply,
    PiLp.smul_apply,smul_eq_mul]
  simp [axes,EuclideanSpace.inner_single_right]

lemma normal_symm (m : E) : (coords (normal m))ᵀ = coords (normal m) := by
  ext i j
  rw [Matrix.transpose_apply,normal_coords,normal_coords,mul_comm]

lemma normal_trace (m : E) : (coords (normal m)).trace = ‖m‖^2 := by
  rw [Matrix.trace,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply,normal_coords,sq]

lemma normal_comp (i : Fin 3) (M : Mat) (w m : E)
    (hm : ∀ v : E, ⟪m,M v⟫ = v i) (r : ℝ) (v : E) :
    normal m (perturb i r M (M w) v) = ((1+r*w i)*v i) • m := by
  rw [normal,ContinuousLinearMap.smulRight_apply,innerSL_apply,perturb_apply,inner_add_right,
    real_inner_smul_right,hm,hm]
  congr 1
  ring

lemma tilt_matrix {i : Fin 3} {M B : Mat} {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hb : coords B = H * coords M)
    (w m : E) (hm : ∀ v : E, ⟪m,M v⟫ = v i) (r b c : ℝ) (he : c*(1+r*w i) = r*b) :
    coords (perturb i r B (B w + b • m)) =
      (H + c • coords (normal m)) * coords (perturb i r M (M w)) := by
  let U := perturb i r (ContinuousLinearMap.id ℝ E) w
  let N := perturb i r M (M w)
  have hN : N = M.comp U := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [N,U,perturb_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_add,map_smul]
  have hB : perturb i r B (B w + b • m) =
      B.comp U + c • (normal m).comp N := by
    apply ContinuousLinearMap.ext
    intro v
    rw [perturb_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,show U = perturb i r (ContinuousLinearMap.id ℝ E) w from rfl,
      perturb_apply,ContinuousLinearMap.id_apply,map_add,map_smul,show N = perturb i r M (M w) from rfl,
      normal_comp i M w m hm,smul_add,smul_smul,smul_smul,← mul_assoc,he,add_assoc]
    rw [mul_right_comm r (v i) b]
  have hcoords (A D : Mat) : coords (A + c • D) = coords A + c • coords D := by
    ext j k
    simp only [coords_apply,add_apply,smul_apply,PiLp.add_apply,PiLp.smul_apply,
      Matrix.add_apply,Matrix.smul_apply]
  rw [hB,hcoords,coords_comp,coords_comp,hb,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc]
  change H * (coords M * coords U) + c • (coords (normal m) * coords N) =
      H * coords N + c • (coords (normal m) * coords N)
  rw [hN,coords_comp]

end ColdSheet.Three.Density.Track
