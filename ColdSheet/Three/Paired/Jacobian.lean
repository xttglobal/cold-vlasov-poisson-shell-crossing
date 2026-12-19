/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Rank
import ColdSheet.Three.Paired.Coords

/-! # Jacobian comparison at unequal source radii

Divide the velocity column by the label radius. This keeps the chart
matrix in a compact family of invertible matrices. -/
noncomputable section
open Set Metric
namespace ColdSheet.Three.Geometry.Paired

def Good (i : Fin 3) (c : ℝ) (L : Mat) (V : E) : Prop :=
  ∀ u a, c * (‖u‖ + |a|) ≤ gauge i L V u a

variable {i : Fin 3} {L : Mat} {V : E} {c : ℝ}

lemma Good.inj (h : Good i c L V) (hc : 0 < c) : Function.Injective (jet i L V) := by
  suffices ker : ∀ z, jet i L V z = 0 → z = 0 from
    fun x y e => sub_eq_zero.mp (ker _ (by rw [map_sub,e,sub_self]))
  rintro ⟨a,u⟩ he
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj (show (u i,a • V + L u) = (0,0) from he)
  have hg := h u a
  rw [gauge,add_comm (L u),he₂,he₁,norm_zero,abs_zero,add_zero] at hg
  have hz := nonpos_of_mul_nonpos_right hg hc
  have hu := norm_eq_zero.mp (by linarith only [hz,abs_nonneg a,norm_nonneg u])
  have ha : a = 0 := abs_eq_zero.mp (by linarith only [hz,abs_nonneg a,norm_nonneg u])
  rw [ha,hu]
  rfl

lemma Good.raw (h : Good i c L V) (hc : 0 < c) {r : ℝ} (hr : 0 < r) :
    Function.Injective (jet i L (r • V)) := by
  rw [← det_pos_iff,det_scale]
  exact mul_pos (abs_pos.mpr hr.ne') (det_pos_iff.mpr (h.inj hc))

def signed (i : Fin 3) (x : Mat × E) := (jet i x.1 x.2).toLinearMap.det

lemma signed_smooth (i : Fin 3) : ContDiff ℝ 1 (signed i) := by
  let b := Module.finBasis ℝ Z
  have hcol (v : Z) : ContDiff ℝ 1 (fun x : Mat × E => jet i x.1 x.2 v) :=
    contDiff_const.prodMk ((contDiff_const.smul contDiff_snd).add
      (contDiff_fst.clm_apply contDiff_const))
  have h (j k) : ContDiff ℝ 1 fun x : Mat × E =>
      LinearMap.toMatrix b b (jet i x.1 x.2).toLinearMap j k := by
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord j).toContinuousLinearMap.contDiff.comp (hcol (b k))
  unfold signed
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  exact ContDiff.sum (fun σ _ => contDiff_const.mul (contDiff_prod (fun j _ => h (σ j) j)))

lemma det_lip (i : Fin 3) (M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ L L' : Mat, ∀ V V' : E,
    ‖L‖ ≤ M → ‖L'‖ ≤ M → ‖V‖ ≤ M → ‖V'‖ ≤ M →
    |det (jet i L V) - det (jet i L' V')| ≤ C * (‖L-L'‖ + ‖V-V'‖) := by
  obtain ⟨C,hC⟩ := (signed_smooth i).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Mat × E) M) (isCompact_closedBall 0 M)
  refine ⟨C+1,add_pos_of_nonneg_of_pos C.coe_nonneg one_pos,?_⟩
  intro L L' V V' hl hl' hv hv'
  have h := hC.dist_le_mul (L,V) (by rw [mem_closedBall,dist_zero_right,Prod.norm_def]; exact max_le hl hv)
    (L',V') (by rw [mem_closedBall,dist_zero_right,Prod.norm_def]; exact max_le hl' hv')
  rw [Real.dist_eq,Prod.dist_eq,dist_eq_norm,dist_eq_norm] at h
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans (h.trans ?_)
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    (le_max_of_le_left (norm_nonneg _)) (add_nonneg C.coe_nonneg zero_le_one)

lemma det_lower (i : Fin 3) (hc : 0 < c) (M : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ L V, ‖L‖ ≤ M → ‖V‖ ≤ M →
      Good i c L V → k ≤ det (jet i L V) := by
  let S := {x : Mat × E | Good i c x.1 x.2}
  have hs : IsClosed S := by
    unfold S Good
    simp_rw [setOf_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun a => isClosed_le continuous_const ?_
    exact (((show Continuous (fun x : Mat × E => x.1) from continuous_fst).clm_apply (continuous_const (y := u))).add
      ((continuous_const (y := a)).smul continuous_snd)).norm.add (continuous_const (y := |u i|))
  have hcomp := (isCompact_closedBall (0 : Mat × E) M).inter_right hs
  obtain ⟨k,hk,hle⟩ := hcomp.exists_forall_le' (signed_smooth i).continuous.abs.continuousOn
    (fun x hx => det_pos_iff.mpr ((show Good i c x.1 x.2 from hx.2).inj hc))
  refine ⟨k,hk,fun L V hl hv hg => hle (L,V) ⟨?_,hg⟩⟩
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le hl hv

end ColdSheet.Three.Geometry.Paired
