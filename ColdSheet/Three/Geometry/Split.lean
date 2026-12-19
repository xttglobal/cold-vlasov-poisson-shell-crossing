/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Recover
import ColdSheet.Three.Geometry.Single
import ColdSheet.Three.Before.Matrix

/-! # A uniform splitting of a symmetric tidal tensor

For each source derivative L close to the crossing, the linear map
sending D to the tangential data D L, the skew part and the trace
has a uniformly bounded left inverse, Lipschitz in L.
-/
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped InnerProductSpace
namespace ColdSheet.Three.Geometry

def recover (L : Mat) := resolve (samples L)
def contact (L : Mat) := recover L (0,0,1)
def tangent (L : Mat) (D : Mat) := recover L (D,0,0)

lemma recover_smooth {L : Mat} (hj : jac L = 0 → fderiv ℝ jac L ≠ 0) :
    ContDiffAt ℝ 1 recover L :=
  (resolve_smooth (samples_injective hj)).comp L samples_smooth.contDiffAt

lemma split_tensor {L D : Mat} (hj : jac L = 0 → fderiv ℝ jac L ≠ 0)
    (hs : D = dualOp D) :
    D = tangent L (D.comp L) + tr D • contact L := by
  have he : samples L D = (D.comp L,0,0) + tr D • ((0,0,1) : DataSpace) := by
    change (D.comp L,D-dualOp D,tr D) = _
    have hz : tr D • (0 : Mat) = 0 := by ext x; simp
    simp only [sub_eq_zero.mpr hs,Prod.mk_add_mk,Prod.smul_mk,hz,smul_eq_mul,mul_one,
      add_zero,zero_add]
  have h : recover L (samples L D) = D := resolve_apply (samples_injective hj) D
  rw [he,map_add,map_smul] at h
  exact h.symm

variable {K : Field} {φ : Potential} {X Y : Sheet} {τ t : ℝ} {w : Window}

theorem recover_uniform (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ),
      w.τ = τ → w.C₀*w.h ≤ δ → MapClass X Y w t → ∀ s ∈ w.interval t,
      (∀ p, (jac (A Y s p) = 0 → fderiv ℝ jac (A Y s p) ≠ 0) ∧ ‖recover (A Y s p)‖ ≤ C) ∧
      (∀ p q, ‖recover (A Y s p) - recover (A Y s q)‖ ≤ C * ‖A Y s p - A Y s q‖) := by
  let S := A X τ '' cube
  let U := {L : Mat | jac L ≠ 0 ∨ fderiv ℝ jac L ≠ 0}
  have hu : IsOpen U := (isOpen_ne_fun jac_smooth.continuous continuous_const).union
    (isOpen_ne_fun (jac_smooth.continuous_fderiv (by simp)) continuous_const)
  obtain ⟨c,hc0,hfall⟩ := endpoint_fall hτ hc hi
  have hsub : S ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    by_cases hj : J X τ q = 0
    · refine Or.inr fun he => ?_
      have hneg := (hfall q hj).trans_lt (neg_neg_of_pos hc0)
      rw [he,zero_apply] at hneg
      exact lt_irrefl _ hneg
    exact Or.inl hj
  obtain ⟨B,_,hB⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  have hA := continuous_of_holder (by norm_num) (hB τ ⟨hτ.le,le_rfl⟩).1
  have hs : IsCompact S := isCompact_cube.image hA
  obtain ⟨δ,hδ,hδ'⟩ := hs.exists_cthickening_subset_open hu hsub
  have hp (L) (hL : L ∈ cthickening δ S) (hj : jac L = 0) : fderiv ℝ jac L ≠ 0 :=
    Or.resolve_left (hδ' hL) (not_not.mpr hj)
  have hlip : LocallyLipschitzOn (cthickening δ S) recover := by
    intro L hL
    obtain ⟨C,T,hT,h⟩ := (recover_smooth (hp L hL)).exists_lipschitzOnWith
    exact ⟨C,T,mem_nhdsWithin_of_mem_nhds hT,h⟩
  have hd : IsCompact (cthickening δ S) := hs.cthickening
  obtain ⟨M,hM⟩ := hd.exists_bound_of_continuousOn hlip.continuousOn
  obtain ⟨N,hN⟩ := hlip.exists_lipschitzOnWith_of_compact hd
  refine ⟨δ,max M (N+1),hδ,lt_max_of_lt_right (by positivity),?_⟩
  intro w Y t hw hsm hy s hmem
  have ha (p) : A Y s p ∈ cthickening δ S := by
    have hsp : A X τ p ∈ S :=
      ⟨rep (proj p),rep_mem _,lift_deriv (endpoint_periodic hτ hc hi).1 _ _ (proj_rep (proj p))⟩
    refine mem_cthickening_of_dist_le _ _ _ _ hsp ?_
    rw [dist_eq_norm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans ((class_close hτ hc hi hw hy hmem p).trans hsm)
  refine ⟨fun p => ⟨hp _ (ha p),(hM _ (ha p)).trans (le_max_left _ _)⟩,fun p q => ?_⟩
  have hn := hN.dist_le_mul _ (ha p) _ (ha q)
  rw [dist_eq_norm,dist_eq_norm] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) (norm_nonneg _))

def atom (i j : Fin 3) : Mat := rankOne ℝ (axes i) (axes j)

lemma atom_norm (i j : Fin 3) : ‖atom i j‖ = 1 := by
  rw [atom, norm_rankOne,axes.norm_eq_one,axes.norm_eq_one,one_mul]

lemma decompose (D : Mat) :
    D = ∑ j, ∑ i, D (axes j) i • atom i j := by
  apply ContinuousLinearMap.ext
  intro v
  have he (j) : (∑ i, D (axes j) i • atom i j) v = ⟪axes j,v⟫_ℝ • D (axes j) := by
    have hs : ∑ i, D (axes j) i • axes i = D (axes j) := axes.sum_repr _
    conv_rhs => rw [← hs]
    simp only [sum_apply, smul_apply,atom,rankOne_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  rw [sum_apply]
  simp_rw [he,← map_smul,← map_sum,axes.sum_repr']

end ColdSheet.Three.Geometry
