/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Fibre
import ColdSheet.Three.Geometry.Variation
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Normal velocity without differentiating a singular frame

The derivative of the determinant annihilates every perturbation
preserving either the null direction or the image normal. Only the
one component of the velocity joining these directions survives.
-/
noncomputable section
open Filter Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace ColdSheet.Three.Geometry

lemma jac_pencil (L D : Mat) (h : ∀ t : ℝ, jac (L + t • D) = 0) :
    fderiv ℝ jac L D = 0 := by
  have hline : HasDerivAt (fun t : ℝ => L + t • D) D 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add L
  have hder := (jac_smooth.differentiable (by simp) L).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by change L = L + (0 : ℝ) • D; rw [zero_smul ℝ D, add_zero])
  exact hder.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall h))

lemma jac_kernel (L D : Mat) {v : E} (hv : v ≠ 0) (hL : L v = 0) (hD : D v = 0) :
    fderiv ℝ jac L D = 0 := by
  refine jac_pencil L D (fun t => LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨v,?_,hv⟩))
  change L v + t • D v = 0
  rw [hL,hD,smul_zero,add_zero]

lemma jac_normal (L D : Mat) {n : E} (hn : ‖n‖ = 1)
    (hL : ∀ u, ⟪n,L u⟫_ℝ = 0) (hD : ∀ u, ⟪n,D u⟫_ℝ = 0) :
    fderiv ℝ jac L D = 0 := by
  refine jac_pencil L D fun t => singular_of_normal _ hn fun u => ?_
  change ⟪n,L u + t • D u⟫_ℝ = 0
  rw [inner_add_right,real_inner_smul_right,hL,hD,mul_zero,add_zero]

theorem jac_normal_component (L V : Mat) {v n : E} (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    (hL : L v = 0) (hN : ∀ u, ⟪n,L u⟫_ℝ = 0) :
    fderiv ℝ jac L V = ⟪n,V v⟫_ℝ * fderiv ℝ jac L (rankOne ℝ n v) := by
  let P : Mat := rankOne ℝ (V v) v
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have h1 : fderiv ℝ jac L (V-P) = 0 := by
    apply jac_kernel L _ hne hL
    change V v - rankOne ℝ (V v) v v = 0
    rw [rankOne_apply, real_inner_self_eq_norm_sq,hv,one_pow,one_smul,sub_self]
  have h2 : fderiv ℝ jac L (P - ⟪n,V v⟫_ℝ • rankOne ℝ n v) = 0 := by
    refine jac_normal L _ hn hN fun u => ?_
    change ⟪n,rankOne ℝ (V v) v u - ⟪n,V v⟫_ℝ • rankOne ℝ n v u⟫_ℝ = 0
    rw [rankOne_apply,rankOne_apply,inner_sub_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,
      mul_comm,sub_self]
  rw [map_sub,sub_eq_zero] at h1
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h2
  exact h1.trans h2

lemma normal_bound {L V : Mat} {n v : E} {c C : ℝ} (hC : 0 < C)
    (hb : ‖fderiv ℝ jac L‖ ≤ C) (hf : fderiv ℝ jac L V ≤ -c)
    (hv : ‖v‖ = 1) (hn : ‖n‖ = 1) (hL : L v = 0) (hN : ∀ u, ⟪n,L u⟫_ℝ = 0) :
    c / C ≤ |⟪n,V v⟫_ℝ| := by
  have hder : c ≤ |fderiv ℝ jac L V| := by
    have hneg := neg_le_neg hf
    rw [neg_neg] at hneg
    exact hneg.trans (neg_le_abs _)
  rw [jac_normal_component _ _ hv hn hL hN, abs_mul] at hder
  have hle := (fderiv ℝ jac L).le_opNorm (rankOne ℝ n v)
  rw [Real.norm_eq_abs,norm_rankOne,hn,hv,one_mul,mul_one] at hle
  exact (div_le_iff₀ hC).mpr (hder.trans (mul_le_mul_of_nonneg_left
    (hle.trans hb) (abs_nonneg _)))

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

theorem normal_speed (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ b : ℝ, 0 < b ∧ ∀ q v n, ‖v‖ = 1 → ‖n‖ = 1 → A X τ q v = 0 →
      (∀ u, ⟪n,A X τ q u⟫_ℝ = 0) → b ≤ |⟪n,DV X τ q v⟫_ℝ| := by
  obtain ⟨c,hc0,hfall⟩ := endpoint_fall hτ hc hi
  obtain ⟨M,hM,hb⟩ := endpoint_bound hτ hi
  obtain ⟨t,ht,ht'⟩ := (hb.and (uniform_A hi 1 one_pos)).exists
  have ha (q) : A X τ q ∈ closedBall (0 : Mat) (M+1) := by
    rw [mem_closedBall, dist_zero_right]
    have hh := norm_sub_norm_le (A X τ q) (A X t q)
    rw [norm_sub_rev] at hh
    linarith only [hh,ht q,ht' q]
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Mat) (M+1)).exists_bound_of_continuousOn
    (jac_smooth.continuous_fderiv (by simp)).continuousOn
  have hcpos := (norm_nonneg _).trans (hC _ (ha 0))
  have hC1 := add_pos_of_nonneg_of_pos hcpos one_pos
  refine ⟨c / (C + 1),div_pos hc0 hC1,fun q v n hv hn hL hN => ?_⟩
  exact normal_bound hC1 ((hC _ (ha q)).trans (le_add_of_nonneg_right zero_le_one))
    (hfall q (singular_of_normal _ hn hN)) hv hn hL hN

end ColdSheet.Three.Geometry
