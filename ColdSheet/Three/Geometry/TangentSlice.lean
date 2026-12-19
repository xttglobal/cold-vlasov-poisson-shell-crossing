/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.KernelPrimitive
import ColdSheet.Three.Geometry.TangentIBP

/-! # Two observations on the same time slice -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

def tangential (G F U : Field) (p u : E) :=
  tangent (fderiv ℝ F u) (row G F p u) (U p-U u)

variable {G F U : Field} {p q : E} {a β M C Q R B ε : ℝ}

lemma row_cont (hg : ContDiff ℝ 1 G) (hf : ContDiff ℝ 1 F) (p : E) :
    Continuous (row G F p) :=
  ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.sub hf.continuous)).clm_comp
    (hf.continuous_fderiv one_ne_zero)

lemma tangential_sub (G F U : Field) (p q u : E) :
    tangential G F U p u - tangential G F U q u =
      tangent (fderiv ℝ F u) ((row G F p-row G F q) u) (U p-U u) +
      tangent (fderiv ℝ F u) (row G F q u) (U p-U q) := by
  unfold tangential
  simp only [← tanOp_eq,Pi.sub_apply,map_sub,sub_apply]
  abel

lemma tan_slice_bound
    (hg : ContDiff ℝ 1 G) (hp : Periodic3 G) (hf : ContDiff ℝ 1 F) (hlift : Lift F)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hb : 0 < β) (hba : β ≤ a) (ha : a ≤ 1/2)
    (hε : ε ∈ Ioc (0:ℝ) 1)
    (hL : ∀ u, ‖fderiv ℝ F u‖ ≤ M) (hlip : ∀ u v, td (F u) (F v) ≤ M * td u v)
    (hA : HolderBound (fderiv ℝ F) a Q)
    (hRc : Continuous fun u => recover (fderiv ℝ F u))
    (hr : ∀ u, ‖recover (fderiv ℝ F u)‖ ≤ R)
    (hv : ∀ u v, ‖recover (fderiv ℝ F u) - recover (fderiv ℝ F v)‖ ≤
      R * ‖fderiv ℝ F u - fderiv ℝ F v‖)
    (hu : Continuous U) (hU : HolderBound U a B)
    (hK : ∀ x r, 0 < r → r ≤ ε + td x 0 →
      ‖G x‖ ≤ C/r^2 ∧ ‖fderiv ℝ G x‖ ≤ C/r^3 ∧
      ∀ y d, 0 < d → r ≤ ε + td y 0 → td x y ≤ M*d →
        ‖G x - G y‖ ≤ C * min 1 (d/r) / r^2 ∧
        ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ C * min 1 (d/r) / r^3)
    (hd : 0 < td p q) :
    let r := radius ε F p q
    ‖∫ u, tangential G F U p u - tangential G F U q u ∂dq‖ ≤
      tanCost M (C*(1+M)) R Q * B * td p q ^ a *
        ((∫ u, graded β (td p q) (r u) ∂dq) + (∫ u, graded β 1 (r u) ∂dq)) := by
  let r := radius ε F p q
  let m (u) := U p - U u
  let n (_ : E) := U p - U q
  have hm : Continuous m := continuous_const.sub hu
  have hn : Continuous n := continuous_const
  have hr₀ (u) : ε ≤ r u := (radius_bounds hε F p q u).1
  have hrc := radius_cont hf.continuous ε p q
  have hrp := radius_periodic hlift ε p q
  have hrl := radius_lip hM hlip ε p q
  have hp₁ : Periodic3 (prim G F p-prim G F q) := by
    intro x y hxy
    simp only [Pi.sub_apply,prim_periodic hp hlift p x y hxy,prim_periodic hp hlift q x y hxy]
  have hm₁ : HolderBound m a B := by
    intro x y
    rw [show m x - m y = U y-U x by unfold m; abel,norm_sub_rev]
    exact hU x y
  have hm₂ (x) : ‖m x‖ ≤ B := (hU p x).trans (mul_le_of_le_one_right hB
    (Real.rpow_le_one (td_nonneg p x) (td_le_one p x) (hb.le.trans hba)))
  have hn₁ : HolderBound n a (B * td p q^a) := by
    intro x y
    unfold n
    rw [sub_self,norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (td_nonneg x y) a)
  have hn₂ (_ : E) : ‖U p - U q‖ ≤ B * td p q ^ a := hU p q
  have hC' : 0 ≤ C*(1+M) := by positivity
  have h₁ := tangent_ibp hp₁ ((prim_smooth hg hf p).sub (prim_smooth hg hf q))
    (D := row G F p-row G F q) (fun u => (prim_deriv hg hf p u).sub (prim_deriv hg hf q u))
    hB hC' hR hQ hb hba ha hRc hA hr hv hm hm₁ hm₂ hε.1 hr₀ hrc hrp hM hrl hd
    (prim_diff_bound hC hM hε hL (hlip p q) hd (fun x r hr hx => (hK x r hr hx).2.2))
  have h₂ := tangent_ibp (prim_periodic hp hlift q) (prim_smooth hg hf q) (prim_deriv hg hf q)
    (by positivity : 0 ≤ B*td p q^a) hC' hR hQ hb hba ha hRc hA hr hv hn hn₁ hn₂
    hε.1 hr₀ hrc hrp hM hrl one_pos
    (prim_bound hC hM hε hL (fun x r hr hx => ⟨(hK x r hr hx).1,(hK x r hr hx).2.1⟩) p q)
  have hi := integrable_dq_cont (tan_cont hRc hm ((row_cont hg hf p).sub (row_cont hg hf q)))
  have hj := integrable_dq_cont (tan_cont hRc hn (row_cont hg hf q))
  dsimp only
  simp_rw [tangential_sub]
  rw [integral_add hi hj,mul_add]
  rw [Real.one_rpow,mul_one,← mul_assoc] at h₂
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end ColdSheet.Three.Geometry
