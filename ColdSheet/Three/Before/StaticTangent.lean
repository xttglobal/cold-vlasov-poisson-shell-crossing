/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.TangentSlice

/-! # Tangential cancellation on a single smooth time slice

This specializes Geometry.Charge, TangentIBP and TangentSlice to a fixed
exponent below a. The discarded power pays for the terminal time integral. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.BeforeTime
open Geometry

variable {r d a β ε M B C : ℝ}

lemma fraction_gain (hr : 0 < r) (hd : 0 < d) (hb : 0 < β) (hba : β ≤ a) (ha : a ≤ 1) :
    r^a * min 1 (d/r) ≤ d^β * r^(a-β) := by
  have hh : min 1 (d/r) ≤ (d/r)^β := by
    rcases le_total (d/r) 1 with h|h
    · exact (min_le_right _ _).trans
        (Real.self_le_rpow_of_le_one (div_pos hd hr).le h (hba.trans ha))
    · exact (min_le_left _ _).trans (Real.one_le_rpow h hb.le)
  refine (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hr.le a)).trans_eq ?_
  rw [Real.div_rpow hd.le hr.le,Real.rpow_sub hr]
  ring

lemma static_point {u v : ℝ} (hr : 0 < r) (hd : 0 < d) (hb : 0 < β) (hba : β ≤ a) (ha : a ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : u ≤ C * min 1 (d/r) / r^3) (hv : v ≤ C * min 1 (d/r) / r^2) :
    B * r^a * u + 2 * B * (1+M) * r^(a-1) * v ≤
      ((1+2*(1+M))*C * B) * d^β * r^(a-β-3) := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))) ?_
  rw [Real.rpow_sub hr,Real.rpow_one]
  let A := (1+2*(1+M))*C*B
  calc
    _ = A * (r^a * min 1 (d/r)) / r^3 := by unfold A; ring
    _ ≤ A * (d^β * r^(a-β)) / r^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (fraction_gain hr hd hb hba ha)
        (by unfold A; positivity)) (by positivity)
    _ = _ := by unfold A; rw [Real.rpow_sub hr (a-β) 3,Real.rpow_ofNat]; ring

lemma static_charge {P g h : Potential} {e : E}
    (hp : Periodic3 P) (hP : ContDiff ℝ 1 P)
    (hg : HolderBound g a B) (hgc : Continuous g)
    (hB : 0 ≤ B) (hb : 0 < β) (hba : β ≤ a) (ha : a ≤ 1)
    (hε : 0 < ε) (hh : ∀ x, ε ≤ h x) (hc : Continuous h) (hper : Periodic3 h)
    (hM : 0 ≤ M) (hl : ∀ x y, |h x-h y| ≤ M * ‖x-y‖) (he : ‖e‖ = 1)
    (hd : 0 < d) (hC : 0 ≤ C)
    (hder : ∀ x, |fderiv ℝ P x e| ≤ C * min 1 (d/h x) / h x^3)
    (hval : ∀ x, |P x| ≤ C * min 1 (d/h x) / h x^2) :
    |∫ x, g x * fderiv ℝ P x e ∂dq| ≤
      ((1+2*(1+M))*C * B) * d^β * ∫ x, h x ^ (a-β-3) ∂dq := by
  have hh' (x) := hε.trans_le (hh x)
  have hco (b : ℝ) : Continuous (fun x => h x ^ b) :=
    hc.rpow_const (fun x => Or.inl (hh' x).ne')
  have h₁ : Continuous (fun x => B * h x ^ a * |fderiv ℝ P x e|) :=
    (continuous_const.mul (hco a)).mul
      (((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs)
  have h₂ : Continuous (fun x => 2 * B * (1+M) * h x ^ (a-1) * |P x|) :=
    (continuous_const.mul (hco (a-1))).mul hP.continuous.abs
  refine (variable_ibp hp hP hg hgc hB (hb.trans_le hba)
    ha hε hh hc hper hM hl he).trans ?_
  rw [← integral_add (integrable_dq_cont h₁) (integrable_dq_cont h₂),← integral_const_mul]
  exact integral_mono (integrable_dq_cont (h₁.add h₂))
    ((integrable_dq_cont (hco (a-β-3))).const_mul _)
      (fun x => static_point (hh' x) hd hb hba ha hM hB hC (hder x) (hval x))

variable {P m : Field} {L D : E → Mat} {h : Potential} {a B C R Q M β ε d : ℝ}

def tanCost (M C R Q : ℝ) := 9 * ((1+2*(1+M))*C*(R*(1+Q)))

lemma tanCost_pos (hM : 0 ≤ M) (hC : 0 < C) (hR : 0 < R) (hQ : 0 ≤ Q) :
    0 < tanCost M C R Q := by unfold tanCost; positivity

lemma static_ibp (hp : Periodic3 P) (hP : ContDiff ℝ 1 P)
    (hD : ∀ u, HasFDerivAt P (D u) u)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hb : 0 < β) (hba : β ≤ a) (ha : a ≤ 1)
    (hL : Continuous fun u => recover (L u)) (hl : HolderBound L a Q)
    (hr : ∀ u, ‖recover (L u)‖ ≤ R)
    (hv : ∀ u v, ‖recover (L u) - recover (L v)‖ ≤ R * ‖L u - L v‖)
    (hm : Continuous m) (hm' : HolderBound m a B) (hbm : ∀ u, ‖m u‖ ≤ B)
    (hε : 0 < ε) (hh : ∀ x, ε ≤ h x) (hc : Continuous h) (hper : Periodic3 h)
    (hM : 0 ≤ M) (hlip : ∀ x y, |h x-h y| ≤ M * ‖x-y‖) (hd : 0 < d)
    (hval : ∀ u, ‖P u‖ ≤ C * min 1 (d/h u) / h u^2 ∧
      ‖D u‖ ≤ C * min 1 (d/h u) / h u^3) :
    ‖∫ u, tangent (L u) (D u) (m u) ∂dq‖ ≤
      tanCost M C R Q * B * d^β * ∫ u, h u ^ (a-β-3) ∂dq := by
  have hDc : Continuous D := by
    rw [show D = fderiv ℝ P from funext fun u => (hD u).fderiv.symm]
    exact hP.continuous_fderiv one_ne_zero
  let A := (1 + 2*(1+M))*C*(R*(1+Q)*B)
  refine (tan_sum_bound (R := A*d^β * ∫ u, h u ^ (a-β-3) ∂dq) hL hm hDc ?_).trans_eq ?_
  · intro ℓ hℓ i j
    let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hp' : Periodic3 (π ∘ P) := fun u v h => congrArg π (hp u v h)
    have hg := coeff_holder hℓ hR hQ hl hr hv hm' hbm i j
    have he (u : E) : fderiv ℝ (π ∘ P) u (axes j) = D u (axes j) i := by
      rw [(π.hasFDerivAt.comp u (hD u)).fderiv]
      rfl
    simp_rw [← he]
    refine static_charge hp' (π.contDiff.comp hP) hg (coeff_cont hL hm ℓ i j)
      (by positivity) hb hba ha hε hh hc hper hM hlip (axes.norm_eq_one j) hd hC ?_ ?_
    · intro u
      rw [he,← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le _ _).trans (((D u).le_opNorm _).trans ?_)
      rw [axes.norm_eq_one,mul_one]
      exact (hval u).2
    · intro u
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (P u) i).trans (hval u).1
  · unfold A tanCost
    ring

variable {G F U : Field} {p q : E}
lemma fixed_tangent
    (hg : ContDiff ℝ 1 G) (hp : Periodic3 G) (hf : ContDiff ℝ 1 F) (hlift : Lift F)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hb : 0 < β) (hba : β ≤ a) (ha : a ≤ 1)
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
      tanCost M (C*(1+M)) R Q * B * td p q ^ β *
        ((∫ u, (r u)^(a-β-3) ∂dq) + (∫ u, (r u)^(a-β-3) ∂dq)) := by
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
  have hn₁ : HolderBound n a (B * td p q^β) := by
    intro x y
    unfold n
    rw [sub_self,norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (td_nonneg x y) a)
  have hn₂ (_ : E) : ‖U p - U q‖ ≤ B * td p q ^ β := (hU p q).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd (td_le_one _ _) hba) hB)
  have hC' : 0 ≤ C*(1+M) := by positivity
  have h₁ := static_ibp hp₁ ((prim_smooth hg hf p).sub (prim_smooth hg hf q))
    (D := row G F p-row G F q) (fun u => (prim_deriv hg hf p u).sub (prim_deriv hg hf q u))
    hB hC' hR hQ hb hba ha hRc hA hr hv hm hm₁ hm₂ hε.1 hr₀ hrc hrp hM hrl hd
    (prim_diff_bound hC hM hε hL (hlip p q) hd (fun x r hr hx => (hK x r hr hx).2.2))
  have h₂ := static_ibp (prim_periodic hp hlift q) (prim_smooth hg hf q) (prim_deriv hg hf q)
    (by positivity : 0 ≤ B*td p q^β) hC' hR hQ hb hba ha hRc hA hr hv hn hn₁ hn₂
    hε.1 hr₀ hrc hrp hM hrl one_pos
    (prim_bound hC hM hε hL (fun x r hr hx => ⟨(hK x r hr hx).1,(hK x r hr hx).2.1⟩) p q)
  have hi := integrable_dq_cont (tan_cont hRc hm ((row_cont hg hf p).sub (row_cont hg hf q)))
  have hj := integrable_dq_cont (tan_cont hRc hn (row_cont hg hf q))
  dsimp only
  simp_rw [tangential_sub]
  rw [integral_add hi hj,mul_add]
  rw [Real.one_rpow,mul_one,← mul_assoc] at h₂
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end ColdSheet.Three.BeforeTime
