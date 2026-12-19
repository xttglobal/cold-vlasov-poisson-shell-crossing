/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Charge
import ColdSheet.Three.Geometry.TangentData

/-! # Integration by parts for the reconstructed tangential tensor -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

variable {P m : Field} {L D : E → Mat} {h : Potential} {a B C R Q M β ε d : ℝ}

def tanCost (M C R Q : ℝ) := 9 * ((1+2*(1+M))*C*(R*(1+Q)))

lemma tanCost_pos (hM : 0 ≤ M) (hC : 0 < C) (hR : 0 < R) (hQ : 0 ≤ Q) :
    0 < tanCost M C R Q := by unfold tanCost; positivity

lemma tangent_ibp (hp : Periodic3 P) (hP : ContDiff ℝ 1 P)
    (hD : ∀ u, HasFDerivAt P (D u) u)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hb : 0 < β) (hba : β ≤ a) (ha : a ≤ 1/2)
    (hL : Continuous fun u => recover (L u)) (hl : HolderBound L a Q)
    (hr : ∀ u, ‖recover (L u)‖ ≤ R)
    (hv : ∀ u v, ‖recover (L u) - recover (L v)‖ ≤ R * ‖L u - L v‖)
    (hm : Continuous m) (hm' : HolderBound m a B) (hbm : ∀ u, ‖m u‖ ≤ B)
    (hε : 0 < ε) (hh : ∀ x, ε ≤ h x) (hc : Continuous h) (hper : Periodic3 h)
    (hM : 0 ≤ M) (hlip : ∀ x y, |h x-h y| ≤ M * ‖x-y‖) (hd : 0 < d)
    (hval : ∀ u, ‖P u‖ ≤ C * min 1 (d/h u) / h u^2 ∧
      ‖D u‖ ≤ C * min 1 (d/h u) / h u^3) :
    ‖∫ u, tangent (L u) (D u) (m u) ∂dq‖ ≤
      tanCost M C R Q * B * d^a * ∫ u, graded β d (h u) ∂dq := by
  have hDc : Continuous D := by
    rw [show D = fderiv ℝ P from funext fun u => (hD u).fderiv.symm]
    exact hP.continuous_fderiv one_ne_zero
  let A := (1 + 2*(1+M))*C*(R*(1+Q)*B)
  refine (tan_sum_bound (R := A*d^a * ∫ u, graded β d (h u) ∂dq) hL hm hDc ?_).trans_eq ?_
  · intro ℓ hℓ i j
    let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hp' : Periodic3 (π ∘ P) := fun u v h => congrArg π (hp u v h)
    have hg := coeff_holder hℓ hR hQ hl hr hv hm' hbm i j
    have he (u : E) : fderiv ℝ (π ∘ P) u (axes j) = D u (axes j) i := by
      rw [(π.hasFDerivAt.comp u (hD u)).fderiv]
      rfl
    simp_rw [← he]
    refine charge_ibp hp' (π.contDiff.comp hP) hg (coeff_cont hL hm ℓ i j)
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

end ColdSheet.Three.Geometry
