/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Schauder
import ColdSheet.Three.Local.Physical
import ColdSheet.Three.Before.DensityHolder

/-! Change labels at a regular time. The two initial vectors required by
the short-time problem are the Eulerian velocity and the Eulerian force. -/
noncomputable section
open Set ColdSheet.Three.BeforeTime
open scoped ContDiff Topology
namespace ColdSheet.Three.Local

variable {α M j D : ℝ} {Y V : Field}

lemma right_cancel_bound (hc : ContDiff ℝ ∞ Y) (hj : 0 < j) (hD : 0 < D)
    (hm : ∀ q, ‖fderiv ℝ Y q‖ ≤ M) (hp : ∀ q, j ≤ jac Y q)
    (hd : ∀ L : Mat, ‖L‖ ≤ M → ∀ v, Geometry.jac L * ‖v‖ ≤ D*M^2*‖L v‖)
    (p : E) (A : Mat) : ‖A‖ ≤ ‖A.comp (fderiv ℝ Y p)‖ * (D*M^2/j) := by
  obtain ⟨e,he⟩ := equiv_derivative hc (fun q => hj.trans_le (hp q)) p
  have he' := he.fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  obtain ⟨v,rfl⟩ := e.surjective w
  have hv : ‖v‖ ≤ D*M^2/j * ‖e v‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hj,mul_comm]
    have h := (mul_le_mul_of_nonneg_right (hp p) (norm_nonneg v)).trans
      (hd _ (hm p) v)
    rwa [he'] at h
  rw [mul_assoc]
  have h := (A.comp (fderiv ℝ Y p)).le_opNorm v
  rw [ContinuousLinearMap.comp_apply,he'] at h
  rw [he']
  exact h.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

theorem velocity_jet (ha : α ∈ Ioo (0:ℝ) 1) (hM : 0 < M) (hj : 0 < j) (hD : 0 < D)
    (hy : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hm : ∀ q, ‖fderiv ℝ Y q‖ ≤ M) (hp : ∀ q, j ≤ jac Y q)
    (hh : HolderBound (fderiv ℝ Y) α M)
    (hd : ∀ L : Mat, ‖L‖ ≤ M → ∀ v, Geometry.jac L * ‖v‖ ≤ D*M^2*‖L v‖)
    (hvp : Periodic3 V) (hvc : ContDiff ℝ ∞ V) (hv : ∀ q, ‖V q‖ ≤ M)
    (hvm : ∀ q, ‖fderiv ℝ V q‖ ≤ M) (hvh : HolderBound (fderiv ℝ V) α M) :
    let B := D*M^2/j
    ∃ v : Jet α, val v = V ∘ Function.invFun Y ∧ ‖v‖ ≤ M + M*B + (M+M*B*M)*B^α*B := by
  intro B
  have hB : 0 < B := by unfold B; positivity
  have hj' (p) := hj.trans_le (hp p)
  have hb := hy.bijective hc hj'
  let W := V ∘ Function.invFun Y
  have hs : ContDiff ℝ ∞ W := hvc.comp (smooth_inverse hc hj' hb)
  have hper : Periodic3 W := by
    intro x y h
    apply hvp
    have he := congrArg proj (hy.inv hb x y h)
    rw [proj_sub,proj_sub,h] at he
    exact sub_left_injective he
  have he (p : E) : (fderiv ℝ W (Y p)).comp (fderiv ℝ Y p) = fderiv ℝ V p := by
    rw [← fderiv_comp p (hs.differentiable (by simp) _) (hc.differentiable (by simp) _),
      show W ∘ Y = V from funext fun q => congrArg V (Function.leftInverse_invFun hb.1 q)]
  have hg (x) : ‖fderiv ℝ W x‖ ≤ M*B := by
    obtain ⟨p,rfl⟩ := hb.2 x
    exact (right_cancel_bound hc hj hD hm hp hd p _).trans
      (mul_le_mul_of_nonneg_right ((congrArg norm (he p)).le.trans (hvm p)) hB.le)
  have hU : 0 ≤ (M+M*B*M)*B^α*B := by positivity
  refine jet_mem ha.1 (by positivity) hper (hs.differentiable (by simp))
    (fun q => (hv _).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right hU))) (fun q => (hg q).trans
        ((le_add_of_nonneg_left hM.le).trans (le_add_of_nonneg_right hU))) ?_
  intro x y
  obtain ⟨p,rfl⟩ := hb.2 x
  obtain ⟨q,rfl⟩ := hb.2 y
  have hl := inverse_lip hy hc hb hD hM hj hm hp hd (Y p) (Y q)
  rw [Function.leftInverse_invFun hb.1,Function.leftInverse_invFun hb.1] at hl
  have hh' := Real.rpow_le_rpow (td_nonneg _ _) hl ha.1.le
  rw [Real.mul_rpow hB.le (td_nonneg _ _)] at hh'
  have hsplit : (fderiv ℝ W (Y p)-fderiv ℝ W (Y q)).comp (fderiv ℝ Y p) =
      (fderiv ℝ V p - fderiv ℝ V q) -
      (fderiv ℝ W (Y q)).comp (fderiv ℝ Y p - fderiv ℝ Y q) := by
    rw [← he,← he]
    ext z i
    simp
  refine (right_cancel_bound hc hj hD hm hp hd p _).trans ?_
  rw [hsplit]
  have hn := (norm_sub_le _ _).trans (add_le_add (hvh p q)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hg (Y q)) (hh p q) (norm_nonneg _) (by positivity))))
  have hr := mul_le_mul_of_nonneg_left hh' (show 0 ≤ M+M*B*M by positivity)
  refine (mul_le_mul_of_nonneg_right (hn.trans (le_trans ?_ hr)) hB.le).trans ?_
  · exact le_of_eq (by ring)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Real.rpow_nonneg (td_nonneg _ _) _))
    exact le_of_eq (by ring)

end ColdSheet.Three.Local
