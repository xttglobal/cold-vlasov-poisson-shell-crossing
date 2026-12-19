/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Shift
import ColdSheet.Three.Geometry.ContactLimit

/-! # Directional size bounds on a time slice -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {Γ χ : Potential} {X Y : Sheet} {w : Window}
  {s t ε M Q R C β ω : ℝ}

def direction (Y : Sheet) (v : E) (s : ℝ) (u : E) := A Y s u v

def dirTerm (G : Field) (Y : Sheet) (v : E) (s : ℝ) (p u : E) :=
  fderiv ℝ G (Y.x s p - Y.x s u) (direction Y v s p - direction Y v s u)

lemma dir_holder {a : ℝ} (ha : HolderBound (A Y s) a Q) (v : E) :
    HolderBound (direction Y v s) a (Q*‖v‖) := by
  intro p q
  change ‖(A Y s p - A Y s q) v‖ ≤ _
  exact ((A Y s p - A Y s q).le_of_opNorm_le (ha p q) v).trans_eq (mul_right_comm _ _ _)

lemma dir_tan_size {G : Field} (hg : ContDiff ℝ 1 G) (hp : Periodic3 G)
    (hy : MapClass X Y w t) (hs : s ∈ w.interval t)
    (hb : 0 < β) (hmin : β ≤ w.aMin) (hmax : w.BStar ≤ Q)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hε : ε ∈ Ioc (0:ℝ) 1)
    (hL : ∀ u, ‖A Y s u‖ ≤ M) (hlip : ∀ u v, td (Y.x s u) (Y.x s v) ≤ M * td u v)
    (hr : ∀ u, (jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0) ∧
       ‖recover (A Y s u)‖ ≤ R)
    (hv : ∀ u v, ‖recover (A Y s u) - recover (A Y s v)‖ ≤ R * ‖A Y s u - A Y s v‖)
    (hK : ∀ x r, 0 < r → r ≤ ε + td x 0 → ‖G x‖ ≤ C/r^2 ∧ ‖fderiv ℝ G x‖ ≤ C/r^3)
    (p v : E) :
    let T := tangential G (Y.x s) (direction Y v s) p
    Integrable T dq ∧ ‖∫ u, T u ∂dq‖ ≤ tanCost M (C*(1+M)) R Q * (Q*‖v‖) *
      ∫ u, graded β 1 (radii Y ε p p (s,u)) ∂dq := by
  obtain ⟨hba,ha,hf,hA⟩ := class_slice hy hmin hmax hs
  have hAc := continuous_of_holder (hb.trans_le hba) hA
  have hrc : Continuous (fun u => recover (A Y s u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (recover_smooth (hr u).1).continuousAt.comp hAc.continuousAt
  let m := fun u => direction Y v s p - direction Y v s u
  have hm : Continuous m := continuous_const.sub (hAc.clm_apply continuous_const)
  have hu := dir_holder hA v
  have hm' : HolderBound m (w.α s) (Q*‖v‖) := by
    intro u x
    rw [show m u - m x = direction Y v s x - direction Y v s u by unfold m; abel,norm_sub_rev]
    exact hu u x
  have hbm (u) : ‖m u‖ ≤ Q*‖v‖ := (hu p u).trans (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (td_nonneg _ _) (td_le_one _ _) (hb.le.trans hba)))
  have hlift := (hy.2.1.1 s hs).1
  have h := tangent_ibp (prim_periodic hp hlift p) (prim_smooth hg hf p) (prim_deriv hg hf p)
    (by positivity : 0 ≤ Q*‖v‖) (by positivity : 0 ≤ C*(1+M)) hR hQ hb hba ha hrc hA
    (fun u => (hr u).2) hv hm hm' hbm hε.1 (fun u => (radius_bounds hε (Y.x s) p p u).1)
    (radius_cont hf.continuous ε p p) (radius_periodic hlift ε p p) hM
    (radius_lip hM hlip ε p p) one_pos (prim_bound hC hM hε hL hK p p)
  rw [Real.one_rpow,mul_one] at h
  exact ⟨integrable_dq_cont (tan_cont hrc hm (row_cont hg hf p)),h⟩

lemma scalar_small {r a x : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hb : 0 < β) (hba : β+β ≤ a)
    (hR : 0 ≤ R) (hω : 0 < ω)
    (hx : x ≤ R*r^a) (hx' : x ≤ ω^2) :
    x ≤ (R+1)*ω * capped β 1 r := by
  have hp := Real.rpow_nonneg hr.1 β
  rw [capped,div_one,min_eq_right (Real.rpow_le_one hr.1 hr.2 hb.le)]
  rcases le_total (r^β) ω with h|h
  · have hl := Real.rpow_le_rpow_of_exponent_ge' hr.1 hr.2 (add_nonneg hb.le hb.le) hba
    rw [Real.rpow_add_of_nonneg hr.1 hb.le hb.le] at hl
    refine (hx.trans (mul_le_mul_of_nonneg_left hl hR)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      h hp (by positivity)) hp
  · refine hx'.trans ?_
    rw [pow_two]
    exact mul_le_mul (le_mul_of_one_le_left hω.le (le_add_of_nonneg_left hR)) h hω.le (by positivity)

lemma dir_contact_size (hg : IsGreen Γ K) (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (hy : MapClass X Y w t) (hs : s ∈ w.interval t)
    (hb : 0 < β) (hmin : β+β ≤ w.aMin) (hmax : w.BStar ≤ Q)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hω : 0 < ω)
    (hr : ∀ u, (jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0) ∧
       ‖recover (A Y s u)‖ ≤ R)
    (hdef : ∀ p q, td (Y.x s q) (Y.x s p) ≤ ε →
      ‖contactDefect (A Y s q) (A Y s p)‖ ≤ ω^2)
    (p v u : E) :
    let G := softened K χ ε
    ‖dirTerm G Y v s p u - tangential G (Y.x s) (direction Y v s) p u‖ ≤
      R*Q*‖v‖ + (R*Q+1)*ω*‖v‖ * profile β 1 χ ε Y p (s,u) := by
  obtain ⟨hba,_,_,hA⟩ := class_slice hy hmin hmax hs
  let L := A Y s u
  let N := contactDefect L (A Y s p)
  let b := bumpValue χ ε Y p (s,u)
  have he : dirTerm (softened K χ ε) Y v s p u -
      tangential (softened K χ ε) (Y.x s) (direction Y v s) p u = N v - b • N v := by
    unfold dirTerm
    rw [soft_tensor hg hχ hε (hr u).1,add_apply,smul_apply,sub_smul,one_smul]
    exact add_sub_cancel_left (tangential (softened K χ ε) (Y.x s) (direction Y v s) p u)
      (N v - b • N v)
  have hn : ‖N‖ ≤ R*Q*td u p^(w.α s) := by
    have hv := hA p u
    rw [td_comm] at hv
    rw [mul_assoc]
    exact ((contact L).opNorm_comp_le _).trans (mul_le_mul (contact_norm (hr _).2)
      hv (norm_nonneg _) hR)
  have hn' := hn.trans (mul_le_of_le_one_right (mul_nonneg hR hQ)
    (Real.rpow_le_one (td_nonneg _ _) (td_le_one _ _) (by linarith only [hba,hb])))
  dsimp only
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (N.le_of_opNorm_le hn' _) ?_)
  change ‖b • N v‖ ≤ _ * (|b| * capped β 1 (td u p))
  rw [norm_smul,Real.norm_eq_abs]
  by_cases hzero : b = 0
  · simp [hzero]
  obtain ⟨_,_,hbound⟩ := bump_bound hχ
  have hn₂ := hdef p u ((hbound _ hε.1 _ _).2 hzero)
  have hx := scalar_small ⟨td_nonneg u p,td_le_one u p⟩ hb hba (mul_nonneg hR hQ) hω hn hn₂
  exact (mul_le_mul_of_nonneg_left (N.le_of_opNorm_le hx v) (abs_nonneg b)).trans_eq (by ring)

end ColdSheet.Three.Geometry
