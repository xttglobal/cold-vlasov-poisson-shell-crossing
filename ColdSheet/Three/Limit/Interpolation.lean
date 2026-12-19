/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Regular

/-! # Position control implies velocity and deformation control

Use the same step r for time and space. The position error C r² therefore
gives a velocity error O(r) and deformation error O(r + r^β).
No spatial derivative of the acceleration is needed. -/
noncomputable section
open Set Metric
namespace ColdSheet.Three.Limit
variable {X Y : Sheet} {a b r C B β T : ℝ}

private theorem secant {u v w : E} (hr : 0 < r) (hu : ‖u‖ ≤ C*r^2) (hv : ‖v‖ ≤ C*r^2)
    {M : ℝ} (he : ‖u-v-r • w‖ ≤ M*r) : ‖w‖ ≤ 2*C*r + M := by
  apply le_of_mul_le_mul_right _ hr
  calc
    ‖w‖ * r = ‖r • w‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm]
    _ = ‖(u-v) - (u-v-r • w)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖u-v‖ + ‖u-v-r • w‖ := norm_sub_le _ _
    _ ≤ (C*r^2+C*r^2)+M*r :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add hu hv)) he
    _ = (2*C*r+M)*r := by ring

private theorem time_secant {f f' : ℝ → E} {w : E} {M : ℝ}
    (hr : 0 < r) (hab : b-a = r)
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (he : ∀ s ∈ Icc a b, ‖f' s - w‖ ≤ M)
    (hfa : ‖f a‖ ≤ C*r^2) (hfb : ‖f b‖ ≤ C*r^2) :
    ‖w‖ ≤ 2*C*r + M := by
  have ha : a ≤ b := sub_nonneg.mp (hab ▸ hr.le : 0 ≤ b-a)
  have hg (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun t => f t - t • w) (f' s - w) (Icc a b) s := by
    have h := (hd s hs).sub (((hasDerivAt_id' s).smul_const w).hasDerivWithinAt)
    simpa only [one_smul] using! h
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hg he
    (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha)
  refine secant hr hfb hfa ?_
  rw [← hab, sub_smul, sub_sub_sub_comm]
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha)] at h
  exact h

/-- At every time use a forward or backward difference staying in the slab. -/
theorem velocity {L : ℝ} (hr : 0 < r) (hs : 2*r ≤ T) (hL : 0 ≤ L)
    (hx : Kinematic X (Icc 0 T)) (hy : Kinematic Y (Icc 0 T))
    (hlx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ q, ‖X.v s q - X.v t q‖ ≤ L * |s-t|)
    (hly : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ q, ‖Y.v s q - Y.v t q‖ ≤ L * |s-t|)
    (hp : ∀ s ∈ Icc 0 T, ∀ q, ‖X.x s q - Y.x s q‖ ≤ C*r^2)
    {t : ℝ} (ht : t ∈ Icc 0 T) (q : E) :
    ‖X.v t q - Y.v t q‖ ≤ (2*C + 2*L)*r := by
  obtain ⟨u,v,hu,hv,hut,htv,huv⟩ :
      ∃ u v : ℝ, 0 ≤ u ∧ v ≤ T ∧ u ≤ t ∧ t ≤ v ∧ v-u = r := by
    by_cases h : t+r ≤ T
    · exact ⟨t,t+r,ht.1,h,le_rfl,le_add_of_nonneg_right hr.le,add_sub_cancel_left _ _⟩
    · exact ⟨t-r,t,by linarith,ht.2,sub_le_self _ hr.le,le_rfl,sub_sub_cancel _ _⟩
  have hi := Icc_subset_Icc hu hv
  have huv' := hut.trans htv
  rw [add_mul]
  refine time_secant (f := fun s => X.x s q - Y.x s q)
    (f' := fun s => X.v s q - Y.v s q) hr huv ?_ ?_
    (hp u (hi (left_mem_Icc.mpr huv')) q) (hp v (hi (right_mem_Icc.mpr huv')) q)
  · intro s hs'
    exact (((hx s (hi hs')).2.2 q).sub ((hy s (hi hs')).2.2 q)).mono hi
  · intro s hs'
    have hst : |s-t| ≤ r := abs_le.mpr ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (hlx s (hi hs') t ht q)
      (hly s (hi hs') t ht q)).trans ?_)
    rw [← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst hL) zero_le_two

theorem deformation {f g : Field} (hr : 0 < r) (hC : 0 ≤ C) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : HolderBound (fderiv ℝ f) β B) (hg' : HolderBound (fderiv ℝ g) β B)
    (hp : ∀ q, ‖f q - g q‖ ≤ C*r^2) (q : E) :
    ‖fderiv ℝ f q - fderiv ℝ g q‖ ≤ 2*C*r + 2*B*r^β := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  have hru : ‖r • u‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
  let D := fun x => fderiv ℝ f x - fderiv ℝ g x
  have hd (p : E) (_ : p ∈ closedBall q r) :
      HasFDerivWithinAt (fun x => f x - g x) (D p) (closedBall q r) p :=
    ((hf p).hasFDerivAt.sub (hg p).hasFDerivAt).hasFDerivWithinAt
  have hb (p : E) (h : p ∈ closedBall q r) : ‖D p - D q‖ ≤ 2*B*r^β := by
    have ht : td p q ≤ r := (td_le_norm_sub p q).trans (by rwa [← dist_eq_norm])
    unfold D
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (hf' p q) (hg' p q)).trans ?_)
    rw [← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (td_nonneg _ _) ht hβ) hB) zero_le_two
  have hy : q + r • u ∈ closedBall q r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,hru]
  have h := (convex_closedBall q r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hd hb (mem_closedBall_self hr.le) hy
  rw [add_sub_cancel_left, hru, map_smul] at h
  exact secant hr (hp (q+r • u)) (hp q) h

end ColdSheet.Three.Limit
