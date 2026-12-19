/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Jet
import ColdSheet.Three.Geometry.Distance
import ColdSheet.Three.Before.Matrix

/-! Bounded arrays of scalar Hölder functions and their divided differences. -/
noncomputable section
open Set BoundedContinuousFunction
open scoped BoundedContinuousFunction ContDiff
namespace ColdSheet.Three.Local

abbrev ScalarTuple := (E →ᵇ ℝ) × (Pair →ᵇ ℝ)
def ScalarRaw := ScalarTuple
instance : NormedAddCommGroup ScalarRaw := inferInstanceAs (NormedAddCommGroup ScalarTuple)
instance : NormedSpace ℝ ScalarRaw := inferInstanceAs (NormedSpace ℝ ScalarTuple)
def scalarSub (α : ℝ) : Submodule ℝ ScalarRaw where
  carrier := {u | Periodic3 u.1 ∧ ∀ p, u.2 p = (u.1 p.x - u.1 p.y) / td p.x p.y ^ α}
  zero_mem' := ⟨fun _ _ _ => rfl,fun p => by change (0:ℝ) = (0 - 0) / _; simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨fun a b h => congrArg₂ (· + ·) (hx.1 a b h) (hy.1 a b h),fun p => ?_⟩
    change x.2 p + y.2 p = (x.1 p.x + y.1 p.x - (x.1 p.y + y.1 p.y)) / _
    rw [hx.2,hy.2,add_sub_add_comm,add_div]
  smul_mem' := by
    intro c x hx
    refine ⟨fun a b h => congrArg (c • ·) (hx.1 a b h),fun p => ?_⟩
    change c * x.2 p = (c * x.1 p.x - c * x.1 p.y) / _
    rw [hx.2,← mul_sub,mul_div_assoc]

abbrev Scalar (α : ℝ) : Type := scalarSub α
variable {α : ℝ}
def read (u : Scalar α) : Potential := u.val.1
lemma read_periodic (u : Scalar α) : Periodic3 (read u) := u.property.1
lemma read_cont (u : Scalar α) : Continuous (read u) := u.val.1.continuous
lemma read_norm (u : Scalar α) (p : E) : ‖read u p‖ ≤ ‖u‖ :=
  (u.val.1.norm_coe_le_norm p).trans (le_max_left _ _)

lemma read_holder (u : Scalar α) : HolderBound (read u) α ‖u‖ := by
  intro x y
  by_cases ht : td x y = 0
  · rw [read_periodic u x y ((Geometry.td_zero_iff _ _).mp ht),sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg u) (Real.rpow_nonneg (td_nonneg _ _) _)
  have h : ‖u.val.2 ⟨x,y⟩‖ ≤ ‖u‖ := (u.val.2.norm_coe_le_norm _).trans (le_max_right _ _)
  have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (td_nonneg x y) (Ne.symm ht)) α
  rw [u.property.2,norm_div,Real.norm_of_nonneg hpos.le,div_le_iff₀ hpos] at h
  exact h

lemma read_ext {u v : Scalar α} (h : ∀ q, read u q = read v q) : u = v := by
  have he : u.val.1 = v.val.1 := BoundedContinuousFunction.ext h
  refine Subtype.ext (Prod.ext he (BoundedContinuousFunction.ext fun p => ?_))
  rw [u.property.2,v.property.2,he]

lemma scalar_mem {f : Potential} {C : ℝ} (hC : 0 ≤ C) (hp : Periodic3 f)
    (hc : Continuous f) (hb : ∀ p, ‖f p‖ ≤ C) (hh : HolderBound f α C) :
    ∃ u : Scalar α, read u = f ∧ ‖u‖ ≤ C := by
  let g := fun p : Pair => (f p.x - f p.y) / td p.x p.y ^ α
  have hg (p) : ‖g p‖ ≤ C := by
    have hd := Real.rpow_nonneg (td_nonneg p.x p.y) α
    unfold g
    rw [norm_div,Real.norm_of_nonneg hd]
    exact div_le_of_le_mul₀ hd hC (hh _ _)
  let v := ofNormedAddCommGroup f hc C hb
  let w := ofNormedAddCommGroupDiscrete g C hg
  exact ⟨⟨(v,w),hp,fun _ => rfl⟩,rfl,max_le ((BoundedContinuousFunction.norm_le hC).mpr hb)
    ((BoundedContinuousFunction.norm_le hC).mpr hg)⟩

theorem mul_mem (u v : Scalar α) :
    ∃ w : Scalar α, read w = (fun p => read u p * read v p) ∧ ‖w‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  apply scalar_mem (by positivity)
    (fun x y h => congrArg₂ (· * ·) (read_periodic u x y h) (read_periodic v x y h))
    ((read_cont u).mul (read_cont v))
  · intro p
    rw [norm_mul]
    exact mul_le_mul ((read_norm u p).trans (le_mul_of_one_le_left (norm_nonneg u) one_le_two))
      (read_norm v p) (norm_nonneg _) (by positivity)
  intro p q
  rw [show read u p * read v p - read u q * read v q =
    (read u p - read u q) * read v p + read u q * (read v p - read v q) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h := mul_nonneg (norm_nonneg u) (Real.rpow_nonneg (td_nonneg p q) α)
  refine (add_le_add (mul_le_mul (read_holder u _ _) (read_norm v _) (norm_nonneg _) h)
    (mul_le_mul (read_norm u _) (read_holder v _ _) (norm_nonneg _) (norm_nonneg u))).trans_eq ?_
  ring

def product (α : ℝ) : Scalar α →L[ℝ] Scalar α →L[ℝ] Scalar α := by
  let m := fun u v : Scalar α => (mul_mem u v).choose
  have hm (u v : Scalar α) : read (m u v) = fun p => read u p * read v p := (mul_mem u v).choose_spec.1
  refine LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ m ?_ ?_ ?_ ?_) 2
    (fun u v => (mul_mem u v).choose_spec.2)
  · intro u v w
    apply read_ext
    intro p
    change read (m _ _) p = read (m u w) p + read (m v w) p
    rw [hm,hm,hm]
    exact add_mul _ _ _
  · intro c u v
    apply read_ext
    intro p
    change read (m _ _) p = c * read (m u v) p
    rw [hm,hm]
    exact mul_assoc _ _ _
  · intro u v w
    apply read_ext
    intro p
    change read (m _ _) p = read (m u v) p + read (m u w) p
    rw [hm,hm,hm]
    exact mul_add _ _ _
  · intro c u v
    apply read_ext
    intro p
    change read (m _ _) p = c * read (m u v) p
    rw [hm,hm]
    exact mul_left_comm _ _ _

lemma read_product (u v : Scalar α) (p) : read (product α u v) p = read u p * read v p :=
  congrFun (mul_mem u v).choose_spec.1 _

end ColdSheet.Three.Local
