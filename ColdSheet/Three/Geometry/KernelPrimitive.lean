/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.KernelDiff
import ColdSheet.Three.Geometry.Radius

/-! # The two periodic primitives in the difference of two fields -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry

def prim (G F : Field) (p u : E) := -G (F p - F u)
def row (G F : Field) (p u : E) := (fderiv ℝ G (F p - F u)).comp (fderiv ℝ F u)

variable {p q : E} {G F : Field} {C M d ε r : ℝ} {L : Mat}

lemma prim_periodic (hp : Periodic3 G) (hF : Lift F) (p : E) : Periodic3 (prim G F p) :=
  fun x y h => congrArg Neg.neg (hp (F p-F x) (F p-F y) (by
    rw [proj_sub,proj_sub,lift_td_eq hF h]))

lemma prim_smooth (hg : ContDiff ℝ 1 G) (hf : ContDiff ℝ 1 F) (p : E) :
    ContDiff ℝ 1 (prim G F p) := (hg.comp (contDiff_const.sub hf)).neg

lemma prim_deriv (hg : ContDiff ℝ 1 G) (hf : ContDiff ℝ 1 F) (p u : E) :
    HasFDerivAt (prim G F p) (row G F p u) u := by
  have ha := (hf.differentiable one_ne_zero u).hasFDerivAt.const_sub (F p)
  have hb := ((hg.differentiable one_ne_zero _).hasFDerivAt.comp u ha).neg
  have he : -(fderiv ℝ G (F p - F u)).comp (-fderiv ℝ F u) = row G F p u := by
    ext x
    simp [row]
  rwa [he] at hb

lemma grow_comp (hM : 0 ≤ M) (hL : ‖L‖ ≤ M) (hr : 0 < r)
    {D : Mat} {A : ℝ} (hA : 0 ≤ A) (hd : ‖D‖ ≤ A/r^3) :
    ‖D.comp L‖ ≤ (A * (1+M)) / r^3 := by
  refine (D.opNorm_comp_le L).trans ?_
  refine (mul_le_mul hd (hL.trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

lemma radius_le (ε : ℝ) (F : Field) (p q u : E) :
    radius ε F p q u ≤ ε + td (F p - F u) 0 ∧
    radius ε F p q u ≤ ε + td (F q - F u) 0 := by
  have he (v : E) : td (v-F u) 0 = td v (F u) := by
    rw [← norm_wrap,sub_zero,norm_wrap]
  rw [he,he]
  exact ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩

lemma prim_diff_bound (hC : 0 ≤ C) (hM : 0 ≤ M) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hL : ∀ u, ‖fderiv ℝ F u‖ ≤ M) (hxy : td (F p) (F q) ≤ M*d) (hd : 0 < d)
    (hK : ∀ x r, 0 < r → r ≤ ε + td x 0 → ∀ y d, 0 < d → r ≤ ε + td y 0 →
      td x y ≤ M*d → ‖G x-G y‖ ≤ C * min 1 (d/r) / r^2 ∧
      ‖fderiv ℝ G x-fderiv ℝ G y‖ ≤ C * min 1 (d/r) / r^3) (u : E) :
    let r := radius ε F p q u
    ‖(prim G F p - prim G F q) u‖ ≤ C*(1+M) * min 1 (d/r) / r^2 ∧
    ‖(row G F p - row G F q) u‖ ≤ C*(1+M) * min 1 (d/r) / r^3 := by
  have hr := hε.1.trans_le (radius_bounds hε F p q u).1
  obtain ⟨hp,hq⟩ := radius_le ε F p q u
  obtain ⟨h₁,h₂⟩ := hK _ _ hr hp _ d hd hq (by rw [td_sub_right]; exact hxy)
  let r := radius ε F p q u
  have hr' : 0 < r := hr
  have hc : C ≤ C*(1+M) := le_mul_of_one_le_right hC (le_add_of_nonneg_right hM)
  dsimp only [Pi.sub_apply,prim,row]
  constructor
  · rw [neg_sub_neg,norm_sub_rev]
    exact h₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity))
  · rw [← ContinuousLinearMap.sub_comp, mul_right_comm C]
    exact grow_comp hM (hL u) hr (by positivity) h₂

lemma prim_bound (hC : 0 ≤ C) (hM : 0 ≤ M) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hL : ∀ u, ‖fderiv ℝ F u‖ ≤ M)
    (hK : ∀ x r, 0 < r → r ≤ ε + td x 0 →
      ‖G x‖ ≤ C/r^2 ∧ ‖fderiv ℝ G x‖ ≤ C/r^3) (p q u : E) :
    let r := radius ε F p q u
    ‖prim G F q u‖ ≤ C*(1+M) * min 1 (1/r) / r^2 ∧
    ‖row G F q u‖ ≤ C*(1+M) * min 1 (1/r) / r^3 := by
  have hh := radius_bounds hε F p q u
  have hr := hε.1.trans_le hh.1
  obtain ⟨h₁,h₂⟩ := hK _ _ hr (radius_le ε F p q u).2
  have hc : C ≤ C*(1+M) := le_mul_of_one_le_right hC (le_add_of_nonneg_right hM)
  dsimp only [prim]
  rw [min_eq_left ((one_le_div hr).mpr hh.2),mul_one,norm_neg]
  exact ⟨h₁.trans (div_le_div_of_nonneg_right hc (by positivity)),
    grow_comp hM (hL u) hr hC h₂⟩

end ColdSheet.Three.Geometry
