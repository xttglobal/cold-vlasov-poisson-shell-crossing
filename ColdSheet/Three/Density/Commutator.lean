/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.HolderFromSecond

/-! # A commutator estimate by first-order remainders

Freeze the multiplier at the base point of each Taylor expansion.
Subtract expansions on three edges of a triangle to compare derivatives. -/
noncomputable section
open Real Set
namespace ColdSheet.Three.Density

variable {g u : Field} {f : Potential} {α A U D : ℝ}

def bracket (g u : Field) (f : Potential) (x : E) : Mat :=
  fderiv ℝ g x - f x • fderiv ℝ u x

def rem (g u : Field) (f : Potential) (x y : E) : E :=
  g y - g x - f x • (u y - u x) - bracket g u f x (y-x)

lemma lip_sub (hu : Differentiable ℝ u) (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ U) (p q : E) :
    ‖u p - u q‖ ≤ U * ‖p-q‖ :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hu x) (fun x _ => hb x) (mem_univ q) (mem_univ p)

lemma second_lip (hu : Differentiable ℝ u) (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ U) (p h : E) :
    ‖secondDiff u p h‖ ≤ 2 * (U * ‖h‖) := by
  have ha := lip_sub hu hb (p+h) p
  have hb' := lip_sub hu hb (p-h) p
  rw [add_sub_cancel_left] at ha
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at hb'
  rw [show secondDiff u p h = (u (p+h)-u p) + (u (p-h)-u p) by
    rw [secondDiff,two_smul]; abel,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ha hb')

lemma remainder_bound (hg : Differentiable ℝ g) (hu : Differentiable ℝ u)
    (hα : 0 < α) (ha : 0 ≤ A) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hf : HolderBound f α D) (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ U)
    (hd : ∀ x v, ‖secondDiff g x v - f x • secondDiff u x v‖ ≤ A * ‖v‖ * ‖v‖^α)
    (x y : E) :
    ‖rem g u f x y‖ ≤ ((A+2*D*U)*stepFactor α) * ‖y-x‖ * ‖y-x‖^α := by
  let w := fun z => g z - f x • u z
  have hw : Differentiable ℝ w := hg.sub (hu.const_smul (f x))
  have hsc (v : E) : ‖secondDiff w (x+v) v‖ ≤ (A+2*D*U) * ‖v‖ * ‖v‖^α := by
    let z := x+v
    have he : secondDiff w z v = secondDiff g z v - f z • secondDiff u z v +
        (f z - f x) • secondDiff u z v := by
      simp only [w,secondDiff,two_smul,sub_smul,smul_add,smul_sub]
      abel
    have htd : td z x ≤ ‖v‖ := by
      simpa only [z,add_sub_cancel_left] using td_le_norm_sub z x
    have hle := (hf z x).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (td_nonneg _ _) htd hα.le) hD)
    change ‖secondDiff w z v‖ ≤ _
    rw [he]
    have hmul := mul_le_mul hle (second_lip hu hb z v) (norm_nonneg _) (by positivity)
    rw [← norm_smul] at hmul
    exact (norm_add_le _ _).trans ((add_le_add (hd z v) hmul).trans_eq (by ring))
  have he : fderiv ℝ w x = bracket g u f x :=
    ((hg x).hasFDerivAt.sub ((hu x).hasFDerivAt.const_smul (f x))).fderiv
  have hh := step_error_at hw hα (by positivity) x hsc (y-x)
  rw [he,add_sub_cancel, norm_sub_rev] at hh
  have he' : w y - w x = g y - g x - f x • (u y-u x) := by
    rw [smul_sub]; unfold w; abel
  rw [he'] at hh
  exact hh.trans_eq (by ring)

lemma rem_triangle (g u : Field) (f : Potential) (p q v : E) :
    (bracket g u f q - bracket g u f p) v =
      rem g u f p (q+v) - rem g u f p q - rem g u f q (q+v) +
        (f p - f q) • (u (q+v) - u q) := by
  simp only [rem,map_sub,map_add,sub_apply,sub_smul,smul_sub]
  abel

theorem holder_bracket (hg : Differentiable ℝ g) (hu : Differentiable ℝ u)
    (hp : Periodic3 g) (hq : Periodic3 u) (hp' : Periodic3 f) (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : 0 ≤ A) (hD : 0 ≤ D) (hU : 0 ≤ U) (hf : HolderBound f α D)
    (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ U)
    (hd : ∀ x v, ‖secondDiff g x v - f x • secondDiff u x v‖ ≤ A * ‖v‖ * ‖v‖^α) :
    HolderBound (bracket g u f) α (6*((A+2*D*U)*stepFactor α)+D*U) := by
  let W := (A+2*D*U)*stepFactor α
  have hW : 0 ≤ W := mul_nonneg (by positivity) (stepFactor_pos hα.1).le
  intro x p
  obtain ⟨q,he,hn⟩ := Geometry.nearest x p
  have heq : bracket g u f q = bracket g u f x := by
    rw [bracket,bracket,hp.derivative _ _ he,hq.derivative _ _ he,hp' _ _ he]
  rw [← heq,← hn]
  change ‖bracket g u f q - bracket g u f p‖ ≤ (6*W+D*U) * ‖q-p‖^α
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · positivity
  intro v hv
  by_cases hqp : q = p
  · rw [hqp,sub_self,zero_apply,norm_zero]
    positivity
  let z := ‖q-p‖ • v
  have hz : ‖z‖ = ‖q-p‖ := by unfold z; rw [norm_smul,norm_norm,hv,mul_one]
  have hrem := remainder_bound hg hu hα.1 ha hD hU hf hb hd
  have hr : ‖rem g u f p (q+z)‖ ≤ W * (2*‖q-p‖) * (2*‖q-p‖^α) := by
    have hs : ‖q+z-p‖ ≤ 2*‖q-p‖ := by
      rw [add_sub_right_comm,two_mul]
      simpa only [hz] using norm_add_le (q-p) z
    have he₁ : ‖q+z-p‖^α ≤ 2*‖q-p‖^α := by
      refine (rpow_le_rpow (norm_nonneg _) hs hα.1.le).trans ?_
      rw [mul_rpow zero_le_two (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le one_le_two hα.2.le)
        (rpow_nonneg (norm_nonneg _) _)
    exact (hrem _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hW) he₁
      (rpow_nonneg (norm_nonneg _) _) (by positivity))
  have hs := hrem q (q+z)
  rw [add_sub_cancel_left,hz] at hs
  have hm : ‖(f p - f q) • (u (q+z)-u q)‖ ≤ (D * ‖q-p‖^α) * (U * ‖q-p‖) := by
    have hl := lip_sub hu hb (q+z) q
    rw [add_sub_cancel_left,hz] at hl
    rw [norm_smul,norm_sub_rev (f p)]
    exact mul_le_mul ((hf _ _).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (td_nonneg _ _) (td_le_norm_sub q p) hα.1.le) hD))
      hl (norm_nonneg _) (by positivity)
  apply (mul_le_mul_iff_right₀ (norm_sub_pos_iff.mpr hqp)).mp
  rw [← Real.norm_of_nonneg (norm_nonneg (q-p)),← norm_smul,← map_smul,norm_norm]
  rw [rem_triangle]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hr (hrem p q))) hs)) hm).trans_eq ?_)
  unfold W
  ring

end ColdSheet.Three.Density
