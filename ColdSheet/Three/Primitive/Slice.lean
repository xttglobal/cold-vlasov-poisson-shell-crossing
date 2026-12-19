/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Contact
import ColdSheet.Three.Primitive.Hard
import ColdSheet.Three.Geometry.ContactCount

/-! # Cancellation of the observation term at a fixed time -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Weak
open Geometry

variable {Γ χ : Potential} {K Y : Field} {r H M C N Q β B : ℝ}

lemma grade_one {x : ℝ} (hr : 0 < r) (hx : r ≤ x) :
    graded 1 r x = r/x^4 := by
  have h := hr.trans_le hx
  rw [graded,min_eq_right (((div_le_one h).mpr hx).trans ((one_le_div hr).mpr hx)),
    Real.rpow_one]
  field_simp

lemma bump_grade (hr : r ∈ Ioc (0:ℝ) 1) (hB : 0 < B)
    (hb : ∀ x y, |bump χ r (x-y)| ≤ B/r^3 ∧ (bump χ r (x-y) ≠ 0 → td y x ≤ r))
    (Y : Field) (p u : E) :
    |bump χ r (Y p-Y u)| ≤ 16*B * graded 1 r (Geometry.radius r Y p p u) := by
  have ha := (radius_bounds hr Y p p u).1
  have hp := hr.1.trans_le ha
  rw [grade_one hr.1 ha]
  by_cases h0 : bump χ r (Y p-Y u) = 0
  · rw [h0,abs_zero]
    exact mul_nonneg (by positivity) (div_nonneg hr.1.le (by positivity))
  have hh := (hb (Y p) (Y u)).2 h0
  rw [td_comm] at hh
  have hle : Geometry.radius r Y p p u ≤ 2*r :=
    (min_le_right _ _).trans ((min_le_left _ _).trans
      (by rw [two_mul]; exact add_le_add le_rfl hh))
  refine (hb (Y p) (Y u)).1.trans ?_
  calc
    _ = 16*B * (r/(2*r)^4) := by have := hr.1; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.1.le (pow_pos hp _)
      (pow_le_pow_left₀ hp.le hle _)) (by positivity)

lemma observation_residual (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hr : r ∈ Ioo (0:ℝ) (1/4)) (hN : 0 < N) (hH : 0 < H) (hB : 0 < B)
    (hh : ∀ z, ‖hard K r z - fderiv ℝ (softened K χ r) z‖ ≤ H*r/(r+td z 0)^4)
    (hb : ∀ x y, |bump χ r (x-y)| ≤ B/r^3 ∧ (bump χ r (x-y) ≠ 0 → td y x ≤ r))
    (p u : E)
    (hj : Geometry.jac (fderiv ℝ Y u) = 0 → fderiv ℝ Geometry.jac (fderiv ℝ Y u) ≠ 0)
    (hn : ‖recover (fderiv ℝ Y u)‖ ≤ N) :
    ‖hard K r (Y p-Y u) - tangent (fderiv ℝ Y u) (row (softened K χ r) Y p u)‖ ≤
      N + (H+16*B*N) * graded 1 r (Geometry.radius r Y p p u) := by
  let G := softened K χ r
  let D := fderiv ℝ G (Y p-Y u)
  let V := tangent (fderiv ℝ Y u) (row G Y p u)
  let g := graded 1 r (Geometry.radius r Y p p u)
  have he : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le.trans (by norm_num)⟩
  have hR : ‖hard K r (Y p-Y u) - D‖ ≤ H * g := by
    have hρ := (radius_bounds he Y p p u).1
    unfold g
    rw [grade_one hr.1 hρ,← mul_div_assoc]
    exact (hh _).trans (div_le_div_of_nonneg_left (mul_nonneg hH.le hr.1.le)
      (pow_pos (hr.1.trans_le hρ) _) (pow_le_pow_left₀ (hr.1.le.trans hρ) (radius_le _ _ _ _ _).1 _))
  have hd : D = V + (1 - bump χ r (Y p-Y u)) • contact (fderiv ℝ Y u) :=
    soft_tensor hg hχ hr hj _
  have hv : ‖D - V‖ ≤ (1 + 16*B*g)*N := by
    rw [hd,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    refine mul_le_mul ?_ (contact_norm hn) (norm_nonneg _) ?_
    · exact (abs_sub _ _).trans (add_le_add (abs_one.le) (bump_grade he hB hb Y p u))
    · have hg' : 0 ≤ g := graded_nonneg 1 hr.1 (hr.1.trans_le (radius_bounds he Y p p u).1)
      positivity
  exact (norm_sub_le_norm_sub_add_norm_sub _ D V).trans
    ((add_le_add hR hv).trans_eq (by unfold g; ring))

lemma observation_tangent (hG : ContDiff ℝ 1 K) (hper : Periodic3 K)
    (hr : r ∈ Ioc (0:ℝ) 1) (hM : 0 < M) (hN : 0 < N) (hC : 0 < C)
    (hβ : 0 < β) (hβ' : β ≤ 1/2) (hQ : 0 ≤ Q)
    (hl : Lift Y) (hy : ContDiff ℝ 1 Y) (hy' : HolderBound (fderiv ℝ Y) β Q)
    (hA : ∀ u, ‖fderiv ℝ Y u‖ ≤ M)
    (hj : ∀ u, Geometry.jac (fderiv ℝ Y u) = 0 → fderiv ℝ Geometry.jac (fderiv ℝ Y u) ≠ 0)
    (hn : ∀ u, ‖recover (fderiv ℝ Y u)‖ ≤ N)
    (hv : ∀ u v, ‖recover (fderiv ℝ Y u)-recover (fderiv ℝ Y v)‖ ≤
      N*‖fderiv ℝ Y u-fderiv ℝ Y v‖)
    (hK : ∀ x a, 0 < a → a ≤ r + td x 0 → ‖K x‖ ≤ C/a^2 ∧ ‖fderiv ℝ K x‖ ≤ C/a^3)
    (p : E) (v : E) (hu : ‖v‖ = 1) :
    let V := fun u => tangent (fderiv ℝ Y u) (row K Y p u) v
    Integrable V dq ∧ ‖∫ u, V u ∂dq‖ ≤ tanCost M (C*(1+M)) N Q *
      ∫ u, graded β 1 (Geometry.radius r Y p p u) ∂dq := by
  have hrc : Continuous (fun u => recover (fderiv ℝ Y u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (recover_smooth (hj u)).continuousAt.comp (hy.continuous_fderiv one_ne_zero).continuousAt
  have hLip := lift_td_lip hl (C := M) (fun x y =>
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hy.differentiable one_ne_zero u) (fun u _ => hA u) (mem_univ y) (mem_univ x))
  have hm : HolderBound (fun _ : E => v) β 1 := by
    intro x y
    rw [sub_self,norm_zero,one_mul]
    exact Real.rpow_nonneg (td_nonneg _ _) _
  have ht := tangent_ibp (prim_periodic hper hl p) (prim_smooth hG hy p)
    (prim_deriv hG hy p) zero_le_one (by positivity : 0 ≤ C*(1+M)) hN.le hQ hβ le_rfl hβ'
    hrc hy' hn hv continuous_const hm (fun _ => hu.le) hr.1
    (fun u => (radius_bounds hr Y p p u).1) (radius_cont hy.continuous r p p)
    (radius_periodic hl r p p) hM.le (radius_lip hM.le hLip r p p)
    one_pos (prim_bound hC.le hM.le hr hA hK p p)
  rw [Real.one_rpow,mul_one,mul_one] at ht
  exact ⟨integrable_dq_cont (tan_cont hrc continuous_const (row_cont hG hy p)),ht⟩

end ColdSheet.Three.Weak
