/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Primitive.Average
import ColdSheet.Three.Kernel.Bounds
import ColdSheet.Three.Geometry.LinearSoft

/-! # Compare a hard cut-off tensor with the regularised tidal tensor -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Weak
open Geometry

variable {Γ χ : Potential} {K : Field}

def hard (K : Field) (r : ℝ) (z : E) : Mat :=
  if 8*r < td z 0 then fderiv ℝ K z else 0

lemma hard_apply (K : Field) (r : ℝ) (z u : E) : hard K r z u = linear K z r u := by
  simp only [hard,linear]
  split <;> rfl

lemma measurable_hard {Ω : Type*} [MeasurableSpace Ω]
    {z : Ω → E} {r : Ω → ℝ} (K : Field) (hz : Measurable z) (hr : Measurable r) :
    Measurable (fun x => hard K (r x) (z x)) := by
  have hd : Measurable (fun x => td (z x) 0) := by
    have h := Geometry.continuous_td.measurable.comp (hz.prodMk (measurable_const (a := (0:E))))
    simpa only [Function.comp_def] using h
  exact Measurable.ite (measurableSet_lt (hr.const_mul _) hd)
    ((measurable_fderiv ℝ K).comp hz) measurable_const

lemma hard_size (hg : IsGreen Γ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ z, ‖hard K r z‖ ≤ C/r^3 := by
  obtain ⟨C,hC,_,hD,_⟩ := green_bounds hg
  refine ⟨C,hC,fun r hr z => ?_⟩
  rw [hard]
  split
  next h =>
    have hd : r ≤ td z 0 := by linarith only [h,hr]
    exact (hD z (nonzero_of_td (hr.trans_le hd))).trans
      (div_le_div_of_nonneg_left hC.le (pow_pos hr _) (pow_le_pow_left₀ hr.le hd _))
  next => rw [norm_zero]; positivity

lemma near_scalar {B d r : ℝ} (hB : 0 < B) (hr : 0 < r) (hd : 0 ≤ d) (h : d ≤ 8*r) :
    B/(r+d)^3 ≤ (9*B)*r/(r+d)^4 := by
  have ha : 0 < r+d := by positivity
  calc
    _ = B*(r+d)/(r+d)^4 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (show r+d ≤ 9*r by linarith only [h]) hB.le).trans_eq
        (by ring)) (by positivity)

lemma far_scalar4 {C d r : ℝ} (hC : 0 < C) (hr : 0 < r) (h : 8*r < d) :
    C/(d/2)^4*r ≤ (4^4*C)*r/(r+d)^4 := by
  have hd : 0 < d := by linarith only [h,hr]
  have hu : r+d ≤ 4*(d/2) := by linarith only [h,hr]
  calc
    _ = (4^4*C)*r/(4*(d/2))^4 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hu _)

theorem hard_bound (hg : IsGreen Γ K) (hχ : Mollifier χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ z,
      ‖hard K r z - fderiv ℝ (softened K χ r) z‖ ≤ C*r/(r+td z 0)^4 := by
  obtain ⟨C,hC,_,_,hD⟩ := green_bounds hg
  obtain ⟨B,hB,hsoft⟩ := scale_bounds hg.2.1 (softBounds hg hχ)
  refine ⟨4^4*C+9*B,by positivity,?_⟩
  intro r hr z
  have hd := td_nonneg z 0
  rw [hard]
  split
  next h =>
    rw [norm_sub_rev]
    refine (far_derivative hg hχ hr.1 h hC hD).trans ((far_scalar4 hC hr.1 h).trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hr.1.le) (by positivity)
  next h =>
    rw [zero_sub,norm_neg]
    have hp := add_pos_of_pos_of_nonneg hr.1 hd
    refine (hsoft r hr |>.2.2 z _ hp le_rfl).1.trans
      ((near_scalar hB hr.1 hd (le_of_not_gt h)).trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hr.1.le) (by positivity)

end ColdSheet.Three.Weak
