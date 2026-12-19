/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Displacement
import ColdSheet.Three.Weak.Schur
import ColdSheet.Three.Weak.Comparison

/-! # One comparison radius for both the displacement and the velocity

Pay L⁻⁴ of the running velocity in the radius. The path estimate then
always applies with velocity at most L⁴ times the radius. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def radius (X : Sheet) (a t L : ℝ) (γ : Trajectory) :=
  exp (-12*L) + spent X a t γ + (L^4)⁻¹ * running X a t γ

variable {X : Sheet} {a t s L T : ℝ} {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem radius_floor (X : Sheet) (a t L : ℝ) (γ : Trajectory) :
    exp (-12*L) ≤ radius X a t L γ := by
  have hn : 0 ≤ running X a t γ := ENNReal.toReal_nonneg
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (spent_nonneg _ _ _ _))
    (mul_nonneg (inv_nonneg.mpr (by positivity)) hn)

theorem radius_pos (X : Sheet) (a t L : ℝ) (γ : Trajectory) : 0 < radius X a t L γ :=
  (exp_pos _).trans_le (radius_floor _ _ _ _ _)

theorem measurable_radius (hv : LipVelocity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (L : ℝ) :
    Measurable (radius X a t L) :=
  (measurable_const.add (measurable_spent hv ha hat ht)).add
    ((measurable_running hv ha ht).const_mul _)

theorem radius_displacement {K : Field} {g : Curve} {γ : Trajectory}
    (hr : Regularity X (Icc 0 T)) (hc : IntegralCurve K g T γ) (h₀ : Agree X a γ)
    (ha : 0 ≤ a) (ht : t ≤ T) (hs : s ∈ Icc a t) (L : ℝ) :
    ‖pos γ s - X.x s (label γ)‖ ≤ radius X a t L γ := by
  have hn : 0 ≤ running X a t γ := ENNReal.toReal_nonneg
  exact (spent_dominates hr hc h₀ ha ht hs).trans
    (le_add_of_le_of_nonneg (le_add_of_nonneg_left (exp_pos _).le)
      (mul_nonneg (inv_nonneg.mpr (by positivity)) hn))

theorem radius_velocity (hv : LipVelocity X (Icc 0 T))
    (ha : 0 ≤ a) (ht : t ≤ T) (hs : s ∈ Icc a t) (hL : 0 < L) (γ : Trajectory) :
    ‖gap X s γ‖ ≤ L^4 * radius X a t L γ := by
  refine (gap_le_running hv ha ht hs γ).trans ?_
  rw [← inv_mul_le_iff₀ (pow_pos hL 4)]
  exact le_add_of_nonneg_left (add_nonneg (exp_pos _).le (spent_nonneg _ _ _ _))

private lemma radius_scalar {D N L : ℝ} (hL : 1 ≤ L) (hn : 0 ≤ N) :
    L * log L * (exp (-12*L) + D + (L^4)⁻¹ * N) ≤
      L * log L * (D + exp (-12*L)) + N / L^2 := by
  have hp := zero_lt_one.trans_le hL
  have hlog : log L ≤ L := (log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  rw [mul_add,add_comm (exp _)]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hp.le)
    (mul_nonneg (by positivity) hn)).trans_eq ?_
  field_simp

theorem radius_norm (hv : LipVelocity X (Icc 0 T)) (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (h2 : MemLp (running X a t) 2 μ) (hL : exp 1 ≤ L) :
    ENNReal.ofReal (L * log L) * eLpNorm' (radius X a t L) (1+1/log L) μ ≤
      ENNReal.ofReal (mainCost (moment μ (running X a)) a L t) := by
  have hL₁ := (one_lt_exp_iff.mpr zero_lt_one).trans_le hL
  have hp := holder_log hL₁
  have hp₂ := (exponent_range hL).2
  let m := 1+1/log L
  let D := growthD (moment μ (running X a)) a m t
  let N := moment μ (running X a) m t
  have hn : 0 ≤ N := moment_nonneg _ _ _ _
  have hd : 0 ≤ D := integral_nonneg fun _ => moment_nonneg _ _ _ _
  have hsf := (measurable_spent hv ha hat ht).aestronglyMeasurable (μ := μ)
  have h₁ := eLpNorm'_add_le (aestronglyMeasurable_const (b := exp (-12*L))) hsf hp.lt.le
  have h₂ := eLpNorm'_add_le
    ((aestronglyMeasurable_const (b := exp (-12*L))).add hsf)
    (h2.1.const_smul ((L^4)⁻¹)) hp.lt.le
  have hb := h₂.trans (add_le_add (h₁.trans
    (add_le_add le_rfl (spent_norm hv ha hat ht h2 hp hp₂))) le_rfl)
  rw [eLpNorm'_const_of_isProbabilityMeasure _ hp.pos, eLpNorm'_const_smul _ hp.pos] at hb
  have he : eLpNorm' (running X a t) m μ = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal (moment_finite h2 (exponent_range hL))).symm
  have hp₀ : 0 ≤ (L^4)⁻¹ := by positivity
  have hf : 0 ≤ L*log L := mul_nonneg (zero_le_one.trans hL₁.le) (log_nonneg hL₁.le)
  refine (mul_le_mul_right hb _).trans ?_
  rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le, ← ofReal_norm,
    Real.norm_eq_abs,abs_of_nonneg hp₀,he,← ENNReal.ofReal_mul hp₀,
    ← ENNReal.ofReal_add (exp_pos _).le hd,← ENNReal.ofReal_add
      (add_nonneg (exp_pos _).le hd) (mul_nonneg hp₀ hn), ← ENNReal.ofReal_mul hf]
  exact ENNReal.ofReal_le_ofReal (radius_scalar hL₁.le hn)

end ColdSheet.Three.Weak
