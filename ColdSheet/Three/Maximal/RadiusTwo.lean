/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Maximal.Ordered
import ColdSheet.Three.Weak.Estimates

/-! # The comparison radius at exponent two -/
noncomputable section
open MeasureTheory Filter Set Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {X : Sheet} {a t T L A : ℝ} {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem budget_norm_two (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (hrow : RowBound X μ T a t L A) :
    eLpNorm' (pairTotal μ (budget X T a t L) (radius X a t L)) 2 μ ≤
      2 * (ENNReal.ofReal A * ENNReal.ofReal (L * log L)) * eLpNorm' (radius X a t L) 2 μ := by
  have hw := measurable_radius hr.2.2.2 ha hat ht L
  refine ordered_pairs hw (budget_symm X T a t L) ?_
    (measurable_budget hT hr a t L (hw.comp measurable_fst) measurable_fst measurable_snd)
    (fun γ => measurable_budget hT hr a t L (measurable_const.max hw)
      measurable_const measurable_id) hrow
  intro γ η r s h₁ h₂
  have hp := (radius_pos X a t L γ).trans_le h₁
  exact budget_mono _ _ _ _ _ _ _ _ _ hp (hp.trans_le h₂) (min_le_min h₂ le_rfl)

private lemma radius_scalar_two {D N L : ℝ} (hL : 1 ≤ L) (hn : 0 ≤ N) :
    L * log L * (exp (-12*L) + D + (L^4)⁻¹ * N) ≤
      L * log L * (D + exp (-12*L)) + N / L^2 := by
  have hp := zero_lt_one.trans_le hL
  have hlog : log L ≤ L := (log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  rw [mul_add,add_comm (exp _)]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hp.le)
    (mul_nonneg (by positivity) hn)).trans_eq ?_
  field_simp

theorem radius_norm_two (hv : LipVelocity X (Icc 0 T)) (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (h2 : MemLp (running X a t) 2 μ) (hL : exp 1 ≤ L) :
    ENNReal.ofReal (L * log L) * eLpNorm' (radius X a t L) 2 μ ≤
      ENNReal.ofReal (mainCost (fun _ => moment μ (running X a) 2) a L t) := by
  have hL₁ := (one_lt_exp_iff.mpr zero_lt_one).trans_le hL
  have hp : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hp₂ := le_refl (2:ℝ)
  let m := (2:ℝ)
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
    (ENNReal.ofReal_toReal (moment_finite h2 ⟨one_le_two,le_rfl⟩)).symm
  have hp₀ : 0 ≤ (L^4)⁻¹ := by positivity
  have hf : 0 ≤ L*log L := mul_nonneg (zero_le_one.trans hL₁.le) (log_nonneg hL₁.le)
  refine (mul_le_mul_right hb _).trans ?_
  rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le, ← ofReal_norm,
    Real.norm_eq_abs,abs_of_nonneg hp₀,he,← ENNReal.ofReal_mul hp₀,
    ← ENNReal.ofReal_add (exp_pos _).le hd,← ENNReal.ofReal_add
      (add_nonneg (exp_pos _).le hd) (mul_nonneg hp₀ hn), ← ENNReal.ofReal_mul hf]
  exact ENNReal.ofReal_le_ofReal (radius_scalar_two hL₁.le hn)

end ColdSheet.Three.Weak
