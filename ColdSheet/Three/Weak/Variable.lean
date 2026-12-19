/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Scales
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Comparison at the larger of two continuously varying radii -/
noncomputable section
open MeasureTheory Set Function Filter Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  {w : α → ℝ} {P : α → α → ℝ → ℝ≥0∞} {A : ℝ≥0∞} {L p : ℝ}

def pairTotal (μ : Measure α) (P : α → α → ℝ → ℝ≥0∞) (w : α → ℝ) (x : α) :=
  ∫⁻ y, P x y (max (w x) (w y)) ∂μ

theorem measurable_transfer (hw : Measurable w)
    (hm : Measurable (fun z : α × α => P z.1 z.2 (w z.2))) :
    Measurable (uncurry (transfer w P)) :=
  Measurable.ite (measurableSet_le (hw.comp measurable_fst) (hw.comp measurable_snd))
    ((hw.comp measurable_snd).inv.ennreal_ofReal.mul hm) measurable_const

omit [SFinite μ] in
theorem pairTotal_le (hw : ∀ x, 0 < w x)
    (hm : ∀ x r, Measurable (fun y => P x y r))
    (h : ∀ᵐ x ∂μ, ∀ r, w x ≤ r → (∫⁻ y, P x y r ∂μ) ≤ A * ENNReal.ofReal r) :
    ∀ᵐ x ∂μ, pairTotal μ P w x ≤
      A * ‖w x‖ₑ + act μ (transfer w P) (fun x => ‖w x‖ₑ) x := by
  filter_upwards [h] with x hx
  have hi (y : α) : P x y (max (w x) (w y)) ≤
      P x y (w x) + transfer w P x y * ‖w y‖ₑ := by
    rcases le_total (w x) (w y) with he | he
    · refine le_add_left ?_
      rw [max_eq_right he,transfer,if_pos he,← ofReal_norm,Real.norm_eq_abs,
        abs_of_nonneg (hw y).le,mul_right_comm,← ENNReal.ofReal_mul (inv_pos.mpr (hw y)).le,
        inv_mul_cancel₀ (hw y).ne',ENNReal.ofReal_one,one_mul]
    · rw [max_eq_left he]
      exact le_add_right le_rfl
  refine (lintegral_mono (μ := μ) hi).trans ?_
  rw [lintegral_add_left (hm x _), ← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hw x).le]
  exact add_le_add (hx _ le_rfl) le_rfl

omit [SFinite μ] in
theorem norm_const_mul (hp : 0 < p) {f : α → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    eLpNorm' (fun x => c * f x) p μ = c * eLpNorm' f p μ := by
  simp only [eLpNorm', enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hf.pow_const p), ENNReal.mul_rpow_of_nonneg _ _
    (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul, mul_one_div, div_self hp.ne',
    ENNReal.rpow_one]

def transferCost : ℝ≥0∞ := 1 + ENNReal.ofReal (exp 1) * ENNReal.ofReal (14 * exp 1)

theorem variable_schur (hL : 1 < L) (hw : ∀ x, exp (-12*L) ≤ w x)
    (hmw : Measurable w) (hs : ∀ x y r, P x y r = P y x r)
    (hp : ∀ x y r s, 0 < r → 0 < s → min r 1 ≤ min s 1 → P x y r ≤ P x y s)
    (hm : ∀ x r, Measurable (fun y => P x y r))
    (hj : Measurable (fun z : α × α => P z.1 z.2 (w z.2)))
    (h : ∀ᵐ x ∂μ, ∀ r, w x ≤ r → (∫⁻ y, P x y r ∂μ) ≤ A * ENNReal.ofReal r) :
    eLpNorm' (pairTotal μ P w) (1+1/log L) μ ≤
      transferCost * A * eLpNorm' w (1+1/log L) μ := by
  have hw₀ (x : α) := (exp_pos _).trans_le (hw x)
  have hH := measurable_transfer hmw hj
  have hc : 1 ≤ ENNReal.ofReal (14 * exp 1) := by
    rw [ENNReal.one_le_ofReal]
    linarith only [one_le_exp_iff.mpr zero_le_one]
  have hcol := (transfer_column hw₀ hs h).mono fun _ hy =>
    hy.trans (le_mul_of_one_le_left zero_le hc)
  have ha := schur_log hL hH hmw.enorm (transfer_row hL.le hw hp hm h) hcol
  have h₁ : Measurable (fun x => A * ‖w x‖ₑ) := hmw.enorm.const_mul _
  have h₂ := measurable_act (μ := μ) hH hmw.enorm
  have hq := holder_log hL
  have hu := pairTotal_le hw₀ hm h
  refine le_trans ?_ ((eLpNorm'_add_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable hq.lt.le).trans
    ((add_le_add le_rfl ha).trans_eq ?_))
  · exact eLpNorm'_mono_enorm_ae hq.nonneg hu
  · rw [norm_const_mul hq.pos hmw.enorm]
    have he : eLpNorm' (fun x => ‖w x‖ₑ) (1+1/log L) μ = eLpNorm' w (1+1/log L) μ := rfl
    rw [he,transferCost,add_mul,one_mul,add_mul]
    simp only [mul_assoc]

end ColdSheet.Three.Weak
