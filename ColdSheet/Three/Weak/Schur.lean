/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # An asymmetric Schur estimate for the absolute errors in §10

One marginal can afford a polynomial loss: the conjugate exponent of
1 + 1/log L is 1 + log L. No partition by velocity is necessary. -/
noncomputable section
open MeasureTheory Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ}

def act (μ : Measure α) (H : α → α → ℝ≥0∞) (f : α → ℝ≥0∞) (x : α) :=
  ∫⁻ y, H x y * f y ∂μ

private theorem schur_row {h f : α → ℝ≥0∞} {R : ℝ≥0∞}
    (hp : p.HolderConjugate q) (hh : Measurable h) (hf : Measurable f)
    (hr : (∫⁻ y, h y ∂μ) ≤ R) :
    (∫⁻ y, h y * f y ∂μ) ^ p ≤
      (R ^ (1/q))^p * ∫⁻ y, h y * (f y)^p ∂μ := by
  have hu := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity h) hp.symm
    (f := fun _ => 1) aemeasurable_const hf.aemeasurable
  simp only [Pi.mul_apply,one_mul,ENNReal.one_rpow] at hu
  rw [lintegral_withDensity_eq_lintegral_mul _ hh hf,
    lintegral_withDensity_eq_lintegral_mul _ hh measurable_const,
    lintegral_withDensity_eq_lintegral_mul _ hh (hf.pow_const p)] at hu
  simp only [Pi.mul_apply,mul_one] at hu
  have hz := ENNReal.rpow_le_rpow hr (one_div_nonneg.mpr hp.symm.nonneg)
  refine (ENNReal.rpow_le_rpow (hu.trans (mul_le_mul_left hz _)) hp.nonneg).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.nonneg,one_div p,ENNReal.rpow_inv_rpow hp.pos.ne']

variable [SFinite μ] {H : α → α → ℝ≥0∞} {f : α → ℝ≥0∞}

theorem measurable_act (hH : Measurable (uncurry H)) (hf : Measurable f) :
    Measurable (act μ H f) :=
  (hH.mul (hf.comp measurable_snd)).lintegral_prod_right'

private theorem schur_col {C : ℝ≥0∞}
    (hH : Measurable (uncurry H)) (hf : Measurable f)
    (hc : ∀ᵐ y ∂μ, (∫⁻ x, H x y ∂μ) ≤ C) :
    (∫⁻ x, ∫⁻ y, H x y * f y ∂μ ∂μ) ≤ C * ∫⁻ y, f y ∂μ := by
  have hm : Measurable (uncurry fun x y => H x y * f y) := hH.mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ hf]
  apply lintegral_mono_ae
  filter_upwards [hc] with y hy
  rw [lintegral_mul_const _ (hH.of_uncurry_right (y := y))]
  exact mul_le_mul_left hy _

theorem schur {R C : ℝ≥0∞} (hp : p.HolderConjugate q)
    (hH : Measurable (uncurry H)) (hf : Measurable f)
    (hr : ∀ᵐ x ∂μ, (∫⁻ y, H x y ∂μ) ≤ R)
    (hc : ∀ᵐ y ∂μ, (∫⁻ x, H x y ∂μ) ≤ C) :
    eLpNorm' (act μ H f) p μ ≤ R^(1/q) * C^(1/p) * eLpNorm' f p μ := by
  apply (ENNReal.rpow_le_rpow_iff hp.pos).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.nonneg,
    ENNReal.mul_rpow_of_nonneg _ _ hp.nonneg,one_div p,ENNReal.rpow_inv_rpow hp.pos.ne',
    ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp.pos,
    ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp.pos]
  simp only [enorm_eq_self]
  have h := lintegral_mono_ae (hr.mono fun x hx =>
    schur_row hp (hH.of_uncurry_left (x := x)) hf hx)
  have hm : Measurable (fun x => ∫⁻ y, H x y * (f y)^p ∂μ) :=
    measurable_act (μ := μ) hH (hf.pow_const p)
  rw [lintegral_const_mul _ hm] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_right (schur_col hH (hf.pow_const p) hc) _)

theorem holder_log {L : ℝ} (hL : 1 < L) :
    (1+1/log L).HolderConjugate (1+log L) := by
  have hlog := log_pos hL
  apply Real.holderConjugate_iff.mpr
  refine ⟨lt_add_of_pos_right _ (one_div_pos.mpr hlog),?_⟩
  field_simp
  ring

private theorem row_loss {L : ℝ} (hL : 1 < L) :
    (ENNReal.ofReal L) ^ (1 / (1 + log L)) ≤ ENNReal.ofReal (exp 1) := by
  have hl := log_pos hL
  have hp : 0 < L := zero_lt_one.trans hL
  rw [ENNReal.ofReal_rpow_of_nonneg hp.le (by positivity), Real.rpow_def_of_pos hp]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp, ← div_eq_mul_one_div, div_le_one (by positivity)]
  linarith only

/-- A row loss of L and the exact column bound suffice at the comparison exponent. -/
theorem schur_log {L : ℝ} {A : ℝ≥0∞} (hL : 1 < L)
    (hH : Measurable (uncurry H)) (hf : Measurable f)
    (hr : ∀ᵐ x ∂μ, (∫⁻ y, H x y ∂μ) ≤ A * ENNReal.ofReal L)
    (hc : ∀ᵐ y ∂μ, (∫⁻ x, H x y ∂μ) ≤ A) :
    eLpNorm' (act μ H f) (1+1/log L) μ ≤
      ENNReal.ofReal (exp 1) * A * eLpNorm' f (1+1/log L) μ := by
  have hp := holder_log hL
  refine (schur hp hH hf hr hc).trans (mul_le_mul_left ?_ _)
  have hq := one_div_nonneg.mpr hp.symm.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq,mul_comm (A^(_ : ℝ)),mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ hq (one_div_nonneg.mpr hp.nonneg),
    one_div (1+log L),one_div (1+1/log L), (Real.holderConjugate_iff.mp hp.symm).2,ENNReal.rpow_one]
  simpa only [one_div] using mul_le_mul_left (row_loss hL) A

end ColdSheet.Three.Weak
