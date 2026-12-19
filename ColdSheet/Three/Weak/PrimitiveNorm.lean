/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Moments
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-! # Minkowski for the path primitive

Test the time-integrated error u against u^(m-1), using the already
available endpoint moment for finiteness. No Bochner integral in L^m
or separability assumption on the path space is needed. -/
noncomputable section
open MeasureTheory Function Filter
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
  {p q : ℝ}

omit [SFinite μ] in
private theorem dual_aux {f g : α → ℝ≥0∞} (hp : p.HolderConjugate q)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * (g x)^(p-1) ∂μ) ≤ eLpNorm' f p μ * (∫⁻ x, (g x)^p ∂μ)^(1/q) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp hf.aemeasurable
    (hg.pow_const (p-1)).aemeasurable
  simp only [Pi.mul_apply,← ENNReal.rpow_mul,hp.sub_one_mul_conj] at h
  simpa only [eLpNorm', enorm_eq_self] using h

theorem primitive_norm {f : β → α → ℝ≥0∞} {u : α → ℝ≥0∞}
    (hp : p.HolderConjugate q)
    (hf : Measurable (uncurry f)) (hu : Measurable u)
    (hint : eLpNorm' u p μ ≠ ∞) (hle : ∀ x, u x ≤ ∫⁻ t, f t x ∂ν) :
    eLpNorm' u p μ ≤ ∫⁻ t, eLpNorm' (f t) p μ ∂ν := by
  let M := ∫⁻ x, (u x)^p ∂μ
  have he : M = (eLpNorm' u p μ)^p :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := u) hp.pos
  have hm : M ≠ ∞ := he.symm ▸ ENNReal.rpow_ne_top_of_nonneg hp.nonneg hint
  have hu' : eLpNorm' u p μ = M^(1/p) := rfl
  rw [hu']
  by_cases h0 : M = 0
  · rw [h0,ENNReal.zero_rpow_of_pos hp.one_div_pos]
    exact zero_le
  have hd := ENNReal.rpow_ne_top_of_nonneg hp.symm.one_div_nonneg hm
  have hn := (ENNReal.rpow_eq_zero_iff_of_pos hp.symm.one_div_pos).not.mpr h0
  apply (ENNReal.mul_le_mul_iff_left hn hd).mp
  have hs : 1 / p + 1 / q = 1 := by rw [one_div,one_div,hp.inv_add_inv_eq_one]
  rw [← ENNReal.rpow_add_of_nonneg _ _ hp.one_div_nonneg hp.symm.one_div_nonneg,hs,
    ENNReal.rpow_one,← lintegral_mul_const' _ _ hd]
  have hh (x : α) : (u x)^p ≤ ∫⁻ t, f t x * (u x)^(p-1) ∂ν := by
    rw [lintegral_mul_const _ (hf.of_uncurry_right (y := x))]
    refine le_trans (le_of_eq ?_) (mul_le_mul_left (hle x) _)
    have h := ENNReal.rpow_add_of_nonneg (x := u x) 1 (p-1) zero_le_one hp.sub_one_pos.le
    rwa [add_sub_cancel, ENNReal.rpow_one] at h
  have hswap : Measurable (uncurry fun x t => f t x * (u x)^(p-1)) :=
    (hf.comp measurable_swap).mul ((hu.comp measurable_fst).pow_const _)
  refine (lintegral_mono (μ := μ) hh).trans ?_
  rw [lintegral_lintegral_swap hswap.aemeasurable]
  exact lintegral_mono fun t => dual_aux hp (hf.of_uncurry_left (x := t)) hu

end ColdSheet.Three.Weak
