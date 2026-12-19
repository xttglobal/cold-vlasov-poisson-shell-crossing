/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # A fixed pair of exponents for the path comparison

On a probability space all the moments with 1 ≤ m ≤ 4/3 fit between the
first moment and its geometric mean with the second moment. Young's
inequality in the form 2k Nₘ ≤ N₁ + k² N₂ then integrates linearly. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : ℝ → Ω → ℝ} {m a b : ℝ}

/-- Nₘ of §10, taking V to be the running velocity error. -/
def moment (μ : Measure Ω) (V : ℝ → Ω → ℝ) (m t : ℝ) : ℝ :=
  (eLpNorm' (V t) m μ).toReal

theorem moment_nonneg (μ : Measure Ω) (V : ℝ → Ω → ℝ) (m t : ℝ) :
    0 ≤ moment μ V m t := ENNReal.toReal_nonneg

theorem moment_finite {f : Ω → ℝ} (hf : MemLp f 2 μ) (hm : m ∈ Icc (1 : ℝ) 2) :
    eLpNorm' f m μ ≠ ∞ := by
  have ht : eLpNorm' f 2 μ < ∞ := by
    have h := hf.2
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)] at h
    simpa using h
  exact (eLpNorm'_lt_top_of_eLpNorm'_lt_top_of_exponent_le hf.1 ht
    (zero_le_one.trans hm.1) hm.2).ne

theorem moment_mono (hv : ∀ t ∈ Icc a b, MemLp (V t) 2 μ)
    (hmv : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ᵐ z ∂μ, ‖V x z‖ ≤ ‖V y z‖)
    (hm : m ∈ Icc (1 : ℝ) 2) : MonotoneOn (moment μ V m) (Icc a b) := by
  intro x hx y hy hxy
  exact ENNReal.toReal_mono (moment_finite (hv y hy) hm)
    (eLpNorm'_mono_ae (zero_le_one.trans hm.1) (hmv x hx y hy hxy))

theorem moment_lower {t : ℝ} (hv : MemLp (V t) 2 μ) (hm : m ∈ Icc (1 : ℝ) 2) :
    moment μ V 1 t ≤ moment μ V m t :=
  ENNReal.toReal_mono (moment_finite hv hm)
    (eLpNorm'_le_eLpNorm'_of_exponent_le zero_lt_one hm.1 μ hv.1)

omit [IsProbabilityMeasure μ] in
private theorem sqrt_product {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm' f (4 / 3) μ ≤
      eLpNorm' f 1 μ ^ (1 / 2 : ℝ) * eLpNorm' f 2 μ ^ (1 / 2 : ℝ) := by
  let g := fun z => ‖f z‖ ^ (1 / 2 : ℝ)
  have hg : AEStronglyMeasurable g μ := by
    simp only [g, ← Real.sqrt_eq_rpow]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hf.norm
  have hgg : g • g = fun z => ‖f z‖ := by
    funext z
    change g z * g z = ‖f z‖
    simp only [g, ← Real.sqrt_eq_rpow,
      Real.mul_self_sqrt (norm_nonneg _)]
  have h := eLpNorm'_smul_le_mul_eLpNorm' (p := 4/3) (q := 2) (r := 4) hg hg
    (by norm_num) (by norm_num) (by norm_num)
  rw [hgg, eLpNorm'_norm] at h
  unfold g at h
  rw [eLpNorm'_norm_rpow f 2 _ (by norm_num), eLpNorm'_norm_rpow f 4 _ (by norm_num),
    show (2:ℝ) * (1/2) = 1 by norm_num, show (4:ℝ) * (1/2) = 2 by norm_num] at h
  exact h

theorem moment_upper {t : ℝ} (hv : MemLp (V t) 2 μ) (hm : m ∈ Icc (1 : ℝ) (4 / 3)) :
    moment μ V m t ≤ √(moment μ V 1 t) * √(moment μ V 2 t) := by
  have h := (eLpNorm'_le_eLpNorm'_of_exponent_le (zero_lt_one.trans_le hm.1)
    hm.2 μ hv.1).trans (sqrt_product hv.1)
  have hr {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
      eLpNorm' (V t) p μ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (moment_finite hv hp)
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (hr ⟨le_rfl, one_le_two⟩)
    (hr ⟨one_le_two, le_rfl⟩)) h
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h'

theorem moment_young {t k : ℝ} (hv : MemLp (V t) 2 μ) (hm : m ∈ Icc (1 : ℝ) (4 / 3))
    (hk : 0 ≤ k) : 2 * k * moment μ V m t ≤ moment μ V 1 t + k^2 * moment μ V 2 t := by
  have h := mul_le_mul_of_nonneg_left (moment_upper hv hm) (mul_nonneg zero_le_two hk)
  refine h.trans ?_
  have hsq := sq_nonneg (√(moment μ V 1 t) - k * √(moment μ V 2 t))
  rw [sub_sq, mul_pow, Real.sq_sqrt (moment_nonneg _ _ _ _),
    Real.sq_sqrt (moment_nonneg _ _ _ _)] at hsq
  linarith only [hsq]

theorem growthD_young {k : ℝ} (hv : ∀ t ∈ Icc a b, MemLp (V t) 2 μ)
    (hmv : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ᵐ z ∂μ, ‖V x z‖ ≤ ‖V y z‖)
    (hm : m ∈ Icc (1 : ℝ) (4 / 3)) (hk : 0 ≤ k) :
    2 * k * growthD (moment μ V) a m b ≤
      growthD (moment μ V) a 1 b + k^2 * growthD (moment μ V) a 2 b := by
  have hi {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) : IntegrableOn (moment μ V p) (Icc a b) :=
    (moment_mono hv hmv hp).integrableOn_isCompact isCompact_Icc
  have h1 := hi ⟨le_rfl, one_le_two⟩
  have h2 := hi ⟨one_le_two, le_rfl⟩
  have hi' := hi ⟨hm.1, hm.2.trans (by norm_num)⟩
  have h := setIntegral_mono_on (hi'.const_mul (2 * k)) (h1.add (h2.const_mul (k^2)))
    measurableSet_Icc (fun t ht => moment_young (hv t ht) hm hk)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add h1 (h2.const_mul (k^2)), integral_const_mul] at h
  exact h

end ColdSheet.Three.Weak
