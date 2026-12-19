/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Energy
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Narrow continuity supplies a jointly Borel field

Portmanteau on open sets proves measurability for the evaluation sigma
algebra. The time variable is clamped only away from [0,T]. -/
noncomputable section
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped Topology ENNReal
namespace ColdSheet.Three.Weak

variable {g : Curve} {K : Field} {T : ℝ}

theorem measurable_curve (hw : WeakSolution K g T) (hT : 0 ≤ T) :
    Measurable (fun t => g (clampTime T t)) := by
  haveI hprob : ∀ t, IsProbabilityMeasure (g (clampTime T t)) :=
    fun t => hw.1 _ (clamp_mem hT t)
  let p : ℝ → ProbabilityMeasure Phase := fun t => ⟨g (clampTime T t), hprob t⟩
  have hp : Continuous p := by
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    have hb : ∃ C : ℝ, ∀ z, |f z| ≤ C :=
      ⟨‖f‖, fun z => (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm z)⟩
    exact (hw.2.1 f f.continuous hb).comp_continuous (continuous_clampTime T) (clamp_mem hT)
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro U hU
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iff_le_liminf.mpr fun t =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hp.tendsto t) hU

theorem measurable_field (hk : Measurable K) (hw : WeakSolution K g T) (hT : 0 ≤ T) :
    Measurable (fun z : ℝ × Torus => fieldAt K (g (clampTime T z.1)) z.2) := by
  let κ : Kernel (ℝ × Torus) Torus :=
    ⟨fun z => spatial (g (clampTime T z.1)),
      (Measure.measurable_map Prod.fst measurable_fst).comp
        ((measurable_curve hw hT).comp measurable_fst)⟩
  haveI : IsMarkovKernel κ := by
    constructor
    intro z
    haveI : IsProbabilityMeasure (g (clampTime T z.1)) := hw.1 _ (clamp_mem hT z.1)
    exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have h : Measurable (fun z : (ℝ × Torus) × Torus => K (rep z.1.2 - rep z.2)) :=
    hk.comp ((measurable_rep.comp measurable_fst.snd).sub (measurable_rep.comp measurable_snd))
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem velocity_integrable (hw : WeakSolution K g T) :
    (∫⁻ t in Icc 0 T, ∫⁻ z, ‖z.2‖ₑ ∂g t) < ∞ := by
  obtain ⟨hi,hint⟩ := hw.2.2.1
  have he : (∫⁻ t in Icc 0 T, ∫⁻ z, ‖z.2‖ₑ ∂g t) =
      ∫⁻ t in Icc 0 T, ‖∫ z, |‖z.2‖| ∂g t‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [hi] with t ht
    have hn := ofReal_integral_norm_eq_lintegral_enorm ht
    simp only [Real.norm_eq_abs, enorm_norm] at hn
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    exact hn.symm
  rw [he]
  exact hint.hasFiniteIntegral

theorem field_integrable (hk : Measurable K) (hw : WeakSolution K g T)
    (he : (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (g t))) < ∞) :
    (∫⁻ t in Icc 0 T, ∫⁻ z, ‖fieldAt K (g t) z.1‖ₑ ∂g t) < ∞ := by
  have hb (x : ℝ≥0∞) : x ≤ 1 + x^2 := by
    rcases le_total x 1 with h | h
    · exact h.trans (le_add_right le_rfl)
    · exact (le_self_pow₀ h (by norm_num : (2:ℕ) ≠ 0)).trans (le_add_left le_rfl)
  have hi : (∫⁻ t in Icc 0 T, ∫⁻ z, ‖fieldAt K (g t) z.1‖ₑ ∂g t) ≤
      ∫⁻ t in Icc 0 T, 1 + fieldEnergy K (spatial (g t)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    haveI : IsProbabilityMeasure (g t) := hw.1 _ ht
    haveI : IsProbabilityMeasure (spatial (g t)) :=
      Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    have hu : ∀ z : Phase, ‖fieldAt K (g t) z.1‖ₑ ≤ 1 + absoluteField K (spatial (g t)) z.1 ^ 2 :=
      fun z => (enorm_integral_le_lintegral_enorm _).trans (hb _)
    refine (lintegral_mono (μ := g t) hu).trans_eq ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul, fieldEnergy]
    exact congrArg (1 + ·) (lintegral_map
      ((absoluteField_measurable hk).pow_const 2) measurable_fst).symm
  refine hi.trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, he⟩

end ColdSheet.Three.Weak
