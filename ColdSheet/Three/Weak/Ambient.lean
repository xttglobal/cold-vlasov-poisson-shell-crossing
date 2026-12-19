/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Pullback
import ColdSheet.Three.Weak.Borel

/-! # Verifying all the Euclidean hypotheses for a competitor -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {K : Field} {g : Curve} {T : ℝ}

theorem measurable_drift (hk : Measurable K) (hw : WeakSolution K g T) (hT : 0 ≤ T) :
    Measurable (uncurry (drift K g T)) :=
  (continuous_spin.measurable.comp measurable_snd).prodMk ((measurable_field hk hw hT).comp
    (measurable_fst.prodMk (measurable_decode.comp measurable_snd.fst)))

theorem drift_bound {t C : ℝ} (ht : t ∈ Icc 0 T) (hC : 0 ≤ C)
    (h : ∀ x v, ‖spin (embed x) v‖ ≤ C * ‖v‖) (z : Phase) :
    ‖drift K g T t (encode z)‖ₑ ≤
      ENNReal.ofReal C * ‖z.2‖ₑ + ‖fieldAt K (g t) z.1‖ₑ := by
  rw [drift_encode ht, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_add (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _), Prod.norm_mk]
  refine ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
  · exact (h _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact le_add_of_nonneg_left (mul_nonneg hC (norm_nonneg _))

theorem drift_integrable (hk : Measurable K) (hw : WeakSolution K g T) (hT : 0 ≤ T)
    (he : (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (g t))) < ∞) :
    (∫⁻ t in Icc 0 T, ∫⁻ z, ‖drift K g T t z‖ₑ ∂ambientLaw g t) < ∞ := by
  obtain ⟨C,hC,h⟩ := spin_bound
  have hd := measurable_drift hk hw hT
  have hm := measurable_curve hw hT
  have hv : Measurable (fun t => ∫⁻ z, ‖z.2‖ₑ ∂g (clampTime T t)) :=
    (Measure.measurable_lintegral measurable_snd.enorm).comp hm
  have hi : (∫⁻ t in Icc 0 T, ∫⁻ z, ‖drift K g T t z‖ₑ ∂ambientLaw g t) ≤
      ∫⁻ t in Icc 0 T, ENNReal.ofReal C * (∫⁻ z, ‖z.2‖ₑ ∂g (clampTime T t)) +
        ∫⁻ z, ‖fieldAt K (g t) z.1‖ₑ ∂g t := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [ambientLaw, lintegral_map (hd.of_uncurry_left (x := t)).enorm
      continuous_encode.measurable, clamp_eq ht]
    refine (lintegral_mono (μ := g t) (drift_bound (K := K) (g := g) ht hC h)).trans_eq ?_
    rw [lintegral_add_left (show Measurable (fun z : Phase => ENNReal.ofReal C * ‖z.2‖ₑ) from measurable_const.mul measurable_snd.enorm),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine hi.trans_lt ?_
  rw [lintegral_add_left (show Measurable (fun t => ENNReal.ofReal C * (∫⁻ z, ‖z.2‖ₑ ∂g (clampTime T t))) from measurable_const.mul hv), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_,
    field_integrable hk hw he⟩
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (velocity_integrable hw)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [clamp_eq ht]

theorem ambient_paths (hat : EuclideanSuperposition) (hk : Measurable K)
    (hw : WeakSolution K g T) (hT : 0 < T)
    (he : (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (g t))) < ∞) :
    ∃ πp : Measure (ATPath T), IsProbabilityMeasure πp ∧
      (∀ t ∈ Icc 0 T, πp.map (fun η => read hT η t) = ambientLaw g t) ∧
      ∀ᵐ η ∂πp, Solves hT (drift K g T) η := by
  have hd := measurable_drift hk hw hT.le
  refine hat T hT _ _ hd ?_ (ambient_narrow hw) (ambient_equation hw hd)
    (drift_integrable hk hw hT.le he)
  intro t ht
  haveI := hw.1 t ht
  exact Measure.isProbabilityMeasure_map continuous_encode.measurable.aemeasurable

end ColdSheet.Three.Weak
