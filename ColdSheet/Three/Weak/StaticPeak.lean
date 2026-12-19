/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.StaticSwap
import ColdSheet.Three.Weak.IntegratedNorm

/-! # Integrating the static maximal estimate in the velocity time -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {K : Field} {Γ : Potential} {X : Sheet} {T a t L v : ℝ} {γ : Trajectory}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem peak_majorant (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (h₂ : MemLp (running X a t) 2 μ)
    (hgood : ∀ᵐ η ∂μ, Agree X a η ∧
      ∀ u ∈ Icc 0 T, HasDerivWithinAt (pos η) (vel η u) (Icc 0 T) u)
    (L : ℝ) :
    ∀ᵐ γ ∂μ, signedPeak K X μ T a t L γ ≤ ∫⁻ σ in Icc a t, testPeak K X μ T a t L σ γ := by
  filter_upwards [hgood] with γ hγ
  obtain ⟨B,hB⟩ := bound_testField hg hr ha hat ht h₂ L γ
  apply iSup_le
  intro v
  have hi : Integrable (uncurry fun σ s => testField K X μ T a t L σ s γ)
      ((volume.restrict (Icc a t)).prod (volume.restrict (Icc a v.val))) :=
    Integrable.of_bound (measurable_testField K hr ha hat ht L measurable_fst measurable_snd
      (measurable_const (a := γ))).aestronglyMeasurable B
        (Eventually.of_forall fun z => hB z.1 z.2)
  have he : (∫ s in Icc a v.val, signedField K X μ T a t L s γ) =
      ∫ σ in Icc a t, ∫ s in Icc a v.val, testField K X μ T a t L σ s γ := by
    rw [integral_integral_swap hi]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    exact field_identity hg hr ha ht h₂ L hgood hγ (Icc_subset_Icc_right v.property.2 hs)
  rw [he]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun σ => ?_)
  exact le_iSup (fun u : Icc a t => ‖∫ s in Icc a u.val, testField K X μ T a t L σ s γ‖ₑ) v

theorem signed_of_static (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (hs : StaticEstimate K X T) : SignedEstimate K X T := by
  obtain ⟨δ,A,L₀,hδ,hA,h⟩ := hs
  refine ⟨δ,A,max L₀ (exp 1),hδ,hA,?_⟩
  intro μ hμ hq a t ha hat ht hlen hgood h₂ L hL
  have hl := (le_max_right _ _).trans hL
  have hL' := (one_lt_exp_iff.mpr zero_lt_one).trans_le hl
  have hp := holder_log hL'
  have hm := exponent_range hl
  let m := 1 + 1/log L
  have hv := hr.2.2.2
  have hj := measurable_testPeak hg hr ha hat ht h₂ L
  have hbound := integrated_norm hp hj (peak_majorant hg hr ha hat ht h₂ hgood L)
  have hmono : ∀ x ∈ Icc a t, ∀ y ∈ Icc a t, x ≤ y →
      ∀ᵐ γ ∂μ, ‖running X a x γ‖ ≤ ‖running X a y γ‖ :=
    fun x hx y hy hxy => Eventually.of_forall (running_mono hv ha hx.1 hxy (hy.2.trans ht))
  have hlp : ∀ s ∈ Icc a t, MemLp (running X a s) 2 μ := fun s hs =>
    h₂.of_le (measurable_running hv ha (hs.2.trans ht)).aestronglyMeasurable
      (hmono s hs t ⟨hat,le_rfl⟩ hs.2)
  have hint := (moment_mono hlp hmono hm).integrableOn_isCompact (μ := volume) isCompact_Icc
  have hi (σ : ℝ) (hσ : σ ∈ Icc a t) :
      eLpNorm' (testPeak K X μ T a t L σ) m μ ≤
      ENNReal.ofReal A * ENNReal.ofReal (L*log L) *
        ENNReal.ofReal (moment μ (running X a) m σ) := by
    have hum := (measurable_instant hr ha hat ht).of_uncurry_left (x := σ)
    have hu (γ : Trajectory) : ‖instant X a t σ γ‖ ≤ ‖running X a σ γ‖ := by
      rw [instant_eq X hσ,Real.norm_eq_abs]
      exact (gap_le_running hv ha (hσ.2.trans ht) ⟨hσ.1,le_rfl⟩ γ).trans (le_abs_self _)
    have hu₂ := (hlp σ hσ).of_le hum.aestronglyMeasurable (Eventually.of_forall hu)
    have htest := h μ hμ hq a t ha hat ht hlen L ((le_max_left _ _).trans hL) σ hσ
      _ (measurable_radius hv ha hat ht L) (radius_floor _ _ _ _) _ hum hu₂
    rw [moment,ENNReal.ofReal_toReal (moment_finite (hlp σ hσ) hm)]
    exact htest.trans (mul_le_mul_right
      (eLpNorm'_mono_ae hp.nonneg (Eventually.of_forall hu)) _)
  refine hbound.trans ((lintegral_mono_ae
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono hi)).trans ?_)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (fun _ => moment_nonneg _ _ _ _)),
    mul_assoc]
  apply mul_le_mul_right
  have hl₀ := mul_nonneg (zero_le_one.trans hL'.le) (log_nonneg hL'.le)
  rw [← ENNReal.ofReal_mul hl₀]
  exact ENNReal.ofReal_le_ofReal (le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) hl₀)
    (div_nonneg (moment_nonneg _ _ _ _) (sq_nonneg _)))

end ColdSheet.Three.Weak
