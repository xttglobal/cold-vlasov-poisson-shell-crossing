/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Truncate
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The running error after removing the tiny force -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace ColdSheet.Three.Weak

def farGap (K : Field) (X : Sheet) (μ : Measure Trajectory) (r a s : ℝ) (γ : Trajectory) :=
  X.v a (label γ) + (∫ t in Icc a s, pathField (outside K r) μ t γ) - X.v s (label γ)

def farPeak (K : Field) (X : Sheet) (μ : Measure Trajectory) (r a t : ℝ) (γ : Trajectory) :
    ℝ≥0∞ := ⨆ s : Icc a t, ‖farGap K X μ r a s γ‖ₑ

variable {K : Field} {Γ : Potential} {g : Curve} {X : Sheet} {T r a s t : ℝ}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem measurable_farPeak (hg : IsGreen Γ K) (hr : 0 < r)
    (hv : LipVelocity X (Icc 0 T)) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) :
    Measurable (farPeak K X μ r a t) := by
  have hsub := Icc_subset_Icc ha ht
  have ha' : a ∈ Icc (0:ℝ) T := ⟨ha,hat.trans ht⟩
  have hm := pathField_measurable (μ := μ) (measurable_outside hg.measurable r)
  have hmes (s : Icc a t) : Measurable (farGap K X μ r a s) :=
    (((continuous_vel_label hv ha').measurable.comp measurable_label).add
      (hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc a s.val))).measurable).sub
        ((continuous_vel_label hv (hsub s.property)).measurable.comp measurable_label)
  have hcont (γ : Trajectory) : ContinuousOn (fun s => ‖farGap K X μ r a s γ‖ₑ) (Icc a t) :=
    ((continuousOn_const.add (intervalIntegral.continuousOn_primitive_Icc
      (outside_integrable hg hr γ))).sub ((continuous_vel_time hv (label γ)).mono hsub)).enorm
  let f := fun (s : Icc a t) (γ : Trajectory) => ‖farGap K X μ r a s γ‖ₑ
  have h : Measurable (⨆ s, f s) := measurable_iSup_of_lowerSemicontinuous
    (fun s => (hmes s).enorm)
    (fun γ => (continuousOn_iff_continuous_restrict.mp (hcont γ)).lowerSemicontinuous)
  convert h using 1
  funext γ
  rw [iSup_apply]
  rfl

private theorem primitive_error {γ : Trajectory} (hg : IsGreen Γ K) (hr : 0 < r)
    (hl : ∀ t ∈ Icc 0 T, μ.map (phase t) = g t)
    (hc : IntegralCurve K g T γ) (ha : 0 ≤ a) (hs : s ∈ Icc a T)
    (h0 : Agree X a γ)
    (hsplit : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      pathField K μ t γ = pathField (outside K r) μ t γ + pathField (cut K r) μ t γ) :
    ‖gap X s γ‖ ≤ ‖farGap K X μ r a s γ‖ + costPath (cut K r) μ T γ := by
  let f := fun u => pathField (outside K r) μ u γ
  let d := fun u => pathField (cut K r) μ u γ
  have hi : IntegrableOn f (Icc 0 T) := outside_integrable hg hr γ
  have he : accel K g γ =ᵐ[volume.restrict (Icc 0 T)] f + d := by
    filter_upwards [hsplit,ae_restrict_mem measurableSet_Icc] with u hu hu'
    exact (pathField_eq hg.measurable (hl u hu') γ).symm.trans hu
  have hd : IntegrableOn d (Icc 0 T) := by
    apply (hc.1.sub hi).congr
    filter_upwards [he] with u hu
    rw [Pi.sub_apply,hu,Pi.add_apply,add_sub_cancel_left]
  have hsub : Icc a s ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha hs.2
  have he' : (∫ u in Icc a s, accel K g γ u) =
      (∫ u in Icc a s, f u) + ∫ u in Icc a s, d u := by
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub he)]
    exact integral_add (hi.mono_set hsub) (hd.mono_set hsub)
  have heq : gap X s γ = farGap K X μ r a s γ + ∫ u in Icc a s, d u := by
    rw [gap,velocity_restart hc ha hs,h0.2,he',farGap,← add_assoc,sub_add_eq_add_sub]
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hd.norm
    (Eventually.of_forall (fun _ => norm_nonneg _)) hsub.eventuallyLE)

theorem peak_error (hg : IsGreen Γ K) (hr : 0 < r) (hw : WeakSolution K g T)
    (hl : ∀ t ∈ Icc 0 T, μ.map (phase t) = g t)
    (hc : ∀ᵐ γ ∂μ, IntegralCurve K g T γ) (ha : 0 ≤ a) (ht : t ≤ T)
    (h0 : ∀ᵐ γ ∂μ, Agree X a γ) :
    ∀ᵐ γ ∂μ, ‖running X a t γ‖ₑ ≤ farPeak K X μ r a t γ + ‖costPath (cut K r) μ T γ‖ₑ := by
  filter_upwards [hc,h0,split_ae hg hr hw hl] with γ hc' ha' he
  rw [running, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_toReal_le.trans (iSup_le fun s => ?_)
  have hs : s.val ∈ Icc a T := Icc_subset_Icc_right ht s.property
  have hb := primitive_error hg hr hl hc' ha hs ha' he
  have hn : 0 ≤ costPath (cut K r) μ T γ := integral_nonneg fun _ => norm_nonneg _
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) hn,ofReal_norm,
    ← ofReal_norm (costPath _ _ _ _),Real.norm_eq_abs,abs_of_nonneg hn]
  exact add_le_add (le_iSup (fun u : Icc a t => ‖farGap K X μ r a u γ‖ₑ) s) le_rfl

theorem split_moment (hg : IsGreen Γ K) (hr : 0 < r) (hw : WeakSolution K g T)
    (hv : LipVelocity X (Icc 0 T)) (hl : ∀ t ∈ Icc 0 T, μ.map (phase t) = g t)
    (hc : ∀ᵐ γ ∂μ, IntegralCurve K g T γ) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (h0 : ∀ᵐ γ ∂μ, Agree X a γ) {m : ℝ} (hm : 1 ≤ m) :
    eLpNorm' (running X a t) m μ ≤
      eLpNorm' (farPeak K X μ r a t) m μ + eLpNorm' (costPath (cut K r) μ T) m μ := by
  let d := fun γ => ‖costPath (cut K r) μ T γ‖ₑ
  have hd : Measurable d := (measurable_costPath (measurable_cut hg.measurable r) T).enorm
  have hf := measurable_farPeak (μ := μ) hg hr hv ha hat ht
  have he : eLpNorm' d m μ = eLpNorm' (costPath (cut K r) μ T) m μ :=
    eLpNorm'_congr_enorm_ae (Eventually.of_forall fun _ => rfl)
  rw [← he]
  refine le_trans ?_ (eLpNorm'_add_le hf.aestronglyMeasurable hd.aestronglyMeasurable hm)
  exact eLpNorm'_mono_enorm_ae (zero_le_one.trans hm) (peak_error hg hr hw hl hc ha ht h0)

end ColdSheet.Three.Weak
