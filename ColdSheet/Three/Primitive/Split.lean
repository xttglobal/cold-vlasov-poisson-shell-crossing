/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Primitive.Hard
import ColdSheet.Three.Weak.Signed

/-! # Separate the signed observation from the moving source -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def sourceField (K : Field) (X : Sheet) (μ : Measure Trajectory) (T a t L s : ℝ)
    (γ : Trajectory) : E :=
  ∫ η, hard K (radius X a t L η) (refPair X T s γ η) (offset X T s η) ∂μ

def observed (K : Field) (X : Sheet) (μ : Measure Trajectory) (T r : ℝ)
    (γ : Trajectory) (s : ℝ) : Mat :=
  ∫ η, hard K r (refPair X T s γ η) ∂μ

variable {K : Field} {Γ : Potential} {X : Sheet} {g : Curve}
  {T a t L A r : ℝ} {μ : Measure Trajectory} [IsProbabilityMeasure μ]

lemma observed_data (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T)) (hT : 0 ≤ T)
    (h : 0 < r) (γ : Trajectory) :
    Measurable (observed K X μ T r γ) ∧ IntegrableOn (observed K X μ T r γ) (Icc 0 T) ∧
      ∀ s, Integrable (fun η => hard K r (refPair X T s γ η)) μ := by
  have hx := measurable_refPos hT hr
  have hz : Measurable (uncurry fun s η => refPair X T s γ η) :=
    (hx.comp (measurable_fst.prodMk (measurable_const (a := γ)))).sub hx
  have hm : Measurable (uncurry fun s η => hard K r (refPair X T s γ η)) :=
    measurable_hard K hz (measurable_const (a := r))
  have hm' : Measurable (observed K X μ T r γ) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C,_,hh⟩ := hard_size hg
  have hb (s) : ∀ᵐ η ∂μ, ‖hard K r (refPair X T s γ η)‖ ≤ C/r^3 :=
    Eventually.of_forall fun η => hh r h _
  refine ⟨hm',Integrable.of_bound hm'.aestronglyMeasurable (C/r^3) ?_,fun s =>
    Integrable.of_bound (hm.of_uncurry_left (x := s)).aestronglyMeasurable (C/r^3) (hb s)⟩
  exact Eventually.of_forall fun s => by
    simpa only [probReal_univ,mul_one,observed] using norm_integral_le_of_norm_le_const (hb s)

lemma observed_label (hr : Regularity X (Icc 0 T)) (hl : μ.map label = dq)
    (K : Field) (r : ℝ) (γ : Trajectory) {s : ℝ} (hs : s ∈ Icc 0 T) :
    observed K X μ T r γ s = ∫ q, hard K r (X.x s (label γ)-X.x s q) ∂dq := by
  unfold observed refPair refPos
  rw [clamp_eq hs,← hl]
  exact (integral_map (f := fun q => hard K r (X.x s (label γ)-X.x s q))
    measurable_label.aemeasurable (measurable_hard K
      (measurable_const.sub (hr.2.1 _ hs).continuous.measurable)
      measurable_const).aestronglyMeasurable).symm

lemma signed_eq (γ : Trajectory) (s : ℝ)
    (hu : Integrable (fun η => hard K (radius X a t L γ) (refPair X T s γ η)) μ)
    (hi : Integrable (signedPair K X T a t L s γ) μ) :
    signedField K X μ T a t L s γ =
      observed K X μ T (radius X a t L γ) γ s (offset X T s γ) - sourceField K X μ T a t L s γ := by
  have hv : Integrable (fun η => hard K (radius X a t L γ) (refPair X T s γ η)
      (offset X T s γ)) μ := (ContinuousLinearMap.apply ℝ E (offset X T s γ)).integrable_comp hu
  have hs : Integrable (fun η => hard K (radius X a t L η) (refPair X T s γ η)
      (offset X T s η)) μ := by
    refine (hv.sub' hi).congr (Eventually.of_forall fun η => ?_)
    simp only [hard_apply,signedPair,sub_sub_cancel]
  rw [signedField,observed,sourceField,ContinuousLinearMap.integral_apply hu,← integral_sub hv hs]
  simp only [hard_apply,signedPair]

theorem signed_split (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (hl : μ.map label = dq)
    (hc : ∀ᵐ γ ∂μ, IntegralCurve K g T γ) (hag : ∀ᵐ γ ∂μ, Agree X a γ) (hA : 0 ≤ A)
    (ho : ∀ r : ℝ, exp (-12*L) ≤ r → ∀ p : E,
      (∫ s in Icc 0 T, ‖∫ q, hard K r (X.x s p-X.x s q) ∂dq‖) ≤ A * (L*log L)) :
    ∀ᵐ γ ∂μ, signedPeak K X μ T a t L γ ≤
      ENNReal.ofReal A * ENNReal.ofReal (L*log L) * ‖radius X a t L γ‖ₑ +
        ∫⁻ s in Icc a t, ‖sourceField K X μ T a t L s γ‖ₑ := by
  filter_upwards [hc,hag] with γ hγ haγ
  let r := radius X a t L γ
  let V := observed K X μ T r γ
  have hp : 0 < r := radius_pos _ _ _ _ _
  obtain ⟨hm,hi,hu⟩ := observed_data (μ := μ) hg hr (ha.trans (hat.trans ht)) hp γ
  have hsigned := (signed_integrable hg hr ha hat ht L hc hag hγ haγ).1
  have hbound : (∫⁻ s in Icc a t, ‖V s‖ₑ) ≤ ENNReal.ofReal A * ENNReal.ofReal (L*log L) := by
    refine (lintegral_mono_set (μ := volume) (Icc_subset_Icc ha ht)).trans ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi,← ENNReal.ofReal_mul hA]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (ho r (radius_floor _ _ _ _ _) (label γ)))
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact congrArg norm (observed_label hr hl K r γ hs)
  refine iSup_le fun u => ?_
  refine (enorm_integral_le_lintegral_enorm _).trans
    ((lintegral_mono_set (Icc_subset_Icc_right u.property.2)).trans ?_)
  refine le_trans (b := ∫⁻ s in Icc a t, ‖V s‖ₑ * ‖r‖ₑ + ‖sourceField K X μ T a t L s γ‖ₑ)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [signed_eq γ s (hu s) (hsigned s hs)]
    refine (enorm_sub_le).trans (add_le_add ?_ le_rfl)
    rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _),
      Real.norm_eq_abs,abs_of_pos hp]
    exact ENNReal.ofReal_le_ofReal (((V s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (offset_bound hr ha ht hγ haγ hs L) (norm_nonneg _)))
  · have hV : Measurable (fun s => ‖V s‖ₑ) := hm.enorm
    have hmul : Measurable (fun s => ‖V s‖ₑ * ‖r‖ₑ) := hV.mul measurable_const
    rw [lintegral_add_left hmul,lintegral_mul_const _ hV]
    exact add_le_add (mul_le_mul_left hbound _) le_rfl

end ColdSheet.Three.Weak
