/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.PairField

/-! # A signed primitive and a positive two-radius operator control the velocity error -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {K : Field} {Γ : Potential} {g : Curve} {X : Sheet} {T a u t L B : ℝ}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

private theorem farGap_eq (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (he : SheetEq K X (Icc 0 T)) (ha : 0 ≤ a) (hu : u ∈ Icc a t)
    (ht : t ≤ T) (L : ℝ) (γ : Trajectory)
    (hi : IntegrableOn (fun s => signedField K X μ T a t L s γ) (Icc a t)) :
    farGap K X μ (exp (-12*L)) a u γ =
      (∫ s in Icc a u, signedField K X μ T a t L s γ) +
        (∫ s in Icc a u, residual K X μ T a t L s γ) := by
  have h₁ := outside_integrable (μ := μ) (u := a) (v := u) hg (exp_pos (-12*L)) γ
  have h₂ := (force_integrable hr he (label γ)).mono_set (Icc_subset_Icc ha (hu.2.trans ht))
  unfold residual farGap
  rw [integral_sub (h₁.sub' h₂) (hi.mono_set (Icc_subset_Icc_right hu.2)),
    integral_sub h₁ h₂,reference_increment hr he _ ha hu.1 (hu.2.trans ht)]
  abel

private theorem bound_residual (hr : Regularity X (Icc 0 T)) (he : SheetEq K X (Icc 0 T))
    (ha : 0 ≤ a) (hu : u ∈ Icc a t) (ht : t ≤ T) (γ : Trajectory)
    (h : ∀ s ∈ Icc a t, Absolute K (X.x s) (label γ) →
        ‖residual K X μ T a t L s γ‖ₑ ≤
          ENNReal.ofReal B * ∫⁻ η, weight X T a t L s γ η ∂μ) :
    ‖∫ s in Icc a u, residual K X μ T a t L s γ‖ₑ ≤
      ENNReal.ofReal B * pairTotal μ (budget X T a t L) (radius X a t L) γ := by
  refine (enorm_integral_le_lintegral_enorm _).trans
    ((lintegral_mono_set (Icc_subset_Icc_right hu.2)).trans ?_)
  calc
    _ ≤ ∫⁻ s in Icc a t, ENNReal.ofReal B * ∫⁻ η, weight X T a t L s γ η ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha ht) (he (label γ))] with s hs hs'
      exact h s hs hs'.1
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap (f := fun s η => weight X T a t L s γ η)
          (measurable_weight hr ha (hu.1.trans hu.2) ht L γ).aemeasurable]
      rfl

theorem peak_remainder (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (he : SheetEq K X (Icc 0 T)) (hl : μ.map label = dq)
    (hc : ∀ᵐ γ ∂μ, IntegralCurve K g T γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ a t L, 0 ≤ a → a ≤ t → t ≤ T →
      (∀ᵐ η ∂μ, Agree X a η) → ∀ᵐ γ ∂μ,
      farPeak K X μ (exp (-12*L)) a t γ ≤ signedPeak K X μ T a t L γ +
        ENNReal.ofReal B * pairTotal μ (budget X T a t L) (radius X a t L) γ := by
  obtain ⟨B,hB,h⟩ := field_remainder hg hr hl hc
  refine ⟨B,hB,?_⟩
  intro a t L ha hat ht h₀
  filter_upwards [hc,h₀] with γ hγ hγ₀
  have hi := (signed_integrable hg hr ha hat ht L hc h₀ hγ hγ₀).2
  apply iSup_le
  intro u
  rw [farGap_eq hg hr he ha u.property ht L γ hi]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_iSup (fun v : Icc a t => ‖∫ s in Icc a v.val, signedField K X μ T a t L s γ‖ₑ) u
  exact bound_residual hr he ha u.property ht γ (h a t L ha hat ht h₀ γ hγ hγ₀)

/-- Taking the positive part avoids any measurability assumption on the signed peak. -/
theorem norm_split {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v z : α → ℝ≥0∞}
    {m : ℝ} (hm : 1 ≤ m) (hu : Measurable u) (hz : Measurable z)
    (h : ∀ᵐ x ∂ν, u x ≤ v x + z x) :
    eLpNorm' u m ν ≤ eLpNorm' v m ν + eLpNorm' z m ν := by
  have hp := zero_le_one.trans hm
  have h₁ := eLpNorm'_add_le (hu.sub hz).aestronglyMeasurable hz.aestronglyMeasurable
    (μ := ν) hm
  refine le_trans ?_ (h₁.trans (add_le_add ?_ le_rfl))
  · exact eLpNorm'_mono_enorm_ae hp (Eventually.of_forall (fun x =>
      (tsub_le_iff_right.mp (le_refl (u x - z x)))))
  exact eLpNorm'_mono_enorm_ae hp (h.mono (fun _ hh => tsub_le_iff_right.mpr hh))

end ColdSheet.Three.Weak
