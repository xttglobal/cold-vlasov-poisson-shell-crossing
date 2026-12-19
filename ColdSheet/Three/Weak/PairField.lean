/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Signed

/-! # Passing the two-radius Taylor inequality through the path average -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def residual (K : Field) (X : Sheet) (μ : Measure Trajectory) (T a t L s : ℝ) (γ : Trajectory) :=
  pathField (outside K (exp (-12*L))) μ s γ -
    F K (X.x s) (label γ) - signedField K X μ T a t L s γ

def weight (X : Sheet) (T a t L s : ℝ) (γ η : Trajectory) : ℝ≥0∞ :=
  ENNReal.ofReal (pairCharge X T L (max (radius X a t L γ) (radius X a t L η)) s γ η)

variable {K : Field} {Γ : Potential} {g : Curve} {X : Sheet} {T κ a s t L : ℝ}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem outside_pair (hg : IsGreen Γ K) (κ s : ℝ) (γ η : Trajectory) :
    outside K κ (rep (phase s γ).1 - rep (phase s η).1) = outside K κ (rivalPair s γ η) := by
  have he : proj (rep (phase s γ).1 - rep (phase s η).1) = proj (rivalPair s γ η) := by
    rw [proj_sub,proj_rep,proj_rep,rivalPair,proj_sub,proj_pos,proj_pos]
  have hd : td (rep (phase s γ).1 - rep (phase s η).1) 0 = td (rivalPair s γ η) 0 := by
    rw [td_rep_sub,rival_distance]
  simp only [outside,cut,hg.2.1 _ _ he,hd]

private theorem outside_pair_integrable (hg : IsGreen Γ K) (hκ : 0 < κ) (s : ℝ) (γ : Trajectory) :
    Integrable (fun η => outside K κ (rep (phase s γ).1 - rep (phase s η).1)) μ := by
  obtain ⟨B,hB⟩ := outside_bound hg hκ
  have hm := (measurable_outside hg.measurable κ).comp
    (measurable_const (a := rep (phase s γ).1) |>.sub (measurable_rep.comp (measurable_phase s).fst))
  exact Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun _ => hB _)

theorem field_remainder (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (hl : μ.map label = dq) (hc : ∀ᵐ γ ∂μ, IntegralCurve K g T γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ a t L, 0 ≤ a → a ≤ t → t ≤ T →
      (∀ᵐ η ∂μ, Agree X a η) →
      ∀ γ, IntegralCurve K g T γ → Agree X a γ →
      ∀ s ∈ Icc a t, Absolute K (X.x s) (label γ) →
        ‖residual K X μ T a t L s γ‖ₑ ≤
          ENNReal.ofReal B * ∫⁻ η, weight X T a t L s γ η ∂μ := by
  obtain ⟨B,hB,hpair⟩ := pair_remainder hg
  refine ⟨B,hB,?_⟩
  intro a t L ha hat ht h₀ γ hγ hγ₀ s hs hi
  have hs' : s ∈ Icc 0 T := Icc_subset_Icc ha ht hs
  have h₁ := outside_pair_integrable (μ := μ) hg (exp_pos (-12*L)) s γ
  have h₂ := ref_integrable hl hr hg.measurable hs' γ hi
  have h₃ := (signed_integrable hg hr ha hat ht L hc h₀ hγ hγ₀).1 s hs
  rw [residual,pathField,← ref_integral hl hr hg.measurable hs' γ,signedField,
    ← integral_sub h₁ h₂,← integral_sub (h₁.sub' h₂) h₃,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hc,h₀] with η hη hη₀
  have h := hpair _ _ _ (exp_pos (-12*L)) (radius_floor X a t L γ) (radius_floor X a t L η)
    (refPair X T s γ η) _ _ (offset_bound hr ha ht hγ hγ₀ hs L)
      (offset_bound hr ha ht hη hη₀ hs L)
  dsimp only at h ⊢
  rw [← rivalPair_eq,rival_distance,refPair,Limit.td_sub] at h
  rw [outside_pair hg,← ofReal_norm,weight,← ENNReal.ofReal_mul hB.le]
  exact ENNReal.ofReal_le_ofReal h

theorem measurable_weight (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (L : ℝ) (γ : Trajectory) :
    Measurable (uncurry fun s η => weight X T a t L s γ η) := by
  have hw := measurable_radius hr.2.2.2 ha hat ht L
  have hT := ha.trans (hat.trans ht)
  exact (measurable_pairCharge hT hr L measurable_fst
    (measurable_const.max (hw.comp measurable_snd)) measurable_const measurable_snd).ennreal_ofReal

theorem measurable_pairTotal (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (L : ℝ) :
    Measurable (pairTotal μ (budget X T a t L) (radius X a t L)) := by
  have hw := measurable_radius hr.2.2.2 ha hat ht L
  have hT := ha.trans (hat.trans ht)
  exact (measurable_budget hT hr a t L
    ((hw.comp measurable_fst).max (hw.comp measurable_snd))
    measurable_fst measurable_snd).lintegral_prod_right'

end ColdSheet.Three.Weak
