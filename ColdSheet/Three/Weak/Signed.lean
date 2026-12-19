/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.ReferencePath
import ColdSheet.Three.Weak.Remainder

/-! # The signed term and its absolute integrability at a fixed cut-off -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def signedPair (K : Field) (X : Sheet) (T a t L s : ℝ) (γ η : Trajectory) : E :=
  let z := refPair X T s γ η
  linear K z (radius X a t L γ) (offset X T s γ) -
    linear K z (radius X a t L η) (offset X T s η)

def signedField (K : Field) (X : Sheet) (μ : Measure Trajectory) (T a t L s : ℝ)
    (γ : Trajectory) : E :=
  ∫ η, signedPair K X T a t L s γ η ∂μ

def signedPeak (K : Field) (X : Sheet) (μ : Measure Trajectory) (T a t L : ℝ)
    (γ : Trajectory) : ℝ≥0∞ :=
  ⨆ u : Icc a t, ‖∫ s in Icc a u.val, signedField K X μ T a t L s γ‖ₑ

variable {K : Field} {Γ : Potential} {g : Curve} {X : Sheet} {T r a s t L : ℝ}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem measurable_pos : Measurable (uncurry fun s γ => pos γ s) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · exact fun γ => (γ.property.fst.sub continuous_const).add continuous_const
  intro s
  have hm (u : ℝ) : Measurable (fun γ : Trajectory => (γ.val u).1) :=
    ((measurable_pi_apply u).comp measurable_subtype_coe).fst
  exact ((hm s).sub (hm 0)).add measurable_label

theorem measurable_linear {α : Type*} [MeasurableSpace α]
    {z u : α → E} {r : α → ℝ} (K : Field)
    (hz : Measurable z) (hu : Measurable u) (hr : Measurable r) :
    Measurable (fun x => linear K (z x) (r x) (u x)) := by
  have hd : Measurable (fun x => td (z x) 0) := by
    have h := Geometry.continuous_td.measurable.comp (hz.prodMk (measurable_const (a := (0:E))))
    simpa only [comp_def] using h
  have hv : Measurable (fun x => fderiv ℝ K (z x) (u x)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp (((measurable_fderiv ℝ K).comp hz).prodMk hu)
  exact Measurable.ite (measurableSet_lt (hr.const_mul _) hd) hv measurable_const

theorem measurable_signedPair (K : Field) (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (L : ℝ) (γ : Trajectory) :
    Measurable (uncurry fun s η => signedPair K X T a t L s γ η) := by
  have hx := measurable_refPos (ha.trans (hat.trans ht)) hr
  have hw := measurable_radius hr.2.2.2 ha hat ht L
  have hγ : Measurable (fun z : ℝ × Trajectory => (z.1,γ)) :=
    measurable_fst.prodMk measurable_const
  have hz : Measurable (uncurry fun s η => refPair X T s γ η) := (hx.comp hγ).sub hx
  have hu : Measurable (uncurry (offset X T)) := measurable_pos.sub hx
  exact (measurable_linear K hz (hu.comp hγ) measurable_const).sub
    (measurable_linear K hz hu (hw.comp measurable_snd))

theorem offset_bound (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (ht : t ≤ T)
    {γ : Trajectory} (hc : IntegralCurve K g T γ) (h₀ : Agree X a γ)
    (hs : s ∈ Icc a t) (L : ℝ) : ‖offset X T s γ‖ ≤ radius X a t L γ := by
  rw [offset,refPos,clamp_eq (Icc_subset_Icc ha ht hs)]
  exact radius_displacement hr hc h₀ ha ht hs L

theorem signed_integrable (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (L : ℝ) (hc : ∀ᵐ η ∂μ, IntegralCurve K g T η)
    (h₀ : ∀ᵐ η ∂μ, Agree X a η)
    {γ : Trajectory} (hγ : IntegralCurve K g T γ) (hγ₀ : Agree X a γ) :
    (∀ s ∈ Icc a t, Integrable (signedPair K X T a t L s γ) μ) ∧
      IntegrableOn (fun s => signedField K X μ T a t L s γ) (Icc a t) := by
  obtain ⟨C,hC,_,hD,_⟩ := green_bounds hg
  let B := C / exp (-12*L) ^ 2
  have hm := measurable_signedPair K hr ha hat ht L γ
  have hbound (s : ℝ) (hs : s ∈ Icc a t) :
      ∀ᵐ η ∂μ, ‖signedPair K X T a t L s γ η‖ ≤ B + B := by
    filter_upwards [hc,h₀] with η hη hη₀
    unfold signedPair
    exact (norm_sub_le _ _).trans (add_le_add
      (linear_uniform hC hD _ (offset_bound hr ha ht hγ hγ₀ hs L)
        (exp_pos _) (radius_floor _ _ _ _ _))
      (linear_uniform hC hD _ (offset_bound hr ha ht hη hη₀ hs L)
        (exp_pos _) (radius_floor _ _ _ _ _)))
  constructor
  · intro s hs
    exact Integrable.of_bound (hm.of_uncurry_left (x := s)).aestronglyMeasurable _ (hbound s hs)
  · refine Integrable.of_bound (hm.stronglyMeasurable.integral_prod_right'
      (ν := μ)).aestronglyMeasurable (B+B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [signedField,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (hbound s hs)

end ColdSheet.Three.Weak
