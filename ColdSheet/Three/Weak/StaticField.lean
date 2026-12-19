/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Static

/-! # Measurability and integrability of the time-independent test operator -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def testField (K : Field) (X : Sheet) (μ : Measure Trajectory) (T a t L σ s : ℝ)
    (γ : Trajectory) :=
  frozenField K X μ T (radius X a t L) (instant X a t σ) σ s γ

def testPeak (K : Field) (X : Sheet) (μ : Measure Trajectory) (T a t L σ : ℝ)
    (γ : Trajectory) :=
  frozenPeak K X μ T a t (radius X a t L) (instant X a t σ) σ γ

variable {K : Field} {Γ : Potential} {X : Sheet} {T a t L s σ : ℝ}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem measurable_testField {α : Type*} [MeasurableSpace α]
    (K : Field) (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (L : ℝ) {σ s : α → ℝ} {γ : α → Trajectory} (hσ : Measurable σ) (hs : Measurable s)
    (hγ : Measurable γ) [SFinite μ] :
    Measurable (fun z => testField K X μ T a t L (σ z) (s z) (γ z)) := by
  have hh := measurable_frozen K hr ha hat ht L (hσ.comp measurable_fst)
    (hs.comp measurable_fst) (hγ.comp measurable_fst) measurable_snd
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_frozen (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (h₂ : MemLp (running X a t) 2 μ)
    (L s : ℝ) (γ : Trajectory) :
    Integrable (uncurry fun σ η => frozen K X T (radius X a t L) (instant X a t σ) σ s γ η)
      ((volume.restrict (Icc a t)).prod μ) := by
  obtain ⟨C,_,hb⟩ := frozen_bound hg hr ha hat ht L
  have hm := measurable_frozen K hr ha hat ht L measurable_fst (measurable_const (a := s))
    (measurable_const (a := γ)) measurable_snd
  have hi : Integrable (fun η => C*(running X a t γ + running X a t η)) μ :=
    ((integrable_const _).add (h₂.integrable (by norm_num))).const_mul C
  exact (hi.comp_snd _).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z =>
    hb z.1 s γ z.2)

theorem bound_testField (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (h₂ : MemLp (running X a t) 2 μ)
    (L : ℝ) (γ : Trajectory) :
    ∃ B : ℝ, ∀ σ s, ‖testField K X μ T a t L σ s γ‖ ≤ B := by
  obtain ⟨C,_,hb⟩ := frozen_bound hg hr ha hat ht L
  have hi : Integrable (fun η => C*(running X a t γ + running X a t η)) μ :=
    ((integrable_const _).add (h₂.integrable (by norm_num))).const_mul C
  refine ⟨∫ η, C*(running X a t γ + running X a t η) ∂μ,?_⟩
  intro σ s
  unfold testField frozenField
  exact norm_integral_le_of_norm_le hi (Eventually.of_forall (hb σ s γ))

theorem measurable_testPeak (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (h₂ : MemLp (running X a t) 2 μ)
    (L : ℝ) : Measurable (uncurry (testPeak K X μ T a t L)) := by
  let f := fun (v : Icc a t) (z : ℝ × Trajectory) =>
    ‖∫ s in Icc a v.val, testField K X μ T a t L z.1 s z.2‖ₑ
  have hm : Measurable (fun z : (ℝ × Trajectory) × ℝ => testField K X μ T a t L z.1.1 z.2 z.1.2) :=
    measurable_testField K hr ha hat ht L measurable_fst.fst measurable_snd measurable_fst.snd
  have hf (v : Icc a t) : Measurable (f v) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc a v.val))).measurable.enorm
  have hcont (z : ℝ × Trajectory) :
      ContinuousOn (fun v => ‖∫ s in Icc a v, testField K X μ T a t L z.1 s z.2‖ₑ) (Icc a t) := by
    obtain ⟨B,hB⟩ := bound_testField hg hr ha hat ht h₂ L z.2
    have hi : IntegrableOn (fun s => testField K X μ T a t L z.1 s z.2) (Icc a t) :=
      Integrable.of_bound (measurable_testField K hr ha hat ht L
        (measurable_const (a := z.1)) measurable_id (measurable_const (a := z.2))).aestronglyMeasurable
          B (Eventually.of_forall (hB z.1))
    exact (intervalIntegral.continuousOn_primitive_Icc hi).enorm
  have h : Measurable (⨆ v, f v) := measurable_iSup_of_lowerSemicontinuous hf
    (fun z => (continuousOn_iff_continuous_restrict.mp (hcont z)).lowerSemicontinuous)
  convert h using 1
  funext z
  rw [iSup_apply]
  rfl

end ColdSheet.Three.Weak
