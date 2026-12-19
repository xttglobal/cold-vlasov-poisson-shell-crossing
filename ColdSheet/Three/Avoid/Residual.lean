/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Avoid.Occupancy

/-! A bounded test of the integral equation. The residual is continuous for
continuous compactly supported fields and has an L¹ bound for measurable fields. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace ColdSheet.Three.Weak.SP

variable {T t : ℝ} {hT : 0 < T} {μ : Measure Z} {b c : Z → Ambient}
  {ρ : Measure (ATPath T)} [IsProbabilityMeasure ρ]

def residual (hT : 0 < T) (t : ℝ) (b : Z → Ambient) (γ : ATPath T) : ℝ :=
  min 1 ‖read hT γ t - read hT γ 0 - ∫ s in Icc 0 t, b (s,read hT γ s)‖

lemma residual_nonneg (hT : 0 < T) (t : ℝ) (b : Z → Ambient) :
    0 ≤ residual hT t b := fun _ => le_min zero_le_one (norm_nonneg _)

lemma residual_bound (hT : 0 < T) (t : ℝ) (b : Z → Ambient) (γ : ATPath T) :
    ‖residual hT t b γ‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (residual_nonneg hT t b γ)]
  exact min_le_left _ _

lemma residual_integrable (hT : 0 < T) (t : ℝ) (hb : Measurable b) :
    Integrable (residual hT t b) ρ := by
  have hi : Measurable (fun γ => ∫ s in Icc (0:ℝ) t, b (s,read hT γ s)) :=
    ((hb.comp (observe_cont hT).measurable).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Icc 0 t))).measurable
  have hm : Measurable (residual hT t b) :=
    measurable_const.min (((measurable_read hT t).sub (measurable_read hT 0)).sub hi).norm
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall (residual_bound hT t b))

lemma primitive_diff {u v : ℝ → Ambient} (ht : t ≤ T)
    (hu : IntegrableOn u (Icc 0 T)) (hv : IntegrableOn v (Icc 0 T)) :
    ‖(∫ s in Icc 0 t, u s) - ∫ s in Icc 0 t, v s‖ ≤ ∫ s in Icc 0 T, ‖u s-v s‖ := by
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  rw [← integral_sub (hu.mono_set hs) (hv.mono_set hs)]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set (hu.sub hv).norm
    (Eventually.of_forall fun _ => norm_nonneg _) hs.eventuallyLE)

theorem PathBound.continuous_residual (hp : PathBound hT μ b ρ)
    (ht : t ∈ Icc 0 T) (hc : Continuous c) (hs : HasCompactSupport c) :
    (∫ γ, residual hT t c γ ∂ρ) ≤ ∫ z, ‖b z - c z‖ ∂μ := by
  have hr : Continuous (residual hT t c) :=
    continuous_const.min (((continuous_read_at hT t).sub
      (continuous_read_at hT 0)).sub (test_continuous hT hc hs t)).norm
  refine hp _ (Nice.error _ hc hs) _ hr ⟨1,residual_bound _ _ _⟩ ?_
  intro γ u hγ
  refine (min_le_right _ _).trans ?_
  rw [hγ.2 t ht,add_sub_cancel_left]
  have hcg : Continuous (fun s => c (s,read hT γ s)) :=
    hc.comp (continuous_id.prodMk (continuous_read _ _))
  exact primitive_diff ht.2 hγ.1 hcg.integrableOn_Icc

lemma residual_comparison (ht : t ∈ Icc 0 T) {γ : ATPath T}
    (hb : IntegrableOn (fun s => b (s,read hT γ s)) (Icc 0 T))
    (hc : Continuous c) :
    residual hT t b γ ≤ residual hT t c γ +
      ∫ s in Icc 0 T, ‖b (s,read hT γ s) - c (s,read hT γ s)‖ := by
  have hcg : Continuous (fun s => c (s,read hT γ s)) :=
    hc.comp (continuous_id.prodMk (continuous_read _ _))
  have hi := primitive_diff ht.2 hb hcg.integrableOn_Icc
  let x := read hT γ t - read hT γ 0
  let y := ∫ s in Icc 0 t, b (s,read hT γ s)
  let z := ∫ s in Icc 0 t, c (s,read hT γ s)
  change min 1 ‖x-y‖ ≤ min 1 ‖x-z‖ + _
  rcases le_total 1 ‖x-z‖ with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right ((norm_nonneg _).trans hi))
  rw [min_eq_right h]
  have he := dist_triangle_right x y z
  simp only [dist_eq_norm] at he
  exact (min_le_right _ _).trans (he.trans (add_le_add le_rfl hi))

end ColdSheet.Three.Weak.SP
