/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Avoid.Residual

/-! Pass to the prescribed drift in L¹ of the occupancy measure. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace ColdSheet.Three.Weak.SP

variable {T t : ℝ} {hT : 0 < T} {μ : Measure Z} [IsFiniteMeasure μ]
  {b c : Z → Ambient} {ρ : Measure (ATPath T)} [IsProbabilityMeasure ρ]

theorem PathBound.comp_integrable (hp : PathBound hT μ b ρ) (hb : Integrable b μ) :
    Integrable (fun x => b (observe hT x)) (ρ.prod (volume.restrict (Icc 0 T))) := by
  rw [← hp.occupancy] at hb
  exact hb.comp_measurable (observe_cont hT).measurable

lemma PathBound.residual_le (hp : PathBound hT μ b ρ) (hbm : Measurable b) (hb : Integrable b μ)
    (ht : t ∈ Icc 0 T) (hc : Continuous c) (hs : HasCompactSupport c) :
    (∫ γ, residual hT t b γ ∂ρ) ≤ (∫ z, ‖b z - c z‖ ∂μ) + ∫ z, ‖b z - c z‖ ∂μ := by
  let U := ρ.prod (volume.restrict (Icc 0 T))
  let W := fun x => ‖b (observe hT x) - c (observe hT x)‖
  have ho := (observe_cont hT).measurable
  have hW : Integrable W U := ((hp.comp_integrable hb).sub (compact_comp hc hs ho)).norm
  have hW' : (∫ γ, (∫ s in Icc 0 T, W (γ,s)) ∂ρ) = ∫ z, ‖b z - c z‖ ∂μ := by
    rw [← integral_prod W hW,← hp.occupancy]
    exact (integral_map ho.aemeasurable (hbm.sub hc.measurable).norm.aestronglyMeasurable).symm
  have hr := residual_integrable (ρ := ρ) hT t hc.measurable
  have hle : (∫ γ, residual hT t b γ ∂ρ) ≤
      ∫ γ, residual hT t c γ + (∫ s in Icc 0 T, W (γ,s)) ∂ρ := by
    refine integral_mono_ae (residual_integrable _ _ hbm) (hr.add hW.integral_prod_left) ?_
    filter_upwards [(hp.comp_integrable hb).prod_right_ae] with γ hγ
    exact residual_comparison ht hγ hc
  rw [integral_add hr hW.integral_prod_left,hW'] at hle
  exact hle.trans (add_le_add (hp.continuous_residual ht hc hs) le_rfl)

theorem PathBound.solve_at (hp : PathBound hT μ b ρ) (hbm : Measurable b)
    (hb : Integrable b μ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ γ ∂ρ, read hT γ t = read hT γ 0 + ∫ s in Icc 0 t, b (s,read hT γ s) := by
  have hnn := residual_nonneg hT t b
  have hi : (∫ γ, residual hT t b γ ∂ρ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    by_contra! hpos
    obtain ⟨c,hc,hs,he⟩ := approx hb _ (div_pos hpos (by norm_num : (0:ℝ)<3))
    linarith only [hpos,he,hp.residual_le hbm hb ht hc hs]
  have ha := (integral_eq_zero_iff_of_nonneg hnn (residual_integrable _ _ hbm)).mp hi
  filter_upwards [ha] with γ hγ
  have h0 : ‖read hT γ t - read hT γ 0 - ∫ s in Icc 0 t, b (s,read hT γ s)‖ ≤ 0 :=
    (min_le_iff.mp hγ.le).resolve_left (not_le.mpr zero_lt_one)
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp (norm_le_zero_iff.mp h0))

theorem PathBound.solve (hp : PathBound hT μ b ρ) (hbm : Measurable b)
    (hb : Integrable b μ) : ∀ᵐ γ ∂ρ, Solves hT (curry b) γ := by
  obtain ⟨D,hcD,hd⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) T)
  have hall : ∀ᵐ γ ∂ρ, ∀ t ∈ D, read hT γ t =
      read hT γ 0 + ∫ s in Icc 0 t.val, b (s,read hT γ s) :=
    (ae_ball_iff hcD).mpr fun t _ => hp.solve_at hbm hb t.property
  filter_upwards [hall,(hp.comp_integrable hb).prod_right_ae] with γ he hi
  have hi' : IntegrableOn (fun s => b (s,read hT γ s)) (Icc 0 T) := hi
  have hv : ContinuousOn (fun t => read hT γ 0 + ∫ s in Icc 0 t, b (s,read hT γ s)) (Icc 0 T) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_Icc hi')
  have h := Continuous.ext_on hd
    (continuousOn_iff_continuous_restrict.mp (continuous_read hT γ).continuousOn)
    (continuousOn_iff_continuous_restrict.mp hv) he
  exact ⟨hi',fun t ht => congrFun h ⟨t,ht⟩⟩

end ColdSheet.Three.Weak.SP
