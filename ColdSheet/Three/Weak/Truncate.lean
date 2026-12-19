/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Tiny
import ColdSheet.Three.Weak.Local

/-! # Removing close encounters from the path comparison

A bounded far field has a continuous time primitive along every path.
The full field is split only on the almost-everywhere set of absolute
integration in the weak solution. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace ColdSheet.Three.Weak

def outside (K : Field) (b : ℝ) : Field := fun z => K z - cut K b z

variable {Γ : Potential} {K : Field} {g : Curve} {T b a s : ℝ}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem measurable_outside (hk : Measurable K) (b : ℝ) : Measurable (outside K b) :=
  hk.sub (measurable_cut hk b)

theorem outside_bound (hg : IsGreen Γ K) (hb : 0 < b) :
    ∃ C : ℝ, ∀ z, ‖outside K b z‖ ≤ C := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := hg
  obtain ⟨C,hC,hK⟩ := h 0
  refine ⟨C / b^2, fun z => ?_⟩
  rw [outside,cut]
  split
  next => rw [sub_self,norm_zero]; exact div_nonneg hC.le (sq_nonneg _)
  next hd =>
    have hlt := lt_of_not_ge hd
    have hne : proj z ≠ 0 := by
      intro he
      have hz := (Geometry.td_zero_iff z 0).mpr (he.trans proj_zero.symm)
      exact (hb.trans hlt).ne hz.symm
    have hu := hK z hne
    rw [norm_iteratedFDeriv_zero,Nat.add_zero] at hu
    rw [sub_zero]
    exact hu.trans (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hb)
      (pow_le_pow_left₀ hb.le hlt.le _))

theorem outside_integrable (hg : IsGreen Γ K) (hb : 0 < b) {u v : ℝ} (γ : Trajectory) :
    IntegrableOn (fun t => pathField (outside K b) μ t γ) (Icc u v) := by
  obtain ⟨C,hC⟩ := outside_bound hg hb
  have hm := pathField_measurable (μ := μ) (measurable_outside hg.measurable b)
  refine Integrable.of_bound (hm.of_uncurry_right (y := γ)).aestronglyMeasurable C ?_
  refine Eventually.of_forall fun t => ?_
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall (fun _ => hC _)) |>.trans
    (by simp)

private theorem split_force {ρ : Measure Phase} [IsProbabilityMeasure ρ] {z : Phase}
    (hg : IsGreen Γ K) (hb : 0 < b)
    (hi : Integrable (fun y => K (rep z.1 - rep y)) (spatial ρ)) :
    fieldAt K ρ z.1 = fieldAt (outside K b) ρ z.1 + fieldAt (cut K b) ρ z.1 := by
  haveI : IsProbabilityMeasure (spatial ρ) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨C,hC⟩ := outside_bound hg hb
  have hf : Integrable (fun y => outside K b (rep z.1 - rep y)) (spatial ρ) :=
    Integrable.of_bound ((measurable_outside hg.measurable b).comp
      (measurable_const.sub measurable_rep)).aestronglyMeasurable C
        (Eventually.of_forall fun _ => hC _)
  have he : (fun y => cut K b (rep z.1 - rep y)) =
      (fun y => K (rep z.1 - rep y) - outside K b (rep z.1 - rep y)) := by
    funext y
    rw [outside, sub_sub_cancel]
  unfold fieldAt
  rw [he, integral_sub hi hf, add_sub_cancel]

theorem split_ae (hg : IsGreen Γ K) (hb : 0 < b) (hw : WeakSolution K g T)
    (hl : ∀ t ∈ Icc 0 T, μ.map (phase t) = g t) :
    ∀ᵐ γ ∂μ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      pathField K μ t γ = pathField (outside K b) μ t γ + pathField (cut K b) μ t γ := by
  have hm := pathField_measurable (μ := μ) hg.measurable
  have hf := pathField_measurable (μ := μ) (measurable_outside hg.measurable b)
  have hn := pathField_measurable (μ := μ) (measurable_cut hg.measurable b)
  apply (Measure.ae_ae_comm (p := fun t γ =>
    pathField K μ t γ = pathField (outside K b) μ t γ + pathField (cut K b) μ t γ)
    (measurableSet_eq_fun hm (hf.add hn))).mp
  filter_upwards [ae_restrict_mem measurableSet_Icc, hw.2.2.2.1] with t ht hint
  haveI := hw.1 t ht
  rw [← hl t ht] at hint
  filter_upwards [ae_of_ae_map (measurable_phase t).aemeasurable hint] with γ hγ
  rw [hl t ht] at hγ
  rw [pathField_eq hg.measurable (hl t ht),pathField_eq (measurable_outside hg.measurable b)
    (hl t ht),pathField_eq (measurable_cut hg.measurable b) (hl t ht)]
  exact split_force hg hb hγ

theorem velocity_restart {γ : Trajectory} (hc : IntegralCurve K g T γ)
    (ha : 0 ≤ a) (hs : s ∈ Icc a T) :
    vel γ s = vel γ a + ∫ t in Icc a s, accel K g γ t := by
  have h0s : s ∈ Icc (0:ℝ) T := ⟨ha.trans hs.1, hs.2⟩
  have hia := hc.1.mono_set (Icc_subset_Icc (le_refl (0:ℝ)) (hs.1.trans hs.2))
  have his := hc.1.mono_set (Icc_subset_Icc (le_refl (0:ℝ)) hs.2)
  have hi := intervalIntegral.integral_interval_sub_left
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h0s.1).mpr his)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr hia)
  rw [intervalIntegral.integral_of_le h0s.1,intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le hs.1] at hi
  rw [(hc.2 s h0s).2, (hc.2 a ⟨ha,hs.1.trans hs.2⟩).2,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← hi, add_assoc, add_sub_cancel]

end ColdSheet.Three.Weak
