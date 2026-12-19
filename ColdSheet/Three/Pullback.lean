/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Force

/-! # Integration against the time-dependent image law -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace ColdSheet.Three

abbrev labelsTime (T : ℝ) := (volume.restrict (Icc (0:ℝ) T)).prod dq
def pull {G : Type*} (X : Sheet) (f : ℝ → Phase → G) (z : ℝ × E) := f z.1 (phaseMap X z.1 z.2)
def MeasOnTime {G : Type*} [MeasurableSpace G] (T : ℝ) (f : ℝ → Phase → G) : Prop :=
  Measurable (fun z : ℝ × Phase => f (clampTime T z.1) z.2)

variable {X : Sheet} {T : ℝ} {K : Field}

theorem MeasOnTime.slice {G : Type*} [MeasurableSpace G] {f : ℝ → Phase → G}
    (h : MeasOnTime T f) {t : ℝ} (ht : t ∈ Icc 0 T) : Measurable (f t) := by
  have hm : Measurable (fun z : Phase => f (clampTime T t) z) :=
    (show Measurable (fun z : ℝ × Phase => f (clampTime T z.1) z.2) from h).comp
      (show Measurable (fun z : Phase => (t,z)) from measurable_const.prodMk measurable_id)
  rwa [clamp_eq ht] at hm

theorem MeasOnTime.pull_clamp {G : Type*} [MeasurableSpace G] {f : ℝ → Phase → G}
    (h : MeasOnTime T f) (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T)) :
    Measurable (fun z : ℝ × E => pull X f (clampTime T z.1,z.2)) := by
  have hx := (continuous_on_clamp hT (regularity_continuousOn_x hr)).measurable
  have hv := (continuous_on_clamp hT (regularity_continuousOn_v hr)).measurable
  exact Measurable.comp h (measurable_fst.prodMk ((continuous_proj.measurable.comp hx).prodMk hv))

/-- The uniform bound can have a different exceptional set on each trajectory. -/
theorem pull_integrable {f : ℝ → Phase → ℝ} (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hf : MeasOnTime T f) {C : ℝ}
    (hc : ∀ q, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖f t (phaseMap X t q)‖ ≤ C) :
    Integrable (pull X f) (labelsTime T) := by
  let g := fun z : ℝ × E => pull X f (clampTime T z.1,z.2)
  have hm : Measurable g := hf.pull_clamp hT hr
  have hb : ∀ᵐ z ∂labelsTime T, ‖g z‖ ≤ C := by
    have hs : MeasurableSet {z | ‖g z‖ ≤ C} := measurableSet_le hm.norm measurable_const
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    apply (Measure.ae_ae_comm hs).mpr
    apply Eventually.of_forall
    intro q
    filter_upwards [ae_restrict_mem measurableSet_Icc,hc q] with t ht h
    simpa only [g,pull,clamp_eq ht] using h
  refine (Integrable.of_bound hm.aestronglyMeasurable C hb).congr ?_
  have hs : ∀ᵐ z ∂labelsTime T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hs] with z hz
  simp only [g,clamp_eq hz]

theorem intTerm_of_pull (hr : Regularity X (Icc 0 T)) {f : ℝ → Phase → ℝ}
    (hf : MeasOnTime T f) (hi : Integrable (pull X f) (labelsTime T)) :
    IntTerm (law X) (Icc 0 T) f := by
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc,hi.prod_right_ae] with t ht h
    exact (integrable_map_measure (hf.slice ht).aestronglyMeasurable
      (continuous_phaseMap hr ht).measurable.aemeasurable).mpr h
  · refine hi.integral_norm_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [pull, Real.norm_eq_abs]
    exact (integral_map (continuous_phaseMap hr ht).measurable.aemeasurable
      (continuous_abs.measurable.comp (hf.slice ht)).aestronglyMeasurable).symm

theorem law_swap (hr : Regularity X (Icc 0 T)) {f : ℝ → Phase → ℝ}
    (hf : MeasOnTime T f) (hi : Integrable (pull X f) (labelsTime T)) :
    (∫ t in Icc 0 T, ∫ z, f t z ∂law X t) =
      ∫ q, (∫ t in Icc 0 T, f t (phaseMap X t q)) ∂dq := by
  refine Eq.trans ?_ (integral_integral_swap (f := fun t q => f t (phaseMap X t q)) hi)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact integral_map (continuous_phaseMap hr ht).measurable.aemeasurable
    (hf.slice ht).aestronglyMeasurable

theorem law_moment (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T)) :
    IntTerm (law X) (Icc 0 T) (fun _ z => ‖z.2‖) := by
  have hm : MeasOnTime T (fun _ z => ‖z.2‖) := measurable_snd.snd.norm
  obtain ⟨M,hM⟩ := velocity_bounded hr
  apply intTerm_of_pull hr hm
  apply pull_integrable hT hr hm (C := M)
  intro q
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [phaseMap,norm_norm] using hM t ht q

theorem measurable_field_law (hm : Measurable K) (hT : 0 ≤ T)
    (hr : Regularity X (Icc 0 T)) :
    MeasOnTime T (fun t z => fieldAt K (law X t) z.1) := by
  let g := fun (z : ℝ × Phase) (p : E) =>
    K (rep z.2.1 - rep (proj (X.x (clampTime T z.1) p)))
  have hx := (continuous_on_clamp hT (regularity_continuousOn_x hr)).measurable
  have hg : Measurable (uncurry g) := hm.comp
    ((measurable_rep.comp measurable_fst.snd.fst).sub
      (measurable_rep.comp (continuous_proj.measurable.comp
        (hx.comp (measurable_fst.fst.prodMk measurable_snd)))))
  have hi : Measurable fun z => ∫ p, g z p ∂dq :=
    hg.stronglyMeasurable.integral_prod_right.measurable
  have he (z : ℝ × Phase) :
      fieldAt K (law X (clampTime T z.1)) z.2.1 = ∫ p, g z p ∂dq := by
    have ht := clamp_mem hT z.1
    rw [fieldAt,spatial_law hr ht]
    exact integral_map (continuous_proj.comp (hr.2.1 _ ht).continuous).measurable.aemeasurable
      (hm.comp (measurable_const.sub measurable_rep)).aestronglyMeasurable
  unfold MeasOnTime
  simp only [he]
  exact hi

end ColdSheet.Three
