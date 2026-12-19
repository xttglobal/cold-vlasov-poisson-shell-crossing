/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Periodic
import ColdSheet.Three.Volume

/-! Periodisation of compactly supported functions in a single coordinate
neighbourhood of the pole, including the pullback of volume. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

def lo : ℝ := -(1/2)
def cell : Set E := {x | ∀ i, x i ∈ Ico lo (lo+1)}
def center (q : Torus) : E := WithLp.toLp 2 fun i => (AddCircle.equivIco 1 lo (q i)).val
def per {V : Type} (f : E → V) (x : E) := f (center (proj x))

theorem center_proj (x : E) (hx : x ∈ cell) : center (proj x) = x := by
  ext i
  change (AddCircle.equivIco 1 lo (x i : UnitAddCircle)).val = x i
  rw [AddCircle.equivIco_coe_eq (hx i)]

theorem proj_center (q : Torus) : proj (center q) = q := by
  funext i
  exact AddCircle.coe_equivIco

theorem cell_measurable : MeasurableSet cell := by
  rw [cell, setOf_forall]
  exact MeasurableSet.iInter (fun i : Fin 3 => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable
    measurableSet_Ico)

theorem center_measurable : Measurable center := by
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  exact measurable_pi_lambda _ fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) lo).measurable.comp (measurable_pi_apply i))

theorem cell_volume : (volume.restrict cell).map proj = torusVolume := by
  let μ := fun _ : Fin 3 => (volume : Measure ℝ)
  have hπ (i : Fin 3) : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      ((μ i).restrict (Ico lo (lo+1))) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    exact AddCircle.measurePreserving_mk 1 lo
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).map_eq, Measure.restrict_map
    (WithLp.measurable_toLp 2 _) cell_measurable,
    Measure.map_map continuous_proj.measurable (WithLp.measurable_toLp 2 _)]
  have he : WithLp.toLp 2 ⁻¹' cell = univ.pi (fun _ : Fin 3 => Ico lo (lo+1)) := by
    ext x
    simp only [cell, mem_preimage, mem_setOf, mem_univ_pi]
  rw [he]
  change Measure.map (proj ∘ WithLp.toLp 2) ((Measure.pi μ).restrict
    (univ.pi (fun _ : Fin 3 => Ico lo (lo+1)))) = torusVolume
  rw [Measure.restrict_pi_pi]
  exact (measurePreserving_pi _ _ hπ).map_eq

theorem center_volume : dq.map (center ∘ proj) = volume.restrict cell := by
  rw [← Measure.map_map center_measurable continuous_proj.measurable, map_proj_dq,
    ← cell_volume, Measure.map_map center_measurable continuous_proj.measurable]
  refine Eq.trans ?_ (Measure.map_id (μ := volume.restrict cell))
  exact Measure.map_congr (by filter_upwards [ae_restrict_mem cell_measurable] with x hx
                              exact center_proj x hx)

theorem small_mem_cell {x : E} (hx : ‖x‖ < 1/2) : x ∈ cell := by
  intro i
  have h : |x i| < 1/2 := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le x i).trans_lt hx
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  exact ⟨hl.le, hu.trans_eq (by unfold lo; norm_num)⟩

theorem center_norm (x : E) : ‖center (proj x)‖ = td x 0 := by
  rw [td, proj_zero, torusDist, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
  let r := center (proj x) i
  have hr : r ∈ Ico lo (lo+1) := (AddCircle.equivIco 1 lo (proj x i)).property
  have hv : |r| ≤ |(1 : ℝ)|/2 := by
    rw [abs_one, abs_le]
    exact ⟨hr.1, hr.2.le.trans_eq (by unfold lo; norm_num)⟩
  have he : (r : UnitAddCircle) = proj x i := congrFun (proj_center (proj x)) i
  exact congrArg (· ^ 2) (((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hv).symm.trans
    (congrArg norm he))

theorem periodic_per {V : Type} (f : E → V) : Periodic3 (per f) :=
  fun _ _ h => by simp only [per, h]

theorem per_small {V : Type} (f : E → V) {x : E} (hx : ‖x‖ < 1/2) :
    per f =ᶠ[𝓝 x] f := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact congrArg f (center_proj y (small_mem_cell hy))

theorem per_large {V : Type} [Zero V] {f : E → V} (hf : ∀ x, 1/4 < ‖x‖ → f x = 0)
    {x : E} (hx : 1/4 < td x 0) : per f =ᶠ[𝓝 x] (fun _ => 0) := by
  have hc : Continuous (fun y : E => td y 0) := by
    unfold td torusDist
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_proj).dist continuous_const).pow 2)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact hf _ (by rw [center_norm]; exact hy)

theorem per_centered {V : Type} [Zero V] {f : E → V} (hf : ∀ x, 1/4 < ‖x‖ → f x = 0)
    {x : E} (hx : x ∈ centered) : per f =ᶠ[𝓝 x] f := by
  rcases lt_or_ge ‖x‖ (1/2) with hs|hs
  · exact per_small f hs
  have hl : 1/4 < ‖x‖ := (show (1:ℝ)/4 < 1/2 by norm_num).trans_le hs
  have ht : 1/4 < td x 0 := by rwa [show td x 0 = ‖x‖ from hx]
  filter_upwards [per_large hf ht, continuous_norm.continuousAt.eventually (lt_mem_nhds hl)]
      with z hz hz'
  exact hz.trans (hf z hz').symm

theorem per_translate {V : Type} [Zero V] {f : E → V} (hf : ∀ z, 1/4 < ‖z‖ → f z = 0)
    {y : E} (hy : y ∈ centered) {x : E} (he : proj y = proj x) :
    per f =ᶠ[𝓝 x] (fun z => f (z + (y-x))) := by
  have hc : Tendsto (fun z => z + (y-x)) (𝓝 x) (𝓝 y) := by
    simpa only [show x + (y-x) = y by abel] using
      (show ContinuousAt (fun z : E => z + (y-x)) x by fun_prop).tendsto
  filter_upwards [hc.eventually (per_centered hf hy)] with z hz
  exact (periodic_per f z (z + (y-x)) (by rw [proj_add, proj_sub, he, sub_self, add_zero])).trans hz

theorem per_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {f : E → V} (hm : Measurable f) (hf : ∀ z, 1/4 < ‖z‖ → f z = 0) :
    (∫ x, per f x ∂dq) = ∫ x, f x := by
  have he : (∫ x, per f x ∂dq) = ∫ x in cell, f x := by
    rw [← center_volume, integral_map (center_measurable.comp continuous_proj.measurable).aemeasurable
      hm.aestronglyMeasurable]
    rfl
  rw [he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  exact hf z ((show (1:ℝ)/4 < 1/2 by norm_num).trans_le (le_of_not_gt (mt small_mem_cell hz)))

theorem per_integrable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {f : E → V} (hm : Measurable f)
    (hf : Integrable f) : Integrable (per f) dq := by
  apply (integrable_map_measure hm.aestronglyMeasurable
    (center_measurable.comp continuous_proj.measurable).aemeasurable).mp
  rw [center_volume]
  exact hf.restrict

end ColdSheet.Three.Kernel
