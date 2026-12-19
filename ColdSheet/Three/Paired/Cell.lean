/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Coords
import ColdSheet.Three.Density.LocalIntegral
import ColdSheet.Three.Geometry.LinearBasic

/-! # A centered fundamental domain for time and label integrals -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry.Paired

def tile (o : E) : Set E :=
  WithLp.ofLp ⁻¹' (univ.pi fun i => Ico (o i - 1/2) (o i - 1/2 + 1))

def cylinder (w : Window) (t : ℝ) (o : E) := Ioo w.start t ×ˢ tile o

lemma tile_meas (o : E) : MeasurableSet (tile o) :=
  (WithLp.measurable_ofLp 2 (Fin 3 → ℝ)) (MeasurableSet.univ_pi (fun _ => measurableSet_Ico))

lemma tile_in {u o : E} (h : ‖u-o‖ < 1/2) : u ∈ tile o := by
  apply mem_univ_pi.mpr
  intro i
  have hb : |u i - o i| < 1/2 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (u-o) i).trans_lt h
  change u i ∈ Ico (o i - 1/2) (o i - 1/2 + 1)
  obtain ⟨hl,hr⟩ := abs_lt.mp hb
  exact ⟨by linarith only [hl],by linarith only [hr]⟩

lemma tile_norm {u o : E} (h : u ∈ tile o) : td u o = ‖u-o‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold td torusDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dist_eq_norm]
  change ‖(u i : UnitAddCircle) - (o i : UnitAddCircle)‖ ^ 2 = ‖u i - o i‖ ^ 2
  have hi : u i ∈ Ico (o i - 1/2) (o i - 1/2 + 1) := (mem_univ_pi.mp h) i
  rw [← AddCircle.coe_sub, Real.norm_eq_abs]
  have hb : |u i - o i| ≤ |(1:ℝ)|/2 := by
    rw [abs_one,abs_le]
    exact ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).mpr hb]

lemma cylinder_preserving (w : Window) (t : ℝ) (o : E) :
    MeasurePreserving (Prod.map id (rep ∘ proj))
      (volume.restrict (cylinder w t o)) (winMeasure w t) := by
  have hπ : MeasurePreserving proj (volume.restrict (tile o)) torusVolume :=
    Density.measurePreserving_box (fun i => o i - 1/2)
  have hr : MeasurePreserving rep torusVolume dq := ⟨measurable_rep,rfl⟩
  have ht : MeasurePreserving id (volume.restrict (Ioo w.start t))
      (volume.restrict (w.interval t)) := ⟨measurable_id,by rw [Measure.map_id,restrict_Ioo_eq_restrict_Icc]; rfl⟩
  change MeasurePreserving _ (((volume : Measure ℝ).prod volume).restrict (Ioo w.start t ×ˢ tile o)) _
  rw [← Measure.prod_restrict]
  exact ht.prod (hr.comp hπ)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {w : Window} {t : ℝ}
  {g : Z → G} {D : Set Z} {o : E}

def Spatial (w : Window) (t : ℝ) (g : Z → G) : Prop :=
  ∀ s ∈ w.interval t, Periodic3 (fun u => g (s,u))

lemma Spatial.on_cylinder (hp : Spatial w t g) (hi : Integrable g (winMeasure w t)) (o : E) :
    IntegrableOn g (cylinder w t o) ∧ (∫ z in cylinder w t o, g z) = ∫ z, g z ∂winMeasure w t := by
  have hm := cylinder_preserving w t o
  have he : g ∘ Prod.map id (rep ∘ proj) =ᵐ[volume.restrict (cylinder w t o)] g := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (tile_meas o))] with z hz
    exact hp z.1 (Ioo_subset_Icc_self hz.1) _ _ (proj_rep _)
  refine ⟨(hm.integrable_comp_of_integrable hi).congr he,?_⟩
  have ha := hi.aestronglyMeasurable
  rw [← hm.map_eq] at ha ⊢
  rw [integral_map hm.measurable.aemeasurable ha]
  exact integral_congr_ae he.symm

lemma local_integral (hp : Spatial w t g) (hi : Integrable g (winMeasure w t))
    (hsub : D ⊆ cylinder w t o) (hm : MeasurableSet D)
    (hs : ∀ z ∈ cylinder w t o, g z ≠ 0 → z ∈ D) :
    IntegrableOn g D ∧ (∫ z in D, g z) = ∫ z, g z ∂winMeasure w t := by
  obtain ⟨hh,he⟩ := hp.on_cylinder hi o
  refine ⟨hh.mono_set hsub, Eq.trans ?_ he⟩
  rw [← inter_eq_self_of_subset_left hsub,← Measure.restrict_restrict hm,
    ← integral_indicator hm]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (tile_meas o))] with z hz
  by_cases h : z ∈ D
  · exact indicator_of_mem h g
  rw [indicator_of_notMem h,show g z = 0 from by_contra fun hn => h (hs z hz hn)]

lemma local_charge {f : Z → ℝ} (hp : Spatial w t f) (hi : Integrable f (winMeasure w t))
    (hsub : D ⊆ cylinder w t o) (hn : ∀ z, 0 ≤ f z) :
    IntegrableOn f D ∧ (∫ z in D, f z) ≤ ∫ z, f z ∂winMeasure w t := by
  obtain ⟨hh,he⟩ := hp.on_cylinder hi o
  exact ⟨hh.mono_set hsub,(setIntegral_mono_set hh (Eventually.of_forall hn) (Eventually.of_forall hsub)).trans_eq he⟩

end ColdSheet.Three.Geometry.Paired
