/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Ambient
import ColdSheet.Three.Weak.Evolves
import ColdSheet.Three.Weak.Reduction

/-! # From the Euclidean superposition principle to the torus representation

The initial marginal is the only support condition used. Subsequent support
and the correct three dimensional lift follow from the angular ODE. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {T : ℝ} {hT : 0 < T} {K : Field} {g : Curve} {η : ATPath T}
  {πp : Measure (ATPath T)}

theorem position_evolves (hT : 0 < T) (η : ATPath T) :
    Evolves T rawPosition vel (liftPath hT η) := by
  refine ⟨(continuous_read hT η).snd.integrableOn_Icc, ?_⟩
  intro t ht
  change position hT η t = position hT η 0 + ∫ s in Icc 0 t, (read hT η s).2
  rw [position_zero, position, intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]

theorem recover_phase (h : Solves hT (drift K g T) η)
    (h0 : embed (decode (read hT η 0).1) = (read hT η 0).1)
    {t : ℝ} (ht : t ∈ Icc 0 T) : phase t (liftPath hT η) = recover (read hT η t) := by
  apply Prod.ext
  · change proj (position hT η t) = decode (read hT η t).1
    rw [angles_eq h h0 ht, decode_embed]
  · rfl

theorem velocity_evolves (h : Solves hT (drift K g T) η)
    (h0 : embed (decode (read hT η 0).1) = (read hT η 0).1) :
    Evolves T vel (extendedAccel K g T) (liftPath hT η) := by
  have he : EqOn (fun s => (drift K g T s (read hT η s)).2)
      (extendedAccel K g T (liftPath hT η)) (Icc 0 T) := by
    intro s hs
    rw [extendedAccel, recover_phase h h0 hs]
    rfl
  refine ⟨IntegrableOn.congr_fun h.1.snd he measurableSet_Icc, ?_⟩
  intro t ht
  have hi := h.1.mono_set (Icc_subset_Icc (le_refl (0:ℝ)) ht.2)
  have hh := congrArg Prod.snd (h.2 t ht)
  rw [Prod.snd_add, snd_integral hi, setIntegral_congr_fun measurableSet_Icc
    (he.mono (Icc_subset_Icc le_rfl ht.2))] at hh
  exact hh

theorem initial_support
    (hl : πp.map (fun η => read hT η 0) = ambientLaw g 0) :
    ∀ᵐ η ∂πp, embed (decode (read hT η 0).1) = (read hT η 0).1 := by
  have hm : MeasurableSet {z : Ambient | embed (decode z.1) = z.1} :=
    measurableSet_eq_fun (continuous_embed.measurable.comp
      (measurable_decode.comp measurable_fst)) measurable_fst
  apply ae_of_ae_map (measurable_read hT 0).aemeasurable
    (p := fun z => embed (decode z.1) = z.1)
  rw [hl, ambientLaw]
  apply (ae_map_iff continuous_encode.measurable.aemeasurable hm).mpr
  exact Eventually.of_forall fun z => by simp only [encode, decode_embed]

theorem lift_marginals
    (hl : ∀ t ∈ Icc 0 T, πp.map (fun η => read hT η t) = ambientLaw g t)
    (hs : ∀ᵐ η ∂πp, Solves hT (drift K g T) η) :
    ∀ t ∈ Icc 0 T, (πp.map (liftPath hT)).map (phase t) = g t := by
  have h0 := initial_support (hl 0 ⟨le_rfl,hT.le⟩)
  intro t ht
  rw [Measure.map_map (measurable_phase t) (measurable_liftPath hT)]
  have he : (phase t ∘ liftPath hT) =ᵐ[πp] recover ∘ (fun η => read hT η t) := by
    filter_upwards [hs,h0] with η h hη using recover_phase h hη ht
  rw [Measure.map_congr he, ← Measure.map_map measurable_recover (measurable_read hT t),
    hl t ht, ambientLaw, Measure.map_map measurable_recover continuous_encode.measurable,
    show recover ∘ encode = id from funext recover_encode, Measure.map_id]

theorem superposition (hat : EuclideanSuperposition) (hk : Measurable K)
    (hT : 0 < T) (hw : WeakSolution K g T)
    (he : (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (g t))) < ∞) :
    PathRepresentation K g T := by
  obtain ⟨πp,hprob,hl,hs⟩ := ambient_paths hat hk hw hT he
  have hm := (measurable_liftPath hT).aemeasurable (μ := πp)
  refine ⟨πp.map (liftPath hT), Measure.isProbabilityMeasure_map hm, lift_marginals hl hs, ?_⟩
  have hp : ∀ᵐ γ ∂πp.map (liftPath hT), Evolves T rawPosition vel γ :=
    (ae_map_iff hm measurableSet_position).mpr (Eventually.of_forall (position_evolves hT))
  have hv : ∀ᵐ γ ∂πp.map (liftPath hT), Evolves T vel (extendedAccel K g T) γ := by
    apply (ae_map_iff hm (measurableSet_velocity hk hw hT.le)).mpr
    filter_upwards [hs, initial_support (hl 0 ⟨le_rfl,hT.le⟩)] with η h h0
    exact velocity_evolves h h0
  filter_upwards [hp,hv] with γ hp' hv' using integral_curve_of_evolves hp' hv'

end ColdSheet.Three.Weak
