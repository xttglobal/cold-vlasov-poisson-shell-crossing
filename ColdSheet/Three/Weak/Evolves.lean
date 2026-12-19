/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Borel
import ColdSheet.Three.Weak.Lift

/-! # Measurable integral-curve events on the lifted path space

A countable dense set of integral identities suffices on paths with
integrable right-hand side. This allows pushing the event forward, even
though no sigma algebra on differentiable paths has been introduced. -/
noncomputable section
open MeasureTheory Set Function Filter
namespace ColdSheet.Three.Weak

def Evolves (T : ℝ) (u f : Trajectory → ℝ → E) (γ : Trajectory) : Prop :=
  IntegrableOn (f γ) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, u γ t = u γ 0 + ∫ s in Icc 0 t, f γ s

theorem measurableSet_evolves {T : ℝ} {u f : Trajectory → ℝ → E}
    (hc : ∀ γ, Continuous (u γ)) (hu : ∀ t, Measurable (fun γ => u γ t))
    (hf : Measurable (uncurry f)) : MeasurableSet {γ | Evolves T u f γ} := by
  obtain ⟨D,hcD,hd⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) T)
  have he : {γ | Evolves T u f γ} = {γ | IntegrableOn (f γ) (Icc 0 T)} ∩
      ⋂ t ∈ D, {γ | u γ t = u γ 0 + ∫ s in Icc 0 t.val, f γ s} := by
    ext γ
    simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, Evolves]
    refine ⟨fun h => ⟨h.1, fun t _ => h.2 t t.property⟩, ?_⟩
    rintro ⟨hi,heq⟩
    have hv : ContinuousOn (fun t => u γ 0 + ∫ s in Icc 0 t, f γ s) (Icc 0 T) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_Icc hi)
    have h := Continuous.ext_on hd
      (continuousOn_iff_continuous_restrict.mp (hc γ).continuousOn)
      (continuousOn_iff_continuous_restrict.mp hv) heq
    exact ⟨hi, fun t ht => congrFun h ⟨t,ht⟩⟩
  rw [he]
  refine (measurableSet_integrable_param (μ := volume.restrict (Icc 0 T)) hf).inter
    (MeasurableSet.biInter hcD fun t _ => ?_)
  have hi : Measurable (fun γ => ∫ s in Icc (0:ℝ) t.val, f γ s) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc 0 t.val))).measurable
  exact measurableSet_eq_fun (hu t) ((hu 0).add hi)

def rawPosition (γ : Trajectory) (t : ℝ) := (γ.val t).1

def extendedAccel (K : Field) (g : Curve) (T : ℝ) (γ : Trajectory) (t : ℝ) :=
  fieldAt K (g (clampTime T t)) (phase t γ).1

theorem measurableSet_position {T : ℝ} :
    MeasurableSet {γ | Evolves T rawPosition vel γ} := by
  refine measurableSet_evolves (fun γ => γ.property.fst) (fun t => ?_) ?_
  · exact ((measurable_pi_apply t).comp
      (measurable_subtype_coe (p := fun f : ℝ → E × E => Continuous f))).fst
  · exact measurable_phase_pair.snd.comp measurable_swap

variable {K : Field} {g : Curve} {T : ℝ}

theorem measurableSet_velocity (hk : Measurable K) (hw : WeakSolution K g T) (hT : 0 ≤ T) :
    MeasurableSet {γ | Evolves T vel (extendedAccel K g T) γ} := by
  refine measurableSet_evolves (fun γ => γ.property.snd) (fun t => (measurable_phase t).snd) ?_
  exact (measurable_field hk hw hT).comp
    (measurable_snd.prodMk (measurable_phase_pair.fst.comp measurable_swap))

theorem integral_curve_of_evolves {γ : Trajectory}
    (hp : Evolves T rawPosition vel γ) (hv : Evolves T vel (extendedAccel K g T) γ) :
    IntegralCurve K g T γ := by
  have hvel : Continuous (vel γ) := γ.property.snd
  have hx (s : ℝ) (hs : s ∈ Icc 0 T) : rawPosition γ s =
      rawPosition γ 0 + ∫ u in (0:ℝ)..s, vel γ u := by
    rw [hp.2 s hs, intervalIntegral.integral_of_le hs.1, integral_Icc_eq_integral_Ioc]
  have heq : EqOn (extendedAccel K g T γ) (accel K g γ) (Icc 0 T) := by
    intro t ht
    rw [extendedAccel, clamp_eq ht, accel]
  refine ⟨hv.1.congr_fun heq measurableSet_Icc, ?_⟩
  intro t ht
  have hd : HasDerivWithinAt (rawPosition γ) (vel γ t) (Icc 0 T) t :=
    ((primitive_deriv hvel t).const_add (rawPosition γ 0)).hasDerivWithinAt.congr_of_mem hx ht
  refine ⟨(hd.sub_const (rawPosition γ 0)).add_const (label γ), ?_⟩
  rw [hv.2 t ht, setIntegral_congr_fun measurableSet_Icc
    (heq.mono (Icc_subset_Icc le_rfl ht.2))]

end ColdSheet.Three.Weak
