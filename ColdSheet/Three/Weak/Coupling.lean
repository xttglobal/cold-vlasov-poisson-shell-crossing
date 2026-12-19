/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Energy
import ColdSheet.Three.Weak.Local
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Coupling by the initial position and finite running error, §10.1 -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {K : Field} {g : Curve} {X : Sheet} {φ : Potential} {a b T : ℝ}
  {μ : Measure Trajectory}

/-- The initial label has law dq. The velocity is read from the initial graph. -/
theorem initial_coupling (hr : Regularity X (Icc 0 T)) (ht : 0 ≤ T)
    (hi : Initial φ X) (hl : μ.map (phase 0) = law X 0) :
    μ.map label = dq ∧ ∀ᵐ γ ∂μ, Agree X 0 γ := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht⟩
  have hp := (continuous_phaseMap hr h0).measurable
  constructor
  · change μ.map ((rep ∘ Prod.fst) ∘ phase 0) = dq
    rw [← Measure.map_map (measurable_rep.comp measurable_fst) (measurable_phase 0), hl]
    change (dq.map (phaseMap X 0)).map (rep ∘ Prod.fst) = dq
    rw [Measure.map_map (measurable_rep.comp measurable_fst) hp]
    have he : (rep ∘ Prod.fst) ∘ phaseMap X 0 = rep ∘ proj := by
      funext q
      simp only [Function.comp_apply, phaseMap, hi.1, id_eq]
    rw [he, ← Measure.map_map measurable_rep continuous_proj.measurable, map_proj_dq]
    rfl
  · have hmeas : MeasurableSet {z : Phase | z.2 = X.v 0 (rep z.1)} :=
      measurableSet_eq_fun measurable_snd ((continuous_vel_label hr.2.2.2 h0).measurable.comp
        (measurable_rep.comp measurable_fst))
    have he : ∀ᵐ z ∂law X 0, z.2 = X.v 0 (rep z.1) := by
      apply (ae_map_iff hp.aemeasurable hmeas).mpr
      apply Eventually.of_forall
      intro q
      exact (hr.1 0 h0).2.1 q _ (by simp [phaseMap, hi.1])
    rw [← hl] at he
    filter_upwards [(ae_map_iff (measurable_phase 0).aemeasurable hmeas).mp he] with γ hγ
    exact ⟨by simp [hi.1], hγ⟩

theorem law_of_agreement (hr : Regularity X (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hl : μ.map (phase t) = g t) (hq : μ.map label = dq)
    (he : ∀ᵐ γ ∂μ, Agree X t γ) : g t = law X t := by
  rw [← hl]
  change μ.map (phase t) = dq.map (phaseMap X t)
  rw [← hq, Measure.map_map (continuous_phaseMap hr ht).measurable measurable_label]
  apply Measure.map_congr
  filter_upwards [he] with γ hγ
  exact Prod.ext ((proj_pos γ t).symm.trans (congrArg proj hγ.1)) hγ.2

theorem running_bound {γ : Trajectory} {B : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (hB : 0 ≤ B) (hX : ∀ t ∈ Icc 0 T, ∀ q, ‖X.v t q‖ ≤ B)
    (h0 : Agree X 0 γ) (hT : 0 ≤ T) (hc : IntegralCurve K g T γ) :
    ‖running X a b γ‖ ≤ (B + B) + ∫ t in Icc 0 T, ‖accel K g γ t‖ := by
  rw [running, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg (add_nonneg hB hB)
    (integral_nonneg (fun _ => norm_nonneg _)))
  apply iSup_le
  intro s
  have hs : s.val ∈ Icc 0 T := Icc_subset_Icc ha hb s.property
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have hi : ‖∫ t in Icc 0 s.val, accel K g γ t‖ ≤ ∫ t in Icc 0 T, ‖accel K g γ t‖ :=
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hc.1.norm
      (Eventually.of_forall (fun _ => norm_nonneg _)) (Icc_subset_Icc le_rfl hs.2).eventuallyLE)
  rw [gap, (hc.2 s.val hs).2, h0.2]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (hX 0 ⟨le_rfl,hT⟩ _) hi))
    (hX s.val hs _)).trans_eq ?_
  ring

variable [IsProbabilityMeasure μ]

/-- No second moment of the competitor's initial velocities is needed as
extra input. It follows from the common graph law and the absolute field. -/
theorem running_memLp (hk : Measurable K) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hl : ∀ t ∈ Icc 0 T, μ.map (phase t) = g t)
    (h0 : ∀ᵐ γ ∂μ, Agree X 0 γ) (hcurves : ∀ᵐ γ ∂μ, IntegralCurve K g T γ)
    {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hdom : ∀ᵐ t ∂volume.restrict (Icc 0 T), spatial (g t) ≤ c • spatial (law X t))
    (he : (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (law X t))) < ∞) :
    MemLp (running X a b) 2 μ := by
  obtain ⟨B,hB⟩ := velocity_bounded hr
  have hm := integrated_field_memLp hk hl hc hdom he
  apply ((memLp_const ((B:ℝ) + B)).add hm).mono'
    (measurable_running hr.2.2.2 ha hb).aestronglyMeasurable
  filter_upwards [h0, hcurves] with γ hi hγ
  have heq : (∫ t in Icc 0 T, ‖pathField K μ t γ‖) =
      ∫ t in Icc 0 T, ‖accel K g γ t‖ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact congrArg norm (pathField_eq hk (hl t ht) γ)
  simp only [Pi.add_apply, heq]
  exact running_bound ha hb B.coe_nonneg hB hi (ha.trans (hab.trans hb)) hγ

end ColdSheet.Three.Weak
