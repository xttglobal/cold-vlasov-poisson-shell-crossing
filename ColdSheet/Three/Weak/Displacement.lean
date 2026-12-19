/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.PrimitiveNorm
import ColdSheet.Three.Weak.Local
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Displacement and its path moments, §10.1 -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal Topology
namespace ColdSheet.Three.Weak

def spent (X : Sheet) (a t : ℝ) (γ : Trajectory) := ∫ u in Icc a t, ‖gap X u γ‖

variable {T a t s p q : ℝ} {X : Sheet} {K : Field} {g : Curve}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem spent_nonneg (X : Sheet) (a t : ℝ) (γ : Trajectory) :
    0 ≤ spent X a t γ := integral_nonneg fun _ => norm_nonneg _

theorem spent_eq (X : Sheet) (ha : 0 ≤ a) (ht : t ≤ T)
    (γ : Trajectory) :
    spent X a t γ = ∫ s in Icc a t, ‖gap X (clampTime T s) γ‖ := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only
  rw [clamp_eq (Icc_subset_Icc ha ht hs)]

theorem joint_gap (hv : LipVelocity X (Icc 0 T)) (hT : 0 ≤ T) :
    Measurable (uncurry fun s γ => gap X (clampTime T s) γ) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun γ => (continuous_gap hv γ).comp_continuous (continuous_clampTime T) (clamp_mem hT))
    (fun t => measurable_gap hv (clamp_mem hT t))

theorem measurable_spent (hv : LipVelocity X (Icc 0 T)) (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) : Measurable (spent X a t) := by
  have hm := joint_gap hv (ha.trans (hat.trans ht))
  rw [funext (spent_eq X ha ht)]
  exact (hm.stronglyMeasurable.norm.integral_prod_left' (μ := volume.restrict (Icc a t))).measurable

theorem spent_dominates {γ : Trajectory} (hr : Regularity X (Icc 0 T))
    (hc : IntegralCurve K g T γ) (h₀ : Agree X a γ)
    (ha : 0 ≤ a) (ht : t ≤ T) (hs : s ∈ Icc a t) :
    ‖pos γ s - X.x s (label γ)‖ ≤ spent X a t γ := by
  have hsub : Icc a t ⊆ Icc 0 T := Icc_subset_Icc ha ht
  let u := fun v => pos γ v - X.x v (label γ)
  have hd : ∀ v ∈ Icc a t, HasDerivWithinAt u (gap X v γ) (Icc a t) v := by
    intro v hv
    exact ((hc.2 v (hsub hv)).1.sub ((hr.1 v (hsub hv)).2.2 (label γ))).mono hsub
  have hcont := (continuous_gap hr.2.2.2 γ).mono hsub
  have hsg : Icc a s ⊆ Icc a t := Icc_subset_Icc_right hs.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    ((HasDerivWithinAt.continuousOn hd).mono hsg)
    (fun v hv => (hd v (hsg (Ioo_subset_Icc_self hv))).hasDerivAt
      (Icc_mem_nhds hv.1 (hv.2.trans_le hs.2)))
    ((hcont.mono hsg).intervalIntegrable_of_Icc hs.1)
  have hz : u a = 0 := sub_eq_zero.mpr h₀.1
  rw [hz,sub_zero,intervalIntegral.integral_of_le hs.1,← integral_Icc_eq_integral_Ioc] at he
  change ‖u s‖ ≤ _
  rw [← he]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hcont.integrableOn_Icc.norm
    (Eventually.of_forall (fun _ => norm_nonneg _)) hsg.eventuallyLE)

omit [IsProbabilityMeasure μ] in
theorem spent_memLp (hv : LipVelocity X (Icc 0 T)) (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (h2 : MemLp (running X a t) 2 μ) :
    MemLp (spent X a t) 2 μ := by
  apply (h2.const_mul (volume.real (Icc a t))).mono'
    (measurable_spent hv ha hat ht).aestronglyMeasurable
  refine Eventually.of_forall fun γ => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (spent_nonneg _ _ _ _)]
  have hi : IntegrableOn (fun s => gap X s γ) (Icc a t) :=
    ((continuous_gap hv γ).mono (Icc_subset_Icc ha ht)).integrableOn_Icc
  have h := setIntegral_mono_on hi.norm (integrableOn_const (μ := volume) (s := Icc a t) (C := running X a t γ)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc (fun _ hs => gap_le_running hv ha ht hs γ)
  rw [setIntegral_const,smul_eq_mul] at h
  exact h

theorem spent_norm (hv : LipVelocity X (Icc 0 T)) (ha : 0 ≤ a)
    (hat : a ≤ t) (ht : t ≤ T) (h2 : MemLp (running X a t) 2 μ)
    (hp : p.HolderConjugate q) (hp2 : p ≤ 2) :
    eLpNorm' (spent X a t) p μ ≤ ENNReal.ofReal (growthD (moment μ (running X a)) a p t) := by
  have hm : p ∈ Icc (1:ℝ) 2 := ⟨hp.lt.le,hp2⟩
  have hi := spent_memLp hv ha hat ht h2
  have hvf := (joint_gap hv (ha.trans (hat.trans ht))).enorm
  let f := fun s γ => ‖gap X (clampTime T s) γ‖ₑ
  have hu : eLpNorm' (spent X a t) p μ = eLpNorm' (fun γ => ‖spent X a t γ‖ₑ) p μ := rfl
  have hf := moment_finite hi hm
  rw [hu] at hf ⊢
  have hle (γ : Trajectory) : ‖spent X a t γ‖ₑ ≤ ∫⁻ s in Icc a t, f s γ := by
    rw [spent_eq X ha ht]
    have h := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Icc a t))
      (fun s => ‖gap X (clampTime T s) γ‖)
    simpa only [enorm_norm] using h
  refine (primitive_norm (ν := volume.restrict (Icc a t)) (f := f) hp hvf
    (measurable_spent hv ha hat ht).enorm hf hle).trans ?_
  have hmono : ∀ x ∈ Icc a t, ∀ y ∈ Icc a t, x ≤ y →
      ∀ᵐ γ ∂μ, ‖running X a x γ‖ ≤ ‖running X a y γ‖ :=
    fun x hx y hy hxy => Eventually.of_forall (running_mono hv ha hx.1 hxy (hy.2.trans ht))
  have hlp : ∀ x ∈ Icc a t, MemLp (running X a x) 2 μ := fun x hx =>
    h2.of_le (measurable_running hv ha (hx.2.trans ht)).aestronglyMeasurable
      (hmono x hx t ⟨hat,le_rfl⟩ hx.2)
  have hint := (moment_mono hlp hmono hm).integrableOn_isCompact (μ := volume) isCompact_Icc
  rw [growthD,ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => moment_nonneg _ _ _ _)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [moment,ENNReal.ofReal_toReal (moment_finite (hlp s hs) hm)]
  apply eLpNorm'_mono_enorm_ae hp.nonneg
  refine Eventually.of_forall fun γ => ?_
  rw [enorm_eq_self,show f s γ = ‖gap X s γ‖ₑ from by
    unfold f; rw [clamp_eq (Icc_subset_Icc ha ht hs)],enorm_le_iff_norm_le]
  exact (gap_le_running hv ha (hs.2.trans ht) ⟨hs.1,le_rfl⟩ γ).trans (le_abs_self _)

end ColdSheet.Three.Weak
