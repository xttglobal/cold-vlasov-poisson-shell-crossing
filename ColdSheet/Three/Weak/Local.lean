/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Exit
import ColdSheet.Three.Weak.Paths
import ColdSheet.Three.Force

/-! # From moment comparison to equality of random paths -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {K : Field} {g : Curve} {μ : Measure Trajectory} [IsProbabilityMeasure μ]
  {X : Sheet} {a b T C L₀ : ℝ}

/-- The lifted path and the reference sheet have the same phase point at time t. -/
def Agree (X : Sheet) (t : ℝ) (γ : Trajectory) : Prop :=
  pos γ t = X.x t (label γ) ∧ vel γ t = X.v t (label γ)

/-- Given a second moment at the end of the interval, the growth estimate
implies agreement of velocities almost surely, simultaneously at all times. -/
theorem velocity_agreement (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hv : LipVelocity X (Icc 0 T)) (hC : 0 < C)
    (h2 : MemLp (running X a b) 2 μ)
    (hg : GrowthEstimate (moment μ (running X a)) a b C L₀) :
    ∀ᵐ γ ∂μ, ∀ t ∈ Icc a b, vel γ t = X.v t (label γ) := by
  have hT := ha.trans (hab.le.trans hb)
  have hmono : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      ∀ᵐ γ ∂μ, ‖running X a x γ‖ ≤ ‖running X a y γ‖ :=
    fun x hx y hy hxy => Eventually.of_forall
      (running_mono hv ha hx.1 hxy (hy.2.trans hb))
  have hm : ∀ t ∈ Icc a b, MemLp (running X a t) 2 μ := fun t ht =>
    h2.of_le (measurable_running hv ha (ht.2.trans hb)).aestronglyMeasurable
      (hmono t ht b ⟨hab.le, le_rfl⟩ ht.2)
  have hzero := growth_forces_zero hab.le hC hm hmono hg
  have hi := (moment_mono hm hmono ⟨le_rfl, one_le_two⟩).integrableOn_isCompact
    (μ := volume) isCompact_Icc
  have h0 := (integral_eq_zero_iff_of_nonneg
    (fun t => moment_nonneg μ (running X a) 1 t) hi).mp hzero
  let w := fun t γ => gap X (clampTime T t) γ
  have hmw : Measurable (Function.uncurry w) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun γ => (continuous_gap hv γ).comp_continuous (continuous_clampTime T) (clamp_mem hT))
      (fun t => measurable_gap hv (clamp_mem hT t))
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hw : ∀ᵐ γ ∂μ, ∀ᵐ t ∂volume.restrict (Icc a b), w t γ = 0 := by
    apply (Measure.ae_ae_comm (p := fun t γ => w t γ = 0)
      (measurableSet_eq_fun hmw measurable_const)).mp
    filter_upwards [ae_restrict_mem measurableSet_Icc, h0] with t ht hmt
    have hn : eLpNorm' (running X a t) 1 μ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hmt |>.resolve_right
        (moment_finite (hm t ht) ⟨le_rfl,one_le_two⟩)
    have hrun := (eLpNorm'_eq_zero_iff zero_lt_one (hm t ht).1).mp hn
    filter_upwards [hrun] with γ hγ
    unfold w
    rw [clamp_eq (hsub ht)]
    exact norm_le_zero_iff.mp ((gap_le_running hv ha (ht.2.trans hb)
      (show t ∈ Icc a t from ⟨ht.1, le_rfl⟩) γ).trans hγ.le)
  filter_upwards [hw] with γ hγ
  have hh : (fun t => gap X t γ) =ᵐ[volume.restrict (Icc a b)] 0 := by
    filter_upwards [hγ, ae_restrict_mem measurableSet_Icc] with t ht ht'
    simpa only [w, clamp_eq (hsub ht'), Pi.zero_apply] using ht
  have he := Measure.eqOn_Icc_of_ae_eq volume hab.ne hh
    ((continuous_gap hv γ).mono hsub) continuousOn_const
  exact fun t ht => sub_eq_zero.mp (he ht)

/-- The lifted position follows from velocity agreement by the mean value theorem. -/
theorem position_agreement {γ : Trajectory} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hk : Kinematic X (Icc 0 T)) (hc : IntegralCurve K g T γ)
    (h0 : pos γ a = X.x a (label γ))
    (hv : ∀ s ∈ Icc a b, vel γ s = X.v s (label γ)) :
    ∀ t ∈ Icc a b, pos γ t = X.x t (label γ) := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  let f := fun s => pos γ s - X.x s (label γ)
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) s := by
    intro s hs
    have h := ((hc.2 s (hsub hs)).1.sub ((hk s (hsub hs)).2.2 (label γ))).mono hsub
    rwa [hv s hs, sub_self] at h
  intro t ht
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : E)) hd (C := 0) (fun _ _ => (norm_zero).le) ⟨le_rfl,hab⟩ ht
  simpa only [f, h0, sub_self, sub_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using h

theorem local_agreement (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hr : Regularity X (Icc 0 T)) (hC : 0 < C)
    (h2 : MemLp (running X a b) 2 μ)
    (hg : GrowthEstimate (moment μ (running X a)) a b C L₀)
    (hc : ∀ᵐ γ ∂μ, IntegralCurve K g T γ) (h0 : ∀ᵐ γ ∂μ, Agree X a γ) :
    ∀ᵐ γ ∂μ, ∀ t ∈ Icc a b, Agree X t γ := by
  filter_upwards [velocity_agreement ha hab hb hr.2.2.2 hC h2 hg, hc, h0] with γ hv hi hγ
  exact fun t ht => ⟨position_agreement ha hab.le hb hr.1 hi hγ.1 hv t ht, hv t ht⟩

end ColdSheet.Three.Weak
