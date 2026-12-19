/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Global
import ColdSheet.Three.Weak.Comparison

/-! # A fixed second moment suffices for the exit argument -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace ColdSheet.Three.Weak
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : ℝ → Ω → ℝ} {a b C L₀ : ℝ}

theorem fixed_zero {N : ℝ → ℝ} (hab : a ≤ b) (hc : 0 < C)
    (hi : IntegrableOn N (Icc a b)) (hn : ∀ t, 0 ≤ N t)
    (hg : GrowthEstimate (fun _ => N) a b C L₀) :
    (∫ t in Icc a b, N t) = 0 := by
  by_contra he
  have hp : 0 < ∫ t in Icc a b, N t :=
    lt_of_le_of_ne (integral_nonneg hn) (Ne.symm he)
  obtain ⟨L,h5,hL₀,hbig⟩ := ((eventually_ge_atTop (5:ℝ)).and
    ((eventually_ge_atTop L₀).and
      (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hp)))).exists
  apply no_exit (D := fun t => ∫ s in Icc a t, N s) hab hc h5 hbig.le
  intro t ht l hl hh
  have hl₁ : 1 < l := lt_of_lt_of_le (by norm_num) (h5.trans hl)
  obtain ⟨x,hx,hx',htime⟩ := band_time (zero_lt_one.trans hl₁) (log_pos hl₁) hc
    (hL₀.trans hl) ht hi (fun s _ => hn s) hg hh
  refine ⟨x,hx,?_,htime⟩
  change (∫ s in Icc a x, N s) = _ at hx'
  rw [hx',exp_le_exp]
  linarith only [hl₁]

/-- A vanishing second-moment integral makes every lower moment
comparison automatic, including at the endpoint. -/
theorem fixed_growth (hab : a ≤ b) (hc : 0 < C)
    (hv : ∀ t ∈ Icc a b, MemLp (V t) 2 μ)
    (hmv : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ᵐ z ∂μ, ‖V x z‖ ≤ ‖V y z‖)
    (hg : RawEstimate (fun _ => moment μ V 2) a b C L₀) :
    GrowthEstimate (moment μ V) a b C (exp 1) := by
  have hm₂ : (2:ℝ) ∈ Icc (1:ℝ) 2 := ⟨one_le_two,le_rfl⟩
  have hi {m : ℝ} (hm : m ∈ Icc (1:ℝ) 2) : IntegrableOn (moment μ V m) (Icc a b) :=
    (moment_mono hv hmv hm).integrableOn_isCompact isCompact_Icc
  have hr := growth_of_remainder hc (N := fun _ => moment μ V 2)
    (fun _ => moment_nonneg μ V 2) hg
  have h0 := fixed_zero hab (mul_pos (by norm_num) hc) (hi hm₂) (moment_nonneg _ _ _) hr
  intro L hL t ht m hd
  have hm := exponent_range hL
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hu : growthD (moment μ V) a m t ≤ growthD (moment μ V) a 2 t := by
    apply setIntegral_mono_on ((hi hm).mono_set hsub) ((hi hm₂).mono_set hsub) measurableSet_Icc
    intro s hs
    exact ENNReal.toReal_mono (moment_finite (hv s (hsub hs)) hm₂)
      (eLpNorm'_le_eLpNorm'_of_exponent_le (zero_lt_one.trans_le hm.1) hm.2 μ (hv s (hsub hs)).1)
  have hsub' := growthD_mono (hi hm₂) (fun s _ => moment_nonneg _ _ _ _) ht
    (show b ∈ Icc a b from ⟨hab,le_rfl⟩) ht.2
  exact False.elim ((exp_pos _).not_ge ((hd.trans (hu.trans hsub')).trans_eq h0))

theorem raw_of_fixed {K : Field} {g : Curve} {X : Sheet} {T : ℝ}
    {πp : Measure Trajectory} [IsProbabilityMeasure πp]
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hr : Regularity X (Icc 0 T))
    (h₂ : MemLp (running X a b) 2 πp) (hC : 0 < C)
    (hcurves : ∀ᵐ γ ∂πp, IntegralCurve K g T γ) (hag : ∀ᵐ γ ∂πp, Agree X a γ)
    (hg : RawEstimate (fun _ => moment πp (running X a) 2) a b C L₀) :
    RawEstimate (moment πp (running X a)) a b 1 (exp 1) := by
  have hv := hr.2.2.2
  have hmono : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      ∀ᵐ γ ∂πp, ‖running X a x γ‖ ≤ ‖running X a y γ‖ :=
    fun x hx y hy hxy => Eventually.of_forall (running_mono hv ha hx.1 hxy (hy.2.trans hb))
  have hm : ∀ t ∈ Icc a b, MemLp (running X a t) 2 πp := fun t ht =>
    h₂.of_le (measurable_running hv ha (ht.2.trans hb)).aestronglyMeasurable
      (hmono t ht b ⟨hab.le, le_rfl⟩ ht.2)
  have hvel := velocity_agreement ha hab hb hv hC h₂ (fixed_growth hab.le hC hm hmono hg)
  intro L hL t ht m
  have hzero : running X a t =ᵐ[πp] 0 := by
    filter_upwards [hvel] with γ hγ
    have he (u : Icc a t) : gap X u.val γ = 0 :=
      sub_eq_zero.mpr (hγ _ (Icc_subset_Icc_right ht.2 u.property))
    simp [running,peak,he]
  have hz : moment πp (running X a) m t = 0 := by
    have hp := (exponent_range hL).1
    rw [moment,(eLpNorm'_eq_zero_iff (zero_lt_one.trans_le hp) (hm t ht).1).mpr hzero,
      ENNReal.toReal_zero]
  have hd : 0 ≤ growthD (moment πp (running X a)) a m t :=
    integral_nonneg fun _ => moment_nonneg _ _ _ _
  have h₁ := (one_le_exp_iff.mpr zero_le_one).trans hL
  have hl := log_nonneg h₁
  have hpos := zero_lt_one.trans_le h₁
  rw [hz]
  positivity

end ColdSheet.Three.Weak
