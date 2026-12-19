/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Paths
import ColdSheet.Three.Force
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The absolute field and comparison of its second moment

The estimate only uses density domination, the marginal identities and a
square integral for the absolute field of the reference sheet. No competitor
velocity moment is assumed. All pointwise inequalities use extended norms. -/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace ColdSheet.Three.Weak

/-- Total variation bound for the field at x, retaining an infinite value. -/
def absoluteField (K : Field) (ρ : Measure Torus) (x : Torus) : ℝ≥0∞ :=
  ∫⁻ y, ‖K (rep x - rep y)‖ₑ ∂ρ

def fieldEnergy (K : Field) (ρ : Measure Torus) : ℝ≥0∞ :=
  ∫⁻ x, absoluteField K ρ x ^ 2 ∂ρ

def pathField (K : Field) (μ : Measure Trajectory) (t : ℝ) (γ : Trajectory) : E :=
  ∫ η, K (rep (phase t γ).1 - rep (phase t η).1) ∂μ

variable {K : Field} {ρ σ : Measure Torus} {c : ℝ≥0∞}

theorem absoluteField_mono (h : ρ ≤ c • σ) (x : Torus) :
    absoluteField K ρ x ≤ c * absoluteField K σ x := by
  unfold absoluteField
  refine (lintegral_mono' h (le_refl _)).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]

theorem fieldEnergy_mono (h : ρ ≤ c • σ) (hc : c ≠ ∞) :
    fieldEnergy K ρ ≤ c ^ 3 * fieldEnergy K σ := by
  calc
    fieldEnergy K ρ ≤ ∫⁻ x, c^2 * absoluteField K σ x ^ 2 ∂(c • σ) := by
      apply lintegral_mono' h
      intro x
      dsimp only
      rw [← mul_pow]
      exact pow_le_pow_left₀ bot_le (absoluteField_mono h x) _
    _ = c^3 * fieldEnergy K σ := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _
        (ENNReal.pow_ne_top hc), ← mul_assoc, ← pow_succ', fieldEnergy]

theorem absoluteField_measurable [SFinite ρ] (hk : Measurable K) :
    Measurable (absoluteField K ρ) := by
  have h : Measurable (fun z : Torus × Torus => ‖K (rep z.1 - rep z.2)‖ₑ) :=
    (hk.comp ((measurable_rep.comp measurable_fst).sub
      (measurable_rep.comp measurable_snd))).enorm
  exact h.lintegral_prod_right'

theorem measurable_phase_pair : Measurable (uncurry phase) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun γ => (continuous_proj.comp γ.property.fst).prodMk γ.property.snd) measurable_phase

variable {μ : Measure Trajectory} [IsProbabilityMeasure μ] {g : Curve} {t T : ℝ}

theorem pathField_measurable (hk : Measurable K) :
    Measurable (uncurry (pathField K μ)) := by
  have h : Measurable (fun z : (ℝ × Trajectory) × Trajectory =>
      K (rep (phase z.1.1 z.1.2).1 - rep (phase z.1.1 z.2).1)) := by
    have hm := measurable_rep.comp measurable_phase_pair.fst
    exact hk.comp ((hm.comp measurable_fst).sub
      (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure μ] in
theorem spatial_path (hl : μ.map (phase t) = g t) :
    spatial (g t) = μ.map (fun γ => (phase t γ).1) := by
  rw [← hl]
  exact Measure.map_map measurable_fst (measurable_phase t)

omit [IsProbabilityMeasure μ] in
theorem pathField_eq (hk : Measurable K) (hl : μ.map (phase t) = g t) (γ : Trajectory) :
    pathField K μ t γ = accel K g γ t := by
  rw [accel, fieldAt, spatial_path hl]
  exact (integral_map (f := fun y => K (rep (phase t γ).1 - rep y))
    (measurable_phase t).fst.aemeasurable
    (hk.comp (measurable_const.sub measurable_rep)).aestronglyMeasurable).symm

theorem pathField_sq (hk : Measurable K) (hl : μ.map (phase t) = g t) :
    (∫⁻ γ, ‖pathField K μ t γ‖ₑ ^ 2 ∂μ) ≤ fieldEnergy K (spatial (g t)) := by
  haveI : IsFiniteMeasure (spatial (g t)) := by rw [spatial_path hl]; infer_instance
  have he : fieldEnergy K (spatial (g t)) =
      ∫⁻ γ, absoluteField K (spatial (g t)) (phase t γ).1 ^ 2 ∂μ := by
    unfold fieldEnergy
    conv_lhs => arg 1; rw [spatial_path hl]
    exact lintegral_map ((absoluteField_measurable hk).pow_const 2) (measurable_phase t).fst
  rw [he]
  apply lintegral_mono
  intro γ
  dsimp only
  rw [pathField_eq hk hl, accel, fieldAt]
  exact pow_le_pow_left₀ bot_le (enorm_integral_le_lintegral_enorm _) 2

theorem pathField_energy (hk : Measurable K) (hl : ∀ t ∈ Icc 0 T, μ.map (phase t) = g t)
    {X : Sheet} (hc : c ≠ ∞)
    (hdom : ∀ᵐ t ∂volume.restrict (Icc 0 T), spatial (g t) ≤ c • spatial (law X t)) :
    (∫⁻ t in Icc 0 T, ∫⁻ γ, ‖pathField K μ t γ‖ₑ ^ 2 ∂μ) ≤
      c^3 * ∫⁻ t in Icc 0 T, fieldEnergy K (spatial (law X t)) := by
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
  apply lintegral_mono_ae
  filter_upwards [hdom, ae_restrict_mem measurableSet_Icc] with t hd ht
  exact (pathField_sq hk (hl t ht)).trans (fieldEnergy_mono hd hc)

/-- Cauchy–Schwarz with the second function equal to one. -/
theorem lintegral_sq_time {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂ν)^2 ≤ ν univ * ∫⁻ s, (f s)^2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun _ => 1) aemeasurable_const hf.aemeasurable
  simp only [Pi.mul_apply, one_mul, one_pow, lintegral_const,
    ENNReal.rpow_two, one_div] at h
  refine (pow_le_pow_left₀ bot_le h 2).trans_eq ?_
  have hs (x : ℝ≥0∞) : (x ^ ((2:ℝ)⁻¹)) ^ 2 = x :=
    (ENNReal.rpow_two _).symm.trans (ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0) _)
  rw [mul_pow, hs, hs]

private theorem square_norm_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → E} (hg : Measurable g) :
    ‖∫ t, ‖g t‖ ∂ν‖ₑ ^ 2 ≤ ν univ * ∫⁻ t, ‖g t‖ₑ ^ 2 ∂ν := by
  have hh := enorm_integral_le_lintegral_enorm (μ := ν) (fun t => ‖g t‖)
  simp only [enorm_norm] at hh
  exact (pow_le_pow_left₀ bot_le hh 2).trans (lintegral_sq_time hg.enorm)

/-- First integrate in time, then take the second moment in paths. -/
theorem integrated_L2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {σ : Measure β} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {f : α → β → E} (hm : Measurable (uncurry f))
    (h2 : (∫⁻ t, ∫⁻ γ, ‖f t γ‖ₑ ^ 2 ∂σ ∂ν) < ∞) :
    MemLp (fun γ => ∫ t, ‖f t γ‖ ∂ν) 2 σ := by
  refine ⟨hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hswap := lintegral_lintegral_swap (μ := ν) (ν := σ)
    (f := fun t γ => ‖f t γ‖ₑ ^ 2) (hm.enorm.pow_const 2).aemeasurable
  rw [hswap] at h2
  have bound (γ : β) := square_norm_integral (ν := ν) (hm.of_uncurry_right (y := γ))
  refine (lintegral_mono (μ := σ) bound).trans_lt ?_
  rw [lintegral_const_mul' _ _ (measure_ne_top ν univ)]
  exact ENNReal.mul_lt_top (measure_lt_top ν univ) h2

theorem integrated_field_memLp (hk : Measurable K) (hl : ∀ t ∈ Icc 0 T, μ.map (phase t) = g t)
    {X : Sheet} (hc : c ≠ ∞)
    (hdom : ∀ᵐ t ∂volume.restrict (Icc 0 T), spatial (g t) ≤ c • spatial (law X t))
    (he : (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (law X t))) < ∞) :
    MemLp (fun γ => ∫ t in Icc 0 T, ‖pathField K μ t γ‖) 2 μ := by
  apply integrated_L2 (f := pathField K μ) (pathField_measurable hk)
  exact (pathField_energy hk hl hc hdom).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hc)) he)

end ColdSheet.Three.Weak
