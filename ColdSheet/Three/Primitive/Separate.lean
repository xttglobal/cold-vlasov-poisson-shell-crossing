/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.ReferencePath
import ColdSheet.Three.Weak.Quadratic

/-! # The diagonal in label-time has zero measure -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal Topology
namespace ColdSheet.Three.Weak
open Limit

variable {X : Sheet} {T D : ℝ}

lemma separation_pos (hc : BallCount X (Icc 0 T) D) (q : E) :
    ∀ᵐ z ∂labelsTime T, 0 < separation X T q z := by
  let a : ℝ := ((2:ℝ)⁻¹)^3
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a < 1 := by norm_num [a]
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)*a^n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one ha ha'
  have h₂ : Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha ha'
  have h₃ : Tendsto (fun n : ℕ => D*((n:ℝ)+1)*scale n^3) atTop (𝓝 0) := by
    have he (n : ℕ) : scale n^3 = a^n := by unfold a; rw [scale,← pow_mul,← pow_mul,Nat.mul_comm]
    simpa only [he,mul_assoc,add_mul,one_mul,add_zero,mul_zero] using
      (h₁.add h₂).const_mul D
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  refine le_antisymm (ge_of_tendsto h₃ (Eventually.of_forall fun n => ?_)) measureReal_nonneg
  refine (measureReal_mono ?_).trans (separation_count hc q n)
  exact fun z hz => (le_of_not_gt hz).trans (scale_pos n).le

theorem refPair_pos (_hT : 0 < T) (_hD : 0 < D) (hc : BallCount X (Icc 0 T) D)
    (_hr : Regularity X (Icc 0 T)) (μ : Measure Trajectory) [IsProbabilityMeasure μ]
    (hl : μ.map label = dq) {a t : ℝ} (ha : 0 ≤ a) (_hat : a ≤ t) (ht : t ≤ T) :
    ∀ γ, ∀ᵐ s ∂volume.restrict (Icc a t), ∀ᵐ η ∂μ, 0 < td (refPair X T s γ η) 0 := by
  intro γ
  have h := Measure.ae_ae_of_ae_prod (separation_pos hc (label γ))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha ht) h] with s hs
  rw [← hl] at hs
  filter_upwards [ae_of_ae_map measurable_label.aemeasurable hs] with η hη
  rw [refPair,td_sub]
  exact hη

theorem refPair_cost (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D) {μ : Measure Trajectory}
    [IsProbabilityMeasure μ] (hl : μ.map label = dq) {a t L r : ℝ} (ha : 0 ≤ a) (ht : t ≤ T)
    (hL : exp 1 ≤ L) (hu : exp (-12*L) ≤ r) (γ : Trajectory) :
    (∫⁻ η, (∫⁻ s in Icc a t, ENNReal.ofReal (refCost r (td (refPair X T s γ η) 0))) ∂μ) ≤
      ENNReal.ofReal (refConstant D) * ENNReal.ofReal (L*log L) * ENNReal.ofReal r := by
  let f := fun z => ENNReal.ofReal (refCost r (separation X T (label γ) z))
  have hm := (separation_continuous hT hr (label γ)).measurable
  have hf : Measurable f := (measurable_refCost r hm).ennreal_ofReal
  have h := quadratic_bound hm (fun _ => td_nonneg _ _) (fun _ => td_le_one _ _)
    hD (separation_count hc (label γ)) hL hu
  have he : Measurable (fun ηs : Trajectory × ℝ => f (ηs.2,label ηs.1)) :=
    hf.comp (measurable_snd.prodMk (measurable_label.comp measurable_fst))
  simp_rw [refPair,td_sub]
  change (∫⁻ η, (∫⁻ s in Icc a t, f (s,label η)) ∂μ) ≤ _
  rw [lintegral_lintegral_swap he.aemeasurable]
  rw [labelsTime,lintegral_prod _ hf.aemeasurable] at h
  refine le_trans ?_ ((lintegral_mono_set (μ := volume) (Icc_subset_Icc ha ht)).trans h)
  apply lintegral_mono
  intro s
  have heq := lintegral_map (μ := μ) (hf.comp (measurable_const (a := s) |>.prodMk
    (measurable_id (α := E)))) measurable_label
  rw [hl] at heq
  exact heq.symm.le

end ColdSheet.Three.Weak
