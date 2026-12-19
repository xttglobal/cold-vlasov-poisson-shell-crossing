/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Capped

/-! # A weighted integral lemma for a contact layer -/
noncomputable section
open Set MeasureTheory Finset Filter
open scoped Topology
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (scale_pos scale_succ region region_sub region_meas)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {β d A D ε : ℝ} {g r : Ω → ℝ}

lemma on_support {S T : Set Ω} (hS : MeasurableSet S)
    (hg : Integrable g μ) (hA : 0 ≤ A)
    (hh : ∀ᵐ z ∂μ, z ∈ S → g z ≤ A ∧ (g z ≠ 0 → z ∈ T)) :
    (∫ z in S, g z ∂μ) ≤ μ.real T * A := by
  classical
  let U := toMeasurable μ T
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have he : μ.real U = μ.real T := by rw [measureReal_def,measureReal_def,measure_toMeasurable]
  have hi := (integrable_const (μ := μ) A).indicator hU
  rw [← integral_indicator hS,← he,← smul_eq_mul,← integral_indicator_const A hU]
  refine integral_mono_ae (hg.indicator hS) hi ?_
  filter_upwards [hh] with z hz
  by_cases hs : z ∈ S
  · rw [indicator_of_mem hs]
    by_cases ht : z ∈ U
    · rw [indicator_of_mem ht]
      exact (hz hs).1
    · have hn : g z = 0 := Classical.byContradiction fun h => ht (subset_toMeasurable μ T ((hz hs).2 h))
      rw [indicator_of_notMem ht,hn]
  · rw [indicator_of_notMem hs]
    exact indicator_nonneg (fun _ _ => hA) z

lemma capped_integral (hb : 0 < β) (hd : 0 < d) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hε : 0 < ε) (hg : Integrable g μ) (hr : Measurable r)
    (hr' : ∀ z, r z ∈ Icc (0:ℝ) 1)
    (hbound : ∀ z, g z ≤ A/ε^3 * capped β d (r z))
    (hsmall : ∃ T, μ.real T ≤ D*ε^3 ∧ ∀ᵐ z ∂μ, r z ≤ ε → z ∈ T)
    (hcount : ∀ R ∈ Ioc (0:ℝ) 1, ∃ T, μ.real T ≤ D*ε^3 ∧
      ∀ᵐ z ∂μ, r z ∈ Icc (R/2) R → g z ≠ 0 → z ∈ T)
    (m : ℕ) (hm : scale m ≤ ε) :
    (∫ z, g z ∂μ) ≤ D*A*(1+∑ j ∈ range m, capped β d (scale j)) := by
  have htel (k : ℕ) : (∫ z, g z ∂μ) = (∫ z in region r k, g z ∂μ) +
      ∑ j ∈ range k, ∫ z in region r j \ region r (j+1), g z ∂μ := by
    induction k with
    | zero =>
      have he : region r 0 = univ := eq_univ_of_forall fun z => by simpa [region,scale] using (hr' z).2
      rw [he,setIntegral_univ,Finset.range_zero,Finset.sum_empty,add_zero]
    | succ k ih =>
      rw [ih,Finset.sum_range_succ,setIntegral_sdiff (region_meas hr _) hg.integrableOn (region_sub r k)]
      ring
  rw [htel m,mul_add,mul_one,Finset.mul_sum]
  refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
  · obtain ⟨T,hT,hs⟩ := hsmall
    refine (on_support (T := T) (region_meas hr m) hg (by positivity : 0 ≤ A/ε^3) ?_).trans ?_
    · filter_upwards [hs] with z hz hmem
      exact ⟨(hbound z).trans (mul_le_of_le_one_right (by positivity) (min_le_left _ _)),
        fun _ => hz ((show r z ≤ scale m from hmem).trans hm)⟩
    · refine (mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ A/ε^3)).trans_eq ?_
      field_simp
  · have hsc : scale j ∈ Ioc (0:ℝ) 1 :=
      ⟨scale_pos j,pow_le_one₀ (by norm_num) (by norm_num)⟩
    obtain ⟨T,hT,hs⟩ := hcount (scale j) hsc
    have hA' := mul_nonneg (by positivity : 0 ≤ A/ε^3) (capped_nonneg β hd hsc.1.le)
    refine (on_support (T := T) ((region_meas hr j).diff (region_meas hr (j+1))) hg hA' ?_).trans ?_
    · filter_upwards [hs] with z hz hmem
      refine ⟨(hbound z).trans (mul_le_mul_of_nonneg_left
        (capped_mono hb hd (hr' z).1 hmem.1) (by positivity)),hz ⟨?_,hmem.1⟩⟩
      rw [← scale_succ]
      exact (not_le.mp hmem.2).le
    · refine (mul_le_mul_of_nonneg_right hT hA').trans_eq ?_
      field_simp

end ColdSheet.Three.Geometry
