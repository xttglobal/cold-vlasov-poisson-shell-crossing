/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.SpatialCount

/-! # Slicing a space-time set of controlled time diameter -/
noncomputable section
open Set MeasureTheory Filter Function Metric
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Geometry

variable {Y : Sheet} {I : Set ℝ} {P : ℝ → E} {S : Set (ℝ × E)}
  {H C R b : ℝ} {q : E}

theorem by_sections (I : Set ℝ) [IsFiniteMeasure (volume.restrict I)]
    (hS : MeasurableSet S) (hC : 0 ≤ C) (hH : 0 < H)
    (ht : ℝ) (htime : ∀ z ∈ S, |z.1 - ht| ≤ H)
    (hsec : ∀ s : ℝ, dq.real (Prod.mk s ⁻¹' S) ≤ C) :
    ((volume.restrict I).prod dq).real S ≤ C*(2*H) := by
  let A := closedBall ht H
  have hm : MeasurableSet A := measurableSet_closedBall
  have hu (s : ℝ) : dq (Prod.mk s ⁻¹' S) ≤ A.indicator (fun _ => ENNReal.ofReal C) s := by
    by_cases h : s ∈ A
    · rw [indicator_of_mem h]
      have hh := ENNReal.ofReal_le_ofReal (hsec s)
      rwa [ofReal_measureReal] at hh
    · have he : Prod.mk s ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun p hp =>
        h (mem_closedBall.mpr (by rw [Real.dist_eq]; exact htime (s,p) hp))
      rw [he,measure_empty]
      exact zero_le
  have hv : volume.restrict I A ≤ ENNReal.ofReal (2*H) := by
    refine (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := I) A).trans_eq ?_
    exact Real.volume_closedBall _ _
  have h := lintegral_mono (μ := volume.restrict I) hu
  rw [← Measure.prod_apply hS,lintegral_indicator_const hm] at h
  have hh := h.trans (mul_le_mul_right hv _)
  rw [← ENNReal.ofReal_mul hC] at hh
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hh

theorem closed_tube (hI : IsClosed I) (hr : ContinuousOn (uncurry Y.x) (I ×ˢ univ)) (hP : Continuous P) (b : ℝ) :
    IsClosed {z : ℝ × E | z.1 ∈ I ∧ td (P z.1) (Y.x z.1 z.2) ≤ b} := by
  have h := (hP.comp continuous_fst).continuousOn.prodMk hr
  have ht := continuous_td.comp_continuousOn h
  have hh := (hI.prod isClosed_univ).isClosed_le ht (continuousOn_const (c := b))
  simpa only [mem_prod,mem_univ,and_true,comp_def,uncurry_def] using hh

theorem spatial_strip (hI : IsClosed I) [IsFiniteMeasure (volume.restrict I)]
    (hr : ContinuousOn (uncurry Y.x) (I ×ˢ univ)) (hP : Continuous P) (hC : 0 < C) (hc : SpatialCount Y I C)
    (hH : 0 < H) (hR : 0 < R) (hb : 0 < b)
    (ht : ℝ) (hsub : ∀ z ∈ S, z.1 ∈ I ∧ td (P z.1) (Y.x z.1 z.2) ≤ b ∧
      td z.2 q ≤ R ∧ |z.1-ht| ≤ H) :
    ((volume.restrict I).prod dq).real S ≤ C*R*b^2*(2*H) := by
  let U := {z : ℝ × E | z.1 ∈ I ∧ td (P z.1) (Y.x z.1 z.2) ≤ b}
  let V := {z : ℝ × E | td z.2 q ≤ R ∧ |z.1-ht| ≤ H}
  have ht₀ : Continuous (fun z : ℝ × E => (z.2,q)) := continuous_snd.prodMk continuous_const
  have ht₁ := continuous_td.comp ht₀
  change Continuous (fun z : ℝ × E => td z.2 q) at ht₁
  have hm₁ : IsClosed {z : ℝ × E | td z.2 q ≤ R} := isClosed_le ht₁ continuous_const
  have hm₂ : IsClosed {z : ℝ × E | |z.1-ht| ≤ H} :=
    isClosed_le (continuous_fst.sub continuous_const).abs continuous_const
  have hm : MeasurableSet (U ∩ V) := ((closed_tube hI hr hP b).inter (hm₁.inter hm₂)).measurableSet
  have hs : S ⊆ U ∩ V := fun z hz => ⟨⟨(hsub z hz).1,(hsub z hz).2.1⟩,(hsub z hz).2.2⟩
  refine (measureReal_mono hs).trans (by_sections I hm (by positivity) hH ht (fun _ h => h.2.2) ?_)
  intro s
  by_cases h : s ∈ I
  · refine (measureReal_mono ?_).trans (hc s h q (P s) R b hR hb)
    intro p hp
    exact ⟨hp.2.1,(td_comm _ _).le.trans hp.1.2⟩
  have he : Prod.mk s ⁻¹' (U ∩ V) = ∅ := eq_empty_of_forall_notMem fun _ hp => h hp.1.1
  rw [he,measureReal_empty]
  positivity

end ColdSheet.Three.Weak
