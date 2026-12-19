/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Distance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Compactifying the label chords down to scale zero -/
noncomputable section
open Metric Set
namespace ColdSheet.Three.Geometry

abbrev Chord := E × ℝ × E

def tip (z : Chord) := z.1 + z.2.1 • z.2.2

lemma continuous_tip : Continuous tip :=
  continuous_fst.add (continuous_snd.fst.smul continuous_snd.snd)

def chords : Set Chord := {z | z.1 ∈ cube ∧ z.2.1 ∈ Icc (0 : ℝ) 1 ∧
  z.2.2 ∈ closedBall (0:E) 1 ∧ z.2.1 / 2 ≤ td (tip z) z.1 ∧ 1/2 ≤ ‖z.2.2‖}

lemma compact_chords : IsCompact chords := by
  let Z := cube ×ˢ (Icc (0:ℝ) 1 ×ˢ closedBall (0:E) 1)
  have hz : IsCompact Z := isCompact_cube.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hclosed : IsClosed {z : Chord | z.2.1 / 2 ≤ td (tip z) z.1 ∧ 1/2 ≤ ‖z.2.2‖} :=
    (isClosed_le (continuous_snd.fst.div_const 2)
      (continuous_td.comp (continuous_tip.prodMk continuous_fst))).inter
      (isClosed_le continuous_const continuous_snd.snd.norm)
  have he : chords = Z ∩ {z : Chord | z.2.1 / 2 ≤ td (tip z) z.1 ∧ 1/2 ≤ ‖z.2.2‖} := by
    ext z
    simp only [chords,Z,mem_setOf,mem_inter_iff,mem_prod,and_assoc]
  rw [he]
  exact hz.inter_right hclosed

def chord (F : Field) (z : Chord) : E :=
  ∫ s in (0:ℝ)..1, fderiv ℝ F (z.1 + s • (z.2.1 • z.2.2)) z.2.2

lemma continuous_chord {F : Field} (h : Continuous (fderiv ℝ F)) : Continuous (chord F) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (h.comp (continuous_fst.fst.add
    (continuous_snd.smul (continuous_fst.snd.fst.smul continuous_fst.snd.snd)))).clm_apply
    continuous_fst.snd.snd

lemma chord_zero (F : Field) (q v : E) :
    chord F (q,0,v) = fderiv ℝ F q v := by simp [chord]

lemma chord_mul {F : Field} (hf : Differentiable ℝ F) (hc : Continuous (fderiv ℝ F))
    (z : Chord) : z.2.1 • chord F z = F (tip z) - F z.1 := by
  let g := fun s : ℝ => z.1 + s • (z.2.1 • z.2.2)
  have hg (s) : HasDerivAt g (z.2.1 • z.2.2) s := by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const
      (z.2.1 • z.2.2)).const_add z.1
  have hc' : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hder (s) : HasDerivAt (F ∘ g) (z.2.1 • (fderiv ℝ F (g s) z.2.2)) s := by
    rw [← map_smul]
    exact (hf (g s)).hasFDerivAt.comp_hasDerivAt s (hg s)
  have hV : Continuous fun s => z.2.1 • (fderiv ℝ F (g s) z.2.2) :=
    (continuous_const (y := z.2.1)).smul ((hc.comp hc').clm_apply (continuous_const (y := z.2.2)))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hV.intervalIntegrable 0 1)
  simpa only [chord,intervalIntegral.integral_smul,g,tip,Function.comp_apply,one_smul,
    zero_smul,add_zero] using ht

def miss (F : Field) (z : Chord) : ℝ := min ‖chord F z‖
  (td (F (tip z)) (F z.1) + max 0 (1/2 - ‖F (tip z) - F z.1‖))

lemma continuous_miss {F : Field} (hf : Differentiable ℝ F) (hc : Continuous (fderiv ℝ F)) :
    Continuous (miss F) := by
  have h₁ := hf.continuous.comp continuous_tip
  have h₂ := hf.continuous.comp (continuous_fst (Y := ℝ × E))
  exact (continuous_chord hc).norm.min ((continuous_td.comp (h₁.prodMk h₂)).add
    (continuous_const.max (continuous_const.sub (h₁.sub h₂).norm)))

lemma miss_nonneg (F : Field) (z : Chord) : 0 ≤ miss F z :=
  le_min (norm_nonneg _) (add_nonneg (td_nonneg _ _) (le_max_left _ _))

lemma miss_le {F : Field} (hf : Differentiable ℝ F) (hc : Continuous (fderiv ℝ F))
    {z : Chord} {δ : ℝ} (hd : 0 ≤ δ) (hr : 0 < z.2.1) (hr1 : z.2.1 ≤ 1)
    (h : td (F (tip z)) (F z.1) ≤ δ * z.2.1) : miss F z ≤ δ := by
  by_cases hs : ‖F (tip z) - F z.1‖ ≤ 1/2
  · rw [td_norm_sub _ _ hs, ← chord_mul hf hc, norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      mul_comm δ] at h
    exact (min_le_left _ _).trans (le_of_mul_le_mul_left h hr)
  · unfold miss
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hs)),add_zero]
    exact (min_le_right _ _).trans (h.trans (mul_le_of_le_one_right hd hr1))

end ColdSheet.Three.Geometry
