/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.TubeScale

/-! # A moving tube from localized volume and the two annular estimates -/
noncomputable section
open Set MeasureTheory Real
namespace ColdSheet.Three.Weak
open Geometry Limit

def tubeConstant (A C δ : ℝ) := A*(11/δ) + smallCoefficient*C*11 + bigCoefficient*C

variable {L r δ b A C : ℝ}

lemma tubeConstant_pos (hA : 0 < A) (hC : 0 < C) (hδ : 0 < δ) : 0 < tubeConstant A C δ := by
  have := big_pos; have := small_pos
  unfold tubeConstant
  positivity

theorem tube_total {μ : Measure (ℝ × E)} [IsFiniteMeasure μ] {S : Set (ℝ × E)}
    {q : E} (hL : exp 1 ≤ L) (hr : exp (-12*L) ≤ r) (hb : 0 < b)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 < A) (hC : 0 < C)
    (hbase : ∀ n, μ.real (withinLabel S q n) ≤ A*scale n*b^2)
    (hann : ∀ j, 11*r ≤ δ*scale j → μ.real (labelAnn S q j) ≤ C*(11*r)*b^2 ∧
       (L^4*r ≤ δ*scale j → μ.real (labelAnn S q j) ≤ C*b^3)) :
    μ.real S ≤ tubeConstant A C δ * b^2 * (r*log L + L*b) := by
  obtain ⟨m,n,hmn,hm,hk,hn,hlarge,hfast⟩ := label_indices hL hr hδ hδ1
  have hL' := (exp_pos _).trans_le hL
  have hl := (le_log_iff_exp_le hL').mpr hL
  have hr' := (exp_pos _).trans_le hr
  have h₁ := label_sum (Nat.zero_le m) (fun i _ hi =>
    (hann i (hlarge i (hi.trans_le hmn))).2 (hfast i hi))
  have h₂ := label_sum hmn (fun i _ hi => (hann i (hlarge i hi)).1)
  have hzero : withinLabel S q 0 = S := by
    ext x
    simp only [withinLabel,mem_setOf_eq,scale,pow_zero,td_le_one,and_true]
  rw [hzero,Nat.sub_zero] at h₁
  have hs : scale n ≤ 11*(r*log L)/δ :=
    hn.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr'.le hl) (by norm_num)) hδ.le)
  have hbase' := (hbase n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs hA.le) (sq_nonneg _))
  have hsmall := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ C*(11*r)*b^2)
  have hbig := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ C*b^3)
  have h := h₁.trans (add_le_add (h₂.trans (add_le_add hbase' hsmall)) hbig)
  have hpos := small_pos
  have hpos' := big_pos
  refine h.trans ?_
  let U := A*(11/δ) + smallCoefficient*C*11
  let V := bigCoefficient*C
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  have hc : U*b^2*(r*log L) + V*b^2*(L*b) ≤ (U+V)*b^2*(r*log L+L*b) := by
    rw [mul_add ( (U+V)*b^2)]
    apply add_le_add
    · gcongr
      exact le_add_of_nonneg_right hV.le
    · gcongr
      exact le_add_of_nonneg_left hU.le
  refine le_trans (le_of_eq ?_) hc
  unfold U V
  ring

end ColdSheet.Three.Weak
