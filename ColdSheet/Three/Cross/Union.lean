/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Small
import ColdSheet.Three.Cross.Power

/-! On the support of the direct comparison the second contact is in
the same source shell with an enlarged image tolerance. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ W : Potential} {X Y : Sheet} {w : Window}
  {U : ℝ → Field} {f : ℝ → ℝ} {t ε b B B' d r R H C : ℝ} {p q : E} {z : ℝ × E}

lemma direct_scale (hd : 0 < d) (he : 0 < ε) (hr : d ≤ r)
    (hs : r ≤ 2*((4*ε)^3/d^2)) :
    d/ε ≤ 8*(d/r)^(1/3:ℝ) ∧ d ≤ 8*ε := by
  have hr' := hd.trans_le hr
  have h : d/ε ≤ 8*(d/r)^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ d/r),
      show (1/3:ℝ)*(↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    rw [← mul_div_assoc] at hs
    have hh := (le_div_iff₀ (by positivity : 0 < d^2)).mp hs
    field_simp
    linarith only [hh,pow_pos he 3]
  exact ⟨h,(div_le_iff₀ he).mp (h.trans (mul_le_of_le_one_right (by norm_num)
    (Real.rpow_le_one (by positivity) ((div_le_one hr').mpr hr) (by norm_num))))⟩

lemma direct_active (hd : 0 < td p q)
    (h : ‖W z.2 • shiftTerm χ ε Y U f p q z‖ ≠ 0) :
    W z.2 ≠ 0 ∧ z ∈ far p q ∧ td p q ≤ td z.2 p ∧
      (bumpValue χ ε Y p z ≠ 0 ∨ bumpValue χ ε Y q z ≠ 0) := by
  have hf : z ∈ far p q := by
    by_contra hn
    exact h (by rw [shiftTerm,indicator_of_notMem hn,smul_zero,norm_zero])
  have hr : 2*td p q < td z.2 p := hf
  refine ⟨fun he => h (by rw [he,zero_smul,norm_zero]),hf,by linarith only [hd,hr],?_⟩
  by_contra! hs
  exact h (by rw [shiftTerm,indicator_of_mem hf,hs.1,hs.2,sub_self,zero_smul,smul_zero,norm_zero])

lemma direct_nearby (hd : 0 < td p q) (he : 0 < ε) (hH : 0 ≤ H)
    (hz : z.1 ∈ w.interval t) (hW : W z.2 ≠ 0 → td z.2 p ≤ 2*((4*ε)^3/(td p q)^2))
    (hl : td (Y.x z.1 p) (Y.x z.1 q) ≤ H*td p q)
    (hb : ∀ x y, bump χ ε (x-y) ≠ 0 → td y x ≤ ε)
    (h : ‖W z.2 • shiftTerm χ ε Y U f p q z‖ ≠ 0) :
    z ∈ nearby Y (w.interval t) p ((1+8*H)*ε) := by
  obtain ⟨hw,_,hr,hs⟩ := direct_active hd h
  have hs' := (direct_scale hd he hr (hW hw)).2
  refine ⟨hz,?_⟩
  rcases hs with hp | hq
  · exact (hb _ _ hp).trans (le_mul_of_one_le_left he.le (le_add_of_nonneg_right (by positivity)))
  · rw [td_comm] at hl
    exact (td_triangle _ (Y.x z.1 q) _).trans ((add_le_add (hb _ _ hq)
      (hl.trans (mul_le_mul_of_nonneg_left hs' hH))).trans_eq (by ring))

lemma direct_norm (h : LinearData K χ X Y U w f t ε b B B') (hd : 0 < td p q)
    (ha : w.aMax ≤ 1/4) (he : 0 < ε) (hH : 0 ≤ H) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hz : z.1 ∈ w.interval t) (hW : W z.2 ∈ Icc (0:ℝ) 1)
    (hs : W z.2 ≠ 0 → td z.2 p ≤ 2*((4*ε)^3/(td p q)^2))
    (hl : td (Y.x z.1 p) (Y.x z.1 q) ≤ H*td p q)
    (hb : ∀ x y, |bump χ ε x - bump χ ε y| ≤ C/ε^4 * td x y)
    (hr : ‖recover (A Y z.1 z.2)‖ ≤ R)
    (hn : ‖W z.2 • shiftTerm χ ε Y U f p q z‖ ≠ 0) :
    td p q ≤ td z.2 p ∧ ‖W z.2 • shiftTerm χ ε Y U f p q z‖ ≤
      (8*C*H*R*B*powerWeight w t f (td p q))/ε^3 * (td p q/td z.2 p)^(1/12:ℝ) := by
  obtain ⟨hw,hf,hdr,_⟩ := direct_active hd hn
  have hB := h.2.2.1
  have hr' := hd.trans_le hdr
  have h₁ := (direct_scale hd he hdr (hs hw)).1
  have h₂ := weighted_power h ha hd hdr (td_le_one _ _)
  have hm := small_mean h (L := 1) le_rfl hR hz hr ⟨hr',td_le_one z.2 p⟩
    (show td z.2 p ≤ 1*td z.2 p by simp)
  have hbp := hb (Y.x z.1 p - Y.x z.1 z.2) (Y.x z.1 q - Y.x z.1 z.2)
  rw [td_sub_right] at hbp
  refine ⟨hdr,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hW.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hW.2).trans ?_
  rw [shiftTerm,indicator_of_mem hf,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul (hbp.trans (mul_le_mul_of_nonneg_left hl (by positivity))) hm
    (norm_nonneg _) (by positivity)).trans ?_
  have hp := powerWeight_nonneg w t f hr'.le
  have h₃ := (mul_le_mul_of_nonneg_left h₁ hp).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h₂ (by norm_num) :
      powerWeight w t f (td z.2 p)*(8*(td p q/td z.2 p)^(1/3:ℝ)) ≤
        8*(powerWeight w t f (td p q)*(td p q/td z.2 p)^(1/12:ℝ)))
  convert mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ C*H*R*B/ε^3) using 1 <;> field_simp

end ColdSheet.Three.Geometry
