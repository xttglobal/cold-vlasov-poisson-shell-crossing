/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Integral
import ColdSheet.Three.Edge.Small
import ColdSheet.Three.Cross.Term

/-! The later of the two times controls the Hölder powers in the
paired integrand. Its coefficient is kept with all such powers. -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ : Potential} {X Y : Sheet} {w : Window} {U : ℝ → Field}
  {f : ℝ → ℝ} {t ε b B B' M N d r s a L : ℝ} {p u v : E}

lemma amp_time (h : LinearData K χ X Y U w f t ε b B B')
    (hs : s ∈ w.interval t) (ha : a ∈ w.interval t) (p u : E) :
    ‖(U s p-U s u)-(U a p-U a u)‖ ≤ B' * Real.sqrt |s-a| *
      td u p ^ w.α (max s a) * (1 - Real.log (td u p)) := by
  have hh (r : ℝ) (hr : r ∈ w.interval t) (t' : ℝ) (ht' : t' ∈ w.interval t)
      (hlt : r < t') := (h.2.2.2.2.2.2.2.1 t' ht').2 r ⟨hr.1,hlt⟩ p u
  rcases lt_trichotomy s a with hlt|he|hlt
  · rw [max_eq_right hlt.le,abs_sub_comm,abs_of_pos (sub_pos.mpr hlt),norm_sub_rev,
      sub_sub_sub_comm,td_comm u p]
    exact hh _ hs _ ha hlt
  · subst a
    simp
  · rw [max_eq_left hlt.le,abs_of_pos (sub_pos.mpr hlt),sub_sub_sub_comm,td_comm u p]
    exact hh _ ha _ hs hlt

lemma amp_sqrt (hM : 0 < M) (hd : 0 < d) (hdr : d ≤ r) (hr : r ≤ 1)
    (hsa : |s-a| ≤ M*d/r) :
    Real.sqrt |s-a| * (1-Real.log r) ≤
      Real.sqrt M * ((d/r)^(1/3:ℝ) * (1-Real.log d)) := by
  have hr' := hd.trans_le hdr
  rw [← mul_assoc]
  refine mul_le_mul ?_ (sub_le_sub_left (Real.log_le_log hd hdr) _)
    (sub_nonneg.mpr ((Real.log_nonpos hr'.le hr).trans zero_le_one)) (by positivity)
  refine (Real.sqrt_le_sqrt hsa).trans ?_
  rw [mul_div_assoc,Real.sqrt_mul hM.le,Real.sqrt_eq_rpow (d/r)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos hd hr')
    ((div_le_one hr').mpr hdr) (by norm_num : (1/3:ℝ) ≤ 1/2)) (by positivity)

lemma amp_factor (h : LinearData K χ X Y U w f t ε b B B')
    (hs : s ∈ w.interval t) (ha : a ∈ w.interval t)
    (hM : 0 < M) (hd : 0 < d) (hr : 0 < r) (hsa : |s-a| ≤ M*d/r) :
    |f s-f a| ≤ (2+M) * min (weightSup w t f) (d/r) := by
  have hw : 0 ≤ weightSup w t f := Real.iSup_nonneg fun _ => abs_nonneg _
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2+M)]
  refine le_min ((abs_sub _ _).trans ?_) ?_
  · linarith only [(weight_both h hs).1,(weight_both h ha).1,mul_nonneg hM.le hw]
  · have hh := h.2.2.2.2.2.2.2.2.1.dist_le_mul s hs a ha
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hh
    rw [mul_div_assoc] at hsa
    exact (hh.trans hsa).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two)
      (div_nonneg hd.le hr.le))

lemma amp_switch {x y : E} (h₁ : ‖x‖ ≤ L) (h₂ : ‖y‖ ≤ L) (f : ℝ → ℝ) (s a : ℝ) :
    ‖f s • x-f a • y‖ ≤ |f s-f a| * L + |f (max s a)| * ‖x-y‖ := by
  rcases le_total s a with h|h
  · rw [max_eq_right h,show f s • x-f a • y = (f s-f a) • x + f a • (x-y) by
      rw [sub_smul,smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) le_rfl
  · rw [max_eq_left h,show f s • x-f a • y = (f s-f a) • y + f s • (x-y) by
      rw [sub_smul,smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)) le_rfl

lemma amp_speed (h : LinearData K χ X Y U w f t ε b B B')
    (hs : s ∈ w.interval t) (hd : 0 < d) (hdr : d ≤ r) (hr : r ≤ 1) :
    |f s| * (d ^ w.α s + r ^ w.α s * ((d/r)^(1/3:ℝ) * (1-Real.log d))) ≤
      speedCost w t f d r := by
  have hr' := hd.trans_le hdr
  have hl := sub_nonneg.mpr ((Real.log_nonpos hd.le (hdr.trans hr)).trans zero_le_one)
  rw [mul_add,← mul_assoc,speedCost,mul_assoc (powerWeight w t f r)]
  exact add_le_add (weight_bound h hd.le (hdr.trans hr) hs)
    (mul_le_mul_of_nonneg_right (weight_bound h hr'.le hr hs) (by positivity))

end ColdSheet.Three.Geometry
