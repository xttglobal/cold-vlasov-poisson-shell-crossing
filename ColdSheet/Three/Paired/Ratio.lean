/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Jacobian

/-! # Bounds for the density ratio on the common image -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry.Paired

variable {i : Fin 3} {L L' : Mat} {V V' : E} {c r r' N : ℝ}

lemma Good.rescale (h : Good i c L (r'⁻¹ • V)) (hc : 0 < c) (hr : 0 < r) (he : r/2 ≤ r') :
    Good i (c/2) L (r⁻¹ • V) := by
  have hr' : 0 < r' := (half_pos hr).trans_le he
  intro u a
  have hh := h u (a * (r' / r))
  rw [gauge,mul_smul,smul_smul (r'/r) r'⁻¹,div_mul_eq_mul_div, mul_inv_cancel₀ hr'.ne',
    one_div,abs_mul,abs_of_pos (div_pos hr' hr)] at hh
  refine le_trans ?_ hh
  have he' : 1/2 ≤ r'/r := (le_div_iff₀ hr).mpr (by linarith only [he])
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_assoc c _ (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  linarith only [norm_nonneg u,mul_le_mul_of_nonneg_left he' (abs_nonneg a)]

lemma normalize_bound (hr : 0 < r) (h : ‖V‖ ≤ N*r) : ‖r⁻¹ • V‖ ≤ N := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_comm]
  exact h

lemma normalize_ratio (hr : 0 < r) :
    det (jet i L V) / det (jet i L' V') =
    det (jet i L (r⁻¹ • V)) / det (jet i L' (r⁻¹ • V')) := by
  rw [det_scale,det_scale,mul_div_mul_left _ _ (abs_pos.mpr (inv_pos.mpr hr).ne').ne']

lemma ratio_lip (i : Fin 3) (hc : 0 < c) (hN : 0 < N) :
    ∃ J : ℝ, 0 < J ∧ ∀ {L L' : Mat} {V V' : E} {r r' : ℝ},
      0 < r → r/2 ≤ r' → r' ≤ 2*r → ‖L‖ ≤ N → ‖L'‖ ≤ N →
      ‖V‖ ≤ N*r → ‖V'‖ ≤ N*r' → Good i c L' (r'⁻¹ • V') →
        let j := det (jet i L V)/det (jet i L' V')
        |j| ≤ J ∧ |1-j| ≤ J*(‖L-L'‖ + ‖V-V'‖/r) := by
  obtain ⟨C,hC,hl⟩ := det_lip i (2*N)
  obtain ⟨k,hk,hb⟩ := det_lower i (half_pos hc) (2*N)
  let J := max (C*N/k) (C/k)
  refine ⟨J,by unfold J; positivity,?_⟩
  intro L L' V V' r r' hr he he' hl₁ hl₂ hv hv' hg
  have hN' : N ≤ 2*N := by linarith only [hN]
  have hv₁ := normalize_bound hr hv
  have hv₂ : ‖r⁻¹ • V'‖ ≤ 2*N := normalize_bound hr (hv'.trans
    ((mul_le_mul_of_nonneg_left he' hN.le).trans_eq (by ring)))
  have hb' := hb L' _ (hl₂.trans hN') hv₂ (hg.rescale hc hr he)
  have hp := hk.trans_le hb'
  dsimp only
  rw [normalize_ratio hr]
  constructor
  · have hd₀ : det (jet i L 0) = 0 := by simpa using det_scale i L (0:E) 0
    have he₀ := hl L L (r⁻¹ • V) 0 (hl₁.trans hN') (hl₁.trans hN') (hv₁.trans hN')
      (by rw [norm_zero]; positivity)
    rw [hd₀,sub_zero,sub_self,norm_zero,zero_add,sub_zero] at he₀
    rw [abs_div,abs_of_pos hp]
    exact (div_le_div₀ (mul_nonneg hC.le hN.le)
      (he₀.trans (mul_le_mul_of_nonneg_left hv₁ hC.le)) hk hb').trans (le_max_left _ _)
  · rw [one_sub_div hp.ne',abs_div,abs_of_pos hp,abs_sub_comm]
    have hd := hl L L' _ _ (hl₁.trans hN') (hl₂.trans hN') (hv₁.trans hN') hv₂
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← div_eq_inv_mul] at hd
    refine (div_le_div₀ ((abs_nonneg _).trans hd) hd hk hb').trans ?_
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ColdSheet.Three.Geometry.Paired
