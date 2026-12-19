/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Measure
import ColdSheet.Three.Geometry.Distance
import ColdSheet.Three.Limit.Annuli

/-! # Single logarithm for a nonsingular sheet

The fixed-time count has no logarithmic loss. Bound every shell by the
same constant and stop at the regularisation radius. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Early
open Limit Geometry

def row (ε : ℝ) (q p : E) := 1 / (ε + td q p)^3

lemma row_integrable {ε : ℝ} (he : 0 < ε) (q : E) : Integrable (row ε q) dq := by
  have hc : Measurable (td q) :=
    (continuous_td.comp (continuous_const.prodMk continuous_id)).measurable
  have hm : Measurable (row ε q) := by unfold row; fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable (1/ε^3)
  refine Filter.Eventually.of_forall fun p => ?_
  have hp := td_nonneg q p
  rw [row,Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left zero_le_one (pow_pos he _)
    (pow_le_pow_left₀ he.le (le_add_of_nonneg_right hp) _)

theorem row_log {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) (q : E) :
    (∫ p, row ε q p ∂dq) ≤ 64 * (2 + (Real.log 2)⁻¹) * (1-Real.log ε) := by
  have hi := row_integrable he.1 q
  have hm : Measurable (td q) := (continuous_td.comp (continuous_const.prodMk continuous_id)).measurable
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one he.1 he.2
    (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  change scale (n+1) < ε at hlo
  have shell (j : ℕ) (S : Set E) (hs : MeasurableSet S) (hb : S ⊆ region (td q) j)
      (h : ∀ p ∈ S, scale (j+1) ≤ ε + td q p) :
      (∫ p in S, row ε q p ∂dq) ≤ 64 := by
    have ha : dq.real S ≤ (2 * scale j)^3 := by
      refine (measureReal_mono ?_).trans (box_bound q (scale_pos j))
      exact fun p hp i _ => Metric.mem_closedBall.mpr ((circle_le_td p q i).trans
        ((td_comm p q).le.trans (hb hp)))
    have hj := scale_pos (j+1)
    have hbound (p) (hp : p ∈ S) : row ε q p ≤ 1 / (scale (j+1))^3 :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hj _) (pow_le_pow_left₀ hj.le (h p hp) _)
    refine (setIntegral_mono_on hi.integrableOn (integrableOn_const (by finiteness)) hs hbound).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1 / (scale (j+1))^3)).trans_eq ?_
    have hp := scale_pos j
    rw [scale_succ]; field_simp; ring
  have h (j : ℕ) (hj : j ≤ n+1) :
      (∫ p in region (td q) j, row ε q p ∂dq) ≤ 64 * ((n:ℝ)+2-j) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      refine (shell _ _ (region_meas hm _) Subset.rfl ?_).trans_eq ?_
      · exact fun p _ => (show scale (n+1+1) ≤ scale (n+1) by
          rw [scale_succ _]; exact half_le_self (scale_pos _).le).trans
          (hlo.le.trans (le_add_of_nonneg_right (td_nonneg _ _)))
      · push_cast; ring
    | of_succ j hj ih =>
      have hh := shell j _ ((region_meas hm j).diff (region_meas hm (j+1))) sdiff_subset (by
        intro p hp
        exact (not_le.mp hp.2).le.trans (le_add_of_nonneg_left he.1.le))
      rw [setIntegral_sdiff (region_meas hm _) hi.integrableOn (region_sub _ j)] at hh
      rw [Nat.cast_succ] at ih
      linarith only [hh,ih]
  have ha := h 0 (Nat.zero_le _)
  rw [show region (td q) 0 = univ from eq_univ_of_forall fun p => by
    simpa [region,scale] using td_le_one q p, setIntegral_univ,Nat.cast_zero,sub_zero] at ha
  have hlog := Real.log_le_log he.1 hhi
  rw [Real.log_pow,Real.log_inv] at hlog
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn : (n:ℝ) ≤ -Real.log ε * (Real.log 2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ h2]; linarith
  linarith only [ha,hn,inv_pos.mpr h2,Real.log_nonpos he.1.le he.2]

end ColdSheet.Three.Early
