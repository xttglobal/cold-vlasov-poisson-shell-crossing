/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Power

/-! # Recovering the logarithmic weight from the first part of the tail -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

private lemma lambda_on_shell {K : Field} {χ : Potential} {X Y : Sheet} {U : ℝ → Field}
    {w : Window} {f : ℝ → ℝ} {t ε b B B' d r : ℝ}
    (h : LinearData K χ X Y U w f t ε b B B') (hd : 0 < d)
    (hdr : d ≤ r) (hr : r ≤ 1) (hu : r ≤ 8*d) :
    Λ w t f d / 8 ≤ Λ w t f r := by
  have hr0 := hd.trans_le hdr
  have hlog := Real.log_le_log hr0 hu
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hd.ne'] at hlog
  have hl : (1 - Real.log d) / 8 ≤ 1 - Real.log r := by
    linarith only [hlog, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
      Real.log_nonpos hr0.le hr]
  change powerWeight w t f d * (1 - Real.log d) / 8 ≤ powerWeight w t f r * (1 - Real.log r)
  rw [mul_div_assoc]
  exact mul_le_mul (weight_mono h ⟨hd.le, hdr.trans hr⟩ ⟨hr0.le, hr⟩ hdr) hl
    (div_nonneg (sub_nonneg.mpr ((Real.log_nonpos hd.le (hdr.trans hr)).trans zero_le_one))
      (by norm_num)) (powerWeight_nonneg w t f hr0.le)

lemma lambda_le_tail {K : Field} {χ : Potential} {X Y : Sheet} {U : ℝ → Field}
    {w : Window} {f : ℝ → ℝ} {t ε b B B' d : ℝ}
    (h : LinearData K χ X Y U w f t ε b B B') (hd : 0 < d) (hd' : d ≤ 1/16) :
    Λ w t f d ≤ 256 * ∫ r in Icc (4*d) 1, Λ w t f r * Real.sqrt (d/r) / r := by
  have h4 : 0 < 4*d := by positivity
  have h8 : 8*d ≤ 1 := by linarith only [hd']
  have hn : ∀ r ∈ Icc (4*d) 1, r ≠ 0 := fun _ hr => (h4.trans_le hr.1).ne'
  have hw : IntegrableOn (powerWeight w t f) (Icc (4*d) 1) :=
    ((weight_mono h).mono (Icc_subset_Icc_left h4.le)).integrableOn_isCompact isCompact_Icc
  have hΛ : IntegrableOn (Λ w t f) (Icc (4*d) 1) :=
    hw.mul_continuousOn (continuousOn_const.sub (continuousOn_id.log hn)) isCompact_Icc
  let g (r : ℝ) := Λ w t f r * Real.sqrt (d/r) / r
  have hi : IntegrableOn g (Icc (4*d) 1) := by
    simp only [g, mul_div_assoc]
    exact hΛ.mul_continuousOn
      (((continuousOn_const.div continuousOn_id hn).sqrt).div continuousOn_id hn) isCompact_Icc
  have h0 : ∀ r ∈ Icc (4*d) 1, 0 ≤ Λ w t f r := fun _ hr =>
    (powerWeight_nonneg w t f (h4.le.trans hr.1)).trans
      (weight_le_Λ w t f (h4.le.trans hr.1) hr.2)
  have hg : 0 ≤ᵐ[volume.restrict (Icc (4*d) 1)] g :=
    ae_restrict_of_forall_mem measurableSet_Icc fun r hr =>
      div_nonneg (mul_nonneg (h0 r hr) (Real.sqrt_nonneg _)) (h4.le.trans hr.1)
  have hsub : Icc (4*d) (8*d) ⊆ Icc (4*d) 1 := Icc_subset_Icc_right h8
  let c := Λ w t f d / 8 * (1/16) / (8*d)
  have hc : ∀ r ∈ Icc (4*d) (8*d), c ≤ g r := by
    intro r hr
    have hr0 := h4.trans_le hr.1
    have hs : 1/16 ≤ Real.sqrt (d/r) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hr0]
      linarith only [hr.2, hd]
    have hl := lambda_on_shell h hd ((show d ≤ 4*d by linarith only [hd]).trans hr.1)
      (hsub hr).2 hr.2
    exact div_le_div₀ (mul_nonneg (h0 r (hsub hr)) (Real.sqrt_nonneg _))
      (mul_le_mul hl hs (by norm_num) (h0 r (hsub hr))) hr0 hr.2
  calc
    Λ w t f d = 256 * ∫ _r in Icc (4*d) (8*d), c := by
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (show 4*d ≤ 8*d by linarith only [hd])]
      unfold c
      field_simp <;> ring
    _ ≤ 256 * ∫ r in Icc (4*d) 1, g r := by
      exact mul_le_mul_of_nonneg_left
        ((setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
          (hi.mono_set hsub) measurableSet_Icc hc).trans
          (setIntegral_mono_set hi hg (Eventually.of_forall fun _ => @hsub _))) (by norm_num)

end ColdSheet.Three.Geometry
