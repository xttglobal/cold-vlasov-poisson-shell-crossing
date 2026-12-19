/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.ConvolutionLog
import ColdSheet.Three.Before.Tidal

/-! # Logarithmic growth at a smooth diffeomorphism -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {Γ r : Potential} {K : Field} {Y : Field} {L R : ℝ}

lemma choose_log_scale (hL : 0 ≤ L) :
    ∃ n : ℕ, exp L * scale n ≤ 1 ∧ (1+(n:ℝ)) ≤ (2+(log 2)⁻¹)*(1+L) := by
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near_of_lt_one (exp_pos (-L))
    (exp_le_one_iff.mpr (neg_nonpos.mpr hL)) (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  refine ⟨m+1,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hm.le (exp_pos L).le).trans_eq
      (by rw [← exp_add,add_neg_cancel,exp_zero])
  · have h₂ : 0 < log 2 := log_pos (by norm_num)
    have he := log_le_log (exp_pos _) hm'
    rw [log_exp,log_pow,log_inv] at he
    have hu : (m:ℝ) ≤ L * (log 2)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ h₂]
      linarith only [he]
    rw [Nat.cast_succ]
    linarith only [hu,hL,inv_pos.mpr h₂]

theorem tidal_log (hg : IsGreen Γ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : Potential, Periodic3 r → ContDiff ℝ ∞ r →
      ∀ R L : ℝ, 0 ≤ R → 0 ≤ L → (∀ z, ‖r z‖ ≤ R) →
      (∀ z, ‖fderiv ℝ r z‖ ≤ R * exp L) →
      ∀ x, ‖fderiv ℝ (convolution K r) x‖ ≤ B * R * (1+L) := by
  obtain ⟨C,hC,hd⟩ := tidal_dyadic hg
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C*(2+(log 2)⁻¹),mul_pos hC (add_pos zero_lt_two (inv_pos.mpr h₂)),?_⟩
  intro r hp hc R L hR hL hb hD x
  obtain ⟨n,hn,hn'⟩ := choose_log_scale hL
  have hm : R * exp L * scale n ≤ R := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hR hn
  exact (hd r hp hc _ _ hb hD n hm x).trans
    ((mul_le_mul_of_nonneg_left hn' (mul_nonneg hC.le hR)).trans_eq (by ring))

theorem derivative_force_log (hg : IsGreen Γ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
      ∀ l L : ℝ, 0 < l → 0 ≤ L → (∀ q, l ≤ jac Y q) →
      (∀ z, ‖fderiv ℝ (rho Y) z‖ ≤ l⁻¹ * exp L) →
      ∀ p, l * ‖fderiv ℝ (F K Y) p‖ ≤ B * (1+L) * ‖fderiv ℝ Y p‖ := by
  obtain ⟨B,hB,hlog⟩ := tidal_log hg
  refine ⟨B,hB,?_⟩
  intro Y hy hc l L hl hL hdet hD p
  have hp (q) := hl.trans_le (hdet q)
  have hb := hy.bijective hc hp
  have hr := hy.rho_periodic hb
  have hs := rho_smooth hc hp hb
  have hrho (z) : ‖rho Y z‖ ≤ l⁻¹ := by
    rw [rho,Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le)]
    exact inv_anti₀ hl (hdet _)
  have hd := (convolution_hasFDeriv hg hr hs (Y p)).differentiableAt
  rw [force_convolution hg hy hc hp hb, fderiv_comp p hd (hc.differentiable (by simp) p)]
  have h := hlog _ hr hs _ _ (inv_pos.mpr hl).le hL hrho hD (Y p)
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) hl.le).trans_eq ?_
  field_simp

end ColdSheet.Three.Density
