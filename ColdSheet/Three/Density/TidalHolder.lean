/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.HolderFromSecond
import ColdSheet.Three.Density.ConvolutionSecond
import ColdSheet.Three.Density.TidalLog
import ColdSheet.Three.Before.Spatial

/-! # Hölder and logarithmic bounds on the tidal field

Estimate the Hölder seminorm by second differences. Test at a dyadic step
small enough that the Hölder error is bounded by the density sup norm.
This avoids differentiation of any singular integral. -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {Γ r : Potential} {K : Field} {α R D L H C : ℝ}

lemma holder_scale (hα : α ∈ Ioo (0:ℝ) 1) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hex : D ≤ R * exp L) :
    ∃ n : ℕ, D * scale n ^ α ≤ R ∧
      1+(n:ℝ) ≤ ((2+(log 2)⁻¹) / α)*(1+L) := by
  have ha := hα.1
  obtain ⟨n,hn,hn'⟩ := choose_log_scale (div_nonneg hL ha.le)
  refine ⟨n,?_,hn'.trans ?_⟩
  · have hm := Real.rpow_le_one (mul_nonneg (exp_pos _).le (scale_pos _).le) hn ha.le
    rw [mul_rpow (exp_pos _).le (scale_pos _).le,← exp_mul,div_mul_cancel₀ _ ha.ne'] at hm
    refine (mul_le_mul_of_nonneg_right hex (rpow_nonneg (scale_pos n).le α)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hR hm
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    have h₂ : 0 < log 2 := log_pos one_lt_two
    rw [add_div (1:ℝ) L α]
    exact mul_le_mul_of_nonneg_left (add_le_add ((one_le_div ha).mpr hα.2.le) le_rfl)
      (by positivity)

lemma tidal_holder_step (hg : IsGreen Γ K) (hp : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (hα : 0 < α) (hR : 0 ≤ R) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hb : ∀ z, ‖r z‖ ≤ R) (hh : HolderBound (fderiv ℝ (convolution K r)) α (H*D))
    (hkernel : ∀ h : E, ∀ n : ℕ, (∫ z, ‖K (z+h)-K z‖ ∂dq) ≤ C * (scale n + n*‖h‖))
    {n : ℕ} (hn : D * scale n ^ α ≤ R) (x : E) (hC : 0 ≤ C) :
    ‖fderiv ℝ (convolution K r) x‖ ≤ C * R * (1+n) + H * R := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · positivity
  intro v hv
  have hd : Differentiable ℝ (convolution K r) :=
    fun y => (convolution_hasFDeriv hg hp hc y).differentiableAt
  have hm (u : ℝ) (hu : u ∈ Icc 0 (scale n)) :
      ‖fderiv ℝ (convolution K r) (x+u • v) v - fderiv ℝ (convolution K r) x v‖ ≤ H*R := by
    have hv' : td (x+u • v) x ≤ scale n := by
      refine (td_le_norm_sub _ _).trans ?_
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hu.1,hv,mul_one]
      exact hu.2
    rw [← sub_apply]
    refine ((ContinuousLinearMap.le_of_opNorm_le _ (hh _ _) v)).trans ?_
    rw [hv,mul_one]
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (td_nonneg _ _) hv' hα.le)
      (mul_nonneg hH hD)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn hH
  have hstep := (convolution_delta hg hp hc.continuous hb x (scale n • v)).trans
    (mul_le_mul_of_nonneg_left (hkernel _ n) hR)
  rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le,hv,mul_one] at hstep
  apply (mul_le_mul_iff_right₀ (scale_pos n)).mp
  refine (direction_by_step (scale_pos n) x v hd hm).trans ?_
  exact (add_le_add hstep le_rfl).trans_eq (by ring)

theorem tidal_holder (hg : IsGreen Γ K) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : Potential, Periodic3 r → ContDiff ℝ ∞ r →
      ∀ R D L : ℝ, 0 ≤ R → 0 ≤ D → 0 ≤ L →
      (∀ z, ‖r z‖ ≤ R) → HolderBound r α D → D ≤ R * exp L →
      HolderBound (fderiv ℝ (convolution K r)) α (B*D) ∧
      ∀ x, ‖fderiv ℝ (convolution K r) x‖ ≤ B * R * (1+L) := by
  obtain ⟨M,hM,hd⟩ := convolution_second hg hα
  obtain ⟨C,hC,hk⟩ := kernel_translation hg
  let H := (2+2*stepFactor α)*M
  let G := (2+(log 2)⁻¹) / α
  have hH : 0 < H := mul_pos (add_pos zero_lt_two (mul_pos zero_lt_two (stepFactor_pos hα.1))) hM
  have hG : 0 < G := div_pos (add_pos zero_lt_two (inv_pos.mpr (log_pos one_lt_two))) hα.1
  refine ⟨C*G+H,by positivity,?_⟩
  intro r hp hc R D L hR hD hL hb hh hex
  have hdiff : Differentiable ℝ (convolution K r) :=
    fun y => (convolution_hasFDeriv hg hp hc y).differentiableAt
  have hhold : HolderBound (fderiv ℝ (convolution K r)) α (H*D) := by
    rw [show H*D = (2+2*stepFactor α)*(M*D) by unfold H; ring]
    exact holder_of_second hdiff (convolution_periodic hp) hα.1 (mul_nonneg hM.le hD)
      (hd r hp hc.continuous D hD hh)
  constructor
  · intro p q
    exact (hhold p q).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hC.le hG.le)) hD) (rpow_nonneg (td_nonneg _ _) _))
  intro x
  obtain ⟨n,hn,hn'⟩ := holder_scale hα hR hL hex
  refine (tidal_holder_step hg hp hc hα.1 hR hD hH.le hb hhold hk hn x hC.le).trans ?_
  have h₂ : H * R ≤ H * R * (1+L) :=
    le_mul_of_one_le_right (mul_nonneg hH.le hR) (le_add_of_nonneg_right hL)
  exact (add_le_add (mul_le_mul_of_nonneg_left hn' (mul_nonneg hC.le hR)) h₂).trans_eq
    (by unfold G; ring)

end ColdSheet.Three.Density
