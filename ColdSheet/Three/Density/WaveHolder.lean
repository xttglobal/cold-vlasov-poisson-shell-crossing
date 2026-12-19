/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.WaveTime
import ColdSheet.Three.Before.Quadrature

/-! # Frequency dependence of the initial Hölder bound -/
noncomputable section
open Set Real Filter
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {φ : Potential} {δ α w a : ℝ} {l : ℕ} {i : Fin 3}

lemma sine_derivative (i : Fin 3) (w a : ℝ) (p v : E) :
    fderiv ℝ (sinusoid i w a) p v =
      (a*w*cos (w*p i)*v i) • EuclideanSpace.single i (1:ℝ) := by
  have hp : HasFDerivAt (fun z : E => z i) (EuclideanSpace.proj i : E →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt
  have hd := (((hp.const_mul w).sin.const_mul a).smul_const
    (EuclideanSpace.single i (1:ℝ))).fderiv
  unfold sinusoid
  rw [hd]
  change (a*(cos (w*p i)*(w*v i))) • EuclideanSpace.single i (1:ℝ) = _
  congr 1
  ring

lemma sine_derivative_lip (i : Fin 3) (hw : 0 ≤ w) (ha : 0 ≤ a) (p q : E) :
    ‖fderiv ℝ (sinusoid i w a) p - fderiv ℝ (sinusoid i w a) q‖ ≤
      a*w*w*‖p-q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply,sine_derivative,sine_derivative,← sub_smul,← sub_mul,← mul_sub,
    norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (mul_nonneg ha hw)]
  have hh := abs_cos_sub_cos_le (w*p i) (w*q i)
  rw [← mul_sub,abs_mul,abs_of_nonneg hw] at hh
  have hp : |p i - q i| ≤ ‖p-q‖ := PiLp.norm_apply_le (p-q) i
  have hv : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
  exact (mul_le_mul (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hp hw)) (mul_nonneg ha hw)) hv (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem initial_wave_holder (hφ : Datum φ) (i : Fin 3) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, 0 < l → Datum (wave φ i δ l) → ∀ α : ℝ, α ≤ 1 →
      HolderBound (fderiv ℝ (u₀ (wave φ i δ l))) α (B*l) := by
  obtain ⟨C,hC,hb⟩ := smooth_holder (gradient_periodic hφ.1.1).derivative
    ((gradient_smooth hφ.1.2.1).fderiv_right (m := ∞) (by simp))
  refine ⟨1+C+δ*(2*π)^3,by positivity,?_⟩
  intro l hl hw α hα p q
  have hp := (gradient_periodic hw.1.1).derivative
  obtain ⟨x,hx,hx'⟩ := Geometry.nearest p q
  rw [← hp _ _ hx]
  have he (y) : fderiv ℝ (u₀ (wave φ i δ l)) y =
      fderiv ℝ (u₀ φ) y + fderiv ℝ (sinusoid i (freq l) (amplitude δ l)) y := by
    have hs := gradient_difference hφ hw
    rw [wave_sub,mode_gradient] at hs
    rw [hs,fderiv_sub ((gradient_smooth hw.1.2.1).differentiable (by simp) y)
      ((gradient_smooth hφ.1.2.1).differentiable (by simp) y)]
    abel
  rw [he,he,add_sub_add_comm]
  obtain ⟨ha,_,hw'⟩ := amplitude_est hδ.le hl
  have hs := sine_derivative_lip i (mul_nonneg (Nat.cast_nonneg l) two_pi_pos.le) ha x q
  change _ ≤ amplitude δ l * freq l * freq l * ‖x-q‖ at hs
  rw [hw',hx'] at hs
  have hxt : td x q = td p q := by rw [td,td,hx]
  have h₁ := hb α hα x q
  rw [hxt] at h₁
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have ht := Real.self_le_rpow_of_le_one (td_nonneg p q) (td_le_one _ _) hα
  refine (norm_add_le _ _).trans ((add_le_add h₁ hs).trans ?_)
  have h₂ := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ δ * (2*π)^2 * freq l by unfold freq; positivity)
  have h₃ := mul_le_mul_of_nonneg_left hl' (mul_nonneg hC (rpow_nonneg (td_nonneg p q) α))
  unfold freq at *
  linarith only [h₂,h₃,mul_nonneg (Nat.cast_nonneg l) (rpow_nonneg (td_nonneg p q) α)]

end ColdSheet.Three.Density
