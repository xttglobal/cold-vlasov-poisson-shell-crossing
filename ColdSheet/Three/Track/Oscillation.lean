/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Rank
import ColdSheet.Three.Density.WaveHolder

/-! The leading oscillating matrices and their primitive in label space. -/
noncomputable section
open Set Real Filter
open scoped ContDiff
namespace ColdSheet.Three.Density.Track

def waveCos (i : Fin 3) (l : ℕ) (p : E) := cos (freq l * p i)

def model (i : Fin 3) (l : ℕ) (U : E → Mat) (W : Field) (p : E) :=
  perturb i (waveCos i l p) (U p) (W p)

def test (i : Fin 3) (l : ℕ) (U W : Field) (p : E) :=
  U p + ((freq l)⁻¹ * sin (freq l * p i)) • W p

variable {i : Fin 3} {l : ℕ} {M : ℝ}

lemma phase_translate (i : Fin 3) (l : ℕ) {x y : E} (h : proj x = proj y) :
    ∃ k : ℤ, freq l * x i = freq l * y i + (k:ℝ) * (2*π) := by
  have he : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
  rw [zsmul_eq_mul, mul_one] at hn
  refine ⟨(l:ℤ)*n,?_⟩
  rw [freq, Int.cast_mul, Int.cast_natCast, hn]
  ring

lemma model_periodic {U : E → Mat} {W : Field} (hu : Periodic3 U) (hw : Periodic3 W) :
    Periodic3 (model i l U W) := by
  intro x y h
  obtain ⟨k,hk⟩ := phase_translate i l h
  rw [model,model,hu _ _ h,hw _ _ h,waveCos,waveCos,hk,cos_add_int_mul_two_pi]

lemma test_periodic {U W : Field} (hu : Periodic3 U) (hw : Periodic3 W) :
    Periodic3 (test i l U W) := by
  intro x y h
  obtain ⟨k,hk⟩ := phase_translate i l h
  rw [test,test,hu _ _ h,hw _ _ h,hk,sin_add_int_mul_two_pi]

lemma test_smooth {U W : Field} (hu : ContDiff ℝ ∞ U) (hw : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (test i l U W) := by
  have h : ContDiff ℝ ∞ (fun q : E => q i) := (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
  exact hu.add ((contDiff_const.mul (contDiff_const.mul h).sin).smul hw)

lemma test_error {U W : Field} (hu : Differentiable ℝ U) (hw : Differentiable ℝ W)
    (hl : 0 < l) (p : E) (hM : ‖fderiv ℝ W p‖ ≤ M) :
    ‖fderiv ℝ (test i l U W) p - model i l (fderiv ℝ U) W p‖ ≤ M / l := by
  have h : HasFDerivAt (fun z : E => z i) (EuclideanSpace.proj i : E →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt
  have hd := ((hu p).hasFDerivAt.add
    ((((h.const_mul (freq l)).sin).const_mul (freq l)⁻¹).smul (hw p).hasFDerivAt)).fderiv
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hf : 0 < freq l := mul_pos hl' two_pi_pos
  have he : fderiv ℝ (test i l U W) p - model i l (fderiv ℝ U) W p =
      ((freq l)⁻¹ * sin (freq l * p i)) • fderiv ℝ W p := by
    unfold model
    change fderiv ℝ (U + (fun y : E => (freq l)⁻¹ * sin (freq l * y i)) • W) p - _ = _
    rw [hd]
    apply ContinuousLinearMap.ext
    intro v
    rw [sub_apply,add_apply,add_apply,ContinuousLinearMap.smulRight_apply,perturb_apply,
      smul_apply,smul_apply]
    have ha : (freq l)⁻¹ * (cos (freq l * p i) * (freq l * v i)) =
        waveCos i l p * v i := by unfold waveCos; field_simp
    change fderiv ℝ U p v + (_ + ((freq l)⁻¹ * (cos (freq l * p i) * (freq l * v i))) • W p) -
      _ = _
    rw [ha]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hf),div_eq_inv_mul]
  have hf' : (freq l)⁻¹ ≤ (l:ℝ)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le hl' (le_mul_of_one_le_right hl'.le
      (show 1 ≤ 2*π by linarith [two_le_pi]))
  exact mul_le_mul ((mul_le_of_le_one_right (inv_nonneg.mpr hf.le) (abs_sin_le_one _)).trans hf')
    hM (norm_nonneg _) (by positivity)

lemma model_norm {U : E → Mat} {W : Field} (i : Fin 3) (l : ℕ) (p : E) :
    ‖model i l U W p‖ ≤ ‖U p‖ + ‖W p‖ := perturb_norm (abs_cos_le_one _) _ _

lemma initial_model {δ : ℝ} {φ : Potential} (hφ : Datum φ) (hw : Datum (wave φ i δ l))
    (hδ : 0 < δ) (hl : 0 < l) (q : E) :
    fderiv ℝ (u₀ (wave φ i δ l)) q =
      perturb i (waveCos i l q) (fderiv ℝ (u₀ φ) q) ((δ*(2*π)^2) • axes i) := by
  have hs := gradient_difference hφ hw
  rw [wave_sub,mode_gradient] at hs
  have he : fderiv ℝ (u₀ (wave φ i δ l)) q =
      fderiv ℝ (u₀ φ) q + fderiv ℝ (sinusoid i (freq l) (amplitude δ l)) q := by
    rw [hs,fderiv_sub ((gradient_smooth hw.1.2.1).differentiable (by simp) q)
      ((gradient_smooth hφ.1.2.1).differentiable (by simp) q)]
    abel
  rw [he]
  apply ContinuousLinearMap.ext
  intro v
  rw [add_apply,sine_derivative,perturb_apply,smul_smul,(amplitude_est hδ.le hl).2.2,waveCos]
  rw [mul_assoc (δ * (2 * π)^2),mul_comm (δ * (2 * π)^2)]
  simp [axes]

end ColdSheet.Three.Density.Track
