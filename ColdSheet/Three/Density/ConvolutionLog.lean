/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.KernelShift
import ColdSheet.Three.Density.Dyadic
import ColdSheet.Three.Before.Convolution

/-! # The logarithmic force derivative estimate without a singular integral

Use a step at scale 2⁻ⁿ to test the derivative in one direction. Translating
the kernel bounds both the step and the modulus of the derivative inside
the step. Choose n so the modulus term costs at most the sup bound. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {Γ r : Potential} {K : Field} {C R L : ℝ} {n : ℕ}

lemma integral_add_vector {f : Field} (hp : Periodic3 f) (hm : Measurable f) (a : E) :
    (∫ x, f (x+a) ∂dq) = ∫ x, f x ∂dq := by
  have ht : Measurable (fun x => f (x+a)) := hm.comp (measurable_id.add measurable_const)
  rw [dq,integral_map measurable_rep.aemeasurable ht.aestronglyMeasurable,
    integral_map measurable_rep.aemeasurable hm.aestronglyMeasurable]
  change (∫ q : Torus, f (rep q+a)) = ∫ q : Torus, f (rep q)
  rw [← integral_add_right_eq_self (fun q : Torus => f (rep q)) (proj a)]
  exact integral_congr_ae (Eventually.of_forall fun q => hp _ _ (by rw [proj_add,proj_rep,proj_rep]))

lemma convolution_delta (hg : IsGreen Γ K) (hp : Periodic3 r) (hc : Continuous r)
    (hb : ∀ z, ‖r z‖ ≤ R) (x h : E) :
    ‖convolution K r (x+h) - convolution K r x‖ ≤ R * (∫ z, ‖K (z+h) - K z‖ ∂dq) := by
  let f := fun z => r (x+h-z) • K z
  have hfp : Periodic3 f := by
    intro p q he
    simp only [f,hp (x+h-p) (x+h-q) (by rw [proj_sub,proj_sub,he]),hg.2.1 p q he]
  have hfm : Measurable f :=
    (hc.measurable.comp (measurable_const.sub measurable_id)).smul hg.measurable
  have h₁ := integrable_translate_dq hg.2.1 hg.2.2.2.1 h
  have hm : AEStronglyMeasurable (fun p => r (x-p)) dq :=
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hh : ∀ᵐ p ∂dq, ‖r (x-p)‖ ≤ R := Eventually.of_forall fun _ => hb _
  have hshift : convolution K r (x+h) = ∫ z, r (x-z) • K (z+h) ∂dq := by
    change (∫ z, f z ∂dq) = _
    rw [← integral_add_vector hfp hfm h]
    simp only [f,add_sub_add_right_eq_sub]
  have hi : Integrable (fun z => r (x-z) • K (z+h)) dq := h₁.bdd_smul R hm hh
  have hi' : Integrable (fun z => r (x-z) • K z) dq := hg.2.2.2.1.bdd_smul R hm hh
  rw [hshift,convolution,← integral_sub hi hi',
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((h₁.sub hg.2.2.2.1).norm).const_mul R) ?_
  exact Eventually.of_forall fun z => by
    rw [← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

lemma convolution_direction (hg : IsGreen Γ K) (hp : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (x v : E) :
    fderiv ℝ (convolution K r) x v = convolution K (fun z => fderiv ℝ r z v) x := by
  let ev : Mat →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  rw [(convolution_hasFDeriv hg hp hc x).fderiv]
  exact (ev.integral_comp_comm (derivativeKernel_integrable hg hp hc x)).symm

lemma direction_by_step {g : Field} {s M : ℝ} (hs : 0 < s) (x v : E)
    (hg : Differentiable ℝ g)
    (hmod : ∀ u ∈ Icc (0:ℝ) s, ‖fderiv ℝ g (x + u • v) v - fderiv ℝ g x v‖ ≤ M) :
    s * ‖fderiv ℝ g x v‖ ≤ ‖g (x+s • v) - g x‖ + M*s := by
  let f := fun u : ℝ => g (x+u • v) - u • fderiv ℝ g x v
  have hd (u : ℝ) : HasDerivAt f (fderiv ℝ g (x + u • v) v - fderiv ℝ g x v) u := by
    have h : HasDerivAt (fun a : ℝ => x + a • v) v u := by
      simpa only [one_smul] using ((hasDerivAt_id' u).smul_const v).const_add x
    exact (((hg _).hasFDerivAt.comp_hasDerivAt u h).sub
      ((hasDerivAt_id' u).smul_const (fderiv ℝ g x v))).congr_deriv (by rw [one_smul])
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ => (hd u).hasDerivWithinAt) (fun u hu => hmod _ (Ico_subset_Icc_self hu))
    s (right_mem_Icc.mpr hs.le)
  rw [sub_zero] at hh
  have he : f s - f 0 = (g (x+s • v)-g x) - s • fderiv ℝ g x v := by
    simp only [f,zero_smul,add_zero,sub_zero,sub_right_comm]
  rw [he,norm_sub_rev] at hh
  have h := (norm_sub_norm_le _ _).trans hh
  rw [norm_smul,Real.norm_of_nonneg hs.le] at h
  exact (sub_le_iff_le_add'.mp h)

theorem tidal_dyadic (hg : IsGreen Γ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : Potential, Periodic3 r → ContDiff ℝ ∞ r →
      ∀ R L : ℝ, (∀ z, ‖r z‖ ≤ R) → (∀ z, ‖fderiv ℝ r z‖ ≤ L) →
      ∀ n : ℕ, L * scale n ≤ R → ∀ x, ‖fderiv ℝ (convolution K r) x‖ ≤ C * R * (1+n) := by
  obtain ⟨C,hC,hbound⟩ := kernel_translation hg
  refine ⟨2*C,by positivity,?_⟩
  intro r hp hc R L hR hL n hscale x
  have hR' := (norm_nonneg _).trans (hR 0)
  have hL' := (norm_nonneg _).trans (hL 0)
  have hkernel (h : E) (hh : ‖h‖ ≤ scale n) :
      (∫ z, ‖K (z+h) - K z‖ ∂dq) ≤ C * (1+n) * scale n := by
    refine (hbound h n).trans ?_
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n))) hC.le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · positivity
  intro v hv
  have hv' (u : ℝ) (hu : u ∈ Icc 0 (scale n)) : ‖u • v‖ ≤ scale n := by
    rw [norm_smul,Real.norm_of_nonneg hu.1,hv,mul_one]; exact hu.2
  have hd : Differentiable ℝ (convolution K r) :=
    fun y => (convolution_hasFDeriv hg hp hc y).differentiableAt
  have hm (u : ℝ) (hu : u ∈ Icc 0 (scale n)) :
      ‖fderiv ℝ (convolution K r) (x+u • v) v - fderiv ℝ (convolution K r) x v‖ ≤
        L * (C * (1+n) * scale n) := by
    rw [convolution_direction hg hp hc,convolution_direction hg hp hc]
    have hp' : Periodic3 (fun z => fderiv ℝ r z v) :=
      fun p q he => congrArg (fun l : E →L[ℝ] ℝ => l v) (hp.derivative p q he)
    have hc' := (hc.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
    have hL'' (z) : ‖fderiv ℝ r z v‖ ≤ L := by
      simpa only [hv,mul_one] using (fderiv ℝ r z).le_of_opNorm_le (hL z) v
    exact (convolution_delta hg hp' hc' hL'' _ _).trans
      (mul_le_mul_of_nonneg_left (hkernel _ (hv' _ hu)) hL')
  apply (mul_le_mul_iff_right₀ (scale_pos n)).mp
  refine (direction_by_step (scale_pos n) x v hd hm).trans ?_
  have hstep := (convolution_delta hg hp hc.continuous hR x (scale n • v)).trans
    (mul_le_mul_of_nonneg_left (hkernel _ (hv' _ (right_mem_Icc.mpr (scale_pos n).le))) hR')
  have hb := mul_le_mul_of_nonneg_right hscale
    (show 0 ≤ C * (1+n) * scale n from mul_nonneg (by positivity) (scale_pos _).le)
  linarith only [hstep,hb]

end ColdSheet.Three.Density
