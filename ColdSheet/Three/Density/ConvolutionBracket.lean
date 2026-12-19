/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Commutator
import ColdSheet.Three.Density.ConvolutionSecond
import ColdSheet.Three.Before.Spatial

/-! # The Hölder commutator for a smooth scalar multiplier -/
noncomputable section
open Set Filter Real MeasureTheory ColdSheet.Three.Geometry
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {Γ r f : Potential} {K : Field} {α D U R : ℝ}

lemma integrable_osc (hg : IsGreen Γ K) (hp : Periodic3 r) (hc : Continuous r) (x h : E) :
    Integrable (fun z => (r (x-z) - r x) • secondDiff K z h) dq := by
  have hi (k : E) := (subtract_constant hg hp hc x k).1
  have h0 := (hi 0).smul (2:ℝ)
  simp only [add_zero] at h0
  simp only [secondDiff,smul_sub,smul_add,smul_comm (r _ - _),show ∀ z : E, z-h = z + -h by intro z; rw [sub_eq_add_neg]]
  exact ((hi h).add (hi (-h))).sub h0

theorem second_product (hg : IsGreen Γ K) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r f : Potential, Periodic3 r → Continuous r →
      Periodic3 f → Continuous f → ∀ R D : ℝ, 0 ≤ R → 0 ≤ D →
      (∀ z, ‖r z‖ ≤ R) → HolderBound f α D → ∀ x h,
      ‖secondDiff (convolution K (r*f)) x h - f x • secondDiff (convolution K r) x h‖ ≤
        C * R * D * ‖h‖ * ‖h‖^α := by
  obtain ⟨C,hC,hk⟩ := weighted_kernel hg hα
  refine ⟨C,hC,?_⟩
  intro r f hp hc hfp hfc R D hR hD hb hf x h
  have hp' : Periodic3 (r*f) := fun a b he => congrArg₂ (·*·) (hp _ _ he) (hfp _ _ he)
  have hc' : Continuous (r*f) := hc.mul hfc
  have hi : Integrable (fun z => f x • ((r (x-z) - r x) • secondDiff K z h)) dq :=
    (integrable_osc hg hp hc x h).smul (f x)
  rw [convolution_second_identity hg hp' hc',convolution_second_identity hg hp hc,
    ← integral_smul,← integral_sub (integrable_osc hg hp' hc' x h) hi]
  refine (norm_integral_le_of_norm_le ((weighted_integrable hg hα.1.le h).const_mul (R*D))
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [Pi.mul_apply,Pi.mul_apply,smul_smul,← sub_smul,
      show r (x-z) * f (x-z) - r x * f x - f x * (r (x-z) - r x) =
        r (x-z) * (f (x-z) - f x) by ring,norm_smul,norm_mul,← mul_assoc, mul_assoc R]
    have he : td (x-z) x = td z 0 := by
      rw [td_comm,← norm_wrap,← norm_wrap,sub_sub_cancel,sub_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hb _) ((hf _ _).trans_eq (by rw [he]))
      (norm_nonneg _) hR) (norm_nonneg _)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hk h) (mul_nonneg hR hD)).trans_eq (by ring)

theorem convolution_bracket (hg : IsGreen Γ K) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r f : Potential, Periodic3 r → ContDiff ℝ ∞ r →
      Periodic3 f → ContDiff ℝ ∞ f → ∀ R U D : ℝ, 0 ≤ R → 0 ≤ U → 0 ≤ D →
      (∀ z, ‖r z‖ ≤ R) → (∀ z, ‖fderiv ℝ (convolution K r) z‖ ≤ U) →
      HolderBound f α D →
      HolderBound (bracket (convolution K (r*f)) (convolution K r) f) α (C * (R+U) * D) := by
  obtain ⟨B,hB,he⟩ := second_product hg hα
  have hs := stepFactor_pos hα.1
  refine ⟨6*(B+2)*stepFactor α+1,by positivity,?_⟩
  intro r f hp hc hfp hfc R U D hR hU hD hb hu hf x y
  have hp' : Periodic3 (r*f) := fun a b he => congrArg₂ (·*·) (hp _ _ he) (hfp _ _ he)
  have hc' : ContDiff ℝ ∞ (r*f) := hc.mul hfc
  have h₁ : Differentiable ℝ (convolution K (r*f)) :=
    fun z => (convolution_hasFDeriv hg hp' hc' z).differentiableAt
  have h₂ : Differentiable ℝ (convolution K r) :=
    fun z => (convolution_hasFDeriv hg hp hc z).differentiableAt
  have h := holder_bracket h₁ h₂ (convolution_periodic hp') (convolution_periodic hp) hfp hα
    (by positivity) hD hU hf hu (he r f hp hc.continuous hfp hfc.continuous R D hR hD hb hf)
  refine (h x y).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (td_nonneg _ _) α))
  have h₃ : 0 ≤ 6*B*stepFactor α*U*D + 12*stepFactor α*R*D + R*D := by positivity
  linarith only [h₃]

end ColdSheet.Three.Density
