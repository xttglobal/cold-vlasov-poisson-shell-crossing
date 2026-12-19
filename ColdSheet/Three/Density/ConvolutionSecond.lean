/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.WeightedKernel
import ColdSheet.Three.Density.ConvolutionLog

/-! # The density oscillation in the second difference of the force

Translate K inside the integral before taking the differences. The
constant density contributes the same vector for every translation. -/

noncomputable section
open MeasureTheory Set Filter Real ColdSheet.Three.Geometry
namespace ColdSheet.Three.Density

variable {Γ r : Potential} {K : Field} {α D : ℝ}

lemma subtract_constant (hg : IsGreen Γ K) (hp : Periodic3 r) (hc : Continuous r) (x k : E) :
    Integrable (fun z => (r (x-z) - r x) • K (z+k)) dq ∧
      (∫ z, (r (x-z) - r x) • K (z+k) ∂dq) =
        convolution K r (x+k) - r x • (∫ z, K z ∂dq) := by
  let f := fun z => r (x+k-z) • K z
  have hfp : Periodic3 f := by
    intro p q he
    simp only [f,hp (x+k-p) (x+k-q) (by rw [proj_sub,proj_sub,he]),hg.2.1 p q he]
  have hfm : Measurable f :=
    (hc.measurable.comp (measurable_const.sub measurable_id)).smul hg.measurable
  obtain ⟨M,hM⟩ := hp.bounded hc
  have hi := integrable_translate_dq hg.2.1 hg.2.2.2.1 k
  have hm : AEStronglyMeasurable (fun p => r (x-p)) dq :=
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have h₁ : Integrable (fun z => r (x-z) • K (z+k)) dq :=
    hi.bdd_smul M hm (Eventually.of_forall fun _ => hM _)
  have h₂ : Integrable (fun z => r x • K (z+k)) dq := hi.smul (r x)
  simp only [sub_smul]
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub h₁ h₂,integral_smul,integral_add_vector hg.2.1 hg.measurable k]
  change _ = (∫ z, f z ∂dq) - _
  rw [← integral_add_vector hfp hfm k]
  simp only [f,add_sub_add_right_eq_sub]

lemma convolution_second_identity (hg : IsGreen Γ K) (hp : Periodic3 r) (hc : Continuous r)
    (x h : E) : secondDiff (convolution K r) x h =
      ∫ z, (r (x-z) - r x) • secondDiff K z h ∂dq := by
  let f := fun k z => (r (x-z) - r x) • K (z+k)
  have hi (k : E) : Integrable (f k) dq := (subtract_constant hg hp hc x k).1
  have he (k : E) : (∫ z, f k z ∂dq) = convolution K r (x+k) - r x • (∫ z, K z ∂dq) :=
    (subtract_constant hg hp hc x k).2
  have hp' : Integrable (fun z => f h z + f (-h) z) dq := (hi h).add (hi (-h))
  have h0 : Integrable (fun z => (2:ℝ) • f 0 z) dq := (hi 0).smul (2:ℝ)
  have he' (z : E) : (r (x-z) - r x) • secondDiff K z h =
      f h z + f (-h) z - (2:ℝ) • f 0 z := by
    simp only [f,secondDiff,smul_neg,smul_add,sub_eq_add_neg,add_zero,two_smul]
  simp_rw [he']
  rw [integral_sub hp' h0,integral_add (hi h) (hi (-h)),integral_smul,he,he,he,secondDiff,
    add_zero,← sub_eq_add_neg,two_smul,two_smul]
  abel

theorem convolution_second (hg : IsGreen Γ K) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : Potential, Periodic3 r → Continuous r →
      ∀ D : ℝ, 0 ≤ D → HolderBound r α D →
      ∀ x h, ‖secondDiff (convolution K r) x h‖ ≤ C * D * ‖h‖ * ‖h‖^α := by
  obtain ⟨C,hC,hb⟩ := weighted_kernel hg hα
  refine ⟨C,hC,?_⟩
  intro r hp hc D hD hh x h
  rw [convolution_second_identity hg hp hc]
  refine (norm_integral_le_of_norm_le ((weighted_integrable hg hα.1.le h).const_mul D)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [norm_smul,← mul_assoc]
    have he : td (x-z) x = td z 0 := by
      rw [td_comm,← norm_wrap,← norm_wrap,sub_sub_cancel,sub_zero]
    exact mul_le_mul_of_nonneg_right ((hh _ _).trans_eq (by rw [he])) (norm_nonneg _)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hb h) hD).trans_eq (by ring)

end ColdSheet.Three.Density
