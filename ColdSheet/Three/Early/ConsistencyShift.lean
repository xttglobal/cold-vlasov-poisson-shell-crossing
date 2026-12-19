/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Compact
import ColdSheet.Three.Kernel.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Shift the observation point before differentiating the force
The two averages may be interchanged because a torus translate of the
integrable singular kernel has exactly the same L¹ norm. -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped ContDiff
namespace ColdSheet.Three.Early

variable {Γ χ r : Potential} {K Y : Field} {ε : ℝ}

lemma chi_integrable (hχ : Mollifier χ) : Integrable χ :=
  Integrable.of_integral_ne_zero (hχ.2.2.2.2.symm ▸ one_ne_zero)

private lemma shifted_integrable (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (x : E) (ε : ℝ) :
    Integrable (fun p : E × E => χ p.2 • K ((x-ε • p.2)-p.1)) (dq.prod volume) := by
  have hkp : Periodic3 (fun q => ‖K q‖) := fun p q hpq => congrArg norm (hg.2.1 p q hpq)
  have hm : Measurable (fun p : E × E => χ p.2 • K ((x-ε • p.2)-p.1)) :=
    (hχ.1.continuous.measurable.comp measurable_snd).smul
      (hg.measurable.comp (show Measurable (fun p : E × E => (x-ε • p.2)-p.1) by fun_prop))
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun z => (integrable_sub_dq hg.2.1 hg.2.2.2.1
    (x-ε • z)).smul (χ z)), ?_⟩
  simp_rw [norm_smul,integral_const_mul,integral_sub_dq hkp hg.measurable.norm]
  exact (chi_integrable hχ).norm.mul_const _

lemma shifted_average (hg : IsGreen Γ K) (hχ : Mollifier χ) (hr : Periodic3 r)
    (hrc : Continuous r) (x : E) (ε : ℝ) :
    (∫ y, r y • Kernel.avg K χ ε (x-y) ∂dq) = Kernel.avg (convolution K r) χ ε x := by
  let g := fun y z => r y • χ z • K ((x-ε • z)-y)
  have hi : Integrable (uncurry g) (dq.prod volume) := by
    obtain ⟨B,hB⟩ := hr.bounded hrc
    exact (shifted_integrable hg hχ x ε).bdd_smul B
      (hrc.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun _ => hB _)
  apply Eq.trans _ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change r y • Kernel.avg K χ ε (x-y) = ∫ z, g y z
    rw [Kernel.avg,← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      unfold g
      rw [sub_right_comm])
  · apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    let a := x-ε • z
    let f := fun y => r y • K (a-y)
    have hp : Periodic3 f := by
      intro p q hpq
      unfold f
      rw [hr p q hpq,hg.2.1 (a-p) (a-q) (by simp only [proj_sub,hpq])]
    have hm : Measurable f :=
      hrc.measurable.smul (hg.measurable.comp (measurable_const.sub measurable_id))
    have he : (∫ y, f y ∂dq) = convolution K r a := by
      rw [← integral_sub_dq hp hm a]
      simp only [f,sub_sub_cancel,convolution]
    change (∫ y, g y z ∂dq) = χ z • convolution K r a
    rw [← he,← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun y => smul_comm _ _ _)

theorem force_average (hg : IsGreen Γ K) (hχ : Mollifier χ) (he : 0 < ε)
    (hl : Lift Y) (hc : ContDiff ℝ ∞ Y) (hj : ∀ q, 0 < jac Y q) :
    F (softened K χ ε) Y = Kernel.avg (convolution K (rho Y)) χ ε ∘ Y := by
  have hb := hl.bijective hc hj
  rw [Kernel.avg_pos he]
  funext q
  have hp : Periodic3 (fun y => Kernel.avg K χ ε (Y q-y)) :=
    fun p r h => Kernel.periodic_avg hg.2.1 χ ε _ _ (by rw [proj_sub,proj_sub,h])
  exact (integral_rho hl (hc.differentiable (by simp)) hb hj hp).trans
    (shifted_average hg hχ (hl.rho_periodic hb) (rho_smooth hc hj hb).continuous (Y q) ε)

end ColdSheet.Three.Early
