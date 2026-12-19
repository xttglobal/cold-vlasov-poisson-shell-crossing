/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Potential
import ColdSheet.Three.Force
import ColdSheet.Three.Density.Translate

/-! # Passing a derivative to a smooth periodic density -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace ColdSheet.Three

def convolution (K : Field) (r : Potential) : Field := fun x => ∫ z, r (x-z) • K z ∂dq
def derivativeKernel (K : Field) (r : Potential) (x z : E) : Mat :=
  (fderiv ℝ r (x-z)).smulRight (K z)

variable {Γ r : Potential} {K : Field}

lemma derivativeKernel_measurable (hg : IsGreen Γ K) (hc : ContDiff ℝ ∞ r) (x : E) :
    Measurable (derivativeKernel K r x) := by
  have hd : Measurable (fun z => fderiv ℝ r (x-z)) :=
    (hc.continuous_fderiv (by simp)).measurable.comp (measurable_const.sub measurable_id)
  have hh : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1.smulRight p.2) :=
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp continuous_fst).clm_apply continuous_snd
  exact hh.measurable.comp (hd.prodMk hg.measurable)

lemma derivativeKernel_bdd (hr : Periodic3 r) (hc : ContDiff ℝ ∞ r) (K : Field) :
    ∃ C : ℝ, ∀ z x, ‖derivativeKernel K r x z‖ ≤ C * ‖K z‖ := by
  obtain ⟨C,hC⟩ := hr.derivative.bounded (hc.continuous_fderiv (by simp))
  exact ⟨C,fun z x => by
    rw [derivativeKernel,ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)⟩

lemma derivativeKernel_integrable (hg : IsGreen Γ K) (hr : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (x : E) : Integrable (derivativeKernel K r x) dq := by
  obtain ⟨C,hC⟩ := derivativeKernel_bdd hr hc K
  exact (hg.2.2.2.1.norm.const_mul C).mono'
    (derivativeKernel_measurable hg hc x).aestronglyMeasurable
    (Eventually.of_forall fun z => hC z x)

theorem convolution_hasFDeriv (hg : IsGreen Γ K) (hr : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (x : E) : HasFDerivAt (convolution K r) (∫ z, derivativeKernel K r x z ∂dq) x := by
  obtain ⟨C,hC⟩ := derivativeKernel_bdd hr hc K
  have hmul (y : E) : Integrable (fun z => r (y-z) • K z) dq := by
    obtain ⟨B,hB⟩ := hr.bounded hc.continuous
    have hm : Continuous (fun z => r (y-z)) := hc.continuous.comp (continuous_const.sub continuous_id)
    exact hg.2.2.2.1.bdd_smul B hm.aestronglyMeasurable (Eventually.of_forall fun _ => hB _)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => r (y-z) • K z) (F' := derivativeKernel K r) (μ := dq)
    (bound := fun z => C * ‖K z‖) univ_mem
    (Eventually.of_forall fun y => (hmul y).aestronglyMeasurable) (hmul x)
    (derivativeKernel_measurable hg hc x).aestronglyMeasurable
    (Eventually.of_forall fun z y _ => hC z y) (hg.2.2.2.1.norm.const_mul C) ?_
  refine Eventually.of_forall fun z y _ => ?_
  exact ((hasFDerivAt_comp_sub z).mpr ((hc.differentiable (by simp) (y-z)).hasFDerivAt)).smul_const _

lemma derivativeKernel_entry (hg : IsGreen Γ K) (hr : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (x : E) (i j : Fin 3) :
    Integrable (fun z => K z i * fderiv ℝ r (x-z) (axes j)) dq ∧
    coords (fderiv ℝ (convolution K r) x) i j =
      ∫ z, K z i * fderiv ℝ r (x-z) (axes j) ∂dq := by
  let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  let L := p.comp (ContinuousLinearMap.apply ℝ E (axes j))
  have he : (fun z => K z i * fderiv ℝ r (x-z) (axes j)) =
      fun z => L (derivativeKernel K r x z) := by
    funext z
    rw [mul_comm]
    rfl
  rw [he, coords_apply, (convolution_hasFDeriv hg hr hc x).fderiv]
  have hi := derivativeKernel_integrable hg hr hc x
  exact ⟨L.integrable_comp hi,(L.integral_comp_comm hi).symm⟩

/-- The divergence of K convolved with a smooth density is its mean minus
its value at the observation point. -/
lemma convolution_trace (hg : IsGreen Γ K) (hr : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (x : E) : (coords (fderiv ℝ (convolution K r) x)).trace = (∫ q, r q ∂dq) - r x := by
  let ψ := fun z => r (x-z)
  have hψ : Periodic3 ψ := fun p q h => hr _ _ (by rw [proj_sub,proj_sub,h])
  have hψc : ContDiff ℝ ∞ ψ := hc.comp (contDiff_const.sub contDiff_id)
  have hh := hg.2.2.2.2.2.2.2.2.1 ψ hψ hψc
  have he (z : E) : inner ℝ (K z) (gradient ψ z) =
      -(∑ i, K z i * fderiv ℝ r (x-z) (axes i)) := by
    rw [real_inner_comm,inner_gradient_left]
    have hd := ((hc.differentiable (by simp) (x-z)).hasFDerivAt.comp (f := fun w => x-w) z
      ((hasFDerivAt_id z).const_sub x))
    have hf : fderiv ℝ ψ z = _ := hd.fderiv
    rw [hf, ContinuousLinearMap.comp_apply]
    change fderiv ℝ r (x-z) (-(K z)) = _
    rw [map_neg]
    have hk : (∑ i, K z i • axes i) = K z := axes.sum_repr _
    conv_lhs => rw [← hk, map_sum]
    simp only [map_smul,smul_eq_mul]
  simp_rw [he] at hh
  rw [integral_neg,integral_finsetSum _
    (fun i _ => (derivativeKernel_entry hg hr hc x i i).1)] at hh
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply,fun i => (derivativeKernel_entry hg hr hc x i i).2]
  have hmean : (∫ q, ψ q ∂dq) = ∫ q, r q ∂dq := by
    exact integral_sub_dq hr hc.continuous.measurable x
  rw [hmean,show ψ 0 = r x by simp [ψ]] at hh
  exact neg_injective (hh.trans (neg_sub _ _).symm)

end ColdSheet.Three
