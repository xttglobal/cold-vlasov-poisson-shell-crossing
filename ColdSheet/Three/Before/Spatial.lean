/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Tidal

/-! # A potential for the Eulerian force -/
noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
namespace ColdSheet.Three
variable {Γ r : Potential} {K : Field}

def spatialPotential (Γ r : Potential) : Potential := fun x => ∫ z, Γ z * r (x-z) ∂dq

lemma spatialPotential_periodic (hr : Periodic3 r) : Periodic3 (spatialPotential Γ r) := by
  intro x y h
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact congrArg (Γ z * ·) (hr _ _ (by rw [proj_sub,proj_sub,h]))

lemma convolution_periodic (hr : Periodic3 r) : Periodic3 (convolution K r) := by
  intro x y h
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact congrArg (· • K z) (hr _ _ (by rw [proj_sub,proj_sub,h]))

lemma spatialPotential_hasFDeriv (hg : IsGreen Γ K) (hr : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (x : E) :
    HasFDerivAt (spatialPotential Γ r) (∫ z, Γ z • fderiv ℝ r (x-z) ∂dq) x ∧
    Integrable (fun z => Γ z • fderiv ℝ r (x-z)) dq := by
  have cd := hc.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := hr.derivative.bounded cd
  have hmul (y : E) : Integrable (fun z => Γ z * r (y-z)) dq := by
    obtain ⟨B,hB⟩ := hr.bounded hc.continuous
    have hm : Continuous (fun z => r (y-z)) := hc.continuous.comp (continuous_const.sub continuous_id)
    exact hg.2.2.1.mul_bdd hm.aestronglyMeasurable (Eventually.of_forall fun _ => hB _)
  have hi : Integrable (fun z => Γ z • fderiv ℝ r (x-z)) dq :=
    hg.2.2.1.smul_bdd C (cd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => hC _)
  refine ⟨?_,hi⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => Γ z * r (y-z)) (F' := fun y z => Γ z • fderiv ℝ r (y-z)) (μ := dq)
    (bound := fun z => ‖Γ z‖ * C) univ_mem
    (Eventually.of_forall fun y => (hmul y).aestronglyMeasurable) (hmul x)
    hi.aestronglyMeasurable ?_ (hg.2.2.1.norm.mul_const C) ?_
  · refine Eventually.of_forall fun z y _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · refine Eventually.of_forall fun z y _ => ?_
    exact ((hasFDerivAt_comp_sub z).mpr ((hc.differentiable (by simp) (y-z)).hasFDerivAt)).const_smul (Γ z)

lemma spatialPotential_entry (hg : IsGreen Γ K) (hr : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (x : E) (i : Fin 3) :
    fderiv ℝ (spatialPotential Γ r) x (axes i) = -(convolution K r x i) := by
  let ψ := fun z => r (x-z)
  have hp : Periodic3 ψ := fun a b h => hr _ _ (by rw [proj_sub,proj_sub,h])
  have hψ : ContDiff ℝ ∞ ψ := hc.comp (contDiff_const.sub contDiff_id)
  have hd (z : E) : fderiv ℝ ψ z (axes i) = -(fderiv ℝ r (x-z) (axes i)) := by
    have h := (hc.differentiable (by simp) (x-z)).hasFDerivAt.comp
      (f := fun w => x-w) z ((hasFDerivAt_id z).const_sub x)
    have he : fderiv ℝ ψ z = _ := h.fderiv
    rw [he,ContinuousLinearMap.comp_apply]
    exact map_neg _ _
  let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  obtain ⟨C,hC⟩ := hp.bounded hψ.continuous
  have hi : Integrable (fun z => ψ z • K z) dq :=
    hg.2.2.2.1.bdd_smul C hψ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  obtain ⟨hf,hi'⟩ := spatialPotential_hasFDeriv hg hr hc x
  change _ = -p (∫ z, ψ z • K z ∂dq)
  rw [hf.fderiv, ContinuousLinearMap.integral_apply hi', ← p.integral_comp_comm hi]
  have h := hg.ibp hp hψ i
  simp only [hd,mul_neg,integral_neg] at h
  have he (z : E) : p (ψ z • K z) = K z i * ψ z := by
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  simp only [he,h,neg_neg,smul_apply,smul_eq_mul]

theorem spatialPotential_gradient (hg : IsGreen Γ K) (hr : Periodic3 r) (hc : ContDiff ℝ ∞ r)
    (x : E) : gradient (spatialPotential Γ r) x = -convolution K r x := by
  ext i
  rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
  exact spatialPotential_entry hg hr hc x i

end ColdSheet.Three
