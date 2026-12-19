/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Spatial

/-! # Energy of a gradient field as the pairing with its divergence -/
noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
namespace ColdSheet.Three

variable {P : Potential} {W : Field} {L : ℝ}

private lemma div_component (hp : Periodic3 P) (hd : Differentiable ℝ P)
    (hw : Periodic3 W) (hc : Differentiable ℝ W)
    (hgrad : ∀ x i, fderiv ℝ P x (axes i) = -W x i)
    (hL : ∀ x, ‖fderiv ℝ W x‖ ≤ L) (i : Fin 3) :
    let D := fun z => -(W z i)^2 + P z * (fderiv ℝ W z (axes i)) i
    Integrable D dq ∧ (∫ z, D z ∂dq) = 0 := by
  let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  let e := fun z => (fderiv ℝ W z (axes i)) i
  let D := fun z => -(W z i)^2 + P z * e z
  have he : Measurable e :=
    (p.comp (ContinuousLinearMap.apply ℝ E (axes i))).continuous.measurable.comp (measurable_fderiv ℝ W)
  have hwi : Continuous (fun z => W z i) := p.continuous.comp hc.continuous
  have hdi : Integrable e dq := by
    refine Integrable.of_bound he.aestronglyMeasurable (‖p‖ * (L * ‖axes i‖)) ?_
    exact Eventually.of_forall fun z => (p.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((fderiv ℝ W z).le_of_opNorm_le (hL z) _) (norm_nonneg _))
  obtain ⟨C,hC⟩ := hp.bounded hd.continuous
  have hm : Measurable D := (hwi.measurable.pow_const 2).neg.add (hd.continuous.measurable.mul he)
  have hi : Integrable D dq := (integrable_dq_cont (hwi.pow 2).neg).add
    (hdi.bdd_smul C hd.continuous.aestronglyMeasurable (Eventually.of_forall hC))
  refine ⟨hi,singular_derivative_zero (P := fun z => P z * W z i) (D := D) i ?_ ?_ hm hi ?_⟩
  · intro x y h
    dsimp only
    rw [hp _ _ h,hw _ _ h]
  · intro x y h
    dsimp only [D,e]
    rw [hp _ _ h,hw _ _ h,hw.derivative _ _ h]
  intro q t _
  let z := q + t • axes i
  have hv : HasDerivAt (fun s : ℝ => q + s • axes i) (axes i) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (axes i)).const_add q
  have hu := (hd _).hasFDerivAt.comp_hasDerivAt t hv
  have hv' := p.hasFDerivAt.comp_hasDerivAt t ((hc _).hasFDerivAt.comp_hasDerivAt t hv)
  refine (hu.mul hv').congr_deriv ?_
  change fderiv ℝ P z (axes i) * W z i + P z * e z = -(W z i)^2 + P z * e z
  rw [hgrad,neg_mul,sq]

/-- This integration by parts only needs bounded first derivatives. -/
theorem energy_div (hp : Periodic3 P) (hd : Differentiable ℝ P)
    (hw : Periodic3 W) (hc : Differentiable ℝ W)
    (hgrad : ∀ x i, fderiv ℝ P x (axes i) = -W x i)
    (hL : ∀ x, ‖fderiv ℝ W x‖ ≤ L)
    {r : Potential} (hr : Continuous r) (hdiv : ∀ x, (coords (fderiv ℝ W x)).trace = r x) :
    (∫ z, ‖W z‖ ^ 2 ∂dq) = ∫ z, P z * r z ∂dq := by
  let D := fun (i : Fin 3) z => -(W z i)^2 + P z * (fderiv ℝ W z (axes i)) i
  have h (i : Fin 3) : Integrable (D i) dq ∧ (∫ z, D i z ∂dq) = 0 :=
    div_component hp hd hw hc hgrad hL i
  have he (z : E) : (∑ i, D i z) = P z * r z - ‖W z‖ ^ 2 := by
    rw [← hdiv, Matrix.trace, EuclideanSpace.real_norm_sq_eq]
    simp only [D,Matrix.diag_apply,coords_apply,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      Finset.mul_sum,sub_eq_add_neg,add_comm]
  have hz : (∫ z, (∑ i, D i z) ∂dq) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (h i).1)]
    exact Finset.sum_eq_zero fun i _ => (h i).2
  simp_rw [he] at hz
  rw [integral_sub (f := fun z => P z * r z) (g := fun z => ‖W z‖ ^ 2) (integrable_dq_cont (hd.continuous.mul hr))
    (integrable_dq_cont (hc.continuous.norm.pow 2))] at hz
  exact (sub_eq_zero.mp hz).symm

end ColdSheet.Three
