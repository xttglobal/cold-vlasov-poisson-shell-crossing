/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Torus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

/-! # Translation and the integral of a periodic derivative

Differentiate a constant family of translated means. The bound for
differentiation is uniform on the cover by periodicity. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three

variable {G : Type*}

lemma Periodic3.shift {f : E → G} (hp : Periodic3 f) (a : E) :
    Periodic3 (fun x => f (x + a)) := by
  intro x y h
  apply hp
  rw [proj_add, proj_add, h]

variable [NormedAddCommGroup G]

lemma Periodic3.derivative [NormedSpace ℝ G] {f : E → G} (hp : Periodic3 f) :
    Periodic3 (fderiv ℝ f) := by
  intro x y h
  have he : (fun t => f (t + x)) = fun t => f (t + y) :=
    funext fun t => hp _ _ (by rw [proj_add, proj_add, h])
  have h' := congrArg (fun g => fderiv ℝ g (0 : E)) he
  simpa only [fderiv_comp_add_right, zero_add] using h'

lemma Periodic3.bounded {f : E → G} (hp : Periodic3 f) (hc : Continuous f) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_cube.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [hp x (rep (proj x)) (proj_rep _).symm]
  exact hC _ (rep_mem _)

lemma integrable_dq_cont {f : E → G} (hc : Continuous f) : Integrable f dq := by
  obtain ⟨C, hC⟩ := isCompact_cube.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C (ae_mem_cube.mono hC)

/-- Haar translation on the torus, expressed on the chosen representatives. -/
theorem integral_add_dq {f : Potential} (hp : Periodic3 f) (hc : Continuous f) (a : E) :
    (∫ x, f (x + a) ∂dq) = ∫ x, f x ∂dq := by
  have hca : Continuous (fun x => f (x + a)) := hc.comp (continuous_id.add continuous_const)
  rw [dq, integral_map measurable_rep.aemeasurable hca.aestronglyMeasurable,
    integral_map measurable_rep.aemeasurable hc.aestronglyMeasurable]
  change (∫ q : Torus, f (rep q + a)) = ∫ q : Torus, f (rep q)
  rw [← integral_add_right_eq_self (fun q : Torus => f (rep q)) (proj a)]
  refine integral_congr_ae (Eventually.of_forall fun q => hp _ _ ?_)
  rw [proj_add, proj_rep, proj_rep]

/-- The mean directional derivative vanishes. -/
theorem integral_direction_dq {f : Potential} (hp : Periodic3 f) (hc : ContDiff ℝ ∞ f)
    (v : E) : (∫ x, fderiv ℝ f x v ∂dq) = 0 := by
  let G : ℝ → E → ℝ := fun t x => f (x + t • v)
  let D : ℝ → E → ℝ := fun t x => fderiv ℝ f (x + t • v) v
  have hD : Continuous (fderiv ℝ f) := hc.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hp.derivative.bounded hD
  have hG (t : ℝ) : Continuous (G t) := hc.continuous.comp (continuous_id.add continuous_const)
  have hdiff (x : E) (t : ℝ) : HasDerivAt (fun s => G s x) (D t x) t := by
    have hv : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    exact ((hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hv)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := D) (μ := dq) (x₀ := (0 : ℝ)) (bound := fun _ => C * ‖v‖)
    univ_mem (Eventually.of_forall fun t => (hG t).aestronglyMeasurable)
    (integrable_dq_cont (hG 0))
    ((hD.comp (continuous_id.add continuous_const)).clm_apply continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun x t _ => (fderiv ℝ f (x + t • v)).le_of_opNorm_le (hC _) v)
    (integrable_const _) (Eventually.of_forall fun x t _ => hdiff x t)
  have he : (fun t => ∫ x, G t x ∂dq) = (fun _ : ℝ => ∫ x, f x ∂dq) :=
    funext fun t => integral_add_dq hp hc.continuous (t • v)
  rw [he] at h
  simpa only [D, zero_smul, add_zero] using h.2.unique (hasDerivAt_const _ _)

end ColdSheet.Three
