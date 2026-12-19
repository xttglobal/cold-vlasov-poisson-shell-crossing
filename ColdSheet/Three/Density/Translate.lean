/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Torus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Integration of periodic translates on the chosen representatives -/
noncomputable section
open MeasureTheory Filter
namespace ColdSheet.Three

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem integral_sub_dq [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {f : E → G} (hp : Periodic3 f) (hm : Measurable f) (a : E) :
    (∫ x, f (a - x) ∂dq) = ∫ x, f x ∂dq := by
  have ht : Measurable (fun x => f (a - x)) := hm.comp (measurable_const.sub measurable_id)
  rw [dq, integral_map measurable_rep.aemeasurable ht.aestronglyMeasurable,
    integral_map measurable_rep.aemeasurable hm.aestronglyMeasurable]
  change (∫ q : Torus, f (a - rep q)) = ∫ q : Torus, f (rep q)
  rw [← integral_sub_left_eq_self (fun q : Torus => f (rep q)) volume (proj a)]
  refine integral_congr_ae (Eventually.of_forall fun q => hp _ _ ?_)
  rw [proj_sub, proj_rep, proj_rep]

theorem integral_add_dq_measurable {f : Potential} (hp : Periodic3 f) (hm : Measurable f)
    (a : E) : (∫ x, f (x + a) ∂dq) = ∫ x, f x ∂dq := by
  have ht : Measurable (fun x => f (x + a)) := hm.comp (measurable_id.add measurable_const)
  rw [dq, integral_map measurable_rep.aemeasurable ht.aestronglyMeasurable,
    integral_map measurable_rep.aemeasurable hm.aestronglyMeasurable]
  change (∫ q : Torus, f (rep q + a)) = ∫ q : Torus, f (rep q)
  rw [← integral_add_right_eq_self (fun q : Torus => f (rep q)) (proj a)]
  refine integral_congr_ae (Eventually.of_forall fun q => hp _ _ ?_)
  rw [proj_add, proj_rep, proj_rep]

omit [NormedSpace ℝ G] in
theorem integrable_translate_dq {f : E → G} (hp : Periodic3 f) (hi : Integrable f dq)
    (a : E) : Integrable (fun x => f (x + a)) dq := by
  have hr : Integrable (f ∘ rep) (volume : Measure Torus) := hi.comp_measurable measurable_rep
  have hπ : MeasurePreserving proj dq (volume : Measure Torus) :=
    ⟨continuous_proj.measurable, map_proj_dq⟩
  have h := hπ.integrable_comp_of_integrable
    ((measurePreserving_add_right volume (proj a)).integrable_comp_of_integrable hr)
  exact h.congr (Eventually.of_forall fun q => hp _ _ (by simp only [proj_rep, proj_add]))

theorem integrable_add_dq {f : Potential} (hp : Periodic3 f) (_hm : Measurable f)
    (hi : Integrable f dq) (a : E) : Integrable (fun x => f (x + a)) dq :=
  integrable_translate_dq hp hi a

omit [NormedSpace ℝ G] in
theorem integrable_sub_dq {f : E → G} (hp : Periodic3 f) (hi : Integrable f dq)
    (a : E) : Integrable (fun x => f (a - x)) dq := by
  have hr : Integrable (f ∘ rep) (volume : Measure Torus) := hi.comp_measurable measurable_rep
  have hπ : MeasurePreserving proj dq (volume : Measure Torus) :=
    ⟨continuous_proj.measurable, map_proj_dq⟩
  have h := hπ.integrable_comp_of_integrable (hr.comp_sub_left (proj a))
  exact h.congr (Eventually.of_forall fun q => hp _ _ (by simp only [proj_rep, proj_sub]))

end ColdSheet.Three
