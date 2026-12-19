/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Periodic
import ColdSheet.Three.Before.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # A smooth positive-Jacobian lift is a diffeomorphism

The displacement is bounded, so the lift is proper. The covering of the
Euclidean cover has an inverse obtained by lifting the identity. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ColdSheet.Three
variable {Y : Field}

lemma Lift.proper (hl : Lift Y) (hc : Continuous Y) : IsProperMap Y := by
  obtain ⟨C,hC⟩ := Periodic3.bounded hl (hc.sub continuous_id)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,?_⟩
  intro s hs
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : E → E) s)
  refine (isCompact_closedBall (0 : E) (R+C)).of_isClosed_subset
    (hs.isClosed.preimage hc) ?_
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖q‖ = ‖Y q - (Y q - q)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖Y q‖ + ‖Y q - q‖ := norm_sub_le _ _
    _ ≤ R+C := add_le_add (hR (Y q) hq) (hC q)

lemma equiv_derivative (hc : ContDiff ℝ ∞ Y)
    (hp : ∀ q, 0 < (fderiv ℝ Y q).toLinearMap.det) (q : E) :
    ∃ L : E ≃L[ℝ] E, HasFDerivAt Y (L : Mat) q := by
  have h : IsUnit (LinearMap.toMatrix axes.toBasis axes.toBasis
      (fderiv ℝ Y q).toLinearMap).det := by
    rw [LinearMap.det_toMatrix]
    exact isUnit_iff_ne_zero.mpr (hp q).ne'
  refine ⟨(LinearEquiv.ofIsUnitDet h).toContinuousLinearEquiv, ?_⟩
  exact (hc.differentiable (by simp) q).hasFDerivAt

lemma Lift.covering (hl : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hp : ∀ q, 0 < (fderiv ℝ Y q).toLinearMap.det) : IsCoveringMap Y := by
  have h := hl.proper hc.continuous
  have hloc : ∀ q, ∃ e : OpenPartialHomeomorph E E, q ∈ e.source ∧ (e : E → E) = Y := by
    intro q
    obtain ⟨L,hL⟩ := equiv_derivative hc hp q
    have hh := hc.contDiffAt.hasStrictFDerivAt' hL (by simp)
    exact ⟨hh.toOpenPartialHomeomorph Y, hh.mem_toOpenPartialHomeomorph_source, rfl⟩
  intro x
  have hdis := IsDiscrete.of_openPartialHomeomorph Y (subset_rfl : Y ⁻¹' {x} ⊆ Y ⁻¹' {x})
    (fun q _ => hloc q)
  exact h.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    ((h.isCompact_preimage isCompact_singleton).finite hdis) (fun q _ => hloc q)

theorem Lift.bijective (hl : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hp : ∀ q, 0 < (fderiv ℝ Y q).toLinearMap.det) : Function.Bijective Y := by
  have hcov := hl.covering hc hp
  obtain ⟨g,⟨hg0,hg⟩,_⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id E)
    (Y 0) 0 rfl
  have hr : Function.RightInverse g Y := fun x => congrFun hg x
  have he : (g ∘ Y) = id := hcov.eq_of_comp_eq (g.continuous.comp hc.continuous)
    continuous_id (funext fun x => hr (Y x)) 0 hg0
  exact ⟨(show Function.LeftInverse g Y from fun x => congrFun he x).injective,hr.surjective⟩

lemma smooth_inverse (hc : ContDiff ℝ ∞ Y)
    (hp : ∀ q, 0 < (fderiv ℝ Y q).toLinearMap.det) (hb : Function.Bijective Y) :
    ContDiff ℝ ∞ (Function.invFun Y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨q,rfl⟩ := hb.2 x
  obtain ⟨L,hL⟩ := equiv_derivative hc hp q
  have hg := hc.contDiffAt.to_localInverse hL (by simp)
  refine hg.congr_of_eventuallyEq ?_
  exact (hc.contDiffAt.hasStrictFDerivAt' hL (by simp)).localInverse_unique
    (Eventually.of_forall (Function.leftInverse_invFun hb.1))

lemma Lift.translate (hl : Lift Y) (x a : E) (ha : proj a = 0) : Y (x + a) = Y x + a := by
  have h : Y (x + a) - (x + a) = Y x - x := hl (x + a) x (by rw [proj_add,ha,add_zero])
  rw [sub_eq_iff_eq_add.mp h, ← add_assoc, sub_add_cancel]

lemma Lift.inv (hl : Lift Y) (hb : Function.Bijective Y) : Lift (Function.invFun Y) := by
  intro x y h
  have ht := hl.translate (Function.invFun Y x) (y - x) (by rw [proj_sub,h,sub_self])
  have hg := Function.rightInverse_invFun hb.2
  rw [hg x] at ht
  have he : Function.invFun Y y = Function.invFun Y x + (y-x) := by
    apply hb.1
    rw [hg y, ht, add_comm x, sub_add_cancel]
  change Function.invFun Y x - x = Function.invFun Y y - y
  rw [sub_eq_sub_iff_add_eq_add, he, add_assoc, sub_add_cancel]

end ColdSheet.Three
