/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach

/-! # A continuously varying left inverse on injective matrices -/
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace ColdSheet.Three.Geometry

section Inner
variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def dualOp : (G →L[ℝ] H) →L[ℝ] (H →L[ℝ] G) :=
  ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap

lemma gram_unit {L : G →L[ℝ] H} (hl : Function.Injective L) :
    IsUnit ((dualOp L).comp L) := by
  have hinj : Function.Injective ((dualOp L).comp L) :=
    (adjoint_comp_self_injective_iff L).mpr hl
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj, (LinearMap.injective_iff_surjective (f := ((dualOp L).comp L).toLinearMap)).mp hinj⟩

def solveInner (L : G →L[ℝ] H) : H →L[ℝ] G :=
  (Ring.inverse ((dualOp L).comp L)).comp (dualOp L)

lemma solveInner_apply {L : G →L[ℝ] H} (hl : Function.Injective L) (u : G) :
    solveInner L (L u) = u :=
  congrArg (fun A : G →L[ℝ] G => A u) (Ring.inverse_mul_cancel _ (gram_unit hl))

lemma solveInner_smooth {L : G →L[ℝ] H} (hl : Function.Injective L) :
    ContDiffAt ℝ 1 solveInner L := by
  have hi : ContDiffAt ℝ 1 Ring.inverse ((dualOp L).comp L) :=
    contDiffAt_ringInverse ℝ (gram_unit hl).unit
  have h : ContDiff ℝ 1 (fun D : G →L[ℝ] H => (dualOp D).comp D) :=
    dualOp.contDiff.clm_comp contDiff_id
  exact (hi.comp (f := fun D : G →L[ℝ] H => (dualOp D).comp D) L h.contDiffAt).clm_comp
    (dualOp (G := G) (H := H)).contDiff.contDiffAt
end Inner

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

abbrev Hilbert (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ G))

def inCoords (L : G →L[ℝ] H) : Hilbert G →L[ℝ] Hilbert H :=
  toEuclidean.toContinuousLinearMap.comp (L.comp toEuclidean.symm.toContinuousLinearMap)

lemma inCoords_inj {L : G →L[ℝ] H} (hl : Function.Injective L) :
    Function.Injective (inCoords L) :=
  toEuclidean.injective.comp (hl.comp toEuclidean.symm.injective)

def resolve (L : G →L[ℝ] H) : H →L[ℝ] G :=
  toEuclidean.symm.toContinuousLinearMap.comp
    ((solveInner (inCoords L)).comp toEuclidean.toContinuousLinearMap)

theorem resolve_apply {L : G →L[ℝ] H} (hl : Function.Injective L) (x : G) :
    resolve L (L x) = x := by
  have hh := solveInner_apply (inCoords_inj hl) (toEuclidean x)
  have he : inCoords L (toEuclidean x) = toEuclidean (L x) := by simp [inCoords]
  rw [he] at hh
  change toEuclidean.symm (solveInner (inCoords L) (toEuclidean (L x))) = x
  rw [hh, ContinuousLinearEquiv.symm_apply_apply]

theorem resolve_smooth {L : G →L[ℝ] H} (hl : Function.Injective L) :
    ContDiffAt ℝ 1 resolve L := by
  have hc : ContDiff ℝ 1 (inCoords (G := G) (H := H)) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hs := (solveInner_smooth (inCoords_inj hl)).comp L hc.contDiffAt
  exact contDiffAt_const.clm_comp (hs.clm_comp contDiffAt_const)

end ColdSheet.Three.Geometry
