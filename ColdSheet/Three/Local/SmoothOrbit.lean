/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Orbit
import ColdSheet.Three.Local.LiftDerivative

/-! Iterate the generator of translations on smooth periodic fields. -/
noncomputable section
open Set Filter ColdSheet.Three.Kernel
open scoped Topology ContDiff
namespace ColdSheet.Three.Local

variable {α : ℝ}

def directional (u : Jet α) (i : Fin 3) : Field := fun x => fderiv ℝ (val u) x (frame i)

theorem directional_smooth {u : Jet α} (hs : ContDiff ℝ ∞ (val u)) (i : Fin 3) :
    ContDiff ℝ ∞ (directional u i) :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem directional_periodic (u : Jet α) (i : Fin 3) : Periodic3 (directional u i) := by
  intro x y h
  rw [directional,directional,(val_periodic u).derivative x y h]

def orbitD (w : Fin 3 → Jet α) (q : E) : E →L[ℝ] Jet α :=
  ∑ i, (EuclideanSpace.proj i : E →L[ℝ] ℝ).smulRight (translate q (w i))

theorem orbitD_eval (u : Jet α) (w : Fin 3 → Jet α) (hw : ∀ i, val (w i) = directional u i)
    (q p : E) : (eval p).comp (orbitD w q) = fderiv ℝ (val u) (p+q) := by
  ext1 h
  rw [ContinuousLinearMap.comp_apply,orbitD,sum_apply,map_sum]
  have hr : ∑ i, h i • frame i = h := frame.sum_repr h
  calc
    _ = ∑ i, h i • fderiv ℝ (val u) (p+q) (frame i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.smulRight_apply, map_smul]
      change h i • val (w i) (p+q) = _
      rw [hw]
      rfl
    _ = _ := by
      have he := congrArg (fderiv ℝ (val u) (p+q)) hr
      simpa only [map_sum,map_smul] using he

theorem smooth_orbit_nat (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) {u : Jet α}
    (hs : ContDiff ℝ ∞ (val u)) : ContDiff ℝ n (fun q => translate q u) := by
  induction n generalizing u with
  | zero => exact contDiff_zero.mpr (orbit_continuous hα hs)
  | succ n ih =>
    choose w hw using fun i => mem_jet hα (directional_periodic u i) (directional_smooth hs i)
    have hc (i) : ContDiff ℝ n (fun q => translate q (w i)) :=
      ih (by rw [hw]; exact directional_smooth hs i)
    have hd : ContDiff ℝ n (orbitD w) := ContDiff.sum (s := Finset.univ)
      (f := fun i q => (EuclideanSpace.proj i : E →L[ℝ] ℝ).smulRight (translate q (w i)))
      fun i _ => contDiff_const.smulRight (hc i)
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨orbitD w,hd,?_⟩
    apply lift_derivative (eval (α := α)) (fun _ _ h => ext_val h) hd.continuous
    intro q p
    rw [orbitD_eval u w hw]
    exact (hasFDerivAt_comp_add_left p).mpr ((hs.differentiable (by simp) _).hasFDerivAt)

theorem smooth_orbit (hα : α ∈ Ioo (0:ℝ) 1) {u : Jet α} (hs : ContDiff ℝ ∞ (val u)) :
    ContDiff ℝ ∞ (fun q => translate q u) :=
  contDiff_infty.mpr fun n => smooth_orbit_nat hα n hs

end ColdSheet.Three.Local
