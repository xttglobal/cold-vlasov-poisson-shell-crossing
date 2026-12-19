/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Translate
import ColdSheet.Three.Force
import ColdSheet.Three.Density.Translate

/-! The open Jacobian domain and the static Lagrangian force estimate. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff
namespace ColdSheet.Three
namespace Local

variable {α : ℝ}

def positions (u : Jet α) : Field := fun q => q + val u q

theorem positions_lift (u : Jet α) : Lift (positions u) := by
  intro x y h
  simp only [positions,add_sub_cancel_left,val_periodic u x y h]

theorem positions_deriv (u : Jet α) (p : E) :
    HasFDerivAt (positions u) (ContinuousLinearMap.id ℝ E + grad u p) p :=
  (hasFDerivAt_id (𝕜 := ℝ) p).add (val_deriv u p)

def jacAt (u : Jet α) (p : E) : ℝ := (ContinuousLinearMap.id ℝ E + grad u p).toLinearMap.det

def good (α : ℝ) : Set (Jet α) := {u | ∃ j : ℝ, 0 < j ∧ ∀ p, j ≤ jacAt u p}

theorem jac_radius (α M j : ℝ) (hj : 0 < j) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Jet α, ‖u‖ ≤ M → (∀ p, j ≤ jacAt u p) →
      ∀ w ∈ closedBall u r, ∀ p, j/2 ≤ jacAt w p := by
  let D : Mat → ℝ := fun A => (ContinuousLinearMap.id ℝ E + A).toLinearMap.det
  have hc : Continuous D :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add continuous_id)
  obtain ⟨δ,hδ,hD⟩ := Metric.mem_uniformity_dist.mp
    ((isCompact_closedBall (0:Mat) M).uniformContinuousAt_of_continuousAt D
      (fun _ _ => hc.continuousAt) (dist_mem_uniformity (half_pos hj)))
  refine ⟨δ/2, half_pos hδ, fun u hu h w hw p => ?_⟩
  have hdist : dist (grad u p) (grad w p) < δ := by
    rw [dist_comm,dist_eq_norm]
    exact (norm_grad_le (w-u) p).trans_lt
      ((mem_closedBall_iff_norm.mp hw).trans_lt (half_lt_self hδ))
  have hd : dist (D (grad u p)) (D (grad w p)) < j / 2 :=
    hD (show (grad u p,grad w p) ∈ {p : Mat × Mat | dist p.1 p.2 < δ} from hdist)
      (mem_closedBall_zero_iff.mpr ((norm_grad_le u p).trans hu))
  change dist (jacAt u p) (jacAt w p) < j / 2 at hd
  rw [Real.dist_eq] at hd
  linarith only [h p, (abs_lt.mp hd).2]

theorem good_open (α : ℝ) : IsOpen (good α) := by
  refine Metric.isOpen_iff.mpr ?_
  rintro u ⟨j,hj,h⟩
  obtain ⟨r,hr,hs⟩ := jac_radius α ‖u‖ j hj
  exact ⟨r,hr,fun w hw => ⟨j/2,half_pos hj,hs u le_rfl h w (ball_subset_closedBall hw)⟩⟩

theorem good_translate (a : E) {u : Jet α} (hu : u ∈ good α) : translate a u ∈ good α := by
  obtain ⟨j,hj,h⟩ := hu
  exact ⟨j,hj,fun p => h (p+a)⟩

def Represents (K : Field) (L : Jet α → Jet α) : Prop :=
  ∀ u ∈ good α, ∀ q, Absolute K (positions u) q ∧ val (L u) q = F K (positions u) q

theorem shift_integral {f : Field} (hp : Periodic3 f) (hm : Measurable f) (a : E) :
    (∫ x, f (x+a) ∂dq) = ∫ x, f x ∂dq := by
  have ht : Measurable (fun x => f (x+a)) := hm.comp (measurable_id.add measurable_const)
  rw [dq, integral_map measurable_rep.aemeasurable ht.aestronglyMeasurable,
    integral_map measurable_rep.aemeasurable hm.aestronglyMeasurable]
  change (∫ q : Torus, f (rep q + a)) = ∫ q : Torus, f (rep q)
  rw [← integral_add_right_eq_self (fun q : Torus => f (rep q)) (proj a)]
  refine integral_congr_ae (Eventually.of_forall fun q => hp _ _ ?_)
  rw [proj_add, proj_rep, proj_rep]

theorem translate_force {Γ K} {L : Jet α → Jet α} (hg : IsGreen Γ K)
    (hL : Represents K L) (a : E) {u : Jet α} (hu : u ∈ good α) :
    translate a (L u) = L (translate a u) := by
  refine ext_val fun q => ?_
  rw [translate_apply,(hL _ hu _).2,(hL _ (good_translate a hu) _).2]
  let f := fun p => K (positions u (q+a) - positions u p)
  have hp : Periodic3 f := by
    intro x y h
    apply hg.2.1
    simp only [proj_sub,positions,proj_add,h,val_periodic u x y h]
  have hc : Continuous (positions u) := continuous_iff_continuousAt.mpr
    fun p => (positions_deriv u p).continuousAt
  have hm : Measurable f := hg.measurable.comp (measurable_const.sub hc.measurable)
  refine (shift_integral hp hm a).symm.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  simp only [f,positions,translate_apply]
  congr 1
  abel

end Local

/-- Static estimate on the open set of orientation preserving displacements.
The norm takes the maximum of the value, derivative and Hölder seminorm. -/
def LocalForceEstimate (K : Field) : Prop :=
  ∀ α ∈ Ioo (0:ℝ) 1, ∃ L : Local.Jet α → Local.Jet α,
    ContDiffOn ℝ ∞ L (Local.good α) ∧ Local.Represents K L ∧
    ∀ M j : ℝ, 0 < M → 0 < j → ∃ B : ℝ, 0 < B ∧
      ∀ u : Local.Jet α, ‖u‖ ≤ M → (∀ p, j ≤ Local.jacAt u p) →
        ‖L u‖ ≤ B ∧ ‖fderiv ℝ L u‖ ≤ B

end ColdSheet.Three
