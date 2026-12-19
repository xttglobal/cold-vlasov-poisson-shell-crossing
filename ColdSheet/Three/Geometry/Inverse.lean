/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Group.CocompactMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Global inversion on the cover

A nonsingular lift is proper since its displacement is bounded. A proper
local homeomorphism of Euclidean space admits a global continuous inverse
by lifting the identity. This avoids any use of degree theory.
-/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Geometry

lemma rep_bound (q : Torus) : ‖rep q‖ ≤ Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h : rep q i ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 (q i)).property
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      simpa using h.2.le
    _ = 3 := by simp

lemma periodic_bounded {V : Type*} [NormedAddCommGroup V] {g : E → V}
    (hp : Periodic3 g) (hc : Continuous g) : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (Real.sqrt 3)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  have hr : proj (rep (proj x)) = proj x := by
    funext i
    exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := proj x i)
  rw [← hp _ _ hr]
  apply hC
  rw [mem_closedBall, dist_zero_right]
  exact rep_bound _

lemma lift_proper {f : Field} (hp : Lift f) (hc : Continuous f) : IsProperMap f := by
  obtain ⟨C, hC⟩ := periodic_bounded hp (hc.sub continuous_id)
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨hc, tendsto_cocompact_cocompact_of_norm ?_⟩
  intro ε
  refine ⟨ε + C, fun x hx => ?_⟩
  have hb : ‖x‖ - ‖f x‖ ≤ C := (norm_sub_norm_le x (f x)).trans
    (by rw [norm_sub_rev]; exact hC x)
  linarith only [hb, hx]

lemma lift_covering {f : Field} (hp : Lift f) (hl : IsLocalHomeomorph f) :
    IsCoveringMap f := by
  obtain ⟨_, hclosed, hcompact⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp
    (lift_proper hp hl.continuous)
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  refine hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => ?_) (fun x _ => hl x)
  refine (hcompact y).finite (.of_openPartialHomeomorph f subset_rfl ?_)
  intro x _
  obtain ⟨e, hx, he⟩ := hl x
  exact ⟨e, hx, he.symm⟩

lemma lift_inverse {f : Field} (hp : Lift f) (hl : IsLocalHomeomorph f) :
    ∃ g : Field, Continuous g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  have hc := lift_covering hp hl
  obtain ⟨g, ⟨hg0, he⟩, _⟩ :=
    hc.existsUnique_continuousMap_lifts (ContinuousMap.id E) (f 0) 0 rfl
  have hr : Function.RightInverse g f := fun y => congrFun he y
  have hi : (g : Field) ∘ f = id :=
    hc.eq_of_comp_eq (g.continuous.comp hl.continuous) continuous_id
      (funext fun x => hr (f x)) 0 hg0
  exact ⟨g, g.continuous, fun x => congrFun hi x, hr⟩

/-- Invertible Jacobian with its original action. -/
abbrev jacEquiv (L : Mat) (hL : L.toLinearMap.det ≠ 0) : E ≃L[ℝ] E :=
  (L.toLinearMap.equivOfDetNeZero hL).toContinuousLinearEquiv

theorem lift_local {f : Field} (hc : ContDiff ℝ 1 f)
    (hd : ∀ x, (fderiv ℝ f x).toLinearMap.det ≠ 0) : IsLocalHomeomorph f := by
  intro x
  have hf : HasFDerivAt f (jacEquiv _ (hd x) : Mat) x :=
    (hc.differentiable one_ne_zero x).hasFDerivAt
  exact ⟨_, hc.contDiffAt.mem_toOpenPartialHomeomorph_source hf one_ne_zero, rfl⟩

/-- A lower derivative bound gives a lower distance bound on the entire cover. -/
theorem lift_lower {f : Field} (hp : Lift f) (hc : ContDiff ℝ 1 f)
    (hd : ∀ x, (fderiv ℝ f x).toLinearMap.det ≠ 0)
    {k : ℝ} (hk : 0 < k) (hb : ∀ x v, k * ‖v‖ ≤ ‖fderiv ℝ f x v‖) (p q : E) :
    k * ‖p - q‖ ≤ ‖f p - f q‖ := by
  obtain ⟨g, hg, hgf, hfg⟩ := lift_inverse hp (lift_local hc hd)
  let L := fun x => jacEquiv _ (hd (g x))
  have hg' (x : E) : HasFDerivAt g ((L x).symm : Mat) x := by
    have hf : HasFDerivAt f (L x : Mat) (g x) :=
      (hc.differentiable one_ne_zero (g x)).hasFDerivAt
    exact HasFDerivAt.of_local_left_inverse hg.continuousAt hf (Eventually.of_forall hfg)
  have hbound (x : E) : ‖((L x).symm : Mat)‖ ≤ k⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hk.le) fun y => ?_
    have h : k * ‖(L x).symm y‖ ≤ ‖L x ((L x).symm y)‖ := hb (g x) _
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact (le_inv_mul_iff₀ hk).mpr h
  have h := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (f := g) (fun x _ => (hg' x).differentiableAt)
    (fun x _ => by rw [(hg' x).fderiv]; exact hbound x)
    (mem_univ (f q)) (mem_univ (f p))
  rw [hgf, hgf] at h
  exact (le_inv_mul_iff₀ hk).mp h

end ColdSheet.Three.Geometry
