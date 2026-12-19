/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Compact
import ColdSheet.Three.Geometry.Distance
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Anchoring the field at an extremum of the periodic potential -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ColdSheet.Three
variable {Γ φ : Potential} {K Y : Field} {X : Sheet} {T t : ℝ}

lemma force_zero (hg : IsGreen Γ K) (hl : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hj : ∀ q, 0 < jac Y q) : ∃ q, F K Y q = 0 := by
  have hb := hl.bijective hc hj
  have hr := hl.rho_periodic hb
  have hs := rho_smooth hc hj hb
  let P := spatialPotential Γ (rho Y)
  have hd : Differentiable ℝ P :=
    fun z => (spatialPotential_hasFDeriv hg hr hs z).1.differentiableAt
  obtain ⟨x,_,hx⟩ := isCompact_cube.exists_isMaxOn ⟨_,rep_mem 0⟩ hd.continuous.continuousOn
  have hmax : IsLocalMax P x := by
    refine Eventually.of_forall fun y => ?_
    have hp : Periodic3 P := spatialPotential_periodic hr
    exact (hp y (rep (proj y)) (proj_rep _).symm).le.trans (hx (rep_mem _))
  have hz : gradient P x = 0 := by rw [gradient,hmax.fderiv_eq_zero,map_zero]
  obtain ⟨q,hq⟩ := hb.2 x
  refine ⟨q,?_⟩
  rw [force_convolution hg hl hc hj hb,Function.comp_apply,hq]
  exact neg_eq_zero.mp ((spatialPotential_gradient hg hr hs x).symm.trans hz)

lemma periodic_lip {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {C : ℝ} (hp : Periodic3 f) (hc : Differentiable ℝ f)
    (hd : ∀ q, ‖fderiv ℝ f q‖ ≤ C) (x y : E) : ‖f x-f y‖ ≤ C * td x y := by
  obtain ⟨z,hz,he⟩ := Geometry.nearest x y
  rw [← hp z x hz,← he]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (fun q _ => hc q)
    (fun q _ => hd q) (mem_univ y) (mem_univ z)

lemma Classical.force_bound (hg : IsGreen Γ K) (h : Classical K φ X (Ico 0 T))
    (ht : t ∈ Ico 0 T) {M : ℝ}
    (hM : ∀ q, ‖fderiv ℝ (F K (X.x t)) q‖ ≤ M) (q : E) :
    ‖F K (X.x t) q‖ ≤ M := by
  have hl := (h.1.2.1 t ht).1
  have hc := slice_smooth h.1.2.2.1 ht
  have hj := h.2 t ht
  obtain ⟨p,hp⟩ := force_zero hg hl hc hj
  have hper : Periodic3 (F K (X.x t)) := by
    have hb := hl.bijective hc hj
    rw [force_convolution hg hl hc hj hb]
    exact fun a b he => convolution_periodic (hl.rho_periodic hb) _ _ (hl.proj_eq he)
  have hs := slice_smooth (f := fun s => F K (X.x s)) h.1.smooth_force ht
  have hle := periodic_lip hper (hs.differentiable (by simp)) hM q p
  rw [hp,sub_zero] at hle
  exact hle.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hM p)) (td_le_one _ _))

lemma smooth_holder {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hp : Periodic3 f) (hc : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, β ≤ 1 → HolderBound f β C := by
  obtain ⟨C,hC⟩ := hp.derivative.bounded (hc.continuous_fderiv (by simp))
  have hn := (norm_nonneg _).trans (hC 0)
  refine ⟨C,hn,fun β hβ p q => ?_⟩
  exact (periodic_lip hp (hc.differentiable (by simp)) hC p q).trans
    (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (td_nonneg p q) (td_le_one p q) hβ) hn)

end ColdSheet.Three
