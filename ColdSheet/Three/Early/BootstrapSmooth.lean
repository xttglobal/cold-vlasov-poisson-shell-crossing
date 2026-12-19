/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Holder

/-! # Smooth dependence up to both endpoints of a softened interval -/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff
namespace ColdSheet.Three.Early
open Geometry
variable {T τ t : ℝ} {f : ℝ → Field} {K : Field} {φ : Potential} {X : Sheet}

lemma closed_slice (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (f t) := by
  exact hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

lemma closed_label (hT : 0 < τ) {f : ℝ → Field}
    (h : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 τ ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => fderiv ℝ (f z.1) z.2) (Icc 0 τ ×ˢ univ) := by
  have hd := h.fderivWithin (m := ∞) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
    (by simp)
  refine (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr ?_
  rintro ⟨t,q⟩ hz
  have h₁ := (h.differentiableOn (by simp) (t,q) hz).hasFDerivWithinAt
  exact (h₁.comp_hasFDerivAt q (hasFDerivAt_prodMk_right t q)
    (Eventually.of_forall (fun _ => ⟨hz.1,mem_univ _⟩))).fderiv

private lemma closed_force_aux (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry X.v) (Icc 0 T ×ˢ univ))
    (hv' : ∀ t ∈ Icc 0 T, ∀ q, Absolute K (X.x t) q ∧
      HasDerivWithinAt (fun s => X.v s q) (F K (X.x t) q) (Icc 0 T) t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => F K (X.x p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have hd := hv.fderivWithin (m := ∞) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
    (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((1:ℝ),(0:E))))).congr ?_
  rintro ⟨t,q⟩ ht
  have he := (hv.differentiableOn (by simp) (t,q) ht).hasFDerivWithinAt
  have hi : HasDerivWithinAt (fun s => (s,q)) (1,(0:E)) (Icc 0 T) t :=
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q)).hasDerivWithinAt
  have hu := uniqueDiffOn_Icc hT t ht.1
  have hF := he.comp_hasDerivWithinAt (f := fun s => (s,q)) t hi (fun s hs => ⟨hs,mem_univ _⟩)
  exact ((hv' t ht.1 q).2.derivWithin hu).symm.trans (hF.derivWithin hu)

lemma closed_force (hT : 0 < T) (h : SmoothSheet K φ X (Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => F K (X.x p.1) p.2) (Icc 0 T ×ˢ univ) :=
  closed_force_aux hT h.2.2.2.1 h.2.2.2.2

lemma closed_periodic_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → E → G} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 t ×ˢ univ))
    (hp : ∀ s ∈ Icc 0 t, Periodic3 (f s)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t, ∀ p q,
      ‖f s p - f r q‖ ≤ L * (|s-r| + td p q) := by
  let D := closedBall (0:E) (Real.sqrt 3 + 1)
  obtain ⟨L,hL⟩ := (hf.mono (prod_mono_right (subset_univ D))).exists_lipschitzOnWith
    (by simp) ((convex_Icc _ _).prod (convex_closedBall _ _))
      (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨L,L.coe_nonneg,fun s hs r hr p q => ?_⟩
  let y := rep (proj q)
  obtain ⟨x,hx,hd⟩ := nearest p y
  have hy : proj y = proj q := proj_rep _
  have he : td p y = td p q := by rw [td,td,hy]
  rw [he] at hd
  have hy' : y ∈ D := by
    rw [mem_closedBall,dist_zero_right]
    exact (rep_bound _).trans (le_add_of_nonneg_right zero_le_one)
  have hx' : x ∈ D := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_norm_sub_add x y).trans (by
      rw [add_comm,hd]
      exact add_le_add (rep_bound _) (td_le_one _ _))
  have h := hL.dist_le_mul (s,x) ⟨hs,hx'⟩ (r,y) ⟨hr,hy'⟩
  rw [dist_eq_norm,Prod.dist_eq,Real.dist_eq,dist_eq_norm,hd] at h
  rw [← hp s hs _ _ hx,← hp r hr _ _ hy]
  exact h.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (td_nonneg _ _)) (le_add_of_nonneg_left (abs_nonneg _)))
    L.coe_nonneg)

end ColdSheet.Three.Early
