/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Variation
import ColdSheet.Three.Geometry.Velocity
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.MetricSpace.Thickening

/-! # The determinant is transverse in a uniform neighbourhood

Apply compactness once to triples consisting of a matrix, a second copy
of the matrix, and its velocity. At a zero of the first determinant this
controls the derivative at every nearby matrix, including every point
of a segment between two nearby deformations.
-/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Geometry

lemma continuous_of_holder {f : E → Mat} {β B : ℝ} (hβ : 0 < β) (hf : HolderBound f β B) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have ht : Tendsto (fun p => td p q) (𝓝 q) (𝓝 0) := by
    have ha : Tendsto (fun p => ‖p-q‖) (𝓝 q) (𝓝 0) := by
      simpa using (continuous_id.sub (continuous_const (y := q))).norm.tendsto q
    exact squeeze_zero (fun p => td_nonneg p q) (fun p => td_le_norm_sub p q) ha
  have hu := (tendsto_const_nhds (x := B)).mul (ht.rpow_const_nhds_zero hβ)
  rw [mul_zero] at hu
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun p => by rw [dist_eq_norm]; exact hf p q) hu

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

theorem transverse_tube (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q (L M V : Mat), ‖L - A X τ q‖ ≤ δ → ‖M - A X τ q‖ ≤ δ →
      ‖V - DV X τ q‖ ≤ δ → jac L = 0 → fderiv ℝ jac M V < 0 := by
  let g (q : E) := (A X τ q, A X τ q, DV X τ q)
  let U := {z : Mat × Mat × Mat | jac z.1 ≠ 0 ∨ fderiv ℝ jac z.2.1 z.2.2 < 0}
  have hu : IsOpen U := by
    have h1 : Continuous fun z : Mat × Mat × Mat => jac z.1 :=
      jac_smooth.continuous.comp continuous_fst
    have h2 : Continuous fun z : Mat × Mat × Mat => fderiv ℝ jac z.2.1 z.2.2 :=
      (jac_smooth.continuous_fderiv_apply (by simp)).comp continuous_snd
    exact (isOpen_ne_fun h1 continuous_const).union (isOpen_lt h2 continuous_const)
  obtain ⟨B,_,hB⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  have hB' := hB τ ⟨hτ.le,le_rfl⟩
  have hA := continuous_of_holder (by norm_num) hB'.1
  have hV := continuous_of_holder (by norm_num) hB'.2
  have hg : Continuous g := hA.prodMk (hA.prodMk hV)
  obtain ⟨c,hc0,hfall⟩ := endpoint_fall hτ hc hi
  have hsub : g '' cube ⊆ U := by
    rintro _ ⟨q,_,rfl⟩
    by_cases hj : J X τ q = 0
    · exact Or.inr ((hfall q hj).trans_lt (neg_neg_of_pos hc0))
    · exact Or.inl hj
  obtain ⟨δ,hd,h⟩ := (isCompact_cube.image hg).exists_cthickening_subset_open hu hsub
  refine ⟨δ,hd,fun q L M V hL hM hV hj => ?_⟩
  obtain ⟨hx,hv⟩ := endpoint_periodic hτ hc hi
  have hm : g q ∈ g '' cube := by
    refine ⟨rep (proj q), rep_mem _, ?_⟩
    have ha : A X τ (rep (proj q)) = A X τ q := lift_deriv hx _ _ (proj_rep _)
    have hb : DV X τ (rep (proj q)) = DV X τ q := periodic_deriv hv _ _ (proj_rep _)
    simp only [g, ha, hb]
  have hdist : dist (L,M,V) (g q) ≤ δ := by
    simp only [g, Prod.dist_eq, max_le_iff]
    simp only [dist_eq_norm]
    exact ⟨hL,hM,hV⟩
  have hz : jac L ≠ 0 ∨ fderiv ℝ jac M V < 0 :=
    h (mem_cthickening_of_dist_le _ _ _ _ hm hdist)
  exact hz.resolve_left (not_not.mpr hj)

lemma segment_no_return {A₀ B₀ L R : Mat} {δ h : ℝ} (hh : 0 < h)
    (htube : ∀ M V : Mat, ‖M-A₀‖ ≤ δ → ‖V-B₀‖ ≤ δ → fderiv ℝ jac M V < 0)
    (hL : ‖L-A₀‖ ≤ δ) (hR : ‖R-A₀‖ ≤ δ) (hV : ‖R-L-h • B₀‖ ≤ δ*h) :
    jac L ≠ jac R := by
  intro he
  let f := AffineMap.lineMap L R (k := ℝ)
  have hder (u : ℝ) : HasDerivAt (jac ∘ f) (fderiv ℝ jac (f u) (R-L)) u :=
    (jac_smooth.differentiable (by simp) (f u)).hasFDerivAt.comp_hasDerivAt u
      AffineMap.hasDerivAt_lineMap
  have hcont : Continuous (jac ∘ f) := continuous_iff_continuousAt.mpr fun u =>
    (hder u).continuousAt
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_zero zero_lt_one hcont.continuousOn
    (by simpa [f] using he) (fun x _ => hder x)
  have hm : f u ∈ closedBall A₀ δ := (convex_closedBall A₀ δ).lineMap_mem
    (by rwa [mem_closedBall, dist_eq_norm]) (by rwa [mem_closedBall, dist_eq_norm])
    (Ioo_subset_Icc_self hu)
  rw [mem_closedBall, dist_eq_norm] at hm
  have hv : ‖h⁻¹ • (R-L) - B₀‖ ≤ δ := by
    rw [show h⁻¹ • (R-L) - B₀ = h⁻¹ • (R-L-h • B₀) by conv_rhs => rw [smul_sub, inv_smul_smul₀ hh.ne'],
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh, mul_comm]
    exact hV
  have hneg := htube _ _ hm hv
  rw [map_smul, hu', smul_zero] at hneg
  exact lt_irrefl _ hneg

end ColdSheet.Three.Geometry
