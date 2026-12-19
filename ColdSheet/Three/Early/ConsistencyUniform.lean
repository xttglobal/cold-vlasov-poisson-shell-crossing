/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Compact
import ColdSheet.Three.Sheet.Classical
import ColdSheet.Three.Geometry.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Uniform smooth force bounds along a classical sheet

Pull the derivative of the spatial force back by the classical sheet.
It is a smooth product of the label derivative and the inverse deformation.
A compactness argument therefore suffices for uniform Lipschitz bounds. -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped ContDiff
namespace ColdSheet.Three.Early

variable {Γ φ : Potential} {K : Field} {X : Sheet} {τ S : ℝ}

lemma invA_smooth (hc : Classical K φ X (Ico 0 τ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => Ring.inverse (A X p.1 p.2)) (Ico 0 τ ×ˢ univ) := by
  intro z hz
  have hu := hc.A_unit hz.1 z.2
  have hi : ContDiffAt ℝ ∞ Ring.inverse (A X z.1 z.2) := contDiffAt_ringInverse ℝ hu.unit
  exact hi.comp_contDiffWithinAt z ((Sheet.smooth_A hc.1) z hz)

lemma compact_bound {G : Type*} [NormedAddCommGroup G]
    {f : ℝ → E → G} (hf : ContinuousOn (uncurry f) (Ico 0 τ ×ˢ univ))
    (hp : ∀ s ∈ Ico 0 τ, Periodic3 (f s)) (hS : S < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ s ∈ Icc 0 S, ∀ q, ‖f s q‖ ≤ D := by
  have hsub : Icc 0 S ×ˢ cube ⊆ Ico 0 τ ×ˢ (univ : Set E) :=
    prod_mono (Icc_subset_Ico_right hS) (subset_univ _)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    (hf.mono hsub)
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),fun t ht q => ?_⟩
  rw [← hp t (Icc_subset_Ico_right hS ht) _ _ (proj_rep (proj q))]
  exact (hC (t,rep (proj q)) ⟨ht,rep_mem _⟩).trans (le_max_right _ _)

theorem uniform_inverse (hc : Classical K φ X (Ico 0 τ)) (hS : S < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc 0 S, ∀ p q, ‖p-q‖ ≤ D * ‖X.x t p - X.x t q‖ := by
  have hp : ∀ t ∈ Ico 0 τ, Periodic3 (fun q => Ring.inverse (A X t q)) :=
    fun t ht p q h => congrArg Ring.inverse (Geometry.lift_deriv (hc.1.2.1 t ht).1 p q h)
  obtain ⟨D,hD,hd⟩ := compact_bound (f := fun t q => Ring.inverse (A X t q))
    (invA_smooth hc).continuousOn hp hS
  refine ⟨D,hD,fun t ht p q => (inv_mul_le_iff₀ hD).mp ?_⟩
  have ht' := Icc_subset_Ico_right hS ht
  refine Geometry.lift_lower (hc.1.2.1 t ht').1 (Geometry.smooth_slice hc ht')
    (fun z => (hc.2 t ht' z).ne') (inv_pos.mpr hD) ?_ p q
  intro z v
  have hi := (Ring.inverse (A X t z)).le_opNorm (A X t z v)
  change ‖(Ring.inverse (A X t z) * A X t z) v‖ ≤ _ at hi
  rw [Ring.inverse_mul_cancel _ (hc.A_unit ht' z),one_apply_eq_self] at hi
  exact (inv_mul_le_iff₀ hD).mpr
    (hi.trans (mul_le_mul_of_nonneg_right (hd t ht z) (norm_nonneg _)))

private def tidal (K : Field) (X : Sheet) (t : ℝ) (q : E) :=
  fderiv ℝ (convolution K (rho (X.x t))) (X.x t q)

private lemma tidal_smooth (hg : IsGreen Γ K) (hc : Classical K φ X (Ico 0 τ)) :
    ContDiffOn ℝ ∞ (uncurry (tidal K X)) (Ico 0 τ ×ˢ univ) := by
  have hd := Sheet.smooth_label (f := fun t => F K (X.x t)) hc.1.smooth_force
  refine (hd.mul (invA_smooth hc)).congr ?_
  rintro ⟨t,q⟩ ht
  have hl := (hc.1.2.1 t ht.1).1
  have hs := slice_smooth hc.1.2.2.1 ht.1
  have hj := hc.2 t ht.1
  have hb := hl.bijective hs hj
  have hd' := (convolution_hasFDeriv hg (hl.rho_periodic hb) (rho_smooth hs hj hb)
    (X.x t q)).differentiableAt
  simp only
  rw [force_convolution hg hl hs hj hb, fderiv_comp q hd' (hs.differentiable (by simp) q)]
  change tidal K X t q = tidal K X t q * A X t q * Ring.inverse (A X t q)
  rw [mul_assoc,Ring.mul_inverse_cancel _ (hc.A_unit ht.1 q),mul_one]

theorem uniform_force (hg : IsGreen Γ K) (hc : Classical K φ X (Ico 0 τ)) (hS : S < τ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 S,
      (∀ q, ‖A X t q‖ ≤ M) ∧ (∀ y, ‖fderiv ℝ (convolution K (rho (X.x t))) y‖ ≤ M) ∧
      ∀ y z, ‖fderiv ℝ (convolution K (rho (X.x t))) y -
        fderiv ℝ (convolution K (rho (X.x t))) z‖ ≤ M * ‖y-z‖ := by
  have hp : ∀ t ∈ Ico 0 τ, Periodic3 (tidal K X t) := by
    intro t ht p q h
    have hl := (hc.1.2.1 t ht).1
    have hb := hl.bijective (slice_smooth hc.1.2.2.1 ht) (hc.2 t ht)
    exact (convolution_periodic (K := K) (hl.rho_periodic hb)).derivative _ _ (hl.proj_eq h)
  obtain ⟨L,hL,hl⟩ := Sheet.smooth_periodic_bound (tidal_smooth hg hc) hp hS
  obtain ⟨D,hD,hd⟩ := uniform_inverse hc hS
  obtain ⟨B,hB,hb⟩ := compact_bound hc.1.continuous_A
    (fun t ht => Geometry.lift_deriv (hc.1.2.1 t ht).1) hS
  obtain ⟨C,hC,hc'⟩ := hc.spatial_bounds hg hS
  refine ⟨max B (max C (L*D)), hB.trans_le (le_max_left _ _),fun t ht =>
    ⟨fun q => (hb t ht q).trans (le_max_left _ _),
      fun y => (hc' t ht y).2.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩⟩
  intro y z
  have ht' := Icc_subset_Ico_right hS ht
  have hsur := ((hc.1.2.1 t ht').1.bijective
    (slice_smooth hc.1.2.2.1 ht') (hc.2 t ht')).2
  obtain ⟨p,rfl⟩ := hsur y
  obtain ⟨q,rfl⟩ := hsur z
  have hh := hl t ht t ht p q
  rw [sub_self,abs_zero,zero_add] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left ((td_le_norm_sub p q).trans (hd t ht p q)) hL).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

end ColdSheet.Three.Early
