/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Split
import ColdSheet.Three.Geometry.LinearBound

/-! # The rank and reconstruction constants on the whole sheet -/
noncomputable section
open Set
namespace ColdSheet.Three.Weak
open Geometry

variable {K : Field} {φ : Potential} {X R : Sheet} {T τ : ℝ}

lemma rank_full (hτ : 0 < τ) (hc : Classical K φ R (Ico 0 τ)) (hi : Inputs R τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (X : Sheet) (T : ℝ),
      w.τ = τ → w.C₀*w.h ≤ δ → 0 < w.h → MapClass R X w T →
      Classical K φ X (Ico 0 τ) → ∀ s ∈ Icc 0 T, ∀ p,
        Geometry.jac (A X s p) = 0 → fderiv ℝ Geometry.jac (A X s p) ≠ 0 := by
  obtain ⟨δ,_,hd,_,hr⟩ := recover_uniform hτ hc hi
  refine ⟨δ,hd,?_⟩
  intro w X T hw hsm hh hm hx s hs p hj
  rcases lt_or_ge s τ with h|h
  · exact False.elim ((hx.2 s ⟨hs.1,h⟩ p).ne' hj)
  have hmem : s ∈ w.interval T :=
    ⟨(sub_le_self w.τ (half_pos hh).le).trans (hw.le.trans h),hs.2⟩
  exact ((hr w X T hw hsm hm s hmem).1 p).1 hj

lemma all_recover (hr : Regularity X (Icc 0 T))
    (hj : ∀ s ∈ Icc 0 T, ∀ p, Geometry.jac (A X s p) = 0 →
      fderiv ℝ Geometry.jac (A X s p) ≠ 0) :
    ∃ M N : ℝ, 0 < M ∧ 0 < N ∧ ∀ s ∈ Icc 0 T,
      (∀ u, ‖A X s u‖ ≤ M) ∧
      (∀ u, ‖recover (A X s u)‖ ≤ N) ∧
      ∀ u v, ‖recover (A X s u)-recover (A X s v)‖ ≤ N*‖A X s u-A X s v‖ := by
  let S := Function.uncurry (A X) '' (Icc 0 T ×ˢ cube)
  have hs : IsCompact S := (isCompact_Icc.prod isCompact_cube).image_of_continuousOn
    (hr.2.2.1.mono (prod_mono_right (subset_univ _)))
  have hmem (s) (hs : s ∈ Icc 0 T) (u) : A X s u ∈ S :=
    ⟨(s,rep (proj u)),⟨hs,rep_mem _⟩,lift_deriv (hr.1 s hs).1 _ _ (proj_rep _)⟩
  have hlip : LocallyLipschitzOn S recover := by
    rintro _ ⟨⟨s,p⟩,⟨hs,_⟩,rfl⟩
    obtain ⟨C,U,hU,h⟩ := (recover_smooth (hj s hs p)).exists_lipschitzOnWith
    exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,h⟩
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuousOn hlip.continuousOn
  obtain ⟨N,hN⟩ := hlip.exists_lipschitzOnWith_of_compact hs
  refine ⟨max 1 M,max L (N+1),lt_max_of_lt_left one_pos,lt_max_of_lt_right (by positivity),?_⟩
  intro s hs
  refine ⟨fun p => (hM _ (hmem s hs p)).trans (le_max_right _ _),
    fun p => (hL _ (hmem s hs p)).trans (le_max_left _ _),?_⟩
  intro u v
  have hh := hN.dist_le_mul _ (hmem s hs u) _ (hmem s hs v)
  rw [dist_eq_norm,dist_eq_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) (norm_nonneg _))

lemma all_holder (hx : RegularSheet K φ X T) :
    ∃ β Q : ℝ, 0 < β ∧ β ≤ 1/2 ∧ 0 ≤ Q ∧ ∀ s ∈ Icc 0 T,
      ContDiff ℝ 1 (X.x s) ∧ HolderBound (A X s) β Q := by
  obtain ⟨a,Q,ha,hQ,hh⟩ := hx.2.2.1
  refine ⟨min a (1/2),Q,by positivity,min_le_right _ _,hQ,?_⟩
  intro s hs
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨hx.2.1.2.1 s hs,continuous_of_holder ha (hh s hs)⟩,?_⟩
  intro p q
  exact (hh s hs p q).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' (td_nonneg _ _) (td_le_one _ _) (by positivity)
      (min_le_left _ _)) hQ)

end ColdSheet.Three.Weak
