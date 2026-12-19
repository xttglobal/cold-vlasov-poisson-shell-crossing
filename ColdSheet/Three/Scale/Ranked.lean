/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Charge
import ColdSheet.Three.Density.Reference

noncomputable section
open Set Real Filter Metric
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry

/-- The secants only use the derivative in their own ball. -/
private lemma slope_local {Y : Field} (hy : ContDiff ℝ ∞ Y) {q : E} {k : ℕ}
    {T : Mat} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ x, ‖x-q‖ ≤ scale k → ‖fderiv ℝ Y x - T‖ ≤ L) :
    ‖slope Y q k - T‖ ≤ 3 * L := by
  have hs (v : E) (hv : ‖v‖ ≤ 1) : ‖step Y q v k - T v‖ ≤ L := by
    have hh : ‖q+scale k • v-q‖ ≤ scale k := by rw [add_sub_cancel_left]; exact step_size hv k
    have hx := (convex_closedBall q (scale k)).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hy.differentiable (by simp) z)
      (fun z hz => hd z (by rw [←dist_eq_norm]; exact mem_closedBall.mp hz))
      (mem_closedBall_self (scale_pos _).le) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hh))
    have hu := hx.trans (mul_le_mul_of_nonneg_left hh hL)
    rw [add_sub_cancel_left,map_smul,mul_comm L] at hu
    rw [step,←inv_smul_smul₀ (scale_pos k).ne' (T v),←smul_sub,norm_smul,norm_inv,
      Real.norm_of_nonneg (scale_pos _).le,inv_mul_le_iff₀ (scale_pos _)]
    exact hu
  apply Kernel.norm_le_from_frame _ hL
  intro i
  rw [show Kernel.frame = axes from rfl,ContinuousLinearMap.sub_apply,slope_axis]
  have hu := half_sub (hs (axes i) (axes.norm_eq_one i).le)
    (hs (-(axes i)) (by rw [norm_neg,axes.norm_eq_one]))
  rw [map_neg,sub_neg_eq_add,←two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hu
  exact hu

theorem ranked_near {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}
    (hφ : InG K φ) (hx : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ (M c η : ℝ) (k₀ : ℕ), 1 ≤ M ∧ 0 < c ∧ 0 < η ∧
      ∀ t ∈ Ico 0 τ, ∀ Y : Field, ContDiff ℝ ∞ Y → (∀ q, ‖fderiv ℝ Y q - A X t q‖ ≤ η) →
        (∀ q, ‖fderiv ℝ Y q‖ ≤ M) ∧ Ranked Y c k₀ := by
  by_cases htau : 0 < τ
  · obtain ⟨D,_,hD⟩ := uniform_pre htau hx hi
    obtain ⟨b,hb,hr⟩ := reference_margin hφ hx hi
    obtain ⟨B,hB,hh⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
    let η := b / 12
    have he : 0 < η := div_pos hb (by norm_num)
    have hs : Tendsto scale atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    have hlim : Tendsto (fun k => B * √(scale k)) atTop (𝓝 0) := by
      simpa using hs.sqrt.const_mul B
    obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds he))
    refine ⟨max 1 (η+D),b/2,η,k₀,le_max_left _ _,half_pos hb,he,?_⟩
    intro t ht Y hy hnear
    refine ⟨fun q => (norm_le_norm_sub_add _ _).trans
      ((add_le_add (hnear q) (hD t ht q)).trans (le_max_right _ _)),?_⟩
    intro q k hk
    have hstep : ‖slope Y q k - A X t q‖ ≤ 3 * (η+η) := by
      apply slope_local hy (add_nonneg he.le he.le)
      intro x hq
      refine (norm_sub_le_norm_sub_add_norm_sub _ (A X t x) _).trans (add_le_add (hnear x) ?_)
      refine ((hh t (Ico_subset_Icc_self ht)).1 x q).trans ?_
      rw [← sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ((td_le_norm_sub x q).trans hq)) hB.le).trans
        (hk₀ k hk).le
    refine le_trans ?_ (sigma_sub_norm (slope Y q k) (A X t q))
    rw [norm_sub_rev]
    exact (show b/2 ≤ b - 3 * (η+η) by unfold η; exact le_of_eq (by ring)).trans
      (sub_le_sub (hr t ht q) hstep)
  · exact ⟨1,1,1,0,le_rfl,zero_lt_one,zero_lt_one,fun _ ht => (htau (ht.1.trans_lt ht.2)).elim⟩

end ColdSheet.Three.Scale
