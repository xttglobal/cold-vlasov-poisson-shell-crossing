/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.HolderGradient
import ColdSheet.Three.Early.HolderSlope
import ColdSheet.Three.Early.HolderData
import ColdSheet.Three.Early.HolderInterpolation
import ColdSheet.Three.Early.Estimate

/-! # Pre-crossing convergence in a fixed Hölder norm -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Early
open Geometry
variable {Γ χ φ : Potential} {K : Field} {X : Sheet} {τ S T : ℝ}

theorem holder_consistency (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : Classical K φ X (Ico 0 τ)) (hS : S < τ) (hST : S < T)
    (hcl : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T →
      ∀ t ∈ Icc 0 S, ∀ q, ‖A Y t q - A X t q‖ ≤ ε^(1/2:ℝ) ∧
        ‖DV Y t q - DV X t q‖ ≤ ε^(1/2:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T →
      ∀ t ∈ Icc 0 S, HolderBound (A Y t - A X t) (1/32) (C*ε^(1/4:ℝ)) ∧
        HolderBound (DV Y t - DV X t) (1/32) (C*ε^(1/4:ℝ)) := by
  by_cases hS0 : 0 ≤ S
  swap
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ ht =>
      False.elim (hS0 (ht.1.trans ht.2))⟩
  obtain ⟨M,k,hM,hk,hm⟩ := compact_classical hc hS
  obtain ⟨C,hC,hc'⟩ := classical_slopes hc hS
  obtain ⟨L,R,hL,hR,hf⟩ := label_gradient hg hχ hk (show 0 < 1+M by positivity)
  let B := max 1 (max (4*C) R)
  have hB : 1 ≤ B := le_max_left _ _
  have hB' := one_pos.trans_le hB
  have hR' : R ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hC' : C ≤ B/4 := by
    linarith only [show 4*C ≤ B from (le_max_left _ _).trans (le_max_right _ _)]
  have htend : Tendsto (fun ε : ℝ => ε^(1/2:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const_nhds_zero
      (by norm_num)
  refine ⟨2*(B+C),by positivity,?_⟩
  filter_upwards [hcl,choose_rate hS0 one_pos hL one_pos,Ioc_mem_nhdsGT zero_lt_one,
    htend.eventually (gt_mem_nhds hk.1)] with ε he hrate he' hsmall Y hy
  obtain ⟨a,ha,hb,ha'⟩ := hrate
  have hs := soft_ico hy
  have hinit (p q : E) : ‖DV Y 0 p - DV Y 0 q‖ ≤ B/4 * ‖p-q‖ := by
    have hi : DV Y 0 = DV X 0 := by rw [DV,DV,hy.1.2,hc.1.1.2]
    rw [hi]
    exact (hc' 0 (left_mem_Icc.mpr hS0) p q).2.trans
      (mul_le_mul hC' (td_le_norm_sub _ _) (td_nonneg _ _) (hC.trans hC'))
  have hsmall' : ε^(1/2:ℝ) ≤ 1 := hsmall.le.trans hk.2
  have hb' (t) (ht : t ∈ Icc 0 S) : major ε a t ≤ 1 ∧ a * major ε a t ≤ 1 :=
    ⟨(hb t ht).2.1,(hb t ht).2.2.2.trans hsmall'⟩
  have hforce (t) (ht : t ∈ Ioo 0 S) (p q : E) :
      ‖fderiv ℝ (F (softened K χ ε) (Y.x t)) p - fderiv ℝ (F (softened K χ ε) (Y.x t)) q‖ ≤
        L * (1 - Real.log ε) * ‖A Y t p - A Y t q‖ + B / ε^4 * ‖p-q‖ := by
    have h := Ioo_subset_Icc_self ht
    have htX := Icc_subset_Ico_right hS h
    have htY := Icc_subset_Ico_right hST h
    have hd : ContDiff ℝ 1 (Y.x t) := (slice_smooth hs.2.2.1 htY).of_le (by simp)
    have hA (r) := (he Y hy t h r).1
    have hl := perturb_lower (hc.1.2.1 t htX).1 (hs.2.1 t htY).1
      ((smooth_slice hc htX).differentiable one_ne_zero)
      (hd.differentiable one_ne_zero) (hm t h).2 (fun r => (hA r).trans hsmall.le)
    have hM' (r) : ‖A Y t r‖ ≤ 1+M :=
      (norm_le_norm_sub_add _ (A X t r)).trans
        (add_le_add ((hA r).trans hsmall') ((hm t h).1 r))
    exact (hf ε he' (Y.x t) hd hM' hl p q).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR' (by positivity)) (norm_nonneg _)))
  intro t ht
  have hl := label_slope hs hST he' hL hB' hinit hforce ha hb' ha' t ht
  have hh := hs.2.1 t (Icc_subset_Ico_right hST ht)
  exact ⟨holder_error he' hB hC (lift_deriv hh.1) (fun p q => (hl p q).1)
      (fun p q => (hc' t ht p q).1) (fun q => (he Y hy t ht q).1),
    holder_error he' hB hC (periodic_deriv hh.2.1) (fun p q => (hl p q).2)
      (fun p q => (hc' t ht p q).2) (fun q => (he Y hy t ht q).2)⟩

theorem holder_estimate (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) (hS0 : 0 ≤ S) (hS : S < τ)
    (hST : S < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T →
      ∀ t ∈ Icc 0 S, HolderBound (A Y t - A X t) (1/32) (C*ε^(1/4:ℝ)) ∧
        HolderBound (DV Y t - DV X t) (1/32) (C*ε^(1/4:ℝ)) := by
  apply holder_consistency hg hχ hc hS hST
  filter_upwards [estimate hg hχ hc hi hS0 hS hST] with ε he Y hy t ht q
  obtain ⟨hx,hd⟩ := he Y hy t ht q
  exact ⟨(max_le_iff.mp (max_le_iff.mp hx).2).2,hd⟩

end ColdSheet.Three.Early
