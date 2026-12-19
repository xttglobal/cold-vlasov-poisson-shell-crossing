/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Estimate
import ColdSheet.Three.Early.HolderData
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform acceleration error before crossing -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Early
open Geometry
variable {Γ χ φ : Potential} {K : Field} {X : Sheet} {τ S T : ℝ}

theorem acceleration (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hS0 : 0 ≤ S) (hS : S < τ) (hST : S < T) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T →
      ∀ t ∈ Icc 0 S, ∀ q, ‖F (softened K χ ε) (Y.x t) q - F K (X.x t) q‖ ≤ 1 ∧
        ‖DV Y t q - DV X t q‖ ≤ 1 := by
  obtain ⟨M,k,hM,hk,hm⟩ := compact_classical hc hS
  obtain ⟨L,hL,hsrc⟩ := source_change hg hχ hk hM.le
  obtain ⟨P,hP,hp⟩ := reference_consistency hg hχ hc hS
  have hr := (Sheet.regular_before hc.1 hS).2.1
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb := h0.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/2)
  have hw : Tendsto (fun ε : ℝ => L*(1-Real.log ε)*ε^(1/2:ℝ)+P*ε) (𝓝[>] 0) (𝓝 0) := by
    have ha := (hb.sub (tendsto_log_mul_rpow_nhdsGT_zero
      (by norm_num : (0:ℝ) < 1/2))).const_mul L
    simpa only [sub_zero,mul_zero,add_zero,mul_assoc,sub_mul,one_mul] using ha.add (h0.const_mul P)
  filter_upwards [estimate hg hχ hc hi hS0 hS hST,Ioc_mem_nhdsGT zero_lt_one,
    hb.eventually (gt_mem_nhds hk.1),hw.eventually (gt_mem_nhds zero_lt_one)]
    with ε hε he hδ hw' Y hY t ht q
  have hy := soft_ico hY
  have hyr := (Sheet.regular_before hy hST).2.1
  have hA (p) : ‖A Y t p - A X t p‖ ≤ ε^(1/2:ℝ) :=
    (max_le_iff.mp (max_le_iff.mp (hε _ hY t ht p).1).2).2
  have hd : ε^(1/2:ℝ) ≤ k := le_of_lt hδ
  have hu := hsrc _ he (X.x t) (Y.x t)
    ((slice_smooth hc.1.2.2.1 (Icc_subset_Ico_right hS ht)).of_le (by simp))
    ((slice_smooth hy.2.2.1 (Icc_subset_Ico_right hST ht)).of_le (by simp))
    (hm t ht).1 (hm t ht).2 _ ⟨Real.rpow_nonneg he.1.le _,hd⟩ hA
    (Stability.derivative_increment hr hyr ht hA) q
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ (F (softened K χ ε) (X.x t) q) _).trans
    ((add_le_add hu.1 (hp ε he t ht q).1).trans (le_of_lt hw')),
    (hε _ hY t ht q).2.trans (hd.trans hk.2)⟩

end ColdSheet.Three.Early
