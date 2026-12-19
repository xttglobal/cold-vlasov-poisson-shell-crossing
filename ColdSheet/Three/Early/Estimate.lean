/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Compare
import ColdSheet.Three.Early.Consistency

/-! # Uniform compact pre-crossing approximation in C¹ -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Early
open Geometry
variable {Γ χ φ : Potential} {K : Field} {X : Sheet} {τ S T : ℝ}

theorem estimate (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hS0 : 0 ≤ S) (hS : S < τ) (hST : S < T) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T →
      ∀ t ∈ Icc 0 S, ∀ q, Stability.earlyError Y X t q ≤ ε^(1/2:ℝ) ∧
        ‖DV Y t q - DV X t q‖ ≤ ε^(1/2:ℝ) := by
  have hτ := hS0.trans_lt hS
  obtain ⟨M,hM,hm⟩ := uniform_pre hτ hc hi
  obtain ⟨c,hc₀,hc'⟩ := lower_pre hτ hc hi
  let k := min 1 (c*(τ-S)/2)
  have hk : k ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (half_pos (mul_pos hc₀ (sub_pos.mpr hS))),
    min_le_left _ _⟩
  have hlower (t) (ht : t ∈ Icc 0 S) (q p : E) :
      2*k * td q p ≤ td (X.x t q) (X.x t p) := by
    refine le_trans ?_ (hc' t (Icc_subset_Ico_right hS ht) q p)
    refine mul_le_mul_of_nonneg_right ?_ (td_nonneg _ _)
    have h : k ≤ c*(τ-S)/2 := min_le_right _ _
    linarith only [h,mul_le_mul_of_nonneg_left (sub_le_sub_left ht.2 τ) hc₀.le]
  obtain ⟨L,hL,hsrc⟩ := source_change hg hχ hk hM
  obtain ⟨P,hP,hp⟩ := reference_consistency hg hχ hc hS
  have hr := (Sheet.regular_before hc.1 hS).2.1
  filter_upwards [choose_rate hS0 hk.1 hL hP,Ioc_mem_nhdsGT zero_lt_one]
    with ε hε he Y hY
  obtain ⟨a,ha,hb,hbound⟩ := hε
  have hy := soft_ico hY
  have hyr := (Sheet.regular_before hy hST).2.1
  have he0 := he.1
  have hforce (t) (ht : t ∈ Ioo 0 S) (hA : ∀ q, ‖A Y t q - A X t q‖ ≤ major ε a t) (q) :
      ‖F (softened K χ ε) (Y.x t) q - F K (X.x t) q‖ ≤ a^2 * major ε a t ∧
      ‖fderiv ℝ (F (softened K χ ε) (Y.x t)) q - fderiv ℝ (F K (X.x t)) q‖ ≤
        a^2 * major ε a t := by
    have ht' := Ioo_subset_Icc_self ht
    have hx₀ := Icc_subset_Ico_right hS ht'
    have hy₀ := Icc_subset_Ico_right hST ht'
    have hb' := hb t ht'
    have hd := he0.le.trans hb'.1
    have hu := hsrc _ he (X.x t) (Y.x t)
      ((slice_smooth hc.1.2.2.1 hx₀).of_le (by simp))
      ((slice_smooth hy.2.2.1 hy₀).of_le (by simp)) (hm t hx₀) (hlower t ht') _
      ⟨hd,hb'.2.1⟩ hA (Stability.derivative_increment hr hyr ht' hA) q
    have hv := hp ε he t ht' q
    have hres : L*(1-Real.log ε)*major ε a t + P*ε ≤ a^2*major ε a t := by
      refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb'.1 hP.le)) ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hbound hd
    constructor
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (F (softened K χ ε) (X.x t) q) _).trans
        ((add_le_add hu.1 hv.1).trans hres)
    · exact (norm_sub_le_norm_sub_add_norm_sub _
        (fderiv ℝ (F (softened K χ ε) (X.x t)) q) _).trans ((add_le_add hu.2 hv.2).trans hres)
  intro t ht q
  obtain ⟨⟨hx,hA⟩,hv,hd⟩ := compare hc.1 hy hS hST he.1 ha hforce t ht q
  have hb' := (hb t ht).2.2
  exact ⟨max_le (hx.trans hb'.1) (max_le (hv.trans hb'.2) (hA.trans hb'.1)), hd.trans hb'.2⟩

end ColdSheet.Three.Early
