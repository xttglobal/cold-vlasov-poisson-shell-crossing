/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.PostWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Choice of the shrinking window in Section 7

The lost exponent is 1/64. Using the reciprocal slope together with
the fourth root of the length supplies both time weights. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three

def crossingWindow (τ h η P b H G : ℝ) : Window where
  τ := τ
  h := h
  η := η
  C₀ := P
  cStar := b
  BStar := H
  BF := G
  aMin := 1/64
  aMax := 1/32
  α := Sheet.decline (1/32) (τ-h/2) (64*h)⁻¹

theorem crossing_small {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (η P b H G C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), let w := crossingWindow τ h η P b H G
      let T := τ+h/2
      0 < h ∧ h ≤ 1 ∧ 0 ≤ w.start ∧ (P+1)*h ≤ κ ∧ T-w.start = h ∧
      ∃ σ : ℝ, 20*C*σ ≤ 1 ∧ h^(1/4:ℝ) ≤ σ ∧
        ∀ t ∈ w.interval T, ∀ z ∈ w.interval t,
          Sheet.cut t w.start z ≤ σ * (w.α z - w.α t) := by
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto (fun h : ℝ => 20*C*(64*h+h^(1/4:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((h0.const_mul 64).add
      (h0.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/4))).const_mul (20*C)
  have hp : Tendsto (fun h : ℝ => (P+1)*h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul (P+1)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,Ioc_mem_nhdsGT hτ,
    he.eventually (gt_mem_nhds zero_lt_one),hp.eventually (gt_mem_nhds hκ)] with h hh hτ' he' hp'
  intro w T
  have hpos := hh.1
  have hstart : w.start = τ-h/2 := rfl
  refine ⟨hh.1,hh.2,by rw [hstart]; linarith [hτ'.2],le_of_lt hp',?_,
    64*h+h^(1/4:ℝ),le_of_lt he',le_add_of_nonneg_left (by positivity),?_⟩
  · rw [hstart]; unfold T; ring
  intro t ht z hz
  have hk : 0 < (64*h)⁻¹ := by positivity
  have hcut : Sheet.cut t w.start z = 64*h * (w.α z - w.α t) := by
    have hc := Sheet.cut_decline (1/32) hk ht.1 z
    rw [inv_inv] at hc
    exact hc
  have hnn : 0 ≤ w.α z - w.α t := by
    rw [← mul_nonneg_iff_of_pos_left (by positivity : 0 < 64*h),← hcut]
    exact le_min (sub_nonneg.mpr hz.2) (sub_nonneg.mpr ht.1)
  exact hcut.le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hnn)

end ColdSheet.Three
