/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.WindowReference
import ColdSheet.Three.Window

/-! # Strict initial estimates for a shrinking crossing window

Choose the spatial and Hölder budgets once. For each sufficiently
small fixed width, take the softening small enough on the compact
classical interval ending at the left face. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three.Early

variable {Γ χ φ : Potential} {K : Field} {R : Sheet} {τ : ℝ}

theorem window_start (hg : IsGreen Γ K) (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ R (Ico 0 τ)) (hi : Inputs R τ) :
    ∃ P₀ H₀ : ℝ, 0 < P₀ ∧ 0 < H₀ ∧ ∀ P H η b G : ℝ,
      P₀ ≤ P → H₀ ≤ H → 0 < η → η ≤ 1/4 → 0 < b →
      ∀ᶠ h in 𝓝[>] (0:ℝ), let w := crossingWindow τ h η P b H G
        ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y (τ+h/2) →
          HolderBound (A Y w.start) w.aMax (H/8) ∧
          HolderBound (DV Y w.start) w.aMax (H/8) ∧ ∀ q,
            ‖A Y w.start q - A R w.start q‖ ≤ b*h ∧
            ‖Y.x w.start q - R.x τ q‖ ≤ P*h/8 ∧
            ‖A Y w.start q - A R τ q‖ ≤ P*h/8 ∧
            ‖DV Y w.start q - DV R τ q‖ ≤ η/4 ∧
            ‖Y.v w.start q‖ ≤ P/8 ∧ ‖DV R τ q‖ + η ≤ P/4 := by
  obtain ⟨M,hM,hm⟩ := window_reference hτ hc hi
  obtain ⟨D,hD,hd⟩ := (hi.2.2.2.2 (1/32) (by constructor <;> norm_num)).2.2
  refine ⟨16*(1+M),8*(1+D),by positivity,by positivity,?_⟩
  intro P H η b G hP hH hη hη' hb
  have hv := (hi.2.2.2.2 (1/32) (by constructor <;> norm_num)).2.1
    (η/8) (by positivity)
  obtain ⟨a,ha,ha'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (hm.and hv)
  filter_upwards [Ioc_mem_nhdsGT hτ,Ioc_mem_nhdsGT (sub_pos.mpr ha)] with h hh hh'
  intro w
  have hw : w.start = τ-h/2 := rfl
  have hpos := hh.1
  have hs : 0 ≤ w.start := by rw [hw]; linarith only [hh.2,hτ]
  have hs' : w.start < τ := by rw [hw]; linarith only [hpos]
  have hst : w.start < τ+h/2 := hs'.trans (lt_add_of_pos_right τ (half_pos hpos))
  have hsa : a ≤ w.start := by rw [hw]; linarith only [hh'.2,hpos]
  obtain ⟨hstart,hv'⟩ := ha' (show w.start ∈ Ico a τ from ⟨hsa,hs'⟩)
  obtain ⟨hA,hV⟩ := hd w.start ⟨hs,hs'.le⟩
  have hB : 0 < w.BStar := (show 0 < 8*(1+D) by positivity).trans_le hH
  have hbudget : 1 + D ≤ w.BStar/8 := by change 1+D ≤ H/8; linarith only [hH]
  have hsp := bootstrap_start (w := w) hg hχ hc hi hs hs' hst rfl hB hbudget hA hV
  have htend : Tendsto (fun ε : ℝ => ε^(1/2:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const_nhds_zero
      (by norm_num)
  have hclose : h + M * (τ-w.start) ≤ P*h/8 := by
    rw [hw]
    linarith only [hpos,mul_pos hM hpos,mul_le_mul_of_nonneg_right hP hpos.le]
  filter_upwards [hsp,estimate hg hχ hc hi hs hs' hst,
    htend.eventually (gt_mem_nhds (mul_pos hb hpos)),
    htend.eventually (gt_mem_nhds hpos),
    htend.eventually (gt_mem_nhds (show 0 < η/8 by positivity))]
    with ε hsp' he he₁ he₂ he₃ Y hy
  refine ⟨(hsp' Y hy).1,(hsp' Y hy).2,fun q => ?_⟩
  obtain ⟨hv₀,hD₀,hx₀,hA₀⟩ := hstart q
  obtain ⟨herr,hDv⟩ := he Y hy w.start (right_mem_Icc.mpr hs) q
  obtain ⟨hx,hrest⟩ := max_le_iff.mp herr
  obtain ⟨hv₁,hA₁⟩ := max_le_iff.mp hrest
  refine ⟨hA₁.trans he₁.le,?_,?_,?_,?_,?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (R.x w.start q) _).trans
      ((add_le_add (hx.trans he₂.le) hx₀).trans hclose)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (A R w.start q) _).trans
      ((add_le_add (hA₁.trans he₂.le) hA₀).trans hclose)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (DV R w.start q) _).trans
      ((add_le_add (hDv.trans he₃.le) (hv'.1 q)).trans_eq (by ring))
  · refine (norm_le_norm_sub_add _ (R.v w.start q)).trans
      ((add_le_add (hv₁.trans he₃.le) hv₀).trans ?_)
    linarith only [hM,hP,hη']
  · linarith only [hM,hP,hη',hD₀]

end ColdSheet.Three.Early
