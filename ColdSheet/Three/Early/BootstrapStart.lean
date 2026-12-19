/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.GlobalHolder

/-! # Strict initial bounds for the crossing window -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three.Early

variable {Γ χ φ : Potential} {K : Field} {R : Sheet} {w : Window} {T D : ℝ}

theorem bootstrap_start (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : Classical K φ R (Ico 0 w.τ)) (hi : Inputs R w.τ)
    (hs : 0 ≤ w.start) (hs' : w.start < w.τ) (hT : w.start < T)
    (ha : w.aMax = 1/32) (hB : 0 < w.BStar) (hD : 1+D ≤ w.BStar/8)
    (hA : HolderBound (A R w.start) (1/32) D)
    (hV : HolderBound (DV R w.start) (1/32) D) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T →
      HolderBound (A Y w.start) w.aMax (w.BStar/8) ∧
      HolderBound (DV Y w.start) w.aMax (w.BStar/8) := by
  obtain ⟨C,_,hh⟩ := holder_estimate hg hχ hc hi hs hs' hT
  have htend : Tendsto (fun ε : ℝ => C*ε^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using
      (h0.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/4)).const_mul C
  filter_upwards [hh,htend.eventually (gt_mem_nhds zero_lt_one)] with ε he hs' Y hy
  obtain ⟨hx,hv⟩ := he Y hy w.start (right_mem_Icc.mpr hs)
  have hle := (add_le_add_left hs'.le D).trans hD
  rw [ha]
  exact ⟨holder_weaken (holder_sum hx hA) (by positivity) hle (by norm_num) le_rfl,
    holder_weaken (holder_sum hv hV) (by positivity) hle (by norm_num) le_rfl⟩

end ColdSheet.Three.Early
