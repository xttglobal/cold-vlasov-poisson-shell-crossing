/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.LinearEstimate
import ColdSheet.Three.Window

/-! # The two exponent ranges in the proof of Theorem A -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three.Geometry
variable {Γ χ φ : Potential} {K : Field} {R : Sheet}

theorem linear_windows (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hτ : 0 < tStar K φ) (hc : Classical K φ R (Ico 0 (tStar K φ))) (hi : Inputs R (tStar K φ))
    -- Hypothesis: §§6–7. Far contact displacement and persistence on the fixed window.
    (hwin : ∀ δ : ℝ, 0 < δ → ∃ η P b H G C : ℝ, 0 < η ∧ 6*η ≤ δ ∧ 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ),
        let w := crossingWindow (tStar K φ) h η P b H G
        let T := tStar K φ + h/2
        (∀ᶠ ε in 𝓝[>] (0:ℝ), ShiftEstimate K χ R w ε C) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T → MapClass R Y w T) ∧
        (∀ β ∈ Ioc (0:ℝ) (1/4), ∀ B F : ℝ, 0 < B → 0 < F → ∃ C' : ℝ, 0 < C' ∧
          ∀ a ∈ Ico w.τ T, ∀ k : ℝ, 0 < k → ∀ᶠ ε in 𝓝[>] (0:ℝ),
            ShiftEstimate K χ R (Sheet.postWindow w (2*η) β B F a k) ε C')) :
    ∀ δ : ℝ, 0 < δ → ∃ η P b H G C : ℝ, 0 < η ∧ 6*η ≤ δ ∧ 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ),
        let w := crossingWindow (tStar K φ) h η P b H G
        let T := tStar K φ + h/2
        (∀ᶠ ε in 𝓝[>] (0:ℝ), LinearEstimate K χ R w ε C) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T → MapClass R Y w T) ∧
        (∀ β ∈ Ioc (0:ℝ) (1/4), ∀ B F : ℝ, 0 < B → 0 < F → ∃ C' : ℝ, 0 < C' ∧
          ∀ a ∈ Ico w.τ T, ∀ k : ℝ, 0 < k → ∀ᶠ ε in 𝓝[>] (0:ℝ),
            LinearEstimate K χ R (Sheet.postWindow w (2*η) β B F a k) ε C') := by
  obtain ⟨κ,hκ,hest⟩ := linearEstimate hg hχ hτ hc hi
  intro δ hδ
  obtain ⟨η,P,b,H,G,C,hη,hη',hC,hs⟩ := hwin (min δ κ) (lt_min hδ hκ)
  obtain ⟨D,hD,hd⟩ := hest (1/64) (by constructor <;> norm_num) (max 0 H) (le_max_left _ _)
  obtain ⟨hηδ,hηκ⟩ := le_min_iff.mp hη'
  refine ⟨η,P,b,H,G,C+D,hη,hηδ,add_nonneg hC hD.le,?_⟩
  filter_upwards [hs,crossing_small hτ hκ η P b H G C] with h hw hsmall
  obtain ⟨h₁,h₂,h₃⟩ := hw
  obtain ⟨hh,hh1,_,hP,_⟩ := hsmall
  let w := crossingWindow (tStar K φ) h η P b H G
  have he : Ioo (0:ℝ) (1/4) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨?_,h₂,?_⟩
  · filter_upwards [h₁,he] with ε hshift hε
    exact hd w ε C rfl (show η ≤ κ by linarith only [hη,hηκ])
      (show P*h ≤ κ by linarith only [hP,hh]) hh1 le_rfl (le_max_right _ _) hε hshift
  · intro β hb B F hB hF
    obtain ⟨C',hC',hcomp⟩ := h₃ β hb B F hB hF
    have hb' : β/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos hb.1,by linarith only [hb.2]⟩
    obtain ⟨D',hD',hd'⟩ := hest (β/2) hb' B hB.le
    refine ⟨C'+D',add_pos hC' hD',?_⟩
    intro a ha k hk
    filter_upwards [hcomp a ha k hk,he] with ε hshift hε
    exact hd' (Sheet.postWindow w (2*η) β B F a k) ε C' rfl
      (show 3*(2*η) ≤ κ by linarith only [hηκ]) hP hh1 le_rfl le_rfl hε hshift

end ColdSheet.Three.Geometry
