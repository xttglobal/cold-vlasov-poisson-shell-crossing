/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Existence
import ColdSheet.Three.Window
import ColdSheet.Three.Sheet.Uniqueness

/-! # A common interval for Theorem A(i), (ii) and (iv) -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three
variable {Γ χ φ : Potential} {K : Field} {R : Sheet}

theorem regularResult (hg : IsGreen Γ K) (hχ : Mollifier χ) (hφ : SmoothMeanZero φ)
    (hτ : 0 < tStar K φ) (hc : Classical K φ R (Ico 0 (tStar K φ))) (hi : Inputs R (tStar K φ))
    -- Hypothesis: §§6–7. Uniform linear estimate, persistence, and the same
    -- linear estimate with the bounds of a competing regular sheet.
    (hwin : ∀ δ : ℝ, 0 < δ → ∃ η P b H G C : ℝ, 0 < η ∧ 6*η ≤ δ ∧ 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ),
        let w := crossingWindow (tStar K φ) h η P b H G
        let T := tStar K φ + h/2
        (∀ᶠ ε in 𝓝[>] (0:ℝ), LinearEstimate K χ R w ε C) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T → MapClass R Y w T) ∧
        (∀ β ∈ Ioc (0:ℝ) (1/4), ∀ B F : ℝ, 0 < B → 0 < F → ∃ C' : ℝ, 0 < C' ∧
          ∀ a ∈ Ico w.τ T, ∀ k : ℝ, 0 < k → ∀ᶠ ε in 𝓝[>] (0:ℝ),
            LinearEstimate K χ R (Sheet.postWindow w (2*η) β B F a k) ε C')) :
    ∀ δ₀ : ℝ, 0 < δ₀ → ∃ (T η c₀ c M D : ℝ) (X : Sheet) (w : Window), tStar K φ < T ∧
      0 < η ∧ 0 < c₀ ∧ 0 < c ∧ 0 < M ∧ 0 < D ∧
      w.τ = tStar K φ ∧ w.η ≤ δ₀ ∧ w.C₀*w.h ≤ δ₀ ∧ 0 < w.h ∧ w.h ≤ 1 ∧
      Extension K φ X T ∧ SheetUnique K φ X T η ∧ MapClass R X w T ∧
      BallCount X (Icc 0 T) D ∧ SoftRate K χ φ X T (1/32) M ∧ LatticeRate K χ φ X T c₀ c M := by
  obtain ⟨κ,hκ,hex⟩ := existence_rates hg hχ hφ hτ hc hi
  obtain ⟨ρ,hρ,huni⟩ := Sheet.unique_on_window hg hχ hτ hc hi
  intro δ₀ hδ₀
  let δ := min (min κ ρ) (min δ₀ 1)
  have hδ : 0 < δ := lt_min (lt_min hκ hρ) (lt_min hδ₀ one_pos)
  obtain ⟨η,P,b,H,G,C,hη,hη',hC,hs⟩ := hwin δ hδ
  obtain ⟨h,⟨hlin,hclass,hcomp⟩,hh,hh1,h0,hP,hT',σ,hσ,hσ',hslope⟩ :=
    (hs.and (crossing_small hτ hδ η P b H G C)).exists
  let w := crossingWindow (tStar K φ) h η P b H G
  let T := tStar K φ + h/2
  have hT : tStar K φ < T := lt_add_of_pos_right _ (half_pos hh)
  have hl : T-w.start = h := hT'
  have hηκ : η ≤ κ := by linarith only [hη,(le_min_iff.mp (le_min_iff.mp hη').1).1]
  have hηρ : 3*(2*η) ≤ ρ := by linarith only [(le_min_iff.mp (le_min_iff.mp hη').1).2]
  obtain ⟨hη₀,hη₁⟩ := le_min_iff.mp (le_min_iff.mp hη').2
  have hη1 : η ≤ 1/4 := by linarith only [hη₁]
  have hη₂ : η ≤ δ₀ := by linarith only [hη₀,hη]
  have hP₀ : P*h ≤ δ₀ := by linarith only [hh,(le_min_iff.mp (le_min_iff.mp hP).2).1]
  have hPκ : P*h ≤ κ := by linarith only [hh,(le_min_iff.mp (le_min_iff.mp hP).1).1]
  have hPρ := (le_min_iff.mp (le_min_iff.mp hP).1).2
  have hη2 : 0 < 2*η := by positivity
  obtain ⟨X,c₀,c,M,D,hc₀,hc',hM,hD,hE,hm,ho,hd,hsoft,hlat⟩ :=
    hex w T (2*η) C σ rfl h0 hh hh1 hT hPκ hη.le hηκ le_rfl hη2 le_rfl hC
      (by change (1:ℝ)/32 ≤ 1/4; norm_num) hσ (hl.le.trans hh1)
      (by rw [hl]; exact hσ') hslope hη1 hlin hclass
  have hu := huni w X T (2*η) rfl h0 hh1 hPρ
    (show η ≤ 2*η by linarith) hηρ hη2 hE ho hm hcomp
  exact ⟨T,2*η,c₀,c,M,D,X,w,hT,hη2,hc₀,hc',hM,hD,rfl,hη₂,hP₀,hh,hh1,hE,hu,hm,hd,hsoft,hlat⟩

end ColdSheet.Three
