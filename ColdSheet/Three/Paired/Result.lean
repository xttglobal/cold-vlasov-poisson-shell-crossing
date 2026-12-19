/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Term
import ColdSheet.Three.Cross.Term

/-! # Transport on the part of the source integral away from the diagonal -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

/-- The signed displacement on the part where both the label shift and
the smoothing scale are small compared with the source distance. -/
def PairedEstimate (K : Field) (χ : Potential) (X : Sheet) (τ : ℝ) : Prop :=
  ∃ δ L M : ℝ, 0 < δ ∧ 0 < L ∧ 0 < M ∧
    ∀ H Lw V : ℝ, 0 < H → 0 < Lw → 0 < V → ∃ C : ℝ, 0 < C ∧
    ∀ (w : Window) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (t ε b B B' : ℝ),
      w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 → w.BStar ≤ H →
      ε ∈ Ioo (0:ℝ) (1/4) → LinearData K χ X Y U w f t ε b B B' → ∀ p q : E,
      let d := td p q
      0 < d → b ≤ d ^ (1-w.α t) → SpeedBound Y w t p d ε M V →
      Integrable (speedTerm χ ε Y w t f p d) (winMeasure w t) →
      Integrable (speedWeightTerm χ ε Y w t f p d) (winMeasure w t) →
      ∀ W : Potential, Periodic3 W → Continuous W → (∀ u, W u ∈ Icc (0:ℝ) 1) →
      (∀ u, W u ≠ 0 → L*d ≤ td u p ∧ L*ε ≤ td u p ∧
        ε ≤ d^(2/3:ℝ) * td u p^(1/3:ℝ)) →
      (∀ u v, 0 < td u p → |W u-W v| ≤ Lw*td u v/td u p) →
      ‖∫ z, W z.2 • shiftTerm χ ε Y U f p q z ∂winMeasure w t‖ ≤
        C*B*((∫ z, edgeTerm χ ε Y w t f p d M z ∂winMeasure w t) +
          (∫ z, edgeTerm χ ε Y w t f q d M z ∂winMeasure w t) +
          (∫ z, speedWeightTerm χ ε Y w t f p d z ∂winMeasure w t)) +
        C*(B+B')*(∫ z, speedTerm χ ε Y w t f p d z ∂winMeasure w t)

end ColdSheet.Three.Geometry
