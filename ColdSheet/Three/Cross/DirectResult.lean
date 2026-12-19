/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Term

noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

def DirectEstimate (K : Field) (χ : Potential) (X : Sheet) (τ : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (w : Window) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (t ε b B B' : ℝ),
      w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 → w.aMax ≤ 1/4 →
      ε ∈ Ioo (0:ℝ) (1/4) → LinearData K χ X Y U w f t ε b B B' → ∀ p q : E,
      let d := td p q
      0 < d → ∀ W : Potential, Continuous W → (∀ u, W u ∈ Icc (0:ℝ) 1) →
      (∀ u, W u ≠ 0 → td u p ≤ 2*((4*ε)^3/d^2)) →
      ‖∫ z, W z.2 • shiftTerm χ ε Y U f p q z ∂winMeasure w t‖ ≤
        C*B*Λ w t f d

end ColdSheet.Three.Geometry
