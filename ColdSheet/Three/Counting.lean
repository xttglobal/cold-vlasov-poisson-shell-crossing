/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Pullback

/-! # Dyadic form of the space-time ball estimate in Section 3 -/
noncomputable section
open MeasureTheory Set
namespace ColdSheet.Three

/-- A real constant D absorbs the factor log 2 and the largest scale. -/
def BallCount (Y : Sheet) (I : Set ℝ) (D : ℝ) : Prop :=
  ∀ (q : E) (n : ℕ), ((volume.restrict I).prod dq).real
    {z : ℝ × E | td (Y.x z.1 q) (Y.x z.1 z.2) ≤ scale n} ≤ D * ((n:ℝ)+1) * scale n ^ 3

end ColdSheet.Three
