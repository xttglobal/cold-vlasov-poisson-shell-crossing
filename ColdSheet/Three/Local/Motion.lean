/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Defs

/-! Smooth positive-J motion with arbitrary initial positions and velocities. -/
noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three

def LocalMotion (K : Field) (Y : Sheet) (δ : ℝ) : Prop :=
  Kinematic Y (Ico 0 δ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry Y.x) (Ico 0 δ ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry Y.v) (Ico 0 δ ×ˢ univ) ∧
  (∀ t ∈ Ico 0 δ, ∀ q, Absolute K (Y.x t) q ∧
    HasDerivWithinAt (fun s => Y.v s q) (F K (Y.x t) q) (Ico 0 δ) t) ∧
  ∀ t ∈ Ico 0 δ, ∀ q, 0 < J Y t q

end ColdSheet.Three
