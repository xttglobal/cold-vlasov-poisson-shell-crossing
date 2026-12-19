/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Defs

/-! Uniform bounds for the local restart argument. -/
noncomputable section
open Set
namespace ColdSheet.Three

def UniformRegular (X : Sheet) (T : ℝ) : Prop :=
  ∃ M α j : ℝ, 0 < M ∧ α ∈ Ioo (0:ℝ) 1 ∧ 0 < j ∧
    ∀ t ∈ Ico 0 T, HolderBound (A X t) α M ∧ HolderBound (DV X t) α M ∧
    ∀ q, ‖X.x t q - q‖ ≤ M ∧ ‖X.v t q‖ ≤ M ∧
      ‖A X t q‖ ≤ M ∧ ‖DV X t q‖ ≤ M ∧ j ≤ J X t q

end ColdSheet.Three
