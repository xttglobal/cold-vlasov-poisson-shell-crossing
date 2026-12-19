/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Coarse
import ColdSheet.Three.Scale.Fine
import ColdSheet.Three.Scale.Limit
import ColdSheet.Three.Scale.Partial

/-! Pass the uniform estimates on finite shell sums to the singular force. -/

noncomputable section
open Filter
namespace ColdSheet.Three.Scale

theorem sum_shells {M C A : ℝ} (hm : 1 ≤ M) (b : Bounds C) (ha : 0 < A) :
    ∃ P : ℝ, 0 < P ∧ ∀ {Y : Field} {l : ℝ} {n : ℕ}, Model Y l M n →
      ∀ (j : ℕ) (q v : E), ‖v‖ ≤ scale j →
      ‖∑ k ∈ Finset.range (j+n), D k Y q‖ ≤ A / l * loss n * (2 + seminorm Y) →
      ‖secondDiff (F (Kernel.per Kernel.W) Y) q v‖ ≤
        P / l * loss n * (2 + seminorm Y) * (scale j * env Y j) := by
  obtain ⟨P, hp, hbound⟩ := partial_shells hm b ha
  refine ⟨P, hp, ?_⟩
  intro Y l n h j q v hv hD
  have hs : HasSum (fun k => secondDiff (F (shell k) Y) q v)
      (secondDiff (F (Kernel.per Kernel.W) Y) q v) :=
    ((shell_hasSum h (q+v)).add (shell_hasSum h (q-v))).sub
      ((shell_hasSum h q).const_smul (2 : ℝ))
  exact le_of_tendsto hs.tendsto_sum_nat.norm
    (eventually_atTop.2 ⟨j+n, hbound h j q v hv hD⟩)

end ColdSheet.Three.Scale
