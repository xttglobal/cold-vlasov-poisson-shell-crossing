/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Model

/-! A Jacobian floor and a uniform derivative bound determine an inverse scale. -/

noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three.Scale

theorem model_bound {M : ℝ} (hm : 1 ≤ M) :
    ∃ P : ℝ, 0 < P ∧ ∀ {Y : Field} {l : ℝ}, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
      (∀ q, ‖fderiv ℝ Y q‖ ≤ M) → l ∈ Ioc (0:ℝ) 1 → (∀ q, l ≤ ColdSheet.Three.jac Y q) →
      ∃ n : ℕ, Model Y l M n ∧ loss n ≤ P / Real.sqrt l := by
  obtain ⟨C,hC,hd⟩ := Geometry.det_lower_uniform M (zero_le_one.trans hm)
  have hp : 0 < max 1 C := hC.trans_le (le_max_right _ _)
  refine ⟨Real.sqrt (2 * max 1 C), Real.sqrt_pos.mpr (mul_pos zero_lt_two hp), ?_⟩
  intro Y l hY hc hb hD hl hf
  apply model_of_inverse hY hc hb hl.1 hl.2 hf hm hD (le_max_left 1 C)
  apply Geometry.lift_lower_td hY (div_pos hl.1 hp).le
  apply Geometry.lift_lower hY (hc.of_le (by simp)) (fun p => (hl.1.trans_le (hf p)).ne')
    (div_pos hl.1 hp)
  intro p v
  rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm _ (max 1 C)]
  exact (mul_le_mul_of_nonneg_right (hf p) (norm_nonneg _)).trans
    ((hd _ (hD p) v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end ColdSheet.Three.Scale
