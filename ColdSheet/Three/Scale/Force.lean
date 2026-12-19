/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Sum
import ColdSheet.Three.Scale.Remainder

/-! Recombine the periodic singular kernel and its smooth remainder at one scale. -/
noncomputable section
open MeasureTheory
namespace ColdSheet.Three.Scale
open Density

private lemma split_secondDiff {Γ : Potential} {K : Field} (hg : IsGreen Γ K)
    {Y : Field} {l M : ℝ} {n : ℕ} (h : Model Y l M n) (q v : E) :
    secondDiff (F K Y) q v = secondDiff (F (Kernel.per Kernel.W) Y) q v +
      secondDiff (F (K - Kernel.per Kernel.W) Y) q v := by
  have hf : F K Y = F (Kernel.per Kernel.W) Y + F (K - Kernel.per Kernel.W) Y := by
    funext p
    have hi : Integrable (fun u => (K - Kernel.per Kernel.W) (Y p - Y u)) dq :=
      integrable_dq_cont ((remainder_smooth hg).continuous.comp
        (continuous_const.sub h.smooth.continuous))
    rw [Pi.add_apply, F, F, F, ← integral_add (per_integrable h p) hi]
    simp only [Pi.sub_apply, add_sub_cancel]
  rw [hf]
  simp only [secondDiff, Pi.add_apply, smul_add]
  abel

private lemma join_coeff {B H l S P : ℝ} {n : ℕ} (hb : 0 < B) (hh : 0 < H)
    (hl : 0 < l) (hl' : l ≤ 1) (hs : 1 ≤ S) (hn : loss n ≤ P / Real.sqrt l) :
    B / l * loss n * S + H ≤ (B + H) * P / (l * Real.sqrt l) * S := by
  have hu : H ≤ H / l := (le_div_iff₀ hl).2 (mul_le_of_le_one_right hh.le hl')
  have hv : H ≤ H / l * loss n :=
    hu.trans (le_mul_of_one_le_right (hh.le.trans hu) (one_loss n))
  refine (add_le_add le_rfl (hv.trans (le_mul_of_one_le_right (hh.le.trans hv) hs))).trans ?_
  rw [← add_mul, ← add_mul, ← add_div, ← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (div_nonneg (add_pos hb hh).le hl.le)) (zero_le_one.trans hs)

theorem force_modulus {Γ : Potential} {K : Field} (hg : IsGreen Γ K)
    {M C A P : ℝ} (hm : 1 ≤ M) (b : Bounds C) (ha : 0 < A) (hp : 0 < P) :
    ∃ R : ℝ, 0 < R ∧ ∀ {Y : Field} {l : ℝ} {n : ℕ}, Model Y l M n →
      loss n ≤ P / Real.sqrt l → (∀ (N : ℕ) (q : E), ‖∑ k ∈ Finset.range N, D k Y q‖ ≤
        A / l * loss n * (2 + seminorm Y)) → ∀ j : ℕ,
        modulus (F K Y) (scale j) ≤ R / (l * Real.sqrt l) * (2 + seminorm Y) * envelope Y (scale j) := by
  obtain ⟨B, hb, hB⟩ := sum_shells hm b ha
  obtain ⟨H, hh, hH⟩ := smooth_remainder hg hm
  refine ⟨(B + H) * P, mul_pos (add_pos hb hh) hp, ?_⟩
  intro Y l n h hn hd j
  refine modulus_le _ (scale_pos j) ?_
  intro q v hv
  rw [split_secondDiff hg h q v]
  refine (norm_add_le _ _).trans ((add_le_add (hB h j q v hv (hd (j+n) q))
    (hH h j q v hv)).trans ?_)
  have hs : 1 ≤ 2 + seminorm Y :=
    one_le_two.trans (le_add_of_nonneg_right (seminorm_nonneg _))
  rw [← add_mul, mul_left_comm (scale j)]
  exact mul_le_mul_of_nonneg_right (join_coeff hb hh h.pos h.small hs hn)
    (mul_nonneg (scale_pos j).le (env_nonneg Y j))

end ColdSheet.Three.Scale
