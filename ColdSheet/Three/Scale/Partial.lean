/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Coarse
import ColdSheet.Three.Scale.Fine

/-! The coarse derivative is estimated only after summation. The fine shells
start at index j + n, so their envelope weights run from j onwards. -/

noncomputable section
open Finset
namespace ColdSheet.Three.Scale
open Density

private lemma sum_blur_bound {B : ℝ} (hB : 0 ≤ B) (i j r : ℕ) (f : ℕ → E)
    (hf : ∀ k < r, ‖f k‖ ≤ B * blur (i+k) j) :
    ‖∑ k ∈ range r, f k‖ ≤ B * 8 := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => hf k (mem_range.mp hk)).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (blur_sum (i+r) j)) hB
  rw [sum_range_add]
  exact le_add_of_nonneg_left (sum_nonneg fun k _ => blur_nonneg k j)

private lemma add_shell_costs {l a b s t e : ℝ} (A : ℝ) (hl : 0 < l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 ≤ s) (ht : 1 ≤ t) (he : 0 ≤ e) :
    A/l*t*s*e + a/l*t*e*8 + b/l*e*8 ≤ (A + a*8 + b*8)/l*t*s*e := by
  have ht₀ := zero_le_one.trans ht
  have hts := one_le_mul_of_one_le_of_one_le ht hs
  calc
    _ ≤ A/l*t*s*e + a/l*t*e*8*s + b/l*e*8*(t*s) :=
      add_le_add (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs))
        (le_mul_of_one_le_right (by positivity) hts)
    _ = _ := by ring

theorem partial_shells {M C A : ℝ} (hm : 1 ≤ M) (b : Bounds C) (ha : 0 < A) :
    ∃ P : ℝ, 0 < P ∧ ∀ {Y : Field} {l : ℝ} {n : ℕ}, Model Y l M n →
      ∀ (j : ℕ) (q v : E), ‖v‖ ≤ scale j →
      ‖∑ k ∈ range (j+n), D k Y q‖ ≤ A / l * loss n * (2 + seminorm Y) →
      ∀ N ≥ j+n, ‖∑ k ∈ range N, secondDiff (F (shell k) Y) q v‖ ≤
        P / l * loss n * (2 + seminorm Y) * (scale j * env Y j) := by
  have hM := zero_lt_one.trans_le hm
  have hC := b.pos
  refine ⟨A + 3840*M*C*8 + 64*C*8, by positivity, ?_⟩
  intro Y l n h j q v hv hD N hN
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hl := h.pos
  have hloss := loss_pos n
  have he := mul_nonneg (scale_pos j).le (env_nonneg Y j)
  have hs : 1 ≤ 2 + seminorm Y :=
    one_le_two.trans (le_add_of_nonneg_right (seminorm_nonneg Y))
  have hy : ‖secondDiff Y q v‖ ≤ scale j * env Y j := by
    refine (lift_diff_le_modulus h.lift h.smooth.continuous (scale_pos j) q v hv).trans
      (mul_le_mul_of_nonneg_left ?_ (scale_pos j).le)
    simpa only [div_self (scale_pos j).ne', min_self, Real.sqrt_one, one_mul]
      using env_cap h.lift h.smooth j j
  let L := ∑ k ∈ range (j+n), D k Y q
  have hL : ‖L (secondDiff Y q v)‖ ≤ A/l * loss n * (2 + seminorm Y) * (scale j * env Y j) :=
    (L.le_opNorm _).trans (mul_le_mul hD hy (norm_nonneg _) ((norm_nonneg L).trans hD))
  rw [sum_range_add]
  refine (norm_add_le _ _).trans (le_trans ?_
    (add_shell_costs A hl (a := 3840*M*C) (b := 64*C) (by positivity) (by positivity)
      hs (one_loss n) he))
  refine add_le_add ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add hL ?_)) ?_
  · unfold L
    rw [_root_.sum_apply, ← sum_sub_distrib]
    refine sum_blur_bound (by positivity) 0 j _ _ ?_
    intro k hk
    rw [Nat.zero_add]
    exact coarse h b hv (by omega) q
  · refine sum_blur_bound (by positivity) j j _ _ ?_
    intro k _
    have hk : j+n+k-n = j+k := by omega
    rw [← hk]
    exact fine h b (by omega) q v

end ColdSheet.Three.Scale
