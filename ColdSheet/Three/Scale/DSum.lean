/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Charge

/-! The normal component telescopes up to changes of the secant frame.
The total variation of that frame is controlled by the dyadic envelope. -/
noncomputable section
open Real
namespace ColdSheet.Three.Scale
open Density Geometry

private lemma charge_sum {Y : Field} {l M C A R c : ℝ} {n k₀ : ℕ}
    (h : Model Y l M n) (b : Bounds C) (s : Slab M c R) (a : Ranked Y c k₀)
    (ha : 0 < A) (hh : 432*M*C*R + 48*C*R ≤ A) (hl : (8*C + 16*C*R)/scale k₀ ≤ A)
    (N : ℕ) (q : E) :
    ‖(∑ k ∈ Finset.range N, D k Y q) - (endpoint Y q k₀ N - endpoint Y q k₀ 0)‖ ≤
      A/l * loss n * (8 * (2 + seminorm Y)) := by
  have hp := h.pos
  have hn := loss_pos n
  have hd (k : ℕ) :
      ‖D k Y q - (endpoint Y q k₀ (k+1) - endpoint Y q k₀ k)‖ ≤
        A/l * loss n * env Y k := by
    have hm {x : ℝ} (hx : x ≤ A) : x/l * loss n * env Y k ≤ A/l * loss n * env Y k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hx hp.le) hn.le) (env_nonneg Y k)
    rcases le_total k₀ k with hk | hk
    · exact (charge_high h b s a hk q).trans (hm hh)
    · exact (charge_low h b s a hk q).trans (hm hl)
  rw [← Finset.sum_range_sub (endpoint Y q k₀) N,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hd k).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (envelope_sum Y (summable_lift h.lift h.smooth) N) (by positivity)

theorem D_sum {M C c : ℝ} (hm : 1 ≤ M) (b : Bounds C) (hc : 0 < c) (k₀ : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Y : Field} {l : ℝ} {n : ℕ}, Model Y l M n → Ranked Y c k₀ →
      ∀ (N : ℕ) (q : E),
        ‖∑ k ∈ Finset.range N, D k Y q‖ ≤ A / l * loss n * (2 + seminorm Y) := by
  obtain ⟨R,hR,ho⟩ := BeforeTime.recover_rank hc (3*M)
  have s : Slab M c R := ⟨hc,hR,ho⟩
  have hC := b.pos
  have hM := zero_lt_one.trans_le hm
  have hs := scale_pos k₀
  let W := 432*M*C*R + 48*C*R + (8*C + 16*C*R)/scale k₀
  have hw : 0 < W := by unfold W; positivity
  have hh : 432*M*C*R + 48*C*R ≤ W := le_add_of_nonneg_right (by positivity)
  have hl : (8*C + 16*C*R)/scale k₀ ≤ W := le_add_of_nonneg_left (by positivity)
  refine ⟨8*W + 16*C*R, by positivity, ?_⟩
  intro Y l n h a N q
  have hp := h.pos
  have h₁ : 1 ≤ 2 + seminorm Y :=
    one_le_two.trans (le_add_of_nonneg_right (seminorm_nonneg _))
  have he := (norm_sub_le _ _).trans (add_le_add (endpoint_le h b s a N q)
    (endpoint_le h b s a 0 q))
  have he' := he.trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_loss n) h₁))
  refine (norm_le_norm_sub_add _ (endpoint Y q k₀ N - endpoint Y q k₀ 0)).trans
    ((add_le_add (charge_sum h b s a hw hh hl N q) he').trans_eq ?_)
  ring

end ColdSheet.Three.Scale
