/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces

/-! # Absorption at the end of §10.1 -/
noncomputable section
open Set Real
namespace ColdSheet.Three.Weak

private theorem absorb_errors {L A D N : ℝ} (ha : 0 < A) (hL : 1 ≤ L)
    (hl : 1 ≤ log L) (hlarge : 2 * A ≤ L) (hn : 0 ≤ N)
    (hd : exp (-3 * L) ≤ D)
    (hb : N ≤ A * L * log L * (D + exp (-12 * L)) + A / L^2 * N + A * exp (-4 * L)) :
    N ≤ 6 * A * L * log L * D := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hc : A ≤ A * L * log L :=
    (le_mul_of_one_le_right ha.le hL).trans
      (le_mul_of_one_le_right (mul_nonneg ha.le hp.le) hl)
  have hc' : 0 < A * L * log L := ha.trans_le hc
  have hκ := (exp_le_exp.mpr (by linarith only [hp] : -12*L ≤ -3*L)).trans hd
  have ht := (exp_le_exp.mpr (by linarith only [hp] : -4*L ≤ -3*L)).trans hd
  have hdiv : A / L^2 ≤ 1/2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    have he := le_mul_of_one_le_right hp.le hL
    linarith only [hlarge, he]
  have h1 := mul_le_mul_of_nonneg_left hκ hc'.le
  have h2 := mul_le_mul_of_nonneg_right hdiv hn
  have h3 := mul_le_mul hc ht (exp_pos _).le hc'.le
  linarith only [hb,h1,h2,h3]

/-- The lower cut-off on D absorbs both exponential errors. The last
coefficient of the raw velocity term becomes at most one half. -/
theorem growth_of_remainder {N : ℝ → ℝ → ℝ} {a b A L₀ : ℝ}
    (ha : 0 < A) (hn : ∀ m t, 0 ≤ N m t)
    (h : ∀ L : ℝ, L₀ ≤ L → ∀ t ∈ Icc a b,
      let m := 1 + 1 / log L
      N m t ≤ A * L * log L * (growthD N a m t + exp (-12 * L)) +
        A / L^2 * N m t + A * exp (-4 * L)) :
    GrowthEstimate N a b (6*A) (max L₀ (max (2*A) (exp 1))) := by
  intro L hL t ht
  have h₀ := (le_max_left _ _).trans hL
  have hh := (le_max_right _ _).trans hL
  have hlarge := (le_max_left _ _).trans hh
  have he := (le_max_right _ _).trans hh
  have hL' := (one_le_exp_iff.mpr zero_le_one).trans he
  have hl := (le_log_iff_exp_le (zero_lt_one.trans_le hL')).mpr he
  intro m hd
  exact absorb_errors ha hL' hl hlarge (hn _ _) hd (h L h₀ t ht)

end ColdSheet.Three.Weak
