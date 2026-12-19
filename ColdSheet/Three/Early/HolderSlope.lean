/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.HolderBarrier

/-! # Polynomial growth of a spatial Lipschitz bound -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace ColdSheet.Three.Early

variable {K : Field} {φ : Potential} {Y : Sheet} {S T ε L B : ℝ}

theorem label_slope (hy : SmoothSheet K φ Y (Ico 0 T)) (hST : S < T)
    (he : ε ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hB : 0 < B)
    (h0 : ∀ p q, ‖DV Y 0 p - DV Y 0 q‖ ≤ B/4 * ‖p-q‖)
    (hf : ∀ t ∈ Ioo 0 S, ∀ p q,
      ‖fderiv ℝ (F K (Y.x t)) p - fderiv ℝ (F K (Y.x t)) q‖ ≤
        L * (1 - Real.log ε) * ‖A Y t p - A Y t q‖ + B / ε^4 * ‖p-q‖)
    {a : ℝ} (ha : 0 < a)
    (hb : ∀ t ∈ Icc 0 S, major ε a t ≤ 1 ∧ a * major ε a t ≤ 1)
    (hL' : L*(1-Real.log ε)+1 ≤ a^2) (t : ℝ) (ht : t ∈ Icc 0 S) (p q : E) :
    ‖A Y t p - A Y t q‖ ≤ B/ε^5 * ‖p-q‖ ∧
      ‖DV Y t p - DV Y t q‖ ≤ B/ε^5 * ‖p-q‖ := by
  by_cases hpq : p = q
  · simp [hpq]
  have hε := he.1
  have hδ := norm_sub_pos_iff.mpr hpq
  let δ := B/ε^4 * ‖p-q‖
  have hδ' : 0 < δ := by unfold δ; positivity
  have hL₀ := mul_nonneg hL.le (sub_nonneg.mpr
    ((Real.log_nonpos hε.le he.2).trans zero_le_one))
  have ha' : 1 ≤ a := by nlinarith only [hL₀,hL',ha]
  have hinit : ‖DV Y 0 p - DV Y 0 q‖ ≤ a*δ/4 := by
    refine (h0 p q).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_div_self hB.le (pow_pos hε 4)
        (pow_le_one₀ hε.le he.2)) hδ.le).trans (le_mul_of_one_le_left hδ'.le ha'))
      (by norm_num)
  have hh (s) (hs : s ∈ Ioo 0 S) (h : ‖A Y s p - A Y s q‖ ≤ major δ a s) :
      ‖fderiv ℝ (F K (Y.x s)) p - fderiv ℝ (F K (Y.x s)) q‖ ≤ a^2 * major δ a s := by
    have hδs : δ ≤ major δ a s :=
      le_mul_of_one_le_right hδ'.le (Real.one_le_exp_iff.mpr (mul_pos ha hs.1).le)
    refine (hf s hs p q).trans ((add_le_add (mul_le_mul_of_nonneg_left h hL₀) hδs).trans ?_)
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hL' (hδ'.le.trans hδs)
  have h := gradient_barrier hy hST hδ' ha p q hinit hh t ht
  let D := B/ε^5 * ‖p-q‖
  have hD : 0 ≤ D := by unfold D; positivity
  have hEq : major δ a t = D * major ε a t := by
    unfold major D δ
    field_simp
  rw [hEq,mul_left_comm a D] at h
  exact ⟨h.1.trans (mul_le_of_le_one_right hD (hb t ht).1),
    h.2.trans (mul_le_of_le_one_right hD (hb t ht).2)⟩

end ColdSheet.Three.Early
