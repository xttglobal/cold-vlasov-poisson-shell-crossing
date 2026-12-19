/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Stability.Weights
import ColdSheet.Three.Stability.Contraction

/-! # Free motion and consistency costs in the time increment -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Stability
open Sheet

theorem budget {h d a b : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1)
    (ha : a ≤ 1/4) (hb : 0 ≤ b) (hfar : b ≤ d^(1-a)) :
    b/2 * gain a h d + (h * (b^2/32) + h * (b^2/32)) + h * (b^2/32) ≤
      5*b/8 * gain a h d := by
  have hb' : b ≤ d^a :=
    hfar.trans (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (by linarith))
  have hh' : h ≤ Real.sqrt h := by
    calc
      _ = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.1).symm
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hh.2)
  have h0 : h*b ≤ gain a h d := by
    rw [mul_comm]
    exact (mul_le_mul hb' hh' hh.1 (Real.rpow_nonneg hd.1.le _)).trans
      (gain_lower hd.1.le hd.2 hh.2)
  linarith only [mul_le_mul_of_nonneg_left h0 hb,
    mul_nonneg hb (gain_nonneg (a := a) (h := h) hd.1.le hd.2)]

variable {X Y : Sheet} {K : Field} {χ φ : Potential} {t r a T ε e b β : ℝ}

theorem cost (hs : SoftBounds K χ) (he : e ∈ Ioc (0:ℝ) ε)
    (hx : Regularity X (Icc 0 T)) (hy : Regularity Y (Icc 0 T))
    (hX : SoftSheet K χ e φ X T) (hY : SoftSheet K χ ε φ Y T)
    (hgap : ∀ q, (∫ z, ‖Limit.pairKernel (softened K χ ε) X q z -
      Limit.pairKernel (softened K χ e) X q z‖ ∂labelsTime T) ≤ b^2/32)
    (hv : ∀ p q, ‖(Y.v a p - Y.v a q) - (X.v a p - X.v a q)‖ ≤ b^2/32)
    (h0 : 0 ≤ a) (ht : t ≤ T) (hr : r ∈ Icc a t) (h1 : t-r ≤ 1)
    {p q : E} (hd : 0 < td p q) (hβ : β ≤ 1/4) (hb : 0 ≤ b)
    (hfar : b ≤ td p q ^ (1-β))
    (hlin : let G := fun U => weighted (softened K χ ε) U (Icc a t) (cut t r) p -
                weighted (softened K χ ε) U (Icc a t) (cut t r) q
            ‖G Y - G X‖ ≤ b/2 * gain β (t-r) (td p q)) :
    ‖pair X Y t p q - pair X Y r p q‖ ≤ 5*b/8 * gain β (t-r) (td p q) := by
  let G := fun u (U : Sheet) i => weighted (softened K χ u) U (Icc a t) (cut t r) i
  have hε := he.1.trans_le he.2
  have h₁ (i) : G e X i = X.x t i - ((t-r) • X.v a i + X.x r i) :=
    primitive (hs.1 _ he.1).continuous (regularity_mono hx (Icc_subset_Icc h0 ht))
      (smooth_eq hX h0 ht) hr i
  have h₂ (i) : G ε Y i = Y.x t i - ((t-r) • Y.v a i + Y.x r i) :=
    primitive (hs.1 _ hε).continuous (regularity_mono hy (Icc_subset_Icc h0 ht))
      (smooth_eq hY h0 ht) hr i
  have h₃ (i) : ‖G ε X i - G e X i‖ ≤ (t-r)*(b^2/32) :=
    weighted_gap hε he.1 hs hx h0 ht hr i (hgap i)
  have h₄ : ‖(t-r) • ((Y.v a p - Y.v a q) - (X.v a p - X.v a q))‖ ≤ (t-r)*(b^2/32) := by
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
    exact mul_le_mul_of_nonneg_left (hv p q) (sub_nonneg.mpr hr.2)
  have heq : pair X Y t p q - pair X Y r p q =
      ((G ε Y p - G ε Y q) - (G ε X p - G ε X q)) +
      ((G ε X p - G e X p) - (G ε X q - G e X q)) +
      (t-r) • ((Y.v a p - Y.v a q) - (X.v a p - X.v a q)) := by
    rw [pair,pair,h₁,h₁,h₂,h₂]
    simp only [smul_sub]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hlin
    ((norm_sub_le _ _).trans (add_le_add (h₃ p) (h₃ q))))) h₄).trans
    (budget ⟨sub_nonneg.mpr hr.2,h1⟩ ⟨hd,td_le_one _ _⟩ hβ hb hfar))

end ColdSheet.Three.Stability
