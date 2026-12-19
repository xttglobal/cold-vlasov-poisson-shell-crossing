/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Weights

/-! # From the linear operator estimate to a contraction on separated pairs -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

private lemma quarter {h σ : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1)
    (hσ : h ^ (1/4 : ℝ) ≤ σ) : Real.sqrt h ≤ σ := by
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_le_rpow_of_exponent_ge' hh h1 (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 ≤ 1/2)).trans hσ

private lemma power_cap {h σ d W a : ℝ} (hw : 0 ≤ W) (hw' : W ≤ h)
    (h1 : h ≤ 1) (hσ : h ^ (1/4 : ℝ) ≤ σ) (ha : a ≤ 1/4)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    W ^ (1 - a) ≤ σ * cap h d := by
  have hs := (Real.rpow_nonneg (hw.trans hw') _).trans hσ
  calc
    _ ≤ W ^ (1/4 + 1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' hw (hw'.trans h1) (by norm_num) (by linarith)
    _ = W ^ (1/4 : ℝ) * Real.sqrt W := by
      rw [Real.rpow_add_of_nonneg hw (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
    _ ≤ _ := mul_le_mul ((Real.rpow_le_rpow hw hw' (by norm_num : (0:ℝ) ≤ 1/4)).trans hσ)
      ((Real.sqrt_le_sqrt hw').trans (cap_ge_sqrt h1 hd hd1)) (Real.sqrt_nonneg _) hs

private lemma budget {B C σ z m W A J : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hz : 0 ≤ z) (hm : 0 ≤ m) (hσ : 20 * C * σ ≤ 1)
    (hW : W ≤ σ * m) (ha : A ≤ σ * m * z) (hj : J ≤ 4 * (σ * m) * z) :
    C * B * (W * z + A) + C * (B+B) * J ≤ B/2 * (z * m) := by
  calc
    _ ≤ C * B * (σ*m*z + σ*m*z) + C * (B+B) * (4 * (σ*m) * z) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hW hz) ha)
        (mul_nonneg hC hB)) (mul_le_mul_of_nonneg_left hj (mul_nonneg hC (add_nonneg hB hB)))
    _ = 20 * C * σ * (B/2 * (z*m)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (div_nonneg hB (by norm_num)) (mul_nonneg hz hm)) hσ

/-- Both uses of the linear estimate in the comparison argument, with
one numerical smallness condition. -/
theorem linear_cut {K : Field} {χ : Potential} {Z Y : Sheet} {U : ℝ → Field}
    {w : Window} {t r ε C b σ : ℝ} (hlin : LinearEstimate K χ Z w ε C)
    (hdata : LinearData K χ Z Y U w (cut t r) t ε b b b)
    (hC : 0 ≤ C) (ha : w.aMax ≤ 1/4) (hσ : 20 * C * σ ≤ 1)
    (hrt : r ≤ t) (h1 : t-r ≤ 1) (hshort : (t-r) ^ (1/4 : ℝ) ≤ σ)
    (hslope : ∀ z ∈ w.interval t, cut t r z ≤ σ * (w.α z - w.α t))
    {p q : E} (hd : 0 < td p q) (hfar : b ≤ td p q ^ (1 - w.α t)) :
    let V := linearForce (softened K χ ε) Y U w t (cut t r)
    ‖V p - V q‖ ≤ b/2 * gain (w.α t) (t-r) (td p q) := by
  have core := hlin Y U (cut t r) t b b b hdata p q hd hfar
  have hmap := hdata.2.2.2.2.1
  have ht : t ∈ w.interval t := ⟨hmap.1.1, le_rfl⟩
  have hd1 := td_le_one p q
  have hσ' := quarter (sub_nonneg.mpr hrt) h1 hshort
  have hσ0 := (Real.sqrt_nonneg _).trans hσ'
  have hm := (Real.sqrt_nonneg _).trans (cap_ge_sqrt h1 hd.le hd1)
  have hlam := fun {ρ} (hρ : ρ ∈ Icc (td p q) 1) =>
    lambda_cut ht.1 hrt h1 hσ' hmap.2.2.1 hslope hd hρ
  have ha' := ((hmap.2.2.2.2.2.2 t ht).1.2.trans ha)
  have hw := power_cap (Real.iSup_nonneg fun _ => abs_nonneg _)
    (weightSup_cut (w := w) ht.1 hrt) h1 hshort ha hd.le hd1
  refine core.trans (budget hdata.2.2.1 hC (Real.rpow_nonneg hd.le _) hm hσ hw
    (hlam ⟨le_rfl,hd1⟩) (tail_bound hd hd1 ha' (mul_nonneg hσ0 hm) _ ?_))
  intro ρ hρ
  have hr := hd.le.trans hρ.1
  exact ⟨mul_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg hr _)) (sub_nonneg.mpr ((Real.log_nonpos hr hρ.2).trans zero_le_one)), hlam hρ⟩

end ColdSheet.Three.Sheet
