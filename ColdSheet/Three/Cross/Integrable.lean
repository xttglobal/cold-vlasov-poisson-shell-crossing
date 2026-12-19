/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Term

/-! # Measurability of the upper envelope and the contact costs -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry
variable {K : Field} {χ : Potential} {X Y : Sheet} {U : ℝ → Field}
  {w : Window} {f : ℝ → ℝ} {t ε b B B' r d : ℝ}

lemma speedWeight_integrable (hχ : Mollifier χ) (he : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B') (p : E) {d : ℝ} (hd : 0 < d) :
    Integrable (speedWeightTerm χ ε Y w t f p d) (winMeasure w t) := by
  classical
  let D := fun z : ℝ × E => td z.2 p
  have hm : Measurable D := (source_dist_cont p).measurable
  let g := fun z => min (weightSup w t f) (d/D z) * D z ^ w.α t
  have hg : Measurable g := by unfold g; fun_prop
  have hy := h.2.2.2.2.1
  have hb := bumpValue_integrable hχ he hy p
  have ht : t ∈ w.interval t := right_mem_Icc.mpr hy.1.1
  have ha := hy.2.2.2.1.le.trans (hy.2.2.2.2.2.2 t ht).1.1
  have hw : 0 ≤ weightSup w t f := Real.iSup_nonneg fun _ => abs_nonneg _
  let S := {z : ℝ × E | d ≤ D z}
  have hs : MeasurableSet S := measurableSet_le measurable_const hm
  have hs' : Measurable (S.indicator g) := hg.indicator hs
  have hi := hb.abs.mul_bdd (c := weightSup w t f) hs'.aestronglyMeasurable (by
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,Real.norm_eq_abs]
      have hn : 0 ≤ d/D z := div_nonneg hd.le (td_nonneg _ _)
      unfold g
      rw [abs_of_nonneg (mul_nonneg (le_min hw hn) (Real.rpow_nonneg (td_nonneg _ _) _))]
      exact (mul_le_of_le_one_right (le_min hw hn)
        (Real.rpow_le_one (td_nonneg _ _) (td_le_one _ _) ha)).trans (min_le_left _ _)
    · rw [indicator_of_notMem hz,norm_zero]
      exact hw)
  exact hi.congr (Eventually.of_forall fun z => by
    change |bumpValue χ ε Y p z| * S.indicator g z =
      S.indicator (fun x => |bumpValue χ ε Y p x| * g x) z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,indicator_of_mem hz]
    · rw [indicator_of_notMem hz,mul_zero,indicator_of_notMem hz])

end ColdSheet.Three.Geometry
