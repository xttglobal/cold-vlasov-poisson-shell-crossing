/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Measure
import ColdSheet.Three.Geometry.Distance
import ColdSheet.Three.Before.Matrix
import ColdSheet.Three.Limit.Annuli

/-! # Slicing by one label coordinate -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (region scale_pos)

def eraseCoord (i : Fin 3) : Mat :=
  ContinuousLinearMap.id ℝ E - (EuclideanSpace.proj i : E →L[ℝ] ℝ).smulRight (axes i)

lemma eraseCoord_apply (i j : Fin 3) (x : E) :
    eraseCoord i x j = if j = i then 0 else x j := by
  change (x - x i • axes i) j = _
  by_cases h : j = i
  · subst j
    simp [axes,EuclideanSpace.basisFun_apply]
  · simp [axes,EuclideanSpace.basisFun_apply,h,Ne.symm h]

lemma eraseCoord_eq (i : Fin 3) {x : E} (h : x i = 0) : eraseCoord i x = x := by
  change x - x i • axes i = x
  rw [h,zero_smul,sub_zero]

lemma eraseCoord_proj (i : Fin 3) {x y : E} (h : proj x = proj y) :
    proj (eraseCoord i x) = proj (eraseCoord i y) := by
  funext j
  change ((eraseCoord i x j) : UnitAddCircle) = ((eraseCoord i y j) : UnitAddCircle)
  rw [eraseCoord_apply,eraseCoord_apply]
  split
  · rfl
  · exact congrFun h j

lemma eraseCoord_nearest (i : Fin 3) (x : E) :
    ∃ z : E, z i = 0 ∧ proj z = proj (eraseCoord i x) ∧ ‖z‖ = td (eraseCoord i x) 0 := by
  refine ⟨wrap (eraseCoord i x),?_,proj_wrap _,?_⟩
  · change eraseCoord i x i - round (eraseCoord i x i) = 0
    simp [eraseCoord_apply]
  · simpa only [sub_zero] using norm_wrap (eraseCoord i x) 0

lemma eraseCoord_count (i : Fin 3) (j : ℕ) :
    dq.real (region (fun z => td (eraseCoord i z) 0) j) ≤ 4 * scale j ^ 2 := by
  let R := scale j
  let B (k : Fin 3) : Set UnitAddCircle := if k = i then univ else closedBall 0 R
  let S := (univ : Set (Fin 3)).pi B
  have hm : MeasurableSet S := MeasurableSet.univ_pi (fun k => by
    unfold B
    split
    · exact MeasurableSet.univ
    · exact measurableSet_closedBall)
  have hs : region (fun z => td (eraseCoord i z) 0) j ⊆ proj ⁻¹' S := by
    intro z hz k _
    by_cases h : k = i
    · simp [B,h]
    rw [show B k = closedBall 0 R by simp [B,h],mem_closedBall]
    have hh := (circle_le_td (eraseCoord i z) 0 k).trans hz
    rw [proj_zero,Pi.zero_apply] at hh
    change dist ((eraseCoord i z k) : UnitAddCircle) 0 ≤ R at hh
    rw [eraseCoord_apply,if_neg h] at hh
    exact hh
  refine (measureReal_mono hs).trans ?_
  rw [measureReal_def,← Measure.map_apply continuous_proj.measurable hm,map_proj_dq]
  change ((Measure.pi fun _ : Fin 3 => (volume : Measure UnitAddCircle))
    (univ.pi B)).toReal ≤ _
  rw [Measure.pi_pi,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he : volume (B i) = 1 := by simp [B]
  have hx : ∏ k ∈ Finset.univ.erase i, volume (B k) =
      (ENNReal.ofReal (min 1 (2*R)))^2 := by
    have hh (k) (hk : k ∈ Finset.univ.erase i) : volume (B k) = ENNReal.ofReal (min 1 (2*R)) := by
      unfold B
      rw [if_neg (Finset.mem_erase.mp hk).1,AddCircle.volume_closedBall]
    rw [Finset.prod_congr rfl hh,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hR : 0 < R := scale_pos j
  rw [he,mul_one,hx,ENNReal.toReal_pow,ENNReal.toReal_ofReal (le_min zero_le_one (by positivity))]
  exact (pow_le_pow_left₀ (le_min zero_le_one (by positivity)) (min_le_right _ _) 2).trans_eq
    (by unfold R; ring)

end ColdSheet.Three.Geometry
