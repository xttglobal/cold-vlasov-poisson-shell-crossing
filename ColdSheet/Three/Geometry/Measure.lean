/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Torus

/-! # A space-time diameter bound on the Euclidean cover

The three coordinate events on the torus have product measure. This avoids
cutting a ball into separate pieces along the seams of a fundamental cube. -/
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ColdSheet.Three.Geometry

lemma circle_le_td (x y : E) (i : Fin 3) : dist (proj x i) (proj y i) ≤ td x y := by
  unfold td torusDist
  rw [← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => dist (proj x j) (proj y j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma box_bound (x : E) {R : ℝ} (hR : 0 < R) :
    dq.real (proj ⁻¹' (univ.pi (fun i => closedBall (proj x i) R))) ≤ (2 * R)^3 := by
  have hm : MeasurableSet (univ.pi (fun i => closedBall (proj x i) R)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_closedBall)
  rw [measureReal_def,← Measure.map_apply continuous_proj.measurable hm, map_proj_dq]
  change ((Measure.pi fun _ : Fin 3 => (volume : Measure UnitAddCircle))
    (univ.pi (fun i => closedBall (proj x i) R))).toReal ≤ _
  rw [Measure.pi_pi]
  simp only [AddCircle.volume_closedBall, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ min (1:ℝ) (2*R)
      from le_min zero_le_one (by positivity))]
  exact pow_le_pow_left₀ (le_min zero_le_one (by positivity)) (min_le_right _ _) _

theorem diameter_volume : ∃ C : ℝ, 0 < C ∧
    ∀ (I : Set ℝ) (S : Set (ℝ × E)) (R T : ℝ), 0 < R → 0 < T →
      (∀ x ∈ S, ∀ y ∈ S, td x.2 y.2 ≤ R ∧ |x.1-y.1| ≤ T) →
      ((volume.restrict I).prod dq).real S ≤ C * T * R^3 := by
  refine ⟨16, by norm_num, ?_⟩
  intro I S R T hR hT h
  rcases S.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · rw [measureReal_empty]; positivity
  let B := proj ⁻¹' (univ.pi (fun i => closedBall (proj y.2 i) R))
  have hsub : S ⊆ closedBall y.1 T ×ˢ B := by
    intro x hx
    refine ⟨mem_closedBall.mpr (by rw [Real.dist_eq]; exact (h x hx y hy).2), ?_⟩
    exact fun i _ => mem_closedBall.mpr ((circle_le_td x.2 y.2 i).trans (h x hx y hy).1)
  have ht : (volume.restrict I).real (closedBall y.1 T) ≤ 2*T := by
    have ha := Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := I) (closedBall y.1 T)
    rw [Real.volume_closedBall] at ha
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hfin : volume.restrict I (closedBall y.1 T) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (Measure.restrict_le_self _)
  refine (measureReal_mono hsub (by rw [Measure.prod_prod]; finiteness)).trans ?_
  rw [measureReal_prod_prod]
  exact (mul_le_mul ht (box_bound y.2 hR) measureReal_nonneg (by positivity)).trans_eq (by ring)

end ColdSheet.Three.Geometry
