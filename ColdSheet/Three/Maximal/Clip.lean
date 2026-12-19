/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Primitive.Double
import ColdSheet.Three.Weak.PairField

/-! # Clipping the displacements before smoothing

A radius of one eighth already deletes the entire torus. Replacing its
vector by zero makes all subsequent estimates uniform over every label. -/
noncomputable section
open MeasureTheory Filter Function Set Real
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Geometry

def width (X : Sheet) (a t L : ℝ) (γ : Trajectory) :=
  min (radius X a t L γ) (1/8)

def clipped (X : Sheet) (T a t L s : ℝ) (γ : Trajectory) :=
  if radius X a t L γ ≤ 1/8 ∧ ‖offset X T s γ‖ ≤ radius X a t L γ then offset X T s γ else 0

variable {X : Sheet} {T a t L C κ r R d : ℝ} {Γ χ : Potential} {K : Field}

theorem width_range (X : Sheet) (a t : ℝ) (hκ : exp (-12*L) ≤ 1/8) (γ : Trajectory) :
    width X a t L γ ∈ Icc (exp (-12*L)) (1/8) :=
  ⟨le_min (radius_floor _ _ _ _ _) hκ,min_le_right _ _⟩

theorem width_pos (X : Sheet) (a t L : ℝ) (γ : Trajectory) : 0 < width X a t L γ :=
  lt_min (radius_pos _ _ _ _ _) (by norm_num)

theorem clipped_le (X : Sheet) (T a t L s : ℝ) (γ : Trajectory) :
    ‖clipped X T a t L s γ‖ ≤ width X a t L γ := by
  unfold clipped
  split
  next h => exact le_min h.2 (h.2.trans h.1)
  next => rw [norm_zero]; exact (width_pos _ _ _ _ _).le

theorem hard_clip (K : Field) {s : ℝ} {γ : Trajectory}
    (h : ‖offset X T s γ‖ ≤ radius X a t L γ) (z : E) :
    hard K (radius X a t L γ) z (offset X T s γ) =
      hard K (width X a t L γ) z (clipped X T a t L s γ) := by
  by_cases he : radius X a t L γ ≤ 1/8
  · rw [width,min_eq_left he,clipped,if_pos ⟨he,h⟩]
  have hd : ¬8 * radius X a t L γ < td z 0 := by linarith only [he,td_le_one z 0]
  rw [clipped,if_neg (fun h' => he h'.1),map_zero,hard,if_neg hd,zero_apply]

theorem measurable_width (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (L : ℝ) :
    Measurable (width X a t L) :=
  (measurable_radius hr.2.2.2 ha hat ht L).min measurable_const

theorem measurable_clipped (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (L : ℝ) :
    Measurable (uncurry (clipped X T a t L)) := by
  have hx := measurable_refPos (ha.trans (hat.trans ht)) hr
  have hu : Measurable (uncurry (offset X T)) := measurable_pos.sub hx
  have hw : Measurable (fun p : ℝ × Trajectory => radius X a t L p.2) := (measurable_radius hr.2.2.2 ha hat ht L).comp
    measurable_snd
  exact Measurable.ite ((measurableSet_le hw measurable_const).inter
    (measurableSet_le hu.norm hw)) hu measurable_const

lemma error_scalar (hC : 0 < C) (hr : 0 < r) (hd : 0 < d)
    (hR : r ≤ min R 1) : C*r/(r+d)^4 * r ≤ C * refCost R d := by
  have h₁ := le_add_of_nonneg_right (a := r) hd.le
  have h₂ := le_add_of_nonneg_left (a := d) hr.le
  have h₃ : r^2 * d^2 ≤ (r+d)^4 := by
    refine (mul_le_mul (pow_le_pow_left₀ hr.le h₁ 2) (pow_le_pow_left₀ hd.le h₂ 2)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  have h₄ : r ≤ 10 * min R 1 := by linarith only [hR,hr]
  calc
    _ = C * (r^2 / (r+d)^4) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      unfold refCost
      apply le_min
      · rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact h₃
      rw [← div_eq_mul_inv]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hr.le h₄ 2) (by positivity)
        (pow_le_pow_left₀ hd.le h₂ 4)

theorem clip_error (hg : IsGreen Γ K) (hχ : Mollifier χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T a t L, exp (-12*L) ≤ 1/8 →
      ∀ s γ η, 0 < td (refPair X T s γ η) 0 →
      let w := width X a t L η
      let v := clipped X T a t L s η
      ‖hard K w (refPair X T s γ η) v -
        ∫ z, bump χ (exp (-12*L)) (z-refPos X T s γ) •
          fderiv ℝ (softened K χ w) (z-refPos X T s η) v ∂dq‖ₑ ≤
        ENNReal.ofReal C * weight X T a t L s γ η := by
  obtain ⟨C,hC,h⟩ := hard_average hg hχ
  refine ⟨C,hC,?_⟩
  intro X T a t L hκ s γ η hd w v
  have hw := width_range X a t hκ η
  have hp := width_pos X a t L η
  have hh := h w ⟨hp,hw.2.trans_lt (by norm_num)⟩ _ ⟨exp_pos _,hw.1⟩
    (refPos X T s γ) (refPos X T s η) v
  have hR : w ≤ min (max (radius X a t L γ) (radius X a t L η)) 1 :=
    le_min ((min_le_left _ _).trans (le_max_right _ _)) (hw.2.trans (by norm_num))
  rw [← ofReal_norm,weight,← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  refine hh.trans ((mul_le_mul_of_nonneg_left (clipped_le _ _ _ _ _ _ _) (by positivity)).trans
    ((error_scalar hC hp hd hR).trans ?_))
  simp only [pairCharge,refPair,Limit.td_sub,charge]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (rivalCost_nonneg _ _ _)) hC.le

end ColdSheet.Three.Weak
