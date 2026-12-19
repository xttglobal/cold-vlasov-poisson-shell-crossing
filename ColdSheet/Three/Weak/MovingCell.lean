/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Sections
import ColdSheet.Three.Weak.MovingInverse

/-! # Two estimates in a moving cell

A strip of width u restricts time to O(u/R). The remaining labels
are within O(u), so the spatial estimate gives O(u b²) per time.
A sufficiently slow observer instead loses no factor u/b. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Weak
open Geometry

variable {X Y : Sheet} {w : Window} {t : ℝ} {P : ℝ → E} {S : Set (ℝ × E)}
  {A B D R u b V : ℝ} {g : ℝ × E → ℝ}

theorem moving_cell (hy : MapClass X Y w t) (hP : Continuous P)
    (hA : 0 < A) (ha : SpatialCount Y (w.interval t) A)
    (hB : 0 < B) (hD : 0 < D) (hu : 0 < u) (huR : u ≤ R) (hb : 0 < b)
    (hs : ∀ z ∈ S, z.1 ∈ w.interval t ∧ td (P z.1) (Y.x z.1 z.2) ≤ b)
    (hg : ∀ x ∈ S, |g x| ≤ B*R)
    (hh : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ u → td x.2 y.2 + |(x.1-y.1)*R| ≤ D*u) :
    ((volume.restrict (w.interval t)).prod dq).real S ≤
      (2*A*(2*B+1)*D^2)*u*b^2 := by
  have hR := hu.trans_le huR
  haveI : IsFiniteMeasure (volume.restrict (w.interval t)) := by unfold Window.interval; infer_instance
  have ht (T : Set (ℝ × E)) (hT : T ⊆ S) (hl : ∀ x ∈ T, ∀ y ∈ T, |g x-g y| ≤ u) :
      ((volume.restrict (w.interval t)).prod dq).real T ≤ A*(D*u)*b^2*(2*(D*u/R)) := by
    rcases T.eq_empty_or_nonempty with rfl|⟨y,hy'⟩
    · rw [measureReal_empty]; positivity
    refine spatial_strip (q := y.2) isClosed_Icc (regularity_continuousOn_x hy.2.1) hP hA ha (by positivity)
      (by positivity) hb y.1 ?_
    intro x hx
    have h := hh _ (hT hx) _ (hT hy') (hl _ hx _ hy')
    rw [abs_mul,abs_of_pos hR] at h
    exact ⟨(hs _ (hT hx)).1,(hs _ (hT hx)).2,
      (le_add_of_nonneg_right (by positivity)).trans h,
      (le_div_iff₀ hR).mpr ((le_add_of_nonneg_left (td_nonneg _ _)).trans h)⟩
  refine (strip_count hu huR hB (by positivity) g hg ht).trans_eq ?_
  field_simp

theorem moving_absorb {a d x : ℝ} (hD : 0 < D) (hd : 0 ≤ d) (_ha : 0 ≤ a)
    (hx : x ≤ (2*D)⁻¹*a) (hh : d+a ≤ D*(b+x)) : d+a ≤ 2*D*b := by
  have h := mul_le_mul_of_nonneg_left hx hD.le
  rw [← mul_assoc,show D*(2*D)⁻¹ = 1/2 by field_simp] at h
  linarith only [h,hh,hd]

end ColdSheet.Three.Weak
