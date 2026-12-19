/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Transverse

/-! # Each fixed label has at most one singular time in the crossing window -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {τ t : ℝ} {w : Window}

lemma class_close (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hw : w.τ = τ) (hy : MapClass X Y w t) {s : ℝ} (hs : s ∈ w.interval t) (q : E) :
    ‖Y.x s q - X.x τ q‖ + ‖A Y s q - A X τ q‖ ≤ w.C₀ * w.h := by
  have hx := (endpoint_periodic hτ hc hi).1
  have hyx := (hy.2.1.1 s hs).1
  have hpx : Periodic3 (fun p => Y.x s p - X.x τ p) := by
    intro p r he
    have h1 : Y.x s p - p = Y.x s r - r := hyx _ _ he
    have h2 : X.x τ p - p = X.x τ r - r := hx _ _ he
    calc
      _ = (Y.x s p - p) - (X.x τ p - p) := by abel
      _ = _ := by rw [h1,h2]; abel
  have hpa : Periodic3 (fun p => A Y s p - A X τ p) := fun p r he =>
    congrArg₂ (· - ·) (lift_deriv hyx _ _ he) (lift_deriv hx _ _ he)
  have hcs : Continuous (A Y s) := by
    have hf : Continuous (fun q : E => (s,q)) := continuous_const.prodMk continuous_id
    exact hy.2.1.2.2.1.comp_continuous hf (fun q => ⟨hs, mem_univ _⟩)
  obtain ⟨_,_,hB⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  have hcx := continuous_of_holder (by norm_num) (hB τ ⟨hτ.le,le_rfl⟩).1
  obtain ⟨Cx,hCx⟩ := periodic_bounded hpx
    ((hy.2.1.2.1 s hs).continuous.sub hi.2.2.1.continuous)
  obtain ⟨Ca,hCa⟩ := periodic_bounded hpa (hcs.sub hcx)
  have hb := (hy.2.2.2.2.2.2 s hs).2.1
  rw [hw] at hb
  have hbx : BddAbove (range fun p => ‖Y.x s p - X.x τ p‖) :=
    ⟨Cx, forall_mem_range.mpr hCx⟩
  have hba : BddAbove (range fun p => ‖A Y s p - A X τ p‖) :=
    ⟨Ca, forall_mem_range.mpr hCa⟩
  exact (add_le_add (le_ciSup hbx q) (le_ciSup hba q)).trans hb

theorem single_zero (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Y : Sheet) (w : Window) (t : ℝ), w.τ = τ →
      w.η ≤ δ → w.C₀ * w.h ≤ δ → MapClass X Y w t → ∀ q,
        {s | s ∈ w.interval t ∧ J Y s q = 0}.Subsingleton := by
  obtain ⟨δ,hd,htube⟩ := transverse_tube hτ hc hi
  refine ⟨δ,hd,fun Y w t hw hη hsmall hy q => ?_⟩
  have hclose {s} (hs : s ∈ w.interval t) : ‖A Y s q - A X τ q‖ ≤ δ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((class_close hτ hc hi hw hy hs q).trans hsmall)
  have hno {u v} (hu : u ∈ w.interval t) (hv : v ∈ w.interval t) (huv : u < v)
      (hju : J Y u q = 0) (hjv : J Y v q = 0) : False := by
    have hstep := gradient_step (X := Y) (W := X.v τ) (convex_Icc _ _) hu hv
      (fun r hr => (hy.2.1.1 r hr).2.2) (hy.2.1.2.1 u hu) (hy.2.1.2.1 v hv)
      hi.2.2.2.1 hd.le (fun r hr p q' => (class_velocity hτ hc hi hw hy hr p q').trans
        (mul_le_mul_of_nonneg_right hη (norm_nonneg _))) q
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr huv)] at hstep
    exact segment_no_return (B₀ := DV X τ q) (sub_pos.mpr huv)
      (fun M V hm hV => htube q _ M V (hclose hu) hm hV hju)
      (hclose hu) (hclose hv) hstep (hju.trans hjv.symm)
  intro u hu v hv
  exact le_antisymm (le_of_not_gt fun hvu => hno hv.1 hu.1 hvu hv.2 hu.2)
    (le_of_not_gt fun huv => hno hu.1 hv.1 huv hu.2 hv.2)

/-- The spatial marginal criterion of Section 7.5, before and across the crossing. -/
theorem single_zero_full (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (T : ℝ), w.τ = τ → w.η ≤ δ →
      w.C₀ * w.h ≤ δ → MapClass X X w T → ∀ q, {s | s ∈ Icc 0 T ∧ J X s q = 0}.Subsingleton := by
  obtain ⟨δ,hd,h⟩ := single_zero hτ hc hi
  refine ⟨δ,hd,fun w T hw hη hsmall hy q => ?_⟩
  suffices sub : {s | s ∈ Icc 0 T ∧ J X s q = 0} ⊆
      {s | s ∈ w.interval T ∧ J X s q = 0} from
    fun _ hu _ hv => h X w T hw hη hsmall hy q (sub hu) (sub hv)
  rintro s ⟨hs,hj⟩
  have hstart : w.start ≤ τ := by
    have h1 := hy.1.1
    have h2 := hy.1.2
    unfold Window.start at h1 ⊢
    linarith only [hw,h1,h2]
  have hsτ : τ ≤ s := le_of_not_gt fun hlt => (hc.2 s ⟨hs.1,hlt⟩ q).ne' hj
  exact ⟨⟨hstart.trans hsτ, hs.2⟩, hj⟩

end ColdSheet.Three.Geometry
