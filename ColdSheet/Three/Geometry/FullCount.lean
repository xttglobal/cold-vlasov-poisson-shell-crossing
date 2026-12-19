/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.EarlyCount

/-! # The ball count on the full interval, uniform for nearby softened maps -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window} {τ t k : ℝ}

theorem compact_count (a : ℝ) (hk : 0 < k) :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : Sheet, (∀ s ∈ Icc 0 a, Lift (Y.x s)) →
      (∀ s ∈ Icc 0 a, ∀ p q, k * td p q ≤ td (Y.x s p) (Y.x s q)) →
      BallCount Y (Icc 0 a) D := by
  obtain ⟨C,hC,hd⟩ := diameter_volume
  let D := C * (|a|+1) * (2/k)^3
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,fun Y hl hb q n => ?_⟩
  rw [nearby_measure measurableSet_Icc hl]
  have hρ : 0 < scale n := pow_pos (by norm_num) _
  let S := nearby Y (Icc 0 a) (rep (proj q)) (scale n)
  have hdist (x) (hx : x ∈ S) : td x.2 (rep (proj q)) ≤ scale n/k :=
    (le_div_iff₀ hk).mpr (by rw [mul_comm]; exact (hb _ hx.1 _ _).trans hx.2)
  refine (hd _ S (2*(scale n/k)) (|a|+1) (by positivity) (by positivity) ?_).trans ?_
  · intro x hx y hy
    have h₁ := hx.1
    have h₂ := hy.1
    refine ⟨(td_triangle _ (rep (proj q)) _).trans ?_,abs_le.mpr
      ⟨by linarith only [h₁.1,h₂.2,le_abs_self a],by linarith only [h₁.2,h₂.1,le_abs_self a]⟩⟩
    rw [td_comm (rep _),two_mul]
    exact add_le_add (hdist x hx) (hdist y hy)
  · calc
      _ = D * scale n^3 := by unfold D; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hD.le (le_add_of_nonneg_left (Nat.cast_nonneg _)))
        (pow_nonneg hρ.le _)

lemma combine_counts {I J S : Set ℝ} {C D : ℝ}
    [IsFiniteMeasure (volume.restrict I)] [IsFiniteMeasure (volume.restrict J)]
    (hI : BallCount Y I C) (hJ : BallCount Y J D) (h : S ⊆ I ∪ J) :
    BallCount Y S (C+D) := by
  have ht : volume.restrict S ≤ volume.restrict I + volume.restrict J :=
    (Measure.restrict_mono h le_rfl).trans (Measure.restrict_union_le _ _)
  have hp := Measure.prod_mono ht (le_rfl : dq ≤ dq)
  rw [Measure.add_prod] at hp
  intro q n
  let V := {x : ℝ × E | td (Y.x x.1 q) (Y.x x.1 x.2) ≤ scale n}
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) (hp V)
  rw [← measureReal_def, ← measureReal_def, measureReal_add_apply] at hh
  rw [add_mul,add_mul]
  exact hh.trans (add_le_add (hI q n) (hJ q n))

lemma count_subset {I J : Set ℝ} {C : ℝ} [IsFiniteMeasure (volume.restrict J)]
    (hJ : BallCount Y J C) (h : I ⊆ J) : BallCount Y I C := by
  have ht : volume.restrict I ≤ volume.restrict J := Measure.restrict_mono h le_rfl
  have hp := Measure.prod_mono ht (le_rfl : dq ≤ dq)
  exact fun q n => (ENNReal.toReal_mono (measure_ne_top _ _) (hp _)).trans (hJ q n)

theorem ball_count_full (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Window, w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      0 < w.h → w.h ≤ 1 → ∃ D : ℝ, 0 < D ∧ ∀ Y T, Regularity Y (Icc 0 T) →
      (∀ s ∈ Icc 0 w.start, ∀ q, ‖A Y s q - A X s q‖ ≤ δ * w.h) →
      MapClass X Y w T → BallCount Y (Icc 0 T) D := by
  obtain ⟨ε,C,hε,hC,hlate⟩ := ball_count hτ hc hi
  obtain ⟨k,hk,hl⟩ := lower_pre hτ hc hi
  let δ := min ε (k/4)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,fun w hw hη hsm hh hh1 => ?_⟩
  obtain ⟨D,hD,hearly⟩ := compact_count w.start (mul_pos hδ hh)
  refine ⟨D+C,add_pos hD hC,fun Y T hr he hy => ?_⟩
  have hsub : Icc 0 w.start ⊆ Icc 0 T := Icc_subset_Icc_right hy.1.1
  have hpre : BallCount Y (Icc 0 w.start) D := by
    apply hearly Y (fun s hs => (hr.1 _ (hsub hs)).1)
    intro s hs
    have hle : w.h/2 ≤ τ-s := by
      have ha := hs.2
      unfold Window.start at ha
      linarith only [ha,hw]
    have hs' : s ∈ Ico 0 τ := ⟨hs.1,sub_pos.mp ((half_pos hh).trans_le hle)⟩
    apply perturb_lower (hc.1.2.1 s hs').1 (hr.1 _ (hsub hs)).1
      ((smooth_slice hc hs').differentiable one_ne_zero) (hr.2.1 _ (hsub hs)) _ (he s hs)
    intro p q
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (td_nonneg p q)) (hl s hs' p q)
    have hd : δ ≤ k/4 := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_right hd hh.le, mul_le_mul_of_nonneg_left hle hk.le]
  have heps : δ ≤ ε := min_le_left _ _
  have hpost := hlate w Y T hw (hη.trans heps) (hsm.trans heps) hh1 hy
  haveI : IsFiniteMeasure (volume.restrict (w.interval T)) := by unfold Window.interval; infer_instance
  apply combine_counts hpre hpost
  intro s hs
  rcases le_total s w.start with h|h
  · exact Or.inl ⟨hs.1,h⟩
  · exact Or.inr ⟨h,hs.2⟩

end ColdSheet.Three.Geometry
