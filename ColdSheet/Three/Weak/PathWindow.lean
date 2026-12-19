/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.EarlyTube
import ColdSheet.Three.Weak.LateTube

/-! # Section 9.1, the moving path estimate on the full interval

The velocity scale is L⁴ times the displacement scale, as supplied by
the single-radius comparison in Weak.Radius. -/
noncomputable section
open Set MeasureTheory Real
namespace ColdSheet.Three.Weak

variable {K : Field} {φ : Potential} {R : Sheet} {τ : ℝ}

theorem path_window (hτ : 0 < τ) (hc : Classical K φ R (Ico 0 τ)) (hi : Inputs R τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (X : Sheet) (T : ℝ), w.τ = τ → w.η ≤ δ →
      w.C₀ * w.h ≤ δ → 0 < w.h → w.h ≤ 1 → MapClass R X w T →
      Classical K φ X (Ico 0 τ) → Regularity X (Icc 0 T) → PathEstimate X T := by
  obtain ⟨δ,C,hδ,hC,hlate⟩ := late_tube hτ hc hi
  refine ⟨δ,hδ,?_⟩
  intro w X T hw hη hsm hh hh1 hm hcx hr
  have hs : w.start < τ := by
    unfold Window.start
    rw [hw]
    exact sub_lt_self _ (half_pos hh)
  obtain ⟨D,hD,hearly⟩ := early_tube hcx hs
  refine path_of_tube hr ⟨D+C,add_pos hD hC,?_⟩
  intro a t ha _hat ht q P r L hP hL hk hpos hvel b hb
  have h₁ := hearly P hP (Icc a t) b hb.1
  have h₂ := hlate w X T hw hη hsm hh1 hm _ q P r L hP hL hk hpos hvel b hb
  refine (split_tube ha ht w.start).trans ((add_le_add h₁ h₂).trans ?_)
  rw [add_mul,add_mul]
  refine add_le_add ?_ le_rfl
  have hl := (one_le_exp_iff.mpr zero_le_one).trans hL
  have hp := (exp_pos _).trans_le hk
  have h : b ≤ r*log L + L*b := le_add_of_nonneg_of_le
    (mul_nonneg hp.le (log_nonneg hl)) (le_mul_of_one_le_left hb.1.le hl)
  rw [show D*b^3 = D*b^2*b by ring]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem row_window {K : Field} {φ : Potential} {R : Sheet}
    (hτ : 0 < tStar K φ) (hc : Classical K φ R (Ico 0 (tStar K φ)))
    (hi : Inputs R (tStar K φ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (X : Sheet) (T D : ℝ),
      w.τ = tStar K φ → w.η ≤ δ → w.C₀ * w.h ≤ δ → 0 < w.h → w.h ≤ 1 →
      MapClass R X w T → Extension K φ X T → 0 ≤ D → BallCount X (Icc 0 T) D →
      RowEstimate K X T := by
  obtain ⟨δ,hδ,h⟩ := path_window hτ hc hi
  exact ⟨δ,hδ,fun w X T _ hw hη hsm hh hh1 hm he hD hcount =>
    row_of_path he.2.1.2.1 hD hcount (h w X T hw hη hsm hh hh1 hm he.1 he.2.1.2.1)⟩

end ColdSheet.Three.Weak
