/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Primitive.Estimate
import ColdSheet.Three.ClassicalInterval
import ColdSheet.Three.Statement

/-! # Uniform observation bound down to the hard floor -/
noncomputable section
open Set MeasureTheory Filter Real
namespace ColdSheet.Three.Weak
open Geometry

variable {Γ : Potential} {K : Field}

theorem observation_estimate (hg : IsGreen Γ K) :
    ∀ φ, InG K φ → ∀ R, Classical K φ R (Ico 0 (tStar K φ)) → Inputs R (tStar K φ) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (X : Sheet) (T D : ℝ),
      w.τ = tStar K φ → w.η ≤ δ → w.C₀*w.h ≤ δ → 0 < w.h → w.h ≤ 1 →
      MapClass R X w T → Extension K φ X T → tStar K φ < T → 0 < D →
      BallCount X (Icc 0 T) D → ∃ A L₀ : ℝ, 0 < A ∧ ∀ L : ℝ, L₀ ≤ L →
        ∀ r : ℝ, exp (-12*L) ≤ r → ∀ p : E,
          (∫ s in Icc 0 T, ‖∫ q, hard K r (X.x s p-X.x s q) ∂dq‖) ≤ A * (L*log L) := by
  intro φ hφ R hc hi
  have hτ := (classicalInterval hg hφ.1).2.1
  obtain ⟨δ,hδ,hj⟩ := rank_full hτ hc hi
  refine ⟨δ,hδ,?_⟩
  intro w X T D hw _ hsm hh _ hm hx ht hD hb
  obtain ⟨χ,hχ⟩ := Kernel.mollifier_exists
  obtain ⟨C,hC,hobs⟩ := observation_log hg hχ (hτ.trans ht) hx.2.1 hD hb
    (hj w X T hw hsm hh hm hx.1)
  refine ⟨13*C,exp 1,by positivity,?_⟩
  intro L hL r hr p
  have hL' := (one_le_exp_iff.mpr zero_le_one).trans hL
  have hp := zero_lt_one.trans_le hL'
  have hl := (le_log_iff_exp_le hp).mpr hL
  have hr' := (exp_pos _).trans_le hr
  rcases lt_or_ge r (1/4) with h|h
  · have hv := (le_log_iff_exp_le hr').mpr hr
    have hle : 1-log r ≤ 13*L := by linarith only [hL',hv]
    refine (hobs r ⟨hr',h⟩ p).trans ((mul_le_mul_of_nonneg_left hle hC.le).trans ?_)
    rw [show C*(13*L) = (13*C)*L by ring,← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hl
  · have hz (z : E) : hard K r z = 0 :=
      if_neg (not_lt.mpr ((td_le_one _ _).trans (by linarith only [h])))
    simp only [hz,integral_zero,norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hp.le (zero_le_one.trans hl))

end ColdSheet.Three.Weak
