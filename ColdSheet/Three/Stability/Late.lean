/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Stability.Contraction
import ColdSheet.Three.Geometry.Velocity

/-! # A late increment uses only the tolerance about the common endpoint -/
noncomputable section
open Set
namespace ColdSheet.Three.Stability
open Geometry Sheet
variable {R X Y : Sheet} {φ : Potential} {K : Field} {w : Window} {T : ℝ}

theorem late_increment (hτ : 0 < w.τ) (hc : Classical K φ R (Ico 0 w.τ)) (hi : Inputs R w.τ)
    (hx : MapClass R X w T) (hy : MapClass R Y w T) (hη : w.η ≤ 1/4)
    (t) (ht : t ∈ w.interval T) (r) (hr : r ∈ w.interval t) (p q : E) :
    ‖pair X Y t p q - pair X Y r p q‖ ≤ 2*(1/4) * td p q * (t-r) := by
  let v := fun u => (Y.v u p - Y.v u q) - (X.v u p - X.v u q)
  have hd (u) (hu : u ∈ w.interval T) :
      HasDerivWithinAt (fun i => pair X Y i p q) (v u) (w.interval T) u := by
    have dx := (hx.2.1.1 u hu).2.2
    have dy := (hy.2.1.1 u hu).2.2
    exact ((dy p).sub (dy q)).sub ((dx p).sub (dx q))
  have hb (u) (hu : u ∈ w.interval T) : ‖v u‖ ≤ 2*(1/4) * td p q := by
    have H (Z : Sheet) (hz : MapClass R Z w T) :
        ‖(Z.v u p-Z.v u q)-(R.v w.τ p-R.v w.τ q)‖ ≤ 1/4 * td p q := by
      have hp : Periodic3 (Z.v u - R.v w.τ) := fun x y he => by
        simp only [Pi.sub_apply,(hz.2.1.1 u hu).2.1 x y he,(endpoint_periodic hτ hc hi).2 x y he]
      rw [sub_sub_sub_comm]
      exact (periodic_lip hp (class_velocity hτ hc hi rfl hz hu) p q).trans
        (mul_le_mul_of_nonneg_right hη (td_nonneg _ _))
    rw [two_mul,add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (R.v w.τ p-R.v w.τ q) _).trans
      (add_le_add (H Y hy) ((norm_sub_rev _ _).le.trans (H X hx)))
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show r ∈ w.interval T from ⟨hr.1,hr.2.trans ht.2⟩) ht
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.2)] at h

end ColdSheet.Three.Stability
