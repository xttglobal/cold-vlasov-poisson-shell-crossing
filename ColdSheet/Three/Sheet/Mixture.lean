/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Blend

/-! # Convexity of the class of maps in Section 5.2
The sum of two suprema can be checked at two independent labels. -/
noncomputable section
open Set MeasureTheory Filter
open ColdSheet.Three.Geometry
namespace ColdSheet.Three.Sheet

variable {R X Y : Sheet} {w : Window} {s t a : ℝ}

lemma two_sup_le {f g : E → ℝ} {b : ℝ} (h : ∀ p q, f p + g q ≤ b) :
    (⨆ p, f p) + (⨆ q, g q) ≤ b := by
  rw [← le_sub_iff_add_le]
  refine ciSup_le fun p => ?_
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  exact ciSup_le fun q => le_sub_iff_add_le.mpr (by rw [add_comm]; exact h p q)

lemma class_errors (hR : Lift (R.x w.τ)) (hRd : Differentiable ℝ (R.x w.τ))
    (hRA : Continuous (A R w.τ)) (hX : MapClass R X w t) (hs : s ∈ w.interval t) :
    ∀ p q, ‖X.x s p - R.x w.τ p‖ + ‖A X s q - A R w.τ q‖ ≤ w.C₀ * w.h := by
  have hl := (hX.2.1.1 s hs).1
  have hp : Periodic3 (fun q => X.x s q - R.x w.τ q) := by
    intro p q hpq
    have h := congrArg₂ (· - ·) (hl p q hpq) (hR p q hpq)
    rwa [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h
  have hp' : Periodic3 (fun q => A X s q - A R w.τ q) := by
    intro p q hpq
    unfold A
    exact congrArg₂ (· - ·) (lift_deriv hl p q hpq) (lift_deriv hR p q hpq)
  have hc : Continuous (A X s) :=
    hX.2.1.2.2.1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hs,mem_univ _⟩)
  obtain ⟨B,hB⟩ := periodic_bounded hp ((hX.2.1.2.1 s hs).continuous.sub hRd.continuous)
  obtain ⟨C,hC⟩ := periodic_bounded hp' (hc.sub hRA)
  have hb : BddAbove (range fun q => ‖X.x s q-R.x w.τ q‖) :=
    ⟨B,by rintro _ ⟨p,rfl⟩; exact hB p⟩
  have hc' : BddAbove (range fun q => ‖A X s q-A R w.τ q‖) :=
    ⟨C,by rintro _ ⟨p,rfl⟩; exact hC p⟩
  exact fun p q => (add_le_add (le_ciSup hb p) (le_ciSup hc' q)).trans
    (hX.2.2.2.2.2.2 s hs).2.1

private lemma blend_two {b : ℝ} {x y : E} {u v : Mat} (ha : a ∈ Icc (0:ℝ) 1)
    (hx : ‖x‖ + ‖u‖ ≤ b) (hy : ‖y‖ + ‖v‖ ≤ b) :
    ‖blend a x y‖ + ‖blend a u v‖ ≤ b := by
  apply (add_le_add (blend_norm ha (le_refl ‖x‖) (le_refl ‖y‖))
    (blend_norm ha (le_refl ‖u‖) (le_refl ‖v‖))).trans
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha.2),
    mul_le_mul_of_nonneg_left hy ha.1]

theorem mapClass_mix (hR : Lift (R.x w.τ)) (hRd : Differentiable ℝ (R.x w.τ))
    (hRA : Continuous (A R w.τ)) (hX : MapClass R X w t) (hY : MapClass R Y w t)
    (ha : a ∈ Icc (0:ℝ) 1) : MapClass R (mix X Y a) w t := by
  have hx := hX.2.1
  have hy := hY.2.1
  refine ⟨hX.1,mix_regular hx hy ha,hX.2.2.1,hX.2.2.2.1,hX.2.2.2.2.1,?_,?_⟩
  · intro q
    rw [mix_A a hx hy (left_mem_Icc.mpr hX.1.1),blend_sub_const]
    exact blend_le ha (hX.2.2.2.2.2.1 q) (hY.2.2.2.2.2.1 q)
  intro s hs
  obtain ⟨hsα,_,hd,hA,hv⟩ := hX.2.2.2.2.2.2 s hs
  obtain ⟨_,_,hd',hA',hv'⟩ := hY.2.2.2.2.2.2 s hs
  refine ⟨hsα,?_,?_,?_,?_⟩
  · apply two_sup_le
    intro p q
    rw [mix_x,mix_A a hx hy hs,blend_sub_const,blend_sub_const]
    exact blend_two ha (class_errors hR hRd hRA hX hs p q) (class_errors hR hRd hRA hY hs p q)
  · filter_upwards [hd,hd',mix_DV a hx hy hs] with q hq hq' h
    rw [h,blend_sub_const]
    exact blend_le ha hq hq'
  · intro p q
    rw [mix_A a hx hy hs,mix_A a hx hy hs,blend_sub]
    exact blend_le ha (hA p q) (hA' p q)
  · intro r hr q
    rw [mix_v,mix_v,blend_sub]
    exact blend_le ha (hv r hr q) (hv' r hr q)

end ColdSheet.Three.Sheet
