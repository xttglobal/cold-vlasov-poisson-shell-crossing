/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Window.Smooth

/-! # Improved position and deformation bounds

The velocity estimate controls all spatial increments of the displacement.
Taking a derivative afterwards avoids an interchange of mixed derivatives. -/
noncomputable section
open Set Filter
namespace ColdSheet.Three.Bootstrap
variable {w : Window} {R Y : Sheet} {K : Field} {φ : Potential} {T u : ℝ}

lemma displacement (hm : MapClass R Y w u) (hP : 0 < w.C₀) (hh : 0 < w.h)
    (hvel : ∀ r ∈ w.interval u, ∀ p, ‖Y.v r p‖ ≤ w.C₀/4)
    (hder : ∀ r ∈ w.interval u, Differentiable ℝ (Y.v r))
    (hdv : ∀ r ∈ w.interval u, ∀ p, ‖DV Y r p‖ ≤ w.C₀/4) (q : E) :
    ‖Y.x u q - Y.x w.start q‖ ≤ w.C₀/4*w.h ∧
    ‖A Y u q - A Y w.start q‖ ≤ w.C₀/4*w.h := by
  have hR := hm.2.1
  have hs : w.start ∈ w.interval u := left_mem_Icc.mpr hm.1.1
  have hu : u ∈ w.interval u := right_mem_Icc.mpr hm.1.1
  have ht : ‖u-w.start‖ ≤ w.h := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hm.1.1),Window.start]
    linarith only [hm.1.2]
  constructor
  · have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hR.1 r hr).2.2 q) (fun r hr => hvel r hr q) hs hu
    exact h.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hl : LipschitzWith ⟨w.C₀/4*w.h,by positivity⟩ (fun p => Y.x u p - Y.x w.start p) := by
    apply LipschitzWith.of_dist_le_mul
    intro p z
    rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_comm]
    have hd (r) (hr : r ∈ w.interval u) :=
      ((hR.1 r hr).2.2 p).fun_sub ((hR.1 r hr).2.2 z)
    have hb (r) (hr : r ∈ w.interval u) : ‖Y.v r p - Y.v r z‖ ≤ w.C₀/4*‖p-z‖ :=
      (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hder r hr x) (fun x _ => hdv r hr x) (mem_univ z) (mem_univ p)
    have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs hu
    rw [mul_right_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
      (norm_nonneg _))
  rw [A,A,← fderiv_fun_sub (hR.2.1 u hu q) (hR.2.1 w.start hs q)]
  exact norm_fderiv_le_of_lipschitz ℝ hl

lemma motion (hy : SmoothSheet K φ Y (Icc 0 T)) (hm : MapClass R Y w u)
    (h0 : 0 ≤ w.start) (hu : u ≤ T)
    (hP : 0 < w.C₀) (hh : 0 < w.h) (hF : 0 < w.BF) (hG : w.BF*w.h ≤ w.C₀/8)
    (hv : ∀ q, ‖Y.v w.start q‖ ≤ w.C₀/8)
    (hd : ∀ q, ‖DV R w.τ q‖ + w.η ≤ w.C₀/4)
    (hd' : ∀ r ∈ w.interval u, ∀ q, ‖DV Y r q - DV R w.τ q‖ ≤ w.η)
    (q : E) :
    ‖Y.x u q - Y.x w.start q‖ ≤ w.C₀/4*w.h ∧
    ‖A Y u q - A Y w.start q‖ ≤ w.C₀/4*w.h := by
  refine displacement hm hP hh ?_ ?_ ?_ q
  · intro r hr p
    have hb := (hm.2.2.2.2.2.2 r hr).2.2.2.2 w.start (left_mem_Icc.mpr hm.1.1) p
    have hs : |r-w.start| ≤ w.h := by
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1),Window.start]
      linarith only [hr.2,hm.1.2]
    refine (norm_le_norm_sub_add _ (Y.v w.start p)).trans ?_
    exact (add_le_add (hb.trans ((mul_le_mul_of_nonneg_left hs hF.le).trans hG))
      (hv p)).trans_eq (by ring)
  · intro r hr
    exact (Early.closed_slice hy.2.2.2.1 (Icc_subset_Icc h0 hu hr)).differentiable (by simp)
  · intro r hr p
    exact (norm_le_norm_sub_add _ (DV R w.τ p)).trans (by linarith only [hd' r hr p,hd p])

end ColdSheet.Three.Bootstrap
