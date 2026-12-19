/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Budget
import ColdSheet.Three.Kernel.Basic

/-! # Quadratic remainder on a ball disjoint from the singular lattice -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ColdSheet.Three.Weak
open Geometry

def linear (K : Field) (z : E) (r : ℝ) (u : E) : E :=
  if 8*r < td z 0 then fderiv ℝ K z u else 0

variable {K : Field} {Γ : Potential} {r R d C : ℝ}

theorem nonzero_of_td {z : E} (h : 0 < td z 0) : proj z ≠ 0 := by
  intro he
  exact h.ne' ((td_zero_iff z 0).mpr (he.trans proj_zero.symm))

theorem green_bounds (hg : IsGreen Γ K) :
    ∃ C : ℝ, 0 < C ∧ (∀ z, ‖K z‖ ≤ C * ((td z 0)^2)⁻¹) ∧
      (∀ z, proj z ≠ 0 → ‖fderiv ℝ K z‖ ≤ C / (td z 0)^3) ∧
      ∀ z, proj z ≠ 0 → ‖fderiv ℝ (fderiv ℝ K) z‖ ≤ C / (td z 0)^4 := by
  have hb := hg.2.2.2.2.2.2.2.2.2.2
  obtain ⟨B,hB,h₀⟩ := hb 0
  obtain ⟨D,hD,h₁⟩ := hb 1
  obtain ⟨H,hH,h₂⟩ := hb 2
  refine ⟨B+D+H,by positivity,?_,?_,?_⟩
  · intro z
    by_cases hz : proj z = 0
    · have ho : K 0 = -K 0 := by simpa only [neg_zero] using Kernel.odd_kernel hg 0
      rw [hg.2.1 z 0 (hz.trans proj_zero.symm),Kernel.self_neg ho,norm_zero]
      positivity
    have h := h₀ z hz
    rw [norm_iteratedFDeriv_zero,Nat.add_zero,div_eq_mul_inv] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hD,hH]) (by positivity))
  · intro z hz
    have h := h₁ z hz
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans (div_le_div_of_nonneg_right (by linarith only [hB,hH])
      (pow_nonneg (td_nonneg _ _) _))
  · intro z hz
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (h₂ z hz).trans (div_le_div_of_nonneg_right (by linarith only [hB,hD]) (pow_nonneg (td_nonneg _ _) _))

theorem linear_bound (hC : 0 < C)
    (hD : ∀ z, proj z ≠ 0 → ‖fderiv ℝ K z‖ ≤ C / (td z 0)^3)
    (z : E) {u : E} (hu : ‖u‖ ≤ r) :
    ‖linear K z r u‖ ≤ C * ((td z 0)^2)⁻¹ := by
  rw [linear]
  split
  next hd =>
    have hr := (norm_nonneg _).trans hu
    have hp : 0 < td z 0 := by linarith only [hr,hd]
    have h := (fderiv ℝ K z).le_opNorm u
    refine h.trans ((mul_le_mul (hD z (nonzero_of_td hp))
      (show ‖u‖ ≤ td z 0 by linarith only [hu,hd,hr]) (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
  next => rw [norm_zero]; positivity

theorem linear_uniform (hC : 0 < C)
    (hD : ∀ z, proj z ≠ 0 → ‖fderiv ℝ K z‖ ≤ C / (td z 0)^3)
    (z : E) {u : E} (hu : ‖u‖ ≤ r) {κ : ℝ} (hκ : 0 < κ) (hkr : κ ≤ r) :
    ‖linear K z r u‖ ≤ C / κ^2 := by
  by_cases h : 8*r < td z 0
  · have hd : κ ≤ td z 0 := by linarith only [hκ,hkr,h]
    refine (linear_bound hC hD z hu).trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC.le (pow_pos hκ _) (pow_le_pow_left₀ hκ.le hd _)
  · rw [linear,if_neg h,norm_zero]
    positivity

theorem refCost_near (h : d ≤ 10 * R) (hd : d ≤ 1) (hd₀ : 0 ≤ d) :
    refCost R d = (d^2)⁻¹ := by
  have he : d ≤ 10 * min R 1 := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10)]
    exact le_min h (by linarith only [hd])
  rw [refCost,min_eq_left]
  rcases hd₀.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hh := pow_le_pow_left₀ hd₀ he 2
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos h0 4)]
  exact (show (d ^ 2)⁻¹ * d ^ 4 = d^2 by field_simp).le.trans hh

private lemma far_scalar (hC : 0 < C) (hR : 0 < R) (hd : 8*R < d) (hd₁ : d ≤ 1) :
    C / (d/2)^4 * (2*R) * (2*R) ≤ C * refCost R d := by
  have hd₀ : 0 < d := by linarith only [hR,hd]
  have hr : R ≤ 1 := by linarith only [hR,hd,hd₁]
  have hu : (8*R)^2 ≤ d^2 := pow_le_pow_left₀ (by positivity) hd.le _
  rw [show C / (d/2)^4 * (2*R) * (2*R) = C * ((8*R)^2 * (d^4)⁻¹)
    by field_simp; ring,refCost,min_eq_left hr]
  have hh : (8*R)^2 * (d^4)⁻¹ ≤ (d^2)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
    field_simp
  have hl : (8*R)^2 ≤ (10*R)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hR]) _
  exact mul_le_mul_of_nonneg_left (le_min hh (mul_le_mul_of_nonneg_right hl (by positivity))) hC.le

theorem quadratic (hg : IsGreen Γ K) (hC : 0 < C)
    (hD : ∀ z, proj z ≠ 0 → ‖fderiv ℝ (fderiv ℝ K) z‖ ≤ C / (td z 0)^4)
    (z w : E) (hR : 0 < R) (hd : 8*R < td z 0) (hw : ‖w-z‖ ≤ 2*R) :
    ‖K w - K z - fderiv ℝ K z (w-z)‖ ≤ C * refCost R (td z 0) := by
  let S := closedBall z (2*R)
  have hd₀ : 0 < td z 0 / 2 := by linarith only [hR,hd]
  have hsep (v : E) (hv : v ∈ S) : td z 0 / 2 ≤ td v 0 := by
    rw [show S = closedBall z (2*R) from rfl,mem_closedBall,dist_comm,dist_eq_norm] at hv
    linarith only [td_triangle z v 0,td_le_norm_sub z v,hv,hd,hR]
  have hne (v : E) (hv : v ∈ S) := nonzero_of_td (hd₀.trans_le (hsep v hv))
  have hz : z ∈ S := mem_closedBall_self (by positivity)
  have hD' (v : E) (hv : v ∈ S) : ‖fderiv ℝ (fderiv ℝ K) v‖ ≤ C / (td z 0 / 2)^4 :=
    (hD v (hne v hv)).trans (div_le_div_of_nonneg_left hC.le (pow_pos hd₀ _)
      (pow_le_pow_left₀ hd₀.le (hsep v hv) _))
  have hdiff (v : E) (hv : v ∈ S) : DifferentiableAt ℝ (fderiv ℝ K) v :=
    ((Kernel.smooth_off hg (hne v hv)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hLip (v : E) (hv : v ∈ S) :
      ‖fderiv ℝ K v - fderiv ℝ K z‖ ≤ C / (td z 0 / 2)^4 * (2*R) := by
    have h := (convex_closedBall z (2*R)).norm_image_sub_le_of_norm_fderiv_le
      hdiff hD' hz hv
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.mp hv)
      (by positivity))
  have h := (convex_closedBall z (2*R)).norm_image_sub_le_of_norm_fderiv_le'
    (fun v hv => (Kernel.smooth_off hg (hne v hv)).differentiableAt (by simp)) hLip hz
    (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw))
  exact h.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans
    (far_scalar hC hR hd (td_le_one _ _)))

end ColdSheet.Three.Weak
