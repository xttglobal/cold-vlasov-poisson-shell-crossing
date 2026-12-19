/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.CountForce

/-! # Error of regularisation away from a ball

Only a uniform error is needed for distant pairs. The mean value theorem
on the ball of radius r/2 avoids a Taylor expansion of the regularisation. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace ColdSheet.Three.Stability
variable {Γ χ : Potential} {K : Field} {ε e r C : ℝ}

lemma far_kernel (hg : IsGreen Γ K) (hC : 0 < C)
    (hb : ∀ x, proj x ≠ 0 → ‖fderiv ℝ K x‖ ≤ C / td x 0 ^ 3)
    (hr : 0 < r) {x y : E} (hx : r ≤ td x 0) (hy : ‖y-x‖ ≤ r/2) :
    ‖K y - K x‖ ≤ C / (r/2)^3 * ‖y-x‖ := by
  have hl {z} (hz : z ∈ closedBall x (r/2)) : r/2 ≤ td z 0 := by
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hz
    linarith only [Geometry.td_triangle x z 0, (td_le_norm_sub x z).trans hz,hx]
  have hp {z} (hz : z ∈ closedBall x (r/2)) : proj z ≠ 0 :=
    fun he => ((half_pos hr).trans_le (hl hz)).ne'
      ((Geometry.td_zero_iff z 0).mpr (he.trans proj_zero.symm))
  refine (convex_closedBall x (r/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (Kernel.smooth_off hg (hp hz)).differentiableAt (by simp))
    (fun z hz => (hb z (hp hz)).trans (div_le_div_of_nonneg_left hC.le
      (pow_pos (half_pos hr) _) (pow_le_pow_left₀ (half_pos hr).le (hl hz) _)))
    (mem_closedBall_self (half_pos hr).le) (mem_closedBall.mpr ?_)
  rwa [dist_eq_norm]

lemma far_avg (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hC : 0 < C) (hb : ∀ x, proj x ≠ 0 → ‖fderiv ℝ K x‖ ≤ C / td x 0 ^ 3)
    (hr : 0 < r) (he : 0 < e) (he' : e ≤ r/2) {x : E} (hx : r ≤ td x 0) :
    ‖softened K χ e x - K x‖ ≤ C / (r/2)^3 * e := by
  let b := C / (r/2)^3 * e
  let f := fun z => χ z • (K (x-e • z) - K x)
  have hχi : Integrable χ := Integrable.of_integral_ne_zero (hχ.2.2.2.2.symm ▸ one_ne_zero)
  have hbound (z : E) : ‖f z‖ ≤ χ z * b := by
    by_cases hz : 1 < ‖z‖
    · simp [f,hχ.2.2.2.1 z hz]
    have hy : ‖(x-e • z)-x‖ ≤ e := by
      rw [sub_right_comm, sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg he.le]
      exact mul_le_of_le_one_right he.le (le_of_not_gt hz)
    rw [show f z = _ from rfl, norm_smul, Real.norm_of_nonneg (hχ.2.1 z)]
    exact mul_le_mul_of_nonneg_left ((far_kernel hg hC hb hr hx (hy.trans he')).trans
      (mul_le_mul_of_nonneg_left hy (by positivity))) (hχ.2.1 z)
  have hf : Integrable f := by
    have hm : Measurable (fun z : E => x-e • z) := by fun_prop
    have hmf : Measurable f :=
      hχ.1.continuous.measurable.smul ((hg.measurable.comp hm).sub measurable_const)
    exact (hχi.mul_const b).mono' hmf.aestronglyMeasurable (Eventually.of_forall hbound)
  have heq : softened K χ e x = (∫ z, f z) + K x := by
    rw [Kernel.avg_pos he, Kernel.avg, ← show (∫ z, χ z • K x) = K x by
      rw [integral_smul_const,hχ.2.2.2.2,one_smul], ← integral_add hf (hχi.smul_const _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp only [f,smul_sub,sub_add_cancel]
  rw [heq, add_sub_cancel_right]
  refine (norm_integral_le_of_norm_le (hχi.mul_const b) (Eventually.of_forall hbound)).trans_eq ?_
  rw [integral_mul_const,hχ.2.2.2.2,one_mul]

theorem far_regularisations (hg : IsGreen Γ K) (hχ : Mollifier χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε e r : ℝ, 0 < e → e ≤ ε → 0 < r → ε ≤ r/2 → ε ≤ r^4 →
      ∀ x, r ≤ td x 0 → ‖softened K χ ε x - softened K χ e x‖ ≤ C * r := by
  obtain ⟨C,hC,h⟩ := hg.2.2.2.2.2.2.2.2.2.2 1
  have hb : ∀ x, proj x ≠ 0 → ‖fderiv ℝ K x‖ ≤ C / td x 0 ^ 3 := by
    intro x hx
    simpa only [norm_iteratedFDeriv_one] using h x hx
  refine ⟨16*C,by positivity,?_⟩
  intro ε e r he he' hr hε hε' x hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ (K x) _).trans ?_
  rw [norm_sub_rev (K x)]
  refine (add_le_add (far_avg hg hχ hC hb hr (he.trans_le he') hε hx)
    (far_avg hg hχ hC hb hr he (he'.trans hε) hx)).trans ?_
  have hm : 0 ≤ C / (r/2)^3 := by positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left hε' hm)
    (mul_le_mul_of_nonneg_left (he'.trans hε') hm)).trans_eq ?_
  field_simp
  ring

end ColdSheet.Three.Stability
