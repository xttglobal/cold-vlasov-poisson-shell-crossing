/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Taylor
import ColdSheet.Three.Early.ConsistencyAverage
import ColdSheet.Three.Force

/-! # The derivative of a regularisation away from the pole -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace ColdSheet.Three.Weak
open Geometry

variable {Γ χ : Potential} {K : Field} {x : E} {r C : ℝ}

lemma support_sep (hr : 0 < r) (hx : 8*r < td x 0)
    {y u : E} (hy : y ∈ ball x r) (hu : ‖u‖ ≤ 1) :
    td x 0 / 2 ≤ td (y-r • u) 0 := by
  have hxy := td_le_norm_sub x y
  rw [← dist_eq_norm, dist_comm] at hxy
  have h := td_le_norm_sub y (y-r • u)
  rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg hr.le] at h
  linarith only [hr,hx,hxy,mem_ball.mp hy,td_triangle x y 0,td_triangle y (y-r • u) 0,
    h.trans (mul_le_of_le_one_right hr.le hu)]

lemma average_diff (hg : IsGreen Γ K) (hχ : Mollifier χ) (hr : 0 < r)
    (hx : 8*r < td x 0) :
    fderiv ℝ (softened K χ r) x = ∫ z, χ z • fderiv ℝ K (x-r • z) := by
  obtain ⟨C,hC,hK,hD,_⟩ := green_bounds hg
  have hpos : 0 < td x 0 / 2 := by linarith only [hx,hr]
  have hi := Early.chi_integrable hχ
  have hm (y : E) : Measurable (fun z : E => y-r • z) := by fun_prop
  have hmf (y : E) : Measurable (fun z => χ z • K (y-r • z)) :=
    hχ.1.continuous.measurable.smul (hg.measurable.comp (hm y))
  have hmd : Measurable (fun z => χ z • fderiv ℝ K (x-r • z)) :=
    hχ.1.continuous.measurable.smul ((measurable_fderiv ℝ K).comp (hm x))
  have hint : Integrable (fun z => χ z • K (x-r • z)) := by
    refine (hi.norm.mul_const (C/(td x 0/2)^2)).mono' (hmf x).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [norm_smul]
    by_cases hz : 1 < ‖z‖
    · simp [hχ.2.2.2.1 z hz]
    have hh := support_sep hr hx (mem_ball_self hr) (le_of_not_gt hz)
    refine mul_le_mul_of_nonneg_left ((hK _).trans ?_) (norm_nonneg _)
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC.le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hh _)
  rw [Kernel.avg_pos hr]
  apply HasFDerivAt.fderiv
  change HasFDerivAt (fun y => ∫ z, χ z • K (y-r • z)) _ x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => χ z • K (y-r • z)) (F' := fun y z => χ z • fderiv ℝ K (y-r • z))
    (μ := volume) (bound := fun z => ‖χ z‖ * (C/(td x 0/2)^3)) (ball_mem_nhds x hr)
    (Eventually.of_forall fun y => (hmf y).aestronglyMeasurable) hint
    hmd.aestronglyMeasurable (Eventually.of_forall fun z y hy => ?_) (hi.norm.mul_const _) ?_
  · by_cases hz : 1 < ‖z‖
    · simp [hχ.2.2.2.1 z hz]
    have hh := support_sep hr hx hy (le_of_not_gt hz)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hD _ (nonzero_of_td (hpos.trans_le hh))).trans
      (div_le_div_of_nonneg_left hC.le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hh _))) (norm_nonneg _)
  refine Eventually.of_forall fun z y hy => ?_
  by_cases hz : 1 < ‖z‖
  · have hzero (L : Mat) : (0:ℝ) • L = 0 := by ext u; simp
    simp only [hχ.2.2.2.1 z hz,hzero,zero_smul]
    exact hasFDerivAt_const (𝕜 := ℝ) (0:E) y
  have hh := support_sep hr hx hy (le_of_not_gt hz)
  have hd := (Kernel.smooth_off hg (nonzero_of_td (hpos.trans_le hh))).differentiableAt (by simp)
  exact ((hasFDerivAt_comp_sub (r • z)).mpr hd.hasFDerivAt).const_smul (χ z)

lemma far_derivative (hg : IsGreen Γ K) (hχ : Mollifier χ) (hr : 0 < r)
    (hx : 8*r < td x 0) (hC : 0 < C)
    (hD : ∀ z, proj z ≠ 0 → ‖fderiv ℝ (fderiv ℝ K) z‖ ≤ C / (td z 0)^4) :
    ‖fderiv ℝ (softened K χ r) x - fderiv ℝ K x‖ ≤ C/(td x 0/2)^4 * r := by
  let D := fderiv ℝ K
  let c := C/(td x 0/2)^4 * r
  let f := fun z => χ z • (D (x-r • z) - D x)
  have hp : 0 < td x 0/2 := by linarith only [hx,hr]
  have hsep (v) (hv : v ∈ closedBall x r) : td x 0 / 2 ≤ td v 0 := by
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hv
    linarith only [hx,hr,td_triangle x v 0,td_le_norm_sub x v,hv]
  have hne (v) (hv : v ∈ closedBall x r) := nonzero_of_td (hp.trans_le (hsep v hv))
  have hd (v) (hv : v ∈ closedBall x r) : DifferentiableAt ℝ D v :=
    ((Kernel.smooth_off hg (hne v hv)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hb (v) (hv : v ∈ closedBall x r) : ‖fderiv ℝ D v‖ ≤ C / (td x 0 / 2)^4 :=
    (hD v (hne v hv)).trans (div_le_div_of_nonneg_left hC.le (pow_pos hp _)
      (pow_le_pow_left₀ hp.le (hsep v hv) _))
  have hbound (z : E) : ‖f z‖ ≤ χ z * c := by
    by_cases hz : 1 < ‖z‖
    · unfold f
      rw [norm_smul,hχ.2.2.2.1 z hz,norm_zero,zero_mul,zero_mul]
    have hy : ‖(x-r • z)-x‖ ≤ r := by
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (le_of_not_gt hz)
    have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hd hb
      (mem_closedBall_self hr.le) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy))
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (hχ.2.1 z)]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hy (by positivity))) (hχ.2.1 z)
  have hi := Early.chi_integrable hχ
  have hf : Integrable f := by
    have hm : Measurable (fun z : E => x-r • z) := by fun_prop
    have hmf : Measurable f :=
      hχ.1.continuous.measurable.smul (((measurable_fderiv ℝ K).comp hm).sub measurable_const)
    exact (hi.mul_const c).mono' hmf.aestronglyMeasurable (Eventually.of_forall hbound)
  have heq : fderiv ℝ (softened K χ r) x = (∫ z, f z) + D x := by
    rw [average_diff hg hχ hr hx, ← show (∫ z, χ z • D x) = D x by
      rw [integral_smul_const,hχ.2.2.2.2,one_smul], ← integral_add hf (hi.smul_const _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp only [f,D,smul_sub,sub_add_cancel]
  change ‖_ - D x‖ ≤ c
  rw [heq,add_sub_cancel_right]
  refine (norm_integral_le_of_norm_le (hi.mul_const c) (Eventually.of_forall hbound)).trans_eq ?_
  rw [integral_mul_const,hχ.2.2.2.2,one_mul]

end ColdSheet.Three.Weak
