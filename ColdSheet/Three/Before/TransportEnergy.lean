/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Density

/-! # Bounding the potential pairing without interpolating maps

Taylor's inequality on the segment joining X(q) and Y(q) only involves
the field at X(q), plus a quadratic error. Use the upper density bound
for X exactly once to absorb that field value in the energy. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three
variable {P : Potential} {W X Y : Field} {M : ℝ}

lemma lip_deriv (hc : Differentiable ℝ W) (hL : ∀ x, ‖fderiv ℝ W x‖ ≤ M)
    (x y : E) : ‖W y - W x‖ ≤ M * ‖y - x‖ :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (fun x _ => hc x)
    (fun x _ => hL x) (mem_univ x) (mem_univ y)

lemma potential_pair (hM : 0 ≤ M) (hp : Differentiable ℝ P)
    (hw : Differentiable ℝ W) (hgrad : ∀ x, gradient P x = -W x)
    (hL : ∀ x, ‖fderiv ℝ W x‖ ≤ 2*M) (x y : E) :
    2*M * (P y-P x) ≤ (5*M^2) * ‖x-y‖^2 + ‖W x‖^2 := by
  have hnorm (z : E) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
      ‖fderiv ℝ P z‖ ≤ ‖W x‖ + 2*M * ‖y-x‖ := by
    have he : ‖gradient P z‖ = ‖fderiv ℝ P z‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _
    rw [← he,hgrad,norm_neg]
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans ((lip_deriv hw hL x z).trans
      (mul_le_mul_of_nonneg_left hz (by positivity))))
  have h := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hp z) hnorm (Metric.mem_closedBall_self (norm_nonneg _))
    (show y ∈ Metric.closedBall x ‖y-x‖ by rw [Metric.mem_closedBall,dist_eq_norm])
  have h' := mul_le_mul_of_nonneg_left ((le_abs_self (P y-P x)).trans h) (show 0 ≤ 2*M by positivity)
  rw [norm_sub_rev x y]
  nlinarith only [h',sq_nonneg (M*‖y-x‖ - ‖W x‖)]

lemma density_energy_le (hl : Lift X) (hc : ContDiff ℝ ∞ X)
    (hj : ∀ q, 0 < jac X q) (hb : ∀ x, rho X x ≤ M) (hw : Periodic3 W) (hd : Continuous W) :
    (∫ q, ‖W (X q)‖ ^ 2 ∂dq) ≤ M * (∫ z, ‖W z‖ ^ 2 ∂dq) := by
  have hi := hl.bijective hc hj
  have hp : Periodic3 (fun z => ‖W z‖^2) := by
    intro p q h
    dsimp only
    rw [hw p q h]
  have hW := hd.norm.pow 2
  rw [integral_rho hl (hc.differentiable (by simp)) hi hj hp,← integral_const_mul]
  exact integral_mono (integrable_dq_cont ((rho_smooth hc hj hi).continuous.mul hW))
    (integrable_dq_cont (continuous_const.mul hW))
    (fun z => mul_le_mul_of_nonneg_right (hb z) (sq_nonneg _))

theorem field_energy_le (hl : Lift X) (hc : ContDiff ℝ ∞ X) (hj : ∀ q, 0 < jac X q)
    (hb : ∀ x, rho X x ≤ M) (hy : Continuous Y) (hM : 0 ≤ M) (hp : Differentiable ℝ P)
    (hw : Periodic3 W) (hd : Differentiable ℝ W) (hgrad : ∀ x, gradient P x = -W x)
    (hL : ∀ x, ‖fderiv ℝ W x‖ ≤ 2*M)
    (hE : (∫ z, ‖W z‖ ^ 2 ∂dq) = ∫ q, P (Y q) - P (X q) ∂dq) :
    (∫ q, ‖W (X q)‖ ^ 2 ∂dq) ≤ (5*M^2) * (∫ q, ‖X q-Y q‖^2 ∂dq) := by
  have hX := density_energy_le hl hc hj hb hw hd.continuous
  have hP : Integrable (fun q => P (Y q)-P (X q)) dq :=
    integrable_dq_cont ((hp.continuous.comp hy).sub (hp.continuous.comp hc.continuous))
  have hD : Integrable (fun q => ‖X q-Y q‖^2) dq :=
    integrable_dq_cont ((hc.continuous.sub hy).norm.pow 2)
  have hW : Integrable (fun q => ‖W (X q)‖^2) dq :=
    integrable_dq_cont ((hd.continuous.comp hc.continuous).norm.pow 2)
  have hh := integral_mono (hP.const_mul (2*M)) ((hD.const_mul (5*M^2)).add hW)
    (fun q => potential_pair hM hp hd hgrad hL (X q) (Y q))
  simp only [Pi.add_apply] at hh
  rw [integral_add (hD.const_mul _) hW, integral_const_mul, integral_const_mul, ← hE] at hh
  linarith only [hh,hX]

end ColdSheet.Three
