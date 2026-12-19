/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.PeriodicBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A compact Newtonian parametrix. The flux b is constant near zero.
The smooth error has profile b'(r)/r². -/
noncomputable section
open Set Filter Metric InnerProductSpace Laplacian
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

def κ : ℝ := (4 * Real.pi)⁻¹
def cutoff : ContDiffBump (0 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

def b (r : ℝ) : ℝ := κ * (cutoff r - r * deriv cutoff r)
def u (r : ℝ) : ℝ := -κ * cutoff r / r
def a (r : ℝ) : ℝ := b r / r^3
def U (x : E) := u ‖x‖
def W (x : E) := (-a ‖x‖) • x
def R (x : E) := deriv b ‖x‖ / ‖x‖^2

theorem cutoff_inside {r : ℝ} (hr : |r| < 1/8) :
    (⇑cutoff) =ᶠ[𝓝 r] (fun _ => (1 : ℝ)) := by
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hr)] with s hs
  exact cutoff.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hs.le)

theorem cutoff_outside {r : ℝ} (hr : 1/4 < |r|) :
    (⇑cutoff) =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hr)] with s hs
  exact cutoff.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hs.le)

theorem b_smooth : ContDiff ℝ ∞ b := by
  have h : ContDiff ℝ ∞ cutoff := cutoff.contDiff
  exact contDiff_const.mul (h.sub (contDiff_id.mul ((contDiff_infty_iff_deriv.mp h).2)))

theorem b_inside {r : ℝ} (hr : |r| < 1/8) : b r = κ := by
  have h := cutoff_inside hr
  rw [b, h.deriv_eq, h.eq_of_nhds, deriv_const, mul_zero, sub_zero, mul_one]

theorem b_outside {r : ℝ} (hr : 1/4 < |r|) : b r = 0 := by
  have h := cutoff_outside hr
  rw [b, h.deriv_eq, h.eq_of_nhds, deriv_const, mul_zero, sub_zero, mul_zero]

theorem b_compact : HasCompactSupport b := by
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨_, isCompact_closedBall (0 : ℝ) (1/4), fun r hr => b_outside ?_⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hr
  exact lt_of_not_ge hr

theorem U_even (x : E) : U (-x) = U x := by simp only [U, norm_neg]
theorem R_even (x : E) : R (-x) = R x := by simp only [R, norm_neg]
theorem W_odd (x : E) : W (-x) = -W x := by simp only [W, norm_neg, smul_neg]

theorem U_inside {x : E} (h : ‖x‖ < 1/8) : U x = -κ / ‖x‖ := by
  rw [U, u, (cutoff_inside (by rwa [abs_norm])).eq_of_nhds, mul_one]

theorem W_inside {x : E} (h : ‖x‖ < 1/8) : W x = K₀ x := by
  rw [W, a, b_inside (by rwa [abs_norm]), κ, K₀, div_eq_mul_inv]
  simp only [mul_inv]

theorem R_inside {x : E} (h : ‖x‖ < 1/8) : R x = 0 := by
  have he : b =ᶠ[𝓝 ‖x‖] fun _ => κ := by
    have hh : |‖x‖| < 1/8 := by rwa [abs_norm]
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hh)] with r hr using
      b_inside hr
  rw [R, he.deriv_eq, deriv_const, zero_div]

theorem U_outside {x : E} (h : 1/4 < ‖x‖) : U x = 0 := by
  rw [U, u, (cutoff_outside (by rwa [abs_norm])).eq_of_nhds, mul_zero, zero_div]

theorem W_outside {x : E} (h : 1/4 < ‖x‖) : W x = 0 := by
  rw [W, a, b_outside (by rwa [abs_norm]), zero_div, neg_zero, zero_smul]

theorem R_outside {x : E} (h : 1/4 < ‖x‖) : R x = 0 := by
  have he : b =ᶠ[𝓝 ‖x‖] fun _ => 0 := by
    have hh : 1/4 < |‖x‖| := by rwa [abs_norm]
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hh)] with r hr using
      b_outside hr
  rw [R, he.deriv_eq, deriv_const, zero_div]

theorem U_smooth {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ U x := by
  have h := contDiffAt_norm (n := ∞) ℝ hx
  exact (contDiffAt_const.mul (cutoff.contDiff.contDiffAt.comp x h)).div h
    (norm_ne_zero_iff.mpr hx)

theorem W_smooth {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ W x := by
  have h := contDiffAt_norm (n := ∞) ℝ hx
  exact ((b_smooth.contDiffAt.comp x h).div (h.pow 3)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx))).neg.smul contDiffAt_id

theorem R_smooth : ContDiff ℝ ∞ R := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E) (show (0:ℝ) < 1/8 by norm_num)] with y hy using
      R_inside (mem_ball_zero_iff.mp hy)
  have h := contDiffAt_norm (n := ∞) ℝ hx
  have hd : ContDiff ℝ ∞ (deriv b) := (contDiff_infty_iff_deriv.mp b_smooth).2
  exact (hd.contDiffAt.comp x h).div (h.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

theorem du {r : ℝ} (hr : r ≠ 0) : HasDerivAt u (b r / r^2) r := by
  have hd : DifferentiableAt ℝ cutoff r := (cutoff.contDiff (n := ⊤)).differentiable (by simp) r
  have hu := (hd.hasDerivAt.const_mul (-κ)).div (hasDerivAt_id' r) hr
  refine hu.congr_deriv ?_
  dsimp [b]
  ring

theorem da {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt a ((deriv b r / r^2 - 3 * a r) / r) r := by
  have hd := (b_smooth.differentiable (by simp) r).hasDerivAt
  have hu := hd.div ((hasDerivAt_id' r).pow 3) (pow_ne_zero 3 hr)
  refine hu.congr_deriv ?_
  dsimp [a]
  field_simp

theorem norm_derivative {x : E} (hx : x ≠ 0) :
    HasFDerivAt norm (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hn
  refine hn.congr_fderiv ?_
  ext v
  simp only [smul_apply, two_smul, add_apply,
    smul_eq_mul]
  field_simp
  ring

theorem U_derivative {x : E} (hx : x ≠ 0) :
    HasFDerivAt U (a ‖x‖ • innerSL ℝ x) x := by
  have hn := norm_ne_zero_iff.mpr hx
  have hd := (du hn).comp_hasFDerivAt x (norm_derivative hx)
  refine hd.congr_fderiv ?_
  rw [smul_smul, a, show ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ from pow_succ _ 2,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

theorem W_gradient {x : E} (hx : x ≠ 0) : W x = -gradient U x := by
  rw [gradient, (U_derivative hx).fderiv, map_smul, W, neg_smul]
  have h : (toDual ℝ E).symm (innerSL ℝ x) = x := (toDual ℝ E).symm_apply_apply x
  rw [h]

end ColdSheet.Three.Kernel
