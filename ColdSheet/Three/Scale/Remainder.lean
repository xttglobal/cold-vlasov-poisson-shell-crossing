/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Model
import ColdSheet.Three.Kernel.Parametrix

/-! A smooth periodic correction contributes at most the lift modulus
plus the quadratic error of a symmetric second difference. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Scale
open Density Kernel

private lemma remainder_periodic {Γ : Potential} {K : Field} (hg : IsGreen Γ K) :
    Periodic3 (K - Kernel.per Kernel.W) := by
  intro x y he
  rw [Pi.sub_apply, Pi.sub_apply, hg.2.1 x y he, periodic_per W x y he]

lemma remainder_smooth {Γ : Potential} {K : Field} (hg : IsGreen Γ K) :
    ContDiff ℝ ∞ (K - Kernel.per Kernel.W) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : proj x = 0
  · refine smooth_translate (remainder_periodic hg) (proj_zero.trans hx.symm) ?_
    refine (residual_smooth_zero (odd_kernel hg) hg.2.2.2.2.2.2.2.2.2.1).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0:E) (show (0:ℝ) < 1/8 by norm_num)] with z hz
    have ht := mem_ball_zero_iff.mp hz
    rw [Pi.sub_apply, Pi.sub_apply,
      (per_small W (ht.trans (by norm_num : (1:ℝ)/8 < 1/2))).eq_of_nhds, W_inside ht]
  exact (smooth_off hg hx).sub (per_W_smooth x hx)

/-- Reflect the forward displacement. The mismatch of the other endpoint
is exactly the second difference of the input. -/
private lemma reflected_bound {R : Field} (hp : Periodic3 R) (hc : ContDiff ℝ ∞ R) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x y z : E,
      ‖R y + R z - (2:ℝ) • R x‖ ≤ A * ‖y-x‖^2 + B * ‖y + z - (2:ℝ) • x‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ R) := hc.fderiv_right (by simp)
  obtain ⟨A,hA⟩ := hp.derivative.derivative.bounded (hd.continuous_fderiv (by simp))
  obtain ⟨B,hB⟩ := hp.derivative.bounded hd.continuous
  have hL (x y : E) : ‖fderiv ℝ R y - fderiv ℝ R x‖ ≤ A * ‖y-x‖ :=
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable (by simp) z) (fun z _ => hA z) (mem_univ x) (mem_univ y)
  have hR := hc.differentiable (by simp)
  refine ⟨A,B,(norm_nonneg _).trans (hA 0),(norm_nonneg _).trans (hB 0),fun x y z => ?_⟩
  have hl : ‖R z - R (x-(y-x))‖ ≤ B * ‖z-(x-(y-x))‖ :=
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hR w) (fun w _ => hB w) (mem_univ _) (mem_univ z)
  rw [show z-(x-(y-x)) = y + z - (2:ℝ) • x by rw [two_smul]; abel] at hl
  have he : R y + R z - (2:ℝ) • R x =
      secondDiff R x (y-x) + (R z - R (x-(y-x))) := by
    rw [secondDiff, add_sub_cancel]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (second_le_lipschitz hR hL x (y-x)) hl)

theorem smooth_remainder {Γ : Potential} {K : Field} (hg : IsGreen Γ K) {M : ℝ} (hm : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Field} {l : ℝ} {n : ℕ}, Model Y l M n → ∀ (j : ℕ) (q v : E),
    ‖v‖ ≤ scale j → ‖secondDiff (F (K - Kernel.per Kernel.W) Y) q v‖ ≤ C * (scale j * env Y j) := by
  have hc := remainder_smooth hg
  obtain ⟨A,B,ha,hb,hr⟩ := reflected_bound (remainder_periodic hg) hc
  let C := max (A*M^2) B + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (hb.trans (le_max_right _ _)) zero_lt_one
  have haC : A*M^2 ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hbC : B ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C,hC,?_⟩
  intro Y l n h j q v hv
  let f := fun p u => (K - per W) (Y p - Y u)
  have hi (p : E) : Integrable (f p) dq :=
    integrable_dq_cont (hc.continuous.comp (continuous_const.sub h.smooth.continuous))
  have he : secondDiff (F (K - per W) Y) q v =
      ∫ u, f (q+v) u + f (q-v) u - (2:ℝ) • f q u ∂dq := by
    have hadd : Integrable (fun u => f (q+v) u + f (q-v) u) dq := (hi _).add (hi _)
    have hsmul : Integrable (fun u => (2:ℝ) • f q u) dq := (hi q).smul (2:ℝ)
    rw [integral_sub hadd hsmul,
      integral_add (hi (q+v)) (hi (q-v)),integral_smul]
    rfl
  rw [he]
  refine le_trans (norm_integral_le_of_norm_le
    (integrable_const (μ := dq) (C * (scale j * env Y j))) (Eventually.of_forall fun u => ?_))
    (by simp)
  have hi₁ : ‖Y (q+v) - Y q‖ ≤ M * scale j :=
    (h.lip _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [add_sub_cancel_left]; exact hv) (zero_le_one.trans hm))
  have hi₂ := lift_diff_le_modulus h.lift h.smooth.continuous (scale_pos j) q v hv
  have ht := hr (Y q-Y u) (Y (q+v)-Y u) (Y (q-v)-Y u)
  rw [sub_sub_sub_cancel_right, show Y (q+v)-Y u + (Y (q-v)-Y u) - (2:ℝ) • (Y q-Y u) =
    secondDiff Y q v by simp only [secondDiff,two_smul]; abel] at ht
  refine ht.trans ?_
  calc
    _ ≤ A * (M * scale j)^2 + B * (scale j * modulus Y (scale j)) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi₁ 2) ha)
        (mul_le_mul_of_nonneg_left hi₂ hb)
    _ = A*M^2 * (scale j)^2 + B * (scale j * modulus Y (scale j)) := by ring
    _ ≤ C * (scale j)^2 + C * (scale j * modulus Y (scale j)) :=
      add_le_add (mul_le_mul_of_nonneg_right haC (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hbC ((norm_nonneg _).trans hi₂))
    _ = C * (scale j * (modulus Y (scale j) + scale j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (envelope_self (summable_lift h.lift h.smooth) j) (scale_pos j).le) hC.le

end ColdSheet.Three.Scale
