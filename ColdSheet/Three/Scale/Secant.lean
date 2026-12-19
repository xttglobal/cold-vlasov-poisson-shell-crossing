/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Model
import ColdSheet.Three.Density.Reference
import ColdSheet.Three.Kernel.PeriodicBounds

/-! Centred secants retain rank two at small scales. The variation of their
columns is summable in the second-difference norm. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry
open Metric

def sec (Y : Field) (q v : E) (k : ℕ) : E :=
  (2:ℝ)⁻¹ • (step Y q v k - step Y q (-v) k)

def slope (Y : Field) (q : E) (k : ℕ) : Mat :=
  ∑ i, (EuclideanSpace.proj i : E →L[ℝ] ℝ).smulRight (sec Y q (axes i) k)

variable {M l L : ℝ} {n k : ℕ} {q u v : E} {Y : Field}

lemma slope_axis (Y : Field) (q : E) (k : ℕ) (i : Fin 3) :
    slope Y q k (axes i) = sec Y q (axes i) k := by
  simp [slope,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    axes,EuclideanSpace.basisFun_apply,PiLp.single_apply]

lemma half_diff {x y : E} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖(2:ℝ)⁻¹ • (x-y)‖ ≤ L := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  linarith only [norm_sub_le x y,hx,hy]

lemma half_sub {x y z w : E} (hx : ‖x-z‖ ≤ L) (hy : ‖y-w‖ ≤ L) :
    ‖(2:ℝ)⁻¹ • (x-y) - (2:ℝ)⁻¹ • (z-w)‖ ≤ L := by
  rw [←smul_sub,sub_sub_sub_comm]
  exact half_diff hx hy

lemma step_size (hv : ‖v‖ ≤ 1) (k : ℕ) : ‖scale k • v‖ ≤ scale k := by
  rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le]
  exact mul_le_of_le_one_right (scale_pos _).le hv

lemma sec_bound (h : Model Y l M n) (hv : ‖v‖ ≤ 1) (q : E) (k : ℕ) : ‖sec Y q v k‖ ≤ M := by
  have ha (w : E) (hw : ‖w‖ ≤ 1) : ‖step Y q w k‖ ≤ M := by
    rw [step,norm_smul,norm_inv,Real.norm_of_nonneg (scale_pos _).le,
      inv_mul_le_iff₀ (scale_pos k),mul_comm]
    exact (h.lip _ _).trans (mul_le_mul_of_nonneg_left (by rw [add_sub_cancel_left]; exact step_size hw k)
      (zero_le_one.trans h.one))
  exact half_diff (ha _ hv) (ha _ (by rwa [norm_neg]))

lemma slope_bound (h : Model Y l M n) (q : E) (k : ℕ) : ‖slope Y q k‖ ≤ 3*M := by
  apply Kernel.norm_le_from_frame _ (zero_le_one.trans h.one)
  intro i
  rw [show Kernel.frame = axes from rfl,slope_axis]
  exact sec_bound h (axes.norm_eq_one i).le _ _

lemma slope_inc (h : Model Y l M n) (q : E) (k : ℕ) :
    ‖slope Y q (k+1)-slope Y q k‖ ≤ 3*modulus Y (scale (k+1)) := by
  apply Kernel.norm_le_from_frame _ (modulus_nonneg _ (scale_pos _).le)
  intro i
  rw [ContinuousLinearMap.sub_apply,show Kernel.frame = axes from rfl,slope_axis,slope_axis]
  exact half_sub (step_inc h.lift h.smooth.continuous (axes.norm_eq_one i).le q k)
    (step_inc h.lift h.smooth.continuous (by rw [norm_neg,axes.norm_eq_one]) q k)

lemma step_mixed (h : Model Y l M n) (hv : ‖v‖ ≤ 1)
    (hu : td (Y q) (Y u) ≤ scale k) :
    ‖step Y q v k - step Y u v k‖ ≤ 10 * (loss n * env Y k) := by
  rw [step,step,←smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg (scale_pos _).le,
    inv_mul_le_iff₀ (scale_pos k)]
  have hs := sqrt_shift k n k
  rw [div_self (scale_pos k).ne',sqrt_one,mul_one] at hs
  exact (mixed h.lift h.smooth (Nat.sub_le k n) (h.close hu) (step_size hv k)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs (env_nonneg _ _)) (by norm_num)) (scale_pos _).le)

lemma sec_mixed (h : Model Y l M n) (hv : ‖v‖ ≤ 1)
    (hu : td (Y q) (Y u) ≤ scale k) :
    ‖sec Y q v k - sec Y u v k‖ ≤ 10 * (loss n * env Y k) :=
  half_sub (step_mixed h hv hu) (step_mixed h (by rwa [norm_neg]) hu)

lemma sec_cont (h : Model Y l M n) (v : E) (k : ℕ) :
    Continuous (fun u => sec Y u v k) := by
  have hc := h.smooth.continuous
  have hh (w : E) : Continuous (fun u => step Y u w k) :=
    ((hc.comp (continuous_id.add (continuous_const (y := scale k • w)))).sub hc).const_smul ((scale k)⁻¹)
  exact ((hh v).sub (hh (-v))).const_smul ((2:ℝ)⁻¹)

lemma sec_limit (h : Model Y l M n) (q v : E) :
    Tendsto (sec Y q v) atTop (𝓝 (fderiv ℝ Y q v)) := by
  have ht : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hs (w : E) : Tendsto (step Y q w) atTop (𝓝 (fderiv ℝ Y q w)) := by
    unfold step
    simpa only [scale,inv_pow,inv_inv,Function.comp_def] using
      (((h.smooth.differentiable (by simp) q).hasFDerivAt.lim_real w).comp ht)
  have hh := ((hs v).sub (hs (-v))).const_smul ((2:ℝ)⁻¹)
  rw [map_neg,sub_neg_eq_add,←two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact hh

lemma sec_delta (Y : Field) (u v : E) (m : ℕ) :
    let w := scale (m+1) • v
    sec Y u v (m+1) - sec Y u v m =
      ((2:ℝ)⁻¹ * (scale m)⁻¹) • (secondDiff Y (u-w) w - secondDiff Y (u+w) w) := by
  intro w
  rw [sec,sec,←smul_sub,sub_sub_sub_comm,step_delta,step_delta,smul_neg,
    ←sub_eq_add_neg,show secondDiff Y (u-w) (-w) = secondDiff Y (u-w) w by
      rw [secondDiff,secondDiff,sub_neg_eq_add,←sub_eq_add_neg,add_comm]]
  dsimp only [w]
  simp only [neg_smul,mul_smul,smul_sub,smul_neg]
  abel

lemma sec_local (h : Model Y l M n) {A : Mat} (hL : 0 ≤ L)
    (hd : ∀ x, ‖x-q‖ ≤ scale k → ‖fderiv ℝ Y x - A‖ ≤ L)
    (hv : ‖v‖ ≤ 1) : ‖sec Y q v k - A v‖ ≤ L := by
  have hs (w : E) (hw : ‖w‖ ≤ 1) : ‖step Y q w k - A w‖ ≤ L := by
    have hh : ‖q+scale k • w-q‖ ≤ scale k := by rw [add_sub_cancel_left]; exact step_size hw k
    have hx := (convex_closedBall q (scale k)).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => h.smooth.differentiable (by simp) z)
      (fun z hz => hd z (by rw [←dist_eq_norm]; exact mem_closedBall.mp hz))
      (mem_closedBall_self (scale_pos _).le) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hh))
    have hy := hx.trans (mul_le_mul_of_nonneg_left hh hL)
    rw [add_sub_cancel_left,map_smul,mul_comm L] at hy
    rw [step,←inv_smul_smul₀ (scale_pos k).ne' (A w),←smul_sub,norm_smul,norm_inv,
      Real.norm_of_nonneg (scale_pos _).le,inv_mul_le_iff₀ (scale_pos _)]
    exact hy
  have hu := half_sub (hs v hv) (hs (-v) (by rwa [norm_neg]))
  rw [map_neg,sub_neg_eq_add,←two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hu
  exact hu

end ColdSheet.Three.Scale
