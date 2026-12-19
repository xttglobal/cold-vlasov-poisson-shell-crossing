/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Norm
import ColdSheet.Three.Density.Large
import ColdSheet.Three.Geometry.Distance

/-! The mixed increment on a long thin parallelogram. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Scale
open Density Geometry

variable {Y : Field} {p q v : E} {i j : ℕ}

def env (Y : Field) (j : ℕ) := envelope Y (scale j)

lemma env_nonneg (Y : Field) (j : ℕ) : 0 ≤ env Y j := envelope_nonneg _ _

lemma env_cap (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (j i : ℕ) :
    √(min (scale j / scale i) (scale i / scale j)) * modulus Y (scale i) ≤ env Y j := by
  let g := fun k => √(min (scale j / scale k) (scale k / scale j)) *
    (modulus Y (scale k) + scale k)
  have hs := summable_lift hy hc
  have h (k) : g k ≤ seminorm Y + 1 := by
    refine (mul_le_of_le_one_left
      (add_nonneg (modulus_nonneg _ (scale_pos k).le) (scale_pos k).le)
      ((blur_bound j k).trans (blur_le_one _ _))).trans ?_
    exact add_le_add (hs.le_tsum k (fun n _ => modulus_nonneg Y (scale_pos n).le))
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num))
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (scale_pos i).le)
    (sqrt_nonneg _)).trans (le_ciSup (f := g) ⟨_,forall_mem_range.mpr h⟩ i)

lemma scale_anti (h : i ≤ j) : scale j ≤ scale i :=
  pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) h

lemma root_ratio (h : i ≤ j) :
    min (scale j / scale i) (scale i / scale j) = scale j / scale i :=
  min_eq_left (((div_le_one (scale_pos i)).mpr (scale_anti h)).trans
    ((one_le_div (scale_pos j)).mpr (scale_anti h)))

lemma env_large (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (h : i ≤ j) :
    modulus Y (scale i) ≤ √(scale i / scale j) * env Y j := by
  have hh := env_cap hy hc j i
  rw [root_ratio h,← inv_div, sqrt_inv] at hh
  exact (inv_mul_le_iff₀ (sqrt_pos.2 (div_pos (scale_pos _) (scale_pos _)))).mp hh

lemma env_small (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (h : j ≤ i) :
    scale i / scale j * modulus Y (scale i) ≤ blur i j * env Y j := by
  have hh := env_cap hy hc j i
  have hb := blur_bound i j
  rw [min_comm,root_ratio h] at hh
  rw [root_ratio h] at hb
  rw [← show √(scale i / scale j) * √(scale i / scale j) =
    scale i / scale j from Real.mul_self_sqrt (div_pos (scale_pos _) (scale_pos _)).le, mul_assoc]
  exact mul_le_mul hb hh (mul_nonneg (sqrt_nonneg _) (modulus_nonneg _ (scale_pos _).le))
    (blur_nonneg _ _)

lemma mixed_at_scale (hy : Lift Y) (hc : Continuous Y)
    (hq : td p q ≤ scale i) (hv : ‖v‖ ≤ scale i) :
    ‖(Y (p+v)-Y p) - (Y (q+v)-Y q)‖ ≤ 2 * (scale i * modulus Y (scale i)) := by
  obtain ⟨z,hz,hz'⟩ := nearest p q
  have hp : Y (p+v) - Y p = Y (z+v) - Y z := by
    have h₀ : Y z - z = Y p - p := hy z p hz
    have h₁ : Y (z+v) - (z+v) = Y (p+v) - (p+v) := hy _ _ (by rw [proj_add,proj_add,hz])
    rw [sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₀]
    abel
  rw [hp]
  let x := (2:ℝ)⁻¹ • (z+q+v)
  let a := (2:ℝ)⁻¹ • ((z-q)+v)
  let b := (2:ℝ)⁻¹ • ((z-q)-v)
  have ha : ‖a‖ ≤ scale i := by
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    linarith only [norm_add_le (z-q) v,hv,hq,hz']
  have hb : ‖b‖ ≤ scale i := by
    unfold b
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    linarith only [norm_sub_le (z-q) v,hv,hq,hz']
  have he : (Y (z+v)-Y z) - (Y (q+v)-Y q) = secondDiff Y x a - secondDiff Y x b := by
    rw [secondDiff,secondDiff,show x+a = z+v by unfold x a; module,
      show x-a = q by unfold x a; module, show x+b = z by unfold x b; module,
      show x-b = q+v by unfold x b; module]
    abel
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (lift_diff_le_modulus hy hc (scale_pos i) _ _ ha) (lift_diff_le_modulus hy hc (scale_pos i) _ _ hb))

lemma step_inc (hy : Lift Y) (hc : Continuous Y) (hv : ‖v‖ ≤ 1) (p : E) (k : ℕ) :
    ‖step Y p v (k+1) - step Y p v k‖ ≤ modulus Y (scale (k+1)) := by
  rw [step_delta, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (scale_pos k).le]
  apply (inv_mul_le_iff₀ (scale_pos k)).mpr
  have h : ‖scale (k+1) • v‖ ≤ scale (k+1) := by
    rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le]
    exact mul_le_of_le_one_right (scale_pos _).le hv
  exact (lift_diff_le_modulus hy hc (scale_pos _) _ _ h).trans
    (mul_le_mul_of_nonneg_right (scale_anti (Nat.le_succ _)) (modulus_nonneg _ (scale_pos _).le))

lemma step_range (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hv : ‖v‖ ≤ 1) (h : i ≤ j) (p : E) :
    ‖step Y p v j - step Y p v i‖ ≤ 4 * (√(scale i / scale j) * env Y j) := by
  induction h using Nat.decreasingInduction with
  | self => rw [sub_self,norm_zero]; exact mul_nonneg (by norm_num) (mul_nonneg (sqrt_nonneg _) (env_nonneg _ _))
  | of_succ k hk ih =>
    have hh : √(scale (k+1) / scale j) ≤ 3/4 * √(scale k / scale j) := by
      rw [scale_succ,div_right_comm,← mul_one_div,Real.sqrt_mul (div_pos (scale_pos _) (scale_pos _)).le,mul_comm]
      exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (sqrt_nonneg _)
    have hh' := mul_le_mul_of_nonneg_right hh (env_nonneg Y j)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (step Y p v (k+1)) _).trans ?_
    linarith only [ih, hh', (step_inc hy hc.continuous hv p k).trans (env_large hy hc hk),
      mul_nonneg (sqrt_nonneg (scale k / scale j)) (env_nonneg Y j)]

theorem mixed (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (h : i ≤ j)
    (hq : td p q ≤ scale i) (hv : ‖v‖ ≤ scale j) :
    ‖(Y (p+v)-Y p) - (Y (q+v)-Y q)‖ ≤
      scale j * (10 * (√(scale i / scale j) * env Y j)) := by
  let w := (scale j)⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    rw [show w = (scale j)⁻¹ • v from rfl,norm_smul,norm_inv,Real.norm_of_nonneg (scale_pos _).le,
      inv_mul_le_iff₀ (scale_pos _),mul_one]
    exact hv
  have hx : ‖step Y p w i - step Y q w i‖ ≤ 2 * (√(scale i / scale j) * env Y j) := by
    have hs : ‖scale i • w‖ ≤ scale i := by
      rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le]
      exact mul_le_of_le_one_right (scale_pos _).le hw
    rw [step,step,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg (scale_pos _).le,
      inv_mul_le_iff₀ (scale_pos _),mul_left_comm (scale i) 2]
    exact (mixed_at_scale hy hc.continuous hq hs).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (env_large hy hc h)
        (scale_pos _).le) zero_le_two)
  have ht := norm_sub_le_norm_sub_add_norm_sub (step Y p w j) (step Y p w i) (step Y q w j)
  have hu := norm_sub_le_norm_sub_add_norm_sub (step Y p w i) (step Y q w i) (step Y q w j)
  rw [norm_sub_rev (step Y q w i)] at hu
  have hm : ‖step Y p w j - step Y q w j‖ ≤ 10 * (√(scale i / scale j) * env Y j) := by
    linarith only [ht,hu,hx,step_range hy hc hw h p,step_range hy hc hw h q]
  rw [step,step,show scale j • w = v from smul_inv_smul₀ (scale_pos _).ne' v,
    ← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg (scale_pos _).le,inv_mul_le_iff₀ (scale_pos _)] at hm
  exact hm

end ColdSheet.Three.Scale
