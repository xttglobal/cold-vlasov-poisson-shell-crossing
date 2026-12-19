/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Mixed
import ColdSheet.Three.Geometry.Measure
import ColdSheet.Three.Geometry.EarlyCount

/-! Two sizes for the inverse of a lift. The full loss controls the diameter
of a fibre in a ball. Only its square root occurs in the mixed increment. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry

structure Model (Y : Field) (l M : ℝ) (n : ℕ) : Prop where
  lift : Lift Y
  smooth : ContDiff ℝ ∞ Y
  bij : Function.Bijective Y
  pos : 0 < l
  small : l ≤ 1
  floor : ∀ q, l ≤ ColdSheet.Three.jac Y q
  one : 1 ≤ M
  lip : ∀ q u, ‖Y q-Y u‖ ≤ M * ‖q-u‖
  inv : ∀ q u, scale n * td q u ≤ td (Y q) (Y u)

variable {Y : Field} {l M : ℝ} {j n k : ℕ} {q u : E}

def loss (n : ℕ) := √(scale n)⁻¹

lemma scale_one (j : ℕ) : scale j ≤ 1 := by simpa [scale] using scale_anti (Nat.zero_le j)

lemma one_loss (n : ℕ) : 1 ≤ loss n := by
  simpa [loss] using Real.sqrt_le_sqrt ((one_le_inv₀ (scale_pos n)).mpr (scale_one n))

lemma loss_pos (n : ℕ) : 0 < loss n := zero_lt_one.trans_le (one_loss _)

lemma model_of_inverse (hY : Lift Y) (hc : ContDiff ℝ ∞ Y) (hb : Function.Bijective Y)
    (hl : 0 < l) (hl' : l ≤ 1) (hf : ∀ q, l ≤ ColdSheet.Three.jac Y q)
    (hM : 1 ≤ M) (hD : ∀ q, ‖fderiv ℝ Y q‖ ≤ M) {C : ℝ} (hC : 1 ≤ C)
    (hinv : ∀ q u, l / C * td q u ≤ td (Y q) (Y u)) :
    ∃ n, Model Y l M n ∧ loss n ≤ √(2*C) / √l := by
  have hp := zero_lt_one.trans_le hC
  have hh : ∃ n, scale n ≤ l / C := by
    have ht : Tendsto scale atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    exact (ht.eventually (gt_mem_nhds (div_pos hl hp))).exists.imp (fun _ h => h.le)
  let n := Nat.find hh
  have hu : scale n ≤ l / C := Nat.find_spec hh
  have hd : l ≤ 2*C * scale n := by
    by_cases h0 : n = 0
    · rw [h0,show scale 0 = 1 by simp [scale],mul_one]
      linarith only [hl',hC]
    have h : l / C < scale (n-1) := not_le.mp (Nat.find_min hh (show n-1 < n by omega))
    have he : scale n = scale (n-1)/2 := by rw [←scale_succ,Nat.sub_add_cancel (by omega)]
    rw [he]
    linarith only [(div_lt_iff₀ hp).mp h]
  refine ⟨n,⟨hY,hc,hb,hl,hl',hf,hM,?_,fun q u =>
    (mul_le_mul_of_nonneg_right hu (td_nonneg _ _)).trans (hinv q u)⟩,?_⟩
  · intro q u
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hc.differentiable (by simp) p) (fun p _ => hD p) (mem_univ u) (mem_univ q)
  · rw [← Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hl,inv_mul_le_iff₀ (scale_pos n),mul_comm]
    exact hd

lemma Model.close (h : Model Y l M n) (hu : td (Y q) (Y u) ≤ scale k) :
    td q u ≤ scale (k-n) := by
  rcases le_total k n with hk|hk
  · simpa [Nat.sub_eq_zero_of_le hk,scale] using td_le_one q u
  have ha : scale n * scale (k-n) = scale k := by
    rw [scale,scale,←pow_add,Nat.add_sub_of_le hk]; rfl
  exact le_of_mul_le_mul_left (((h.inv q u).trans hu).trans_eq ha.symm) (scale_pos _)

lemma sqrt_shift (k n j : ℕ) :
    √(scale (k-n) / scale j) ≤ loss n * √(scale k / scale j) := by
  rw [loss, ←Real.sqrt_mul (inv_nonneg.mpr (scale_pos _).le),←mul_div_assoc]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (scale_pos _).le
  rw [le_inv_mul_iff₀ (scale_pos n),scale,scale,←pow_add]
  exact scale_anti (show k ≤ n+(k-n) by omega)

lemma blurred (k n j : ℕ) :
    √(scale (k-n) / scale j) * min 1 (scale j / scale k) ≤ loss n * blur k j := by
  refine (mul_le_mul_of_nonneg_right (sqrt_shift k n j) (le_min zero_le_one
    (div_pos (scale_pos _) (scale_pos _)).le)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _).le
  refine le_trans ?_ (blur_bound k j)
  rcases le_total j k with hj|hj
  · rw [root_ratio hj,min_eq_left ((one_le_div (scale_pos k)).mpr (scale_anti hj)),mul_one]
  · rw [min_comm (scale k / scale j),root_ratio hj,
      min_eq_right ((div_le_one (scale_pos k)).mpr (scale_anti hj)),← inv_div (scale j) (scale k),
      Real.sqrt_inv,inv_mul_le_iff₀ (sqrt_pos.2 (div_pos (scale_pos _) (scale_pos _))),
      Real.mul_self_sqrt (div_pos (scale_pos _) (scale_pos _)).le]

end ColdSheet.Three.Scale
