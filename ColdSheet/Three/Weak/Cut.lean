/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.SmallForce

/-! # Square integral of the competitor force below the cut-off -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Geometry Limit

def cut (K : Field) (b : ℝ) : Field := fun z => if td z 0 ≤ b then K z else 0

variable {Γ : Potential} {K : Field} {X : Sheet} {T D b a : ℝ}

theorem measurable_cut (hk : Measurable K) (b : ℝ) : Measurable (cut K b) := by
  have hd : Measurable (fun z : E => td z 0) := by
    have h := continuous_td.measurable.comp ((measurable_id (α := E)).prodMk
      (measurable_const (a := (0:E))))
    simpa only [Function.comp_def, id_eq] using h
  exact Measurable.ite (measurableSet_le hd measurable_const) hk measurable_const

theorem smallEnergy_mono (ρ : Measure Torus) (hab : a ≤ b) :
    smallEnergy a ρ ≤ smallEnergy b ρ := by
  refine lintegral_mono fun x => pow_le_pow_left₀ zero_le (lintegral_mono fun y => ?_) 2
  by_cases ha : torusDist x y ≤ a
  · rw [nearKernel,nearKernel,if_pos ha,if_pos (ha.trans hab)]
  · rw [nearKernel,if_neg ha]
    exact zero_le

theorem cut_bound (hg : IsGreen Γ K) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ b x y,
      ‖cut K b (rep x - rep y)‖ₑ ≤ C * nearKernel b x y := by
  obtain ⟨_,_,_,_,_,_,_,ho,_,_,hb⟩ := hg
  obtain ⟨C,hC,hK⟩ := hb 0
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun b x y => ?_⟩
  rw [cut,td_rep_sub,nearKernel]
  split
  next h =>
    by_cases hx : proj (rep x - rep y) = 0
    · rw [proj_sub,proj_rep,proj_rep,sub_eq_zero] at hx
      have hzero : K 0 = 0 := by
        have hn : K 0 = -K 0 := by simpa only [neg_zero] using ho 0
        have hs : (2:ℝ) • K 0 = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hn
        exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
      rw [hx,sub_self,hzero,enorm_zero]
      exact zero_le
    have hk := hK _ hx
    rw [norm_iteratedFDeriv_zero,td_rep_sub,Nat.add_zero,div_eq_mul_inv] at hk
    rw [← ofReal_norm,← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hk
  next => simp

theorem cut_energy (hg : IsGreen Γ K) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ b ρ,
      fieldEnergy (cut K b) ρ ≤ C * smallEnergy b ρ := by
  obtain ⟨C,hC,h⟩ := cut_bound hg
  refine ⟨C^2,ENNReal.pow_lt_top hC,fun b ρ => ?_⟩
  rw [smallEnergy,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC.ne)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← mul_pow]
  refine pow_le_pow_left₀ zero_le ((lintegral_mono (μ := ρ) (h b x)).trans_eq ?_) 2
  rw [lintegral_const_mul' _ _ hC.ne,smallForce]

private theorem cutoff_scale {L : ℝ} (hL : 1 ≤ L) :
    ∃ n : ℕ, exp (-12*L) ≤ scale (n+1) ∧ (3/5:ℝ)^n ≤ 4 * (exp (-4*L))^2 := by
  have hκ := exp_pos (-12*L)
  have hu : exp (-12*L) ≤ scale (0+1) := by
    rw [show scale (0+1) = (2:ℝ)⁻¹ by norm_num [scale], neg_mul]
    rw [exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith only [add_one_le_exp (12*L), hL])
  obtain ⟨n,_,hn,hb⟩ := dyadic_index hκ hu
  refine ⟨n,hn,?_⟩
  have hpos := scale_pos n
  rw [← one_div, div_le_div_iff₀ (pow_pos hκ 2) (pow_pos hpos 2),one_mul] at hb
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3:ℕ) ≠ 0)).mp
  have hh : ((3/5:ℝ)^n)^3 ≤ scale n ^ 2 := by
    rw [scale,pow_right_comm,pow_right_comm _ n 2]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  refine hh.trans (hb.trans ?_)
  rw [show -12*L = (3:ℕ)*(-4*L) by norm_num; ring,exp_nat_mul,mul_pow,pow_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem cutoff_decay (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T)) (hT : 0 < T)
    (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ L : ℝ, 1 ≤ L →
      (∫⁻ t in Icc 0 T, fieldEnergy (cut K (exp (-12*L))) (spatial (law X t))) ≤
        B * (ENNReal.ofReal (exp (-4*L)))^2 := by
  obtain ⟨A,hA,ha⟩ := cut_energy hg
  obtain ⟨C,hC,hs⟩ := smallForce_decay hr hT hD hc
  refine ⟨A * (4*C),by finiteness,fun L hL => ?_⟩
  obtain ⟨n,hn,hb⟩ := cutoff_scale hL
  have hi : ∀ t : ℝ, fieldEnergy (cut K (exp (-12*L))) (spatial (law X t)) ≤
      A * smallEnergy (scale (n+1)) (spatial (law X t)) :=
    fun t => (ha _ _).trans (mul_le_mul_right (smallEnergy_mono _ hn) A)
  refine (lintegral_mono (μ := volume.restrict (Icc 0 T)) hi).trans ?_
  rw [lintegral_const_mul' _ _ hA.ne]
  have h' := (hs n).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) C)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (exp_pos _).le] at h'
  refine (mul_le_mul_right h' A).trans_eq ?_
  simp only [mul_assoc]
  rw [mul_comm _ C]

end ColdSheet.Three.Weak
