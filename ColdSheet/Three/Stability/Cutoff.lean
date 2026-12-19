/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Annuli

/-! # Choice of the dyadic radius for the consistency error -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three.Stability
open ColdSheet.Three.Limit

lemma tail_power (D C M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ j, 2 * tailCost D C j + M * scale j ≤ A * Real.sqrt (scale j) := by
  let x := Real.sqrt ((2:ℝ)⁻¹)
  have hx : 0 < x := Real.sqrt_pos_of_pos (by norm_num)
  have hu : x < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
  have ht := tendsto_self_mul_const_pow_of_lt_one hx.le hu
  have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hu
  have ha := (((ht.const_mul 2).add (ht'.const_mul 4)).const_mul (8*D*C)).add (ht'.const_mul M)
  obtain ⟨A,hA⟩ := ha.bddAbove_range
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), fun j => ?_⟩
  have hb : 8*D*C*(2*((j:ℝ)*x^j)+4*x^j) + M*x^j ≤ max 1 A :=
    (hA (mem_range_self j)).trans (le_max_right _ _)
  have he' : scale j = (x^j)^2 := by
    rw [pow_right_comm, show x^2 = (2:ℝ)⁻¹ from Real.sq_sqrt (by norm_num)]
    rfl
  have he : Real.sqrt (scale j) = x^j := by rw [he',Real.sqrt_sq (by positivity)]
  rw [he,tailCost,he']
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hb (pow_nonneg hx.le j))

theorem cutoff (D C M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ j : ℕ,
      ε ≤ scale j/2 ∧ ε ≤ scale j^4 ∧ 2 * tailCost D C j + M * scale j ≤ A * ε^(1/8:ℝ) := by
  obtain ⟨A,hA,h⟩ := tail_power D C M
  have h0 : Tendsto (fun ε : ℝ => ε^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const_nhds_zero
      (by norm_num)
  refine ⟨A*2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with ε he hsm
  have he' : 0 < ε := he
  have hρ := Real.rpow_pos_of_pos he' (1/4)
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hρ (hsm.le.trans (by norm_num))
    (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  change scale (j+1) < ε^(1/4:ℝ) at hlo
  change ε^(1/4:ℝ) ≤ scale j at hhi
  rw [scale_succ] at hlo
  have hp : (ε^(1/4:ℝ))^4 = ε := by rw [← Real.rpow_mul_natCast he'.le]; norm_num
  have hs : (ε^(1/8:ℝ))^2 = ε^(1/4:ℝ) := by
    rw [← Real.rpow_mul_natCast he'.le]; norm_num
  refine ⟨j,?_,?_,(h j).trans ?_⟩
  · have hb : (ε^(1/4:ℝ))^3 ≤ (1/2:ℝ)^3 :=
      pow_le_pow_left₀ hρ.le hsm.le 3
    have ht := mul_le_mul_of_nonneg_right hb hρ.le
    linarith only [ht,hp,hhi,hρ]
  · exact hp.symm.le.trans (pow_le_pow_left₀ hρ.le hhi 4)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by linarith only [hs,hlo,hρ]⟩

end ColdSheet.Three.Stability
