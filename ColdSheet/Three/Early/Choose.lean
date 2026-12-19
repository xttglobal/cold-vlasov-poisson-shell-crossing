/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Barrier
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The growth exponent on a fixed time interval -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace ColdSheet.Three.Early

lemma choose_rate {S k L M : ℝ} (hS : 0 ≤ S) (hk : 0 < k) (hL : 0 < L) (hM : 0 < M) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ a : ℝ, 0 < a ∧
      (∀ t ∈ Icc 0 S, ε ≤ major ε a t ∧ major ε a t ≤ k ∧
        major ε a t ≤ ε^(1/2:ℝ) ∧ a*major ε a t ≤ ε^(1/2:ℝ)) ∧
      L*(1-log ε)+M ≤ a^2 := by
  let R := 2*(S+1)
  have hR : 0 < R := by unfold R; positivity
  have h0 : Tendsto (fun ε : ℝ => ε^(1/2:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const_nhds_zero
      (by norm_num)
  have ht : Tendsto (fun ε : ℝ => -log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((2*L+M)*R^2)),
    h0.eventually (gt_mem_nhds hk)] with ε he h1 h2 hε
  have he' : 0 < ε := he
  let a := -log ε/R
  have ha : 0 < a := div_pos (zero_lt_one.trans_le h1) hR
  have htop : major ε a (S+1) = ε^(1/2:ℝ) := by
    rw [major,Real.rpow_def_of_pos he']
    have ha' : a*(S+1) = -log ε/2 := by unfold a R; field_simp
    rw [ha']
    nth_rw 1 [← Real.exp_log he']
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨a,ha,?_,?_⟩
  · intro t ht
    have hb : ε ≤ major ε a t :=
      le_mul_of_one_le_right he'.le (Real.one_le_exp_iff.mpr (mul_nonneg ha.le ht.1))
    have hm : Monotone (major ε a) := fun _ _ h => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha.le)) he'.le
    have hc := (hm (ht.2.trans (le_of_lt (lt_add_one S)))).trans_eq htop
    refine ⟨hb,hc.trans hε.le,hc,?_⟩
    refine le_trans ?_ ((hm (add_le_add_left ht.2 1)).trans_eq htop)
    have h : a ≤ Real.exp a := (le_of_lt (lt_add_one a)).trans (Real.add_one_le_exp a)
    refine (mul_le_mul_of_nonneg_right h (he'.le.trans hb)).trans_eq ?_
    rw [major,major,mul_add,mul_one,Real.exp_add]
    ring
  · unfold a
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hR)]
    have h3 : L*(1-log ε)+M ≤ (2*L+M)*(-log ε) := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 hL.le,mul_le_mul_of_nonneg_left h1 hM.le]
    refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans ?_
    rw [mul_right_comm, sq (-log ε)]
    exact mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h1)

end ColdSheet.Three.Early
