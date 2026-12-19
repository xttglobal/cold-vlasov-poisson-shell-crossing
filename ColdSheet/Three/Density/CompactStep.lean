/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Projection

/-! # Closing the estimate on a compact earlier interval -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density

lemma threshold_lower {d R s : ℝ} (hd : 0 < d) (hR : 0 ≤ R) (hs : 0 ≤ s) :
    d ≤ d * exp (R*s) :=
  le_mul_of_one_le_right hd.le (one_le_exp (mul_nonneg hR hs))

lemma threshold_upper {d R s a e : ℝ} (hd : 0 < d) (hR : 0 ≤ R) (hs : s ≤ a)
    (hd' : d < e / (3 * exp (R*a))) : 3 * (d * exp (R*s)) ≤ e := by
  have h : d * (3 * exp (R*a)) < e :=
    (lt_div_iff₀ (mul_pos (by norm_num) (exp_pos _))).mp hd'
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hR)) (by norm_num)) hd.le).trans h.le

lemma close_position {x v : ℝ → Field} {t d R : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Icc 0 t, Periodic3 (x s) ∧ ContDiff ℝ ∞ (x s))
    (hv : ∀ s ∈ Icc 0 t, Periodic3 (v s) ∧ ContDiff ℝ ∞ (v s))
    (hd : ∀ s ∈ Icc 0 t, ∀ p, HasDerivWithinAt (fun u => x u p) (v s p) (Icc 0 t) s)
    (hd' : 0 < d) (hR : 3 ≤ R) (h₀ : x 0 = 0)
    (hprev : ∀ s ∈ Icc 0 t, seminorm (v s) ≤ 3*(d*exp (R*s))) :
    seminorm (x t) < 3*(d*exp (R*t)) := by
  have h₁ : seminorm (x 0) ≤ d := by rw [h₀,seminorm_zero]; exact hd'.le
  have hb := test_comparison ht 0 hx (fun s hs => hv s (Ico_subset_Icc_self hs)) hd h₁
    (R := R) (fun s hs n => by
      have hs' := Ico_subset_Icc_self hs
      exact (tail_sum_le (hv s hs').2 (hv s hs').1 0 n).trans ((hprev _ hs').trans
        ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hR (mul_pos hd' (exp_pos _)).le))))
  have he : seminorm (x t) ≤ d*exp (R*t) :=
    Real.tsum_le_of_sum_range_le (fun j => modulus_nonneg _ (scale_pos j).le)
      (fun n => by simpa only [zero_add] using hb n)
  linarith only [he,mul_pos hd' (exp_pos (R*t))]

lemma close_velocity {v f : ℝ → Field} {t d R : ℝ} (ht : 0 ≤ t)
    (hv : ∀ s ∈ Icc 0 t, Periodic3 (v s) ∧ ContDiff ℝ ∞ (v s))
    (hf : ∀ s ∈ Ico 0 t, Periodic3 (f s) ∧ ContDiff ℝ ∞ (f s))
    (hd : ∀ s ∈ Icc 0 t, ∀ p, HasDerivWithinAt (fun u => v u p) (f s p) (Icc 0 t) s)
    (hd' : 0 < d) (hR : 0 ≤ R) (h₀ : seminorm (v 0) ≤ d) {N : ℕ}
    (hlow : ∑ j ∈ Finset.range N, modulus (v t) (scale j) ≤ d)
    (hder : ∀ s ∈ Ico 0 t, ∀ n, ∑ j ∈ Finset.range n, modulus (f s) (scale (N+j))
      ≤ d * exp (R*s) * R) :
    seminorm (v t) < 3*(d*exp (R*t)) := by
  have h := combine_modes hlow (test_comparison ht N hv hf hd h₀ hder)
  linarith only [h,hd',threshold_lower hd' hR ht]

lemma tail_arithmetic {L d R w z s : ℝ} (hL : 0 ≤ L) (hd : 0 < d) (hR : 32*L ≤ R)
    (hs : 0 ≤ s) (hw : w ≤ d) (hz : z ≤ 3*(d*exp (R*s))) :
    8*L*(w+z) ≤ d*exp (R*s)*R := by
  have hR' : 0 ≤ R := (mul_nonneg (by norm_num) hL).trans hR
  have h₁ := hw.trans (threshold_lower hd hR' hs)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ hz) (mul_nonneg (by norm_num) hL)).trans ?_
  exact le_trans (le_of_eq (by ring : 8*L*(d*exp (R*s) + 3*(d*exp (R*s))) =
    d*exp (R*s)*(32*L))) (mul_le_mul_of_nonneg_left hR (mul_pos hd (exp_pos _)).le)

theorem early_bootstrap {x v : ℝ → Field} {b d R : ℝ} (hb : 0 ≤ b) (hd : 0 < d)
    (hx : ContinuousOn (fun t => seminorm (x t)) (Icc 0 b))
    (hv : ContinuousOn (fun t => seminorm (v t)) (Icc 0 b))
    (h₀ : x 0 = 0) (h₁ : seminorm (v 0) ≤ d)
    (hstep : ∀ t ∈ Icc 0 b,
      (∀ s ∈ Icc 0 t, seminorm (x s) ≤ 3*(d*exp (R*s)) ∧ seminorm (v s) ≤ 3*(d*exp (R*s))) →
      seminorm (x t) < 3*(d*exp (R*t)) ∧ seminorm (v t) < 3*(d*exp (R*t))) :
    seminorm (x b) ≤ 3*(d*exp (R*b)) ∧ seminorm (v b) ≤ 3*(d*exp (R*b)) := by
  let g := fun t (_ : E) => max (seminorm (x t)) (seminorm (v t)) - 3*(d*exp (R*t))
  have hc : ContinuousOn (Function.uncurry g) (Icc 0 b ×ˢ cube) := by
    have h : Continuous (fun t : ℝ => 3*(d*exp (R*t))) :=
      continuous_const.mul (continuous_const.mul (continuous_const.mul continuous_id).rexp)
    exact ((hx.sup hv).sub h.continuousOn).comp continuousOn_fst (fun _ hz => hz.1)
  have hinit (q : E) (_ : q ∈ cube) : g 0 q < 0 := by
    simp only [g,sub_neg,h₀,seminorm_zero,mul_zero,exp_zero,mul_one,max_lt_iff]
    constructor <;> linarith only [hd,h₁]
  have h := uniform_bootstrap hc hinit (fun t ht hp _ _ =>
    sub_neg.mpr (max_lt (hstep t ht (fun s hs =>
      max_le_iff.mp (sub_nonpos.mp (hp s hs _ (rep_mem 0))))).1
      (hstep t ht (fun s hs => max_le_iff.mp (sub_nonpos.mp (hp s hs _ (rep_mem 0))))).2))
    b (right_mem_Icc.mpr hb) _ (rep_mem 0)
  exact max_le_iff.mp (sub_nonpos.mp h.le)

end ColdSheet.Three.Density
