/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Barrier
import ColdSheet.Three.Statement

/-! # Choice of softening and absorption of the logarithmic factor
The linear term in √log N is absorbed by completing one square. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace ColdSheet.Three.Sheet

variable {A M T c c₀ θ C : ℝ}

lemma rate_pos (c : ℝ) (n : ℕ) : 0 < rate c n := Real.exp_pos _

lemma rate_mem (hc : 0 < c) (n : ℕ) : rate c n ∈ Ioc (0:ℝ) 1 := by
  refine ⟨rate_pos c n, Real.exp_le_one_iff.mpr ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _)

lemma rate_tendsto (hc : 0 < c) : Tendsto (rate c) atTop (𝓝[>] (0:ℝ)) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun n : ℕ => log ((n:ℝ)^3)) atTop atTop := by
    simp only [Real.log_pow]
    exact (tendsto_const_mul_atTop_of_pos (by positivity : 0 < ((3:ℕ):ℝ))).mpr ht
  have hR := Real.tendsto_sqrt_atTop.comp hN
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (rate_pos _)⟩
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos hc).mpr hR)).congr fun n => by
      simp [rate]

private lemma exponent_le {R H q : ℝ} (hm : 0 ≤ M) (hH : 0 ≤ H)
    (hc : 2 * M * H * c^2 ≤ 1/6)
    (hs : q + H + 2*M*H + 3*c^2 ≤ R^2/12) :
    q + (1 + M * (1+c*R)^2) * H ≤ -c*R + R^2/3 := by
  have hh := mul_nonneg (mul_nonneg hm hH) (sq_nonneg (1-c*R))
  have hk := mul_le_mul_of_nonneg_right hc (sq_nonneg R)
  linarith only [hh,hk,hs,sq_nonneg (R-6*c)]

private lemma barrier_le {n : ℕ} (hn : 0 < n) {u R H : ℝ} (ha : 0 < A)
    (h : log (8*A) + (1+u) * H ≤ -c*R + log n) :
    barrier (A/n) u H ≤ exp (-c*R) / 4 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),Real.exp_log hn'] at hh
  unfold barrier
  rw [neg_mul] at hh
  field_simp
  linarith only [hh]

lemma choose_softening (ha : 0 < A) (hm : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      barrier (A/n) (M * (1-log (rate c n))^2) (T+1) ≤ rate c n / 4 := by
  let H := T+1
  have hH : 0 ≤ H := by unfold H; positivity
  have hcont : Continuous (fun c : ℝ => 2*M*H*c^2) := by fun_prop
  have hl : ∀ᶠ c in 𝓝[>] (0:ℝ), 2*M*H*c^2 < 1/6 :=
    (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (by norm_num : 2*M*H*0^2 < 1/6))
  obtain ⟨c,hsmall,hc⟩ := (hl.and self_mem_nhdsWithin).exists
  refine ⟨c,hc,?_⟩
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),
    ht.eventually (eventually_ge_atTop (4 * (log (8*A) + H + 2*M*H + 3*c^2)))]
      with n hn hb
  let R := Real.sqrt (log ((n:ℝ)^3))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn.ne')
  have hs : R^2 = 3 * log n := by
    unfold R
    rw [Real.sq_sqrt (Real.log_nonneg (one_le_pow₀ hn')),Real.log_pow]
    norm_num
  have he := exponent_le hm hH hsmall.le
    (show log (8*A) + H + 2*M*H + 3*c^2 ≤ R^2/12 by linarith only [hb,hs])
  unfold rate
  rw [Real.log_exp,neg_mul,sub_neg_eq_add,← neg_mul]
  exact barrier_le (c := c) (R := R) hn ha (by
    change log (8*A) + (1+M*(1+c*R)^2)*H ≤ -c*R + log n
    linarith only [he,hs])

lemma rate_mono {d : ℝ} (h : c ≤ d) (n : ℕ) : rate d n ≤ rate c n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.sqrt_nonneg _))

lemma rate_pow (n : ℕ) (c α : ℝ) : rate c n ^ α = rate (c * α) n := by
  unfold rate
  rw [← Real.exp_mul]
  congr 1
  ring

lemma rate_cost (hc : 0 < c₀) (hθ : 0 < θ) (hC : 0 ≤ C) (n : ℕ) :
    rate c₀ n / 4 + (C * rate c₀ n ^ θ + C * rate c₀ n ^ (θ/2)) ≤
      (1+2*C) * rate (min c₀ (c₀*(θ/2))) n := by
  rw [rate_pow,rate_pow]
  have h₁ := rate_mono (min_le_left c₀ (c₀*(θ/2))) n
  have h₂ := rate_mono (min_le_right c₀ (c₀*(θ/2))) n
  have h₃ := (rate_mono (mul_le_mul_of_nonneg_left (half_le_self hθ.le) hc.le) n).trans h₂
  linarith only [rate_pos c₀ n,h₁,mul_le_mul_of_nonneg_left h₂ hC,mul_le_mul_of_nonneg_left h₃ hC]

end ColdSheet.Three.Sheet
