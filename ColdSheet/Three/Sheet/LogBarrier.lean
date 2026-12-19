/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Dyadic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Agreement from a sequence of logarithmic force bounds
At dyadic depth n take a maximum after multiplication by an exponential
weight. Time growth over a short interval then loses less than the dyadic
factor, so letting n tend to infinity proves equality. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace ColdSheet.Three.Sheet

variable {x v : ℝ → E → E} {a u C : ℝ}

private lemma exponent_deriv (B h a z : ℝ) :
    HasDerivAt (fun t => B/2 * exp (h*(t-a))) (B/2 * (exp (h*(z-a))*h)) z := by
  simpa only [mul_one] using
    (((hasDerivAt_id' z).sub_const a).const_mul h).exp.const_mul (B/2)

private lemma maximum (hau : a ≤ u) (h : ℝ)
    (hp : ∀ t ∈ Icc a u, Periodic3 (x t))
    (hc : ContinuousOn (Function.uncurry x) (Icc a u ×ˢ cube)) :
    ∃ z ∈ Icc a u ×ˢ cube, ∀ t ∈ Icc a u, ∀ q,
      ‖x t q‖ ≤ (‖x z.1 z.2‖ / exp (h*(z.1-a))) * exp (h*(t-a)) := by
  let f := fun z : ℝ × E => ‖x z.1 z.2‖ / exp (h*(z.1-a))
  have hf : ContinuousOn f (Icc a u ×ˢ cube) :=
    hc.norm.div (by fun_prop) (fun _ _ => (exp_pos _).ne')
  obtain ⟨z,hz,hmax⟩ := (isCompact_Icc.prod isCompact_cube).exists_isMaxOn
    ⟨(u,rep 0),right_mem_Icc.mpr hau,rep_mem _⟩ hf
  refine ⟨z,hz,fun t ht q => ?_⟩
  have hq := hp t ht (rep (proj q)) q (proj_rep _)
  rw [← hq,← div_le_iff₀ (exp_pos _)]
  change f (t,rep (proj q)) ≤ f z
  exact hmax (show (t,rep (proj q)) ∈ Icc a u ×ˢ cube from ⟨ht,rep_mem _⟩)

private lemma weighted_max (hau : a ≤ u) (hC : 0 < C) (hx : x a = 0)
    (hp : ∀ t ∈ Icc a u, Periodic3 (x t))
    (hc : ContinuousOn (Function.uncurry x) (Icc a u ×ˢ cube))
    (hd : ∀ q t, t ∈ Icc a u → HasDerivWithinAt (fun z => x z q) (v t q) (Icc a u) t)
    (n : ℕ) (hv : ∀ t ∈ Icc a u, ∀ D : ℝ, 0 ≤ D →
      (∀ z ∈ Icc a t, ∀ p, ‖x z p‖ ≤ D) → ∀ q, ‖v t q‖ ≤ C * (scale n + n*D)) :
    ∀ q, ‖x u q‖ ≤ scale n * exp (2*C*((n:ℝ)+1)*(u-a)) := by
  let h := 2*C*((n:ℝ)+1)
  have hh : 0 ≤ h := by unfold h; positivity
  obtain ⟨z,hz,hsup⟩ := maximum hau h hp hc
  let B := ‖x z.1 z.2‖ / exp (h*(z.1-a))
  change ∀ t ∈ Icc a u, ∀ q, ‖x t q‖ ≤ B * exp (h*(t-a)) at hsup
  suffices hB : B ≤ scale n from fun q => (hsup _ (right_mem_Icc.mpr hau) q).trans
    (mul_le_mul_of_nonneg_right hB (exp_pos _).le)
  by_contra! hB
  have hpos := (Limit.scale_pos n).trans hB
  have hb (t : ℝ) (ht : t ∈ Ico a u) :
      ‖v t z.2‖ ≤ B/2 * (exp (h*(t-a))*h) := by
    have hs : scale n ≤ B * exp (h*(t-a)) :=
      hB.le.trans (le_mul_of_one_le_right hpos.le (Real.one_le_exp_iff.mpr
        (mul_nonneg hh (sub_nonneg.mpr ht.1))))
    refine (hv t (Ico_subset_Icc_self ht) _ ((Limit.scale_pos n).le.trans hs) ?_ z.2).trans ?_
    · exact fun r hr p => (hsup _ ⟨hr.1,hr.2.trans ht.2.le⟩ p).trans
        (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) hh)) hpos.le)
    · apply (mul_le_mul_of_nonneg_left (add_le_add_left hs _) hC.le).trans_eq
      unfold h
      ring
  have hg : ‖x z.1 z.2‖ ≤ B/2 * exp (h*(z.1-a)) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun s => x s z.2) (fun s hs => (hd _ _ hs).continuousWithinAt)
      (fun s hs => (hd _ _ (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) ?_ (exponent_deriv B h a) hb hz.1
    rw [hx,Pi.zero_apply,norm_zero]
    positivity
  have hm : B ≤ B/2 := (div_le_iff₀ (exp_pos _)).mpr hg
  linarith only [hm,hpos]

private lemma depth_decay {d : ℝ} (hd : d < log 2) :
    Tendsto (fun n : ℕ => scale n * exp ((n+1)*d)) atTop (𝓝 0) := by
  have hr : (2:ℝ)⁻¹ * exp d < 1 := by
    have h : exp d < 2 := by simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using Real.exp_lt_exp.mpr hd
    linarith only [h]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).mul_const (exp d)
  rw [zero_mul] at ht
  refine ht.congr (fun n => ?_)
  rw [mul_pow,← Real.exp_nat_mul,add_mul,one_mul,Real.exp_add,mul_assoc]
  rfl

theorem log_barrier (hau : a ≤ u) (hC : 0 < C) (hsmall : 2*C*(u-a) < log 2)
    (hx : x a = 0) (hp : ∀ t ∈ Icc a u, Periodic3 (x t))
    (hc : ContinuousOn (Function.uncurry x) (Icc a u ×ˢ cube))
    (hd : ∀ q t, t ∈ Icc a u → HasDerivWithinAt (fun z => x z q) (v t q) (Icc a u) t)
    (hv : ∀ n : ℕ, ∀ t ∈ Icc a u, ∀ D : ℝ, 0 ≤ D →
      (∀ z ∈ Icc a t, ∀ p, ‖x z p‖ ≤ D) → ∀ q, ‖v t q‖ ≤ C * (scale n + n*D)) :
    x u = 0 := by
  funext q
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto (depth_decay hsmall) (Eventually.of_forall fun n => ?_)
  rw [← mul_assoc ((n:ℝ)+1), mul_comm _ (2*C)]
  exact weighted_max hau hC hx hp hc hd n (hv n) q

end ColdSheet.Three.Sheet
