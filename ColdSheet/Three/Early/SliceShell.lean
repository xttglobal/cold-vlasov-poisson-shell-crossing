/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Annuli
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform force on a reflected two-dimensional slice

Pairing labels on opposite sides of a foot leaves a term proportional
to the normal distance and a Taylor remainder. Each has a geometric
sum in the slice radius, in opposite directions. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Early
open Limit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d g : Ω → ℝ} {D C δ β : ℝ}

private lemma slice_shell (hC : 0 ≤ C) (hδ : 0 < δ) (hβ : 0 < β)
    (hd : Measurable d) (hd' : ∀ x, 0 ≤ d x)
    (hc : ∀ j, μ.real (region d j) ≤ D * scale j ^ 2)
    (hg : Integrable g μ)
    (hb : ∀ x, g x ≤ C * (δ + d x * d x ^ β) / (δ+d x)^3) (j : ℕ) :
    (∫ x in region d j \ region d (j+1), g x ∂μ) ≤
      8*C*D * (δ/scale j + scale j ^ β) := by
  let S := region d j \ region d (j+1)
  have hs : MeasurableSet S := (region_meas hd _).diff (region_meas hd _)
  have h := scale_pos j
  have hh := scale_pos (j+1)
  have hp (x) (hx : x ∈ S) :
      g x ≤ C * (δ + scale j * scale j ^ β) / scale (j+1)^3 := by
    have h₁ : d x ≤ scale j := hx.1
    have h₂ : scale (j+1) ≤ δ+d x :=
      (not_le.mp hx.2).le.trans (le_add_of_nonneg_left hδ.le)
    have hdx := hd' x
    refine (hb x).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul h₁
        (Real.rpow_le_rpow hdx h₁ hβ.le) (Real.rpow_nonneg hdx _) h.le)) hC)
      (pow_pos hh _) (pow_le_pow_left₀ hh.le h₂ _)
  refine (setIntegral_mono_on hg.integrableOn (integrableOn_const (by finiteness)) hs hp).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono sdiff_subset).trans (hc j))
    (by positivity : 0 ≤ C * (δ + scale j * scale j ^ β) / scale (j+1)^3)).trans_eq ?_
  rw [scale_succ]
  field_simp
  ring

theorem slice_integral (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hβ : 0 < β) (hd : Measurable d) (hd' : ∀ x, d x ∈ Icc (0:ℝ) 1)
    (hc : ∀ j, μ.real (region d j) ≤ D * scale j ^ 2)
    (hg : Integrable g μ)
    (hb : ∀ x, g x ≤ C * (δ + d x * d x ^ β) / (δ+d x)^3) :
    (∫ x, g x ∂μ) ≤ 8*C*D * (2 + 1/(1-(2⁻¹:ℝ)^β)) := by
  have hδ₀ := hδ.1
  obtain ⟨m,hm,hδm⟩ := exists_nat_pow_near_of_lt_one hδ.1 hδ.2
    (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  change scale (m+1) < δ at hm
  change δ ≤ scale m at hδm
  let k := (2⁻¹:ℝ)^β
  have hk : 0 < 1-k := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  let b := fun j => 8*C*D * (2 - δ/scale j + (scale j)^β / (1-k))
  have hbound (x) : g x ≤ C / δ^2 := by
    have hdx := (hd' x).1
    have hr := Real.rpow_le_one hdx (hd' x).2 hβ.le
    refine (hb x).trans ?_
    have h := mul_le_of_le_one_right hdx hr
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl h) hC) (by positivity : 0 ≤ (δ+d x)^3)) ?_
    have hp := add_pos_of_pos_of_nonneg hδ₀ hdx
    rw [show C*(δ+d x)/(δ+d x)^3 = C/(δ+d x)^2 by field_simp]
    exact div_le_div_of_nonneg_left hC (sq_pos_of_pos hδ₀)
      (pow_le_pow_left₀ hδ₀.le (le_add_of_nonneg_right hdx) _)
  have h (j) (hj : j ≤ m) : (∫ x in region d j, g x ∂μ) ≤ b j := by
    induction hj using Nat.decreasingInduction with
    | self =>
      refine (setIntegral_mono_on hg.integrableOn (integrableOn_const (by finiteness))
        (region_meas hd m) (fun x _ => hbound x)).trans ?_
      rw [setIntegral_const,smul_eq_mul]
      rw [scale_succ] at hm
      have hp := scale_pos m
      have h1 : scale m ≤ 2 * δ := by linarith only [hm]
      have h2 := (div_le_one hp).mpr hδm
      have h3 : 0 ≤ scale m ^ β / (1-k) := by positivity
      have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h1 2) hD
      refine (mul_le_mul_of_nonneg_right ((hc m).trans h4)
        (by positivity : 0 ≤ C/δ^2)).trans ?_
      rw [show D*(2*δ)^2*(C/δ^2) = 8*C*D*(1/2) by field_simp; ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [h2,h3]) (by positivity)
    | of_succ j hj ih =>
      have hh := slice_shell hC hδ₀ hβ hd (fun x => (hd' x).1) hc hg hb j
      rw [setIntegral_sdiff (region_meas hd _) hg.integrableOn (region_sub _ _)] at hh
      have he : b j - b (j+1) = 8*C*D * (δ/scale j + scale j ^ β) := by
        have hp := scale_pos j
        have hpow : scale (j+1) ^ β = scale j ^ β * k := by
          rw [scale_succ,div_eq_mul_inv,Real.mul_rpow hp.le (by norm_num)]
        unfold b
        rw [hpow,scale_succ]
        field_simp
        ring
      linarith only [hh,ih,he]
  have hz := h 0 (Nat.zero_le _)
  rw [show region d 0 = univ from eq_univ_of_forall fun x => by
    simpa only [region,scale,pow_zero,mem_setOf_eq] using (hd' x).2, setIntegral_univ] at hz
  refine hz.trans ?_
  unfold b
  rw [show scale 0 = 1 by simp [scale],div_one,Real.one_rpow]
  exact mul_le_mul_of_nonneg_left (add_le_add (sub_le_self _ hδ₀.le) le_rfl) (by positivity)

end ColdSheet.Three.Early
