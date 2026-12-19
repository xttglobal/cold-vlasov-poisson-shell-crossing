/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Energy

/-! # The local inverse-square estimate controls the full field

For the coupling and superposition steps only finiteness in §9.1 at b=1/2
is used. This does not assert the additional decay as b tends to zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ColdSheet.Three.Weak

def nearKernel (b : ℝ) (x y : Torus) : ℝ≥0∞ :=
  if torusDist x y ≤ b then ENNReal.ofReal ((torusDist x y ^ 2)⁻¹) else 0

def smallForce (b : ℝ) (ρ : Measure Torus) (x : Torus) : ℝ≥0∞ :=
  ∫⁻ y, nearKernel b x y ∂ρ

def smallEnergy (b : ℝ) (ρ : Measure Torus) : ℝ≥0∞ :=
  ∫⁻ x, smallForce b ρ x ^ 2 ∂ρ

variable {Γ : Potential} {K : Field} {ρ : Measure Torus} {T : ℝ} {X : Sheet}

theorem td_rep_sub (x y : Torus) : td (rep x - rep y) 0 = torusDist x y := by
  simp only [td, proj_zero, proj_sub, proj_rep, torusDist, Pi.sub_apply, Pi.zero_apply,
    dist_eq_norm, sub_zero]

private theorem odd_zero (h : ∀ z, K (-z) = -K z) : K 0 = 0 := by
  have ho : K 0 = -K 0 := by simpa only [neg_zero] using h 0
  have he : (2:ℝ) • K 0 = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp ho
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem near_bound (hg : IsGreen Γ K) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ x y,
      ‖K (rep x - rep y)‖ₑ ≤ c * (1 + nearKernel (1/2) x y) := by
  obtain ⟨_,_,_,_,_,_,_,ho,_,_,hK⟩ := hg
  obtain ⟨C,hC,hk⟩ := hK 0
  have h4 : 0 ≤ 4*C := mul_nonneg (by norm_num) hC.le
  refine ⟨ENNReal.ofReal (4*C), ENNReal.ofReal_ne_top, fun x y => ?_⟩
  by_cases hxy : x = y
  · simp only [hxy, sub_self, odd_zero ho, enorm_zero, zero_le]
  have hx : proj (rep x - rep y) ≠ 0 := by
    rw [proj_sub, proj_rep, proj_rep]
    exact sub_ne_zero.mpr hxy
  have h := hk _ hx
  rw [norm_iteratedFDeriv_zero, td_rep_sub, Nat.add_zero] at h
  rw [← ofReal_norm]
  by_cases hb : torusDist x y ≤ 1/2
  · rw [nearKernel, if_pos hb]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith only [hC] : C ≤ 4*C))
      (le_add_left le_rfl)
  · rw [nearKernel, if_neg hb, add_zero, mul_one]
    apply ENNReal.ofReal_le_ofReal
    apply h.trans
    have hd : (1/2:ℝ) < torusDist x y := lt_of_not_ge hb
    have hs : (1/2:ℝ)^2 ≤ torusDist x y ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hd.le 2
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/2)^2) hs)]
    exact (show C = 4*C * (1/2:ℝ)^2 by ring).le.trans (mul_le_mul_of_nonneg_left hs h4)

private theorem one_add_sq (u : ℝ≥0∞) : (1 + u)^2 ≤ 2^2 * (1 + u^2) := by
  rcases le_total u 1 with hu | hu
  · have h : 1 + u ≤ (2 : ℝ≥0∞) := (add_le_add_right hu 1).trans_eq one_add_one_eq_two
    exact (pow_le_pow_left₀ bot_le h 2).trans
      (le_mul_of_one_le_right bot_le (le_add_right le_rfl))
  · have h : 1 + u ≤ 2*u := by rw [two_mul]; exact add_le_add_left hu u
    refine (pow_le_pow_left₀ bot_le h 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_right (le_add_left le_rfl) _

theorem local_to_full [IsProbabilityMeasure ρ] {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hk : ∀ x y, ‖K (rep x - rep y)‖ₑ ≤ c * (1 + nearKernel (1/2) x y)) :
    fieldEnergy K ρ ≤ (c^2 * 2^2) * (1 + smallEnergy (1/2) ρ) := by
  have h (x : Torus) : absoluteField K ρ x ≤ c * (1 + smallForce (1/2) ρ x) := by
    refine (lintegral_mono (μ := ρ) (hk x)).trans_eq ?_
    rw [lintegral_const_mul' _ _ hc, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, smallForce]
  have hc' : c ^ 2 * 2 ^ 2 ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hc) (by norm_num)
  have hp (x : Torus) : absoluteField K ρ x ^ 2 ≤
      c^2 * 2^2 * (1 + smallForce (1/2) ρ x ^ 2) := by
    refine (pow_le_pow_left₀ bot_le (h x) 2).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_right (one_add_sq _) _
  refine (lintegral_mono (μ := ρ) hp).trans_eq ?_
  rw [lintegral_const_mul' _ _ hc', lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one, smallEnergy]

theorem reference_energy (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (hs : (∫⁻ t in Icc 0 T, smallEnergy (1/2) (spatial (law X t))) < ∞) :
    (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (law X t))) < ∞ := by
  obtain ⟨c,hc,hk⟩ := near_bound hg
  have hc' : c ^ 2 * 2 ^ 2 ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hc) (by norm_num)
  have h : (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (law X t))) ≤
      ∫⁻ t in Icc 0 T, c^2 * 2^2 * (1 + smallEnergy (1/2) (spatial (law X t))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    haveI : IsProbabilityMeasure (law X t) := law_prob hr ht
    haveI : IsProbabilityMeasure (spatial (law X t)) :=
      Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    exact local_to_full hc hk
  refine h.trans_lt ?_
  rw [lintegral_const_mul' _ _ hc', lintegral_add_left measurable_const, lintegral_const, one_mul]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc')
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, hs⟩)

end ColdSheet.Three.Weak
