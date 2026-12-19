/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Budget

/-! # The reference quadratic error, §9.1

Outside the splitting ball the inverse fourth power gives a geometric
*increase* in shell costs. Inside, the inverse square gives a geometric
decrease. Both sums are controlled by one shell. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace ColdSheet.Three.Weak
open Limit

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {d f : α → ℝ} {D ε r R L : ℝ}

private lemma fourth_shell (hd : Measurable d) (hD : 0 ≤ D) (hf : Integrable f μ)
    (hc : ∀ n, μ.real (region d n) ≤ D * ((n:ℝ)+1) * scale n ^ 3)
    (hb : ∀ z, 0 < d z → f z ≤ (10*R)^2 * (d z ^ 4)⁻¹) (j m : ℕ) (hj : j ≤ m) :
    (∫ z in region d j, f z ∂μ) - (∫ z in region d (j+1), f z ∂μ) ≤
      1600 * D * ((m:ℝ)+1) * R^2 * ((scale (j+1))⁻¹ - (scale j)⁻¹) := by
  let S := region d j \ region d (j+1)
  have hm : MeasurableSet S := (region_meas hd j).diff (region_meas hd (j+1))
  have hs := scale_pos (j+1)
  have h (z : α) (hz : z ∈ S) : f z ≤ (10*R)^2 / (scale (j+1))^4 := by
    have hlt : scale (j+1) < d z := lt_of_not_ge hz.2
    rw [div_eq_mul_inv]
    exact (hb z (hs.trans hlt)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using
        one_div_le_one_div_of_le (pow_pos hs 4) (pow_le_pow_left₀ hs.le hlt.le 4)) (sq_nonneg _))
  rw [← setIntegral_sdiff (region_meas hd _) hf.integrableOn (region_sub _ j)]
  refine (setIntegral_mono_on hf.integrableOn (integrableOn_const (by finiteness)) hm h).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  have hvol := (measureReal_mono (μ := μ) (show S ⊆ region d j from sdiff_subset)).trans (hc j)
  have hs' := scale_pos j
  have hvol' := hvol.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr hj) _) hD) (pow_nonneg hs'.le _))
  refine (mul_le_mul_of_nonneg_right hvol' (by positivity : 0 ≤ (10*R)^2 / scale (j+1)^4)).trans_eq ?_
  rw [scale_succ]
  field_simp
  ring

private theorem quadratic_integral (hd : Measurable d) (hd0 : ∀ z, 0 ≤ d z)
    (hd1 : ∀ z, d z ≤ 1) (hD : 0 ≤ D)
    (hc : ∀ n, μ.real (region d n) ≤ D * ((n:ℝ)+1) * scale n ^ 3)
    (hf : Integrable f μ) (hε : 0 < ε) (hb : ∀ z, f z ≤ 4 / (ε + d z)^2)
    (hq : ∀ z, 0 < d z → f z ≤ (10*R)^2 * (d z ^ 4)⁻¹)
    (m : ℕ) (hm : scale (m+1) < R) (hm' : R ≤ scale m) :
    (∫ z, f z ∂μ) ≤ 1664*D*((m:ℝ)+2)*R := by
  let B := 1600*D*((m:ℝ)+1)*R^2
  have hs := scale_pos m
  have hR := (scale_pos _).trans hm
  have hB : 0 ≤ B := by unfold B; positivity
  have hh (j : ℕ) (hj : j ≤ m) : (∫ z in region d j, f z ∂μ) + B * (scale j)⁻¹ ≤
      tailCost D 4 m + B * (scale m)⁻¹ := by
    induction hj using Nat.decreasingInduction with
    | self => exact add_le_add (square_tail hd hd0 hD (by norm_num) hε hf hb hc m) le_rfl
    | of_succ j hj ih =>
      have h := fourth_shell hd hD hf hc hq j m hj.le
      change _ ≤ B * _ at h
      linarith only [h,ih]
  have hu : region d 0 = univ := eq_univ_of_forall fun z => by simpa [region,scale] using hd1 z
  have h := hh 0 (Nat.zero_le m)
  rw [hu,setIntegral_univ] at h
  refine (le_add_of_nonneg_right (mul_nonneg hB (inv_nonneg.mpr (scale_pos 0).le))).trans
    (h.trans ?_)
  have hc₁ : tailCost D 4 m ≤ 64*D*((m:ℝ)+2)*R := by
    rw [scale_succ] at hm
    unfold tailCost
    exact (mul_le_mul_of_nonneg_left (by linarith only [hm] : scale m ≤ 2*R)
      (by positivity : 0 ≤ 4*D*4*(2*(m:ℝ)+4))).trans_eq (by ring)
  have hc₂ : B * (scale m)⁻¹ ≤ 1600*D*((m:ℝ)+2)*R := by
    have hq' : R^2 * (scale m)⁻¹ ≤ R := by
      rw [← div_eq_mul_inv,div_le_iff₀ hs,sq]
      exact mul_le_mul_of_nonneg_left hm' hR.le
    rw [show B = 1600*D*((m:ℝ)+1)*R^2 from rfl,mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add_right one_le_two _) (by positivity)) hq' (by positivity) (by positivity)
  exact (add_le_add hc₁ hc₂).trans_eq (by ring)

theorem measurable_refCost (r : ℝ) (hd : Measurable d) :
    Measurable (fun z => refCost r (d z)) :=
  (hd.pow_const 2).inv.min ((hd.pow_const 4).inv.const_mul _)

private theorem dyadic_quadratic (hd : Measurable d) (hd0 : ∀ z, 0 ≤ d z)
    (hd1 : ∀ z, d z ≤ 1) (hD : 0 ≤ D)
    (hc : ∀ n, μ.real (region d n) ≤ D * ((n:ℝ)+1) * scale n ^ 3)
    (m : ℕ) (hm : scale (m+1) < min r 1) (hm' : min r 1 ≤ scale m) :
    (∫⁻ z, ENNReal.ofReal (refCost r (d z)) ∂μ) ≤
      ENNReal.ofReal (1664*D*((m:ℝ)+2)*min r 1) := by
  let g := fun (n : ℕ) (z : α) => if scale n < d z then refCost r (d z) else 0
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.ite (measurableSet_lt measurable_const hd) (measurable_refCost r hd) measurable_const
  have hn (n : ℕ) (z : α) : 0 ≤ g n z := by
    unfold g
    split
    · exact refCost_nonneg _ _
    · exact le_rfl
  have hm₀ : Monotone (fun n z => ENNReal.ofReal (g n z)) := by
    intro i j hij z
    apply ENNReal.ofReal_le_ofReal
    by_cases h : scale i < d z
    · have h' : scale j < d z := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij).trans_lt h
      simp only [g,if_pos h,if_pos h',le_refl]
    · simp only [g,if_neg h]
      exact hn j z
  have hd' (z : α) : ENNReal.ofReal (refCost r (d z)) ≤ ⨆ n, ENNReal.ofReal (g n z) := by
    rcases (hd0 z).eq_or_lt with hz|hz
    · simp [refCost,← hz]
    have he : Tendsto scale atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
    obtain ⟨n,h⟩ := (he.eventually (gt_mem_nhds hz)).exists
    refine le_trans ?_ (le_iSup (fun n => ENNReal.ofReal (g n z)) n)
    simp only [g,if_pos h,le_refl]
  refine (lintegral_mono hd').trans ?_
  rw [lintegral_iSup (fun n => (hg n).ennreal_ofReal) hm₀]
  refine iSup_le fun n => ?_
  have hs := scale_pos n
  have hb (z : α) : g n z ≤ 4 / (scale n + d z)^2 := by
    unfold g
    split
    next h =>
      refine (min_le_left _ _).trans ?_
      have hp := hs.trans h
      rw [← one_div,div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos (add_pos hs hp)),one_mul]
      exact (pow_le_pow_left₀ (add_pos hs hp).le (by linarith only [h] : scale n+d z ≤ 2*d z) 2).trans_eq
        (by ring)
    next => exact div_nonneg (by norm_num) (sq_nonneg _)
  have hi : Integrable (g n) μ := by
    refine Integrable.of_bound (hg n).aestronglyMeasurable (4/scale n^2) ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (hn n z)]
    exact (hb z).trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hs)
      (pow_le_pow_left₀ hs.le (le_add_of_nonneg_right (hd0 z)) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hn n))]
  refine ENNReal.ofReal_le_ofReal (quadratic_integral hd hd0 hd1 hD hc hi hs hb ?_ m hm hm')
  intro z _
  unfold g
  split
  · exact min_le_right _ _
  · positivity

def refConstant (D : ℝ) := 1664 * D * (2 + 12 / log 2)

theorem refConstant_nonneg (hD : 0 ≤ D) : 0 ≤ refConstant D := by
  unfold refConstant
  have := log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem quadratic_bound (hd : Measurable d) (hd0 : ∀ z, 0 ≤ d z)
    (hd1 : ∀ z, d z ≤ 1) (hD : 0 ≤ D)
    (hc : ∀ n, μ.real (region d n) ≤ D * ((n:ℝ)+1) * scale n ^ 3)
    (hL : exp 1 ≤ L) (hr : exp (-12*L) ≤ r) :
    (∫⁻ z, ENNReal.ofReal (refCost r (d z)) ∂μ) ≤
      ENNReal.ofReal (refConstant D) * ENNReal.ofReal (L * log L) * ENNReal.ofReal r := by
  have hL₁ := (one_le_exp_iff.mpr zero_le_one).trans hL
  have hp := zero_lt_one.trans_le hL₁
  have hk : exp (-12*L) ≤ min r 1 := le_min hr (exp_le_one_iff.mpr (by linarith only [hp]))
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near_of_lt_one ((exp_pos _).trans_le hk)
    (min_le_right r 1) (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  have hlog := log_le_log (exp_pos _) (hk.trans hm')
  rw [log_exp,log_pow,log_inv] at hlog
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hmL : (m:ℝ) ≤ 12 / log 2 * L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
    linarith only [hlog]
  have h₁ := (le_log_iff_exp_le hp).mpr hL
  have h₃ : (m:ℝ)+2 ≤ (2 + 12 / log 2) * (L * log L) :=
    (show (m:ℝ)+2 ≤ (2 + 12 / log 2) * L by linarith only [hmL,hL₁]).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le h₁) (by positivity))
  refine (dyadic_quadratic hd hd0 hd1 hD hc m hm hm').trans ?_
  rw [← ENNReal.ofReal_mul (refConstant_nonneg hD),← ENNReal.ofReal_mul
    (mul_nonneg (refConstant_nonneg hD) (mul_nonneg hp.le (zero_le_one.trans h₁)))]
  apply ENNReal.ofReal_le_ofReal
  rw [refConstant,mul_assoc (1664*D) (2 + 12 / log 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by positivity)) (min_le_left _ _)
    ((exp_pos _).le.trans hk) (by positivity)

end ColdSheet.Three.Weak
