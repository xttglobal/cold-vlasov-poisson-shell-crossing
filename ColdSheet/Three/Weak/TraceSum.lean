/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.PathRow

/-! # From tube volumes to the moving-observer integral

At radius b the volume is bounded by C b²(r log L + L b). The first
term incurs one logarithm from the number of shells. The second term
forms a geometric sum. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Limit

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {d : α → ℝ} {A C D κ r R b L : ℝ}

theorem scale_index (hL : 1 ≤ L) :
    ∃ n : ℕ, scale n ≤ exp (-12*L) ∧ (n:ℝ) ≤ (1 + 12 / log 2)*L := by
  have hk : exp (-12*L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one (exp_pos _) hk
    (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
  refine ⟨n+1,hn.le,?_⟩
  have hlog := log_le_log (exp_pos _) hn'
  rw [log_exp,log_pow,log_inv] at hlog
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hmL : (n:ℝ) ≤ 12 / log 2 * L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
    linarith only [hlog]
  rw [Nat.cast_succ]
  linarith only [hL,hmL]

private lemma tube_shell (hd : Measurable d) (_hκ : 0 < κ)
    (hi : Integrable (fun z => rivalCost κ r (d z)) μ) (hb : 0 < b)
    (hc : μ.real {z | d z ≤ b} ≤ C * b^2 * (A + D*b)) :
    (∫ z in {z | d z ≤ b}, rivalCost κ r (d z) ∂μ) -
      (∫ z in {z | d z ≤ b/2}, rivalCost κ r (d z) ∂μ) ≤ 4*C*(A + D*b) := by
  let S := {z | d z ≤ b} \ {z | d z ≤ b/2}
  have hm (u : ℝ) : MeasurableSet {z | d z ≤ u} := measurableSet_le hd measurable_const
  have hs : {z | d z ≤ b/2} ⊆ {z | d z ≤ b} := fun _ h => le_trans h (half_le_self hb.le)
  rw [← setIntegral_sdiff (hm _) hi.integrableOn hs]
  have hh (z : α) (hz : z ∈ S) : rivalCost κ r (d z) ≤ 1/(b/2)^2 := by
    unfold rivalCost
    split
    · rw [← one_div]
      exact one_div_le_one_div_of_le (sq_pos_of_pos (half_pos hb))
        (pow_le_pow_left₀ (half_pos hb).le (le_of_not_ge hz.2) _)
    · positivity
  refine (setIntegral_mono_on hi.integrableOn (integrableOn_const (by finiteness))
    ((hm _).diff (hm _)) hh).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono sdiff_subset).trans hc)
    (by positivity : 0 ≤ 1/(b/2)^2)).trans_eq ?_
  field_simp
  ring

private theorem tube_sum (hd : Measurable d) (hκ : 0 < κ)
    (hi : Integrable (fun z => rivalCost κ r (d z)) μ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 < R)
    (hc : ∀ b ∈ Ioc (0:ℝ) R, μ.real {z | d z ≤ b} ≤ C*b^2*(A + D*b))
    (n : ℕ) (hn : R*scale n ≤ κ) :
    (∫ z in {z | d z ≤ R}, rivalCost κ r (d z) ∂μ) ≤
      4*C*((n:ℝ)*A + 2*D*R) := by
  let H := fun b => ∫ z in {z | d z ≤ b}, rivalCost κ r (d z) ∂μ
  have h (i : ℕ) : H R ≤ H (R*scale i) + 4*C*((i:ℝ)*A + 2*D*(R - R*scale i)) := by
    induction i with
    | zero => simp [scale]
    | succ i ih =>
      have hs := scale_pos i
      have hb := mul_pos hR hs
      have hc' := hc (R*scale i) ⟨hb,mul_le_of_le_one_right hR.le
        (pow_le_one₀ (by norm_num) (by norm_num))⟩
      have hh := tube_shell hd hκ hi hb hc'
      change H _ - H _ ≤ _ at hh
      rw [scale_succ,← mul_div_assoc,Nat.cast_succ]
      linarith only [ih,hh]
  have hz : H (R*scale n) = 0 := by
    refine (setIntegral_congr_fun (measurableSet_le hd measurable_const)
      (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro z hz
    exact if_neg fun h => h.1.not_ge (le_trans hz hn)
  have hb := h n
  rw [hz,zero_add] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_pos hR (scale_pos n)).le) (by positivity))) (by positivity))

theorem trace_bound (hd : Measurable d) (hd1 : ∀ z, d z ≤ 1)
    (hC : 0 < C) (hL : exp 1 ≤ L) (hr : exp (-12*L) ≤ r)
    (hc : ∀ b ∈ Ioc (0:ℝ) (10*r), μ.real {z | d z ≤ b} ≤ C*b^2*(r*log L + L*b)) :
    (∫⁻ z, ENNReal.ofReal (rivalCost (exp (-12*L)) r (d z)) ∂μ) ≤
      ENNReal.ofReal (4*C*(21 + 12/log 2)) * ENNReal.ofReal (L*log L) * ENNReal.ofReal r := by
  let κ := exp (-12*L)
  have hk : 0 < κ := exp_pos _
  have hL₁ := (one_le_exp_iff.mpr zero_le_one).trans hL
  have hp := zero_lt_one.trans_le hL₁
  have hl := (le_log_iff_exp_le hp).mpr hL
  have hlog := log_pos (by norm_num : (1:ℝ) < 2)
  have hr' := hk.trans_le hr
  let R := min (10*r) 1
  have hR : 0 < R := by unfold R; positivity
  let f := fun z => rivalCost κ r (d z)
  have hf : Integrable f μ := by
    refine Integrable.of_bound (measurable_rivalCost κ r hd).aestronglyMeasurable (1/κ^2) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (rivalCost_nonneg _ _ _)]
    unfold rivalCost
    split
    next h =>
      rw [← one_div]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hk) (pow_le_pow_left₀ hk.le h.1.le _)
    next => positivity
  have he : (∫ z in {z | d z ≤ R}, f z ∂μ) = ∫ z, f z ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact if_neg fun h => hz (le_min
      (h.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) (hd1 z))
  obtain ⟨n,hn,hn'⟩ := scale_index hL₁
  have hn₀ : R*scale n ≤ κ :=
    (mul_le_of_le_one_left (scale_pos n).le (min_le_right _ _)).trans hn
  have hs := tube_sum hd hk hf hC.le hp.le hR
    (fun b hb => hc b ⟨hb.1,hb.2.trans (min_le_left _ _)⟩) n hn₀
  rw [← ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall (fun _ => rivalCost_nonneg _ _ _)),← he]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*C*(21+12/log 2)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*C*(21+12/log 2)*(L*log L))]
  apply ENNReal.ofReal_le_ofReal
  refine hs.trans ?_
  have h₂ := mul_le_mul_of_nonneg_left
    ((min_le_left (10*r) 1).trans (le_mul_of_one_le_right (by positivity) hl))
      (by positivity : 0 ≤ 2*L)
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ r*log L)) h₂)
    (by positivity : 0 ≤ 4*C)).trans_eq (by ring)

end ColdSheet.Three.Weak
