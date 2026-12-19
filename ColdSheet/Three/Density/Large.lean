/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Besov
import ColdSheet.Three.Before.Tidal

/-! # Large scales and the absolute force bound -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace ColdSheet.Three.Density

lemma envelope_self {Y : Field} (h : Summable fun j => modulus Y (scale j)) (j : ℕ) :
    modulus Y (scale j) + scale j ≤ envelope Y (scale j) := by
  let g := fun i => √(min (scale j / scale i) (scale i / scale j)) *
    (modulus Y (scale i) + scale i)
  have hb (i) : g i ≤ seminorm Y + 1 := by
    have hu := (blur_bound j i).trans (blur_le_one _ _)
    refine (mul_le_of_le_one_left
      (add_nonneg (modulus_nonneg _ (scale_pos i).le) (scale_pos i).le) hu).trans ?_
    exact add_le_add (h.le_tsum i (fun n _ => modulus_nonneg Y (scale_pos n).le))
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num))
  have hsup : BddAbove (range g) := ⟨_,forall_mem_range.mpr hb⟩
  have he : g j = modulus Y (scale j) + scale j := by
    simp only [g,div_self (scale_pos j).ne',min_self,sqrt_one,one_mul]
  exact he.symm.le.trans (le_ciSup hsup j)

theorem force_sup {K Y : Field} {Γ : Potential} (hg : IsGreen Γ K) (hy : Lift Y)
    (hc : ContDiff ℝ ∞ Y) (hb : Function.Bijective Y) {l : ℝ} (hl : 0 < l)
    (hdet : ∀ q, l ≤ jac Y q) (q : E) :
    ‖F K Y q‖ ≤ (∫ z, ‖K z‖ ∂dq) / l := by
  have hp (p : E) := hl.trans_le (hdet p)
  rw [force_convolution hg hy hc hp hb, Function.comp_apply,convolution]
  have hρ (z : E) : ‖rho Y z‖ ≤ l⁻¹ := by
    rw [rho,Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le)]
    exact inv_anti₀ hl (hdet _)
  refine (norm_integral_le_of_norm_le (hg.2.2.2.1.norm.const_mul l⁻¹)
    (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hρ _) (norm_nonneg _)
  · rw [integral_const_mul,mul_comm,div_eq_mul_inv]

theorem large_scales {K : Field} {Γ : Potential} (hg : IsGreen Γ K) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
      ∀ l : ℝ, 0 < l → (∀ q, l ≤ jac Y q) → ∀ j, r ≤ scale j →
        modulus (F K Y) (scale j) ≤ C / l * (2 + seminorm Y) * envelope Y (scale j) := by
  let M := ∫ z, ‖K z‖ ∂dq
  have hm : 0 ≤ M := integral_nonneg fun z => norm_nonneg _
  let C := 4*(M+1)/r^2
  have hc : 0 < C := div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hm zero_lt_one))
    (sq_pos_of_pos hr)
  refine ⟨C,hc,?_⟩
  intro Y hy hs hb l hl hd j hj
  have henv := envelope_self (summable_lift hy hs) j
  have he : r ≤ envelope Y (scale j) :=
    hj.trans ((le_add_of_nonneg_left (modulus_nonneg _ (scale_pos j).le)).trans henv)
  have hnorm : 1 ≤ 2 + seminorm Y := one_le_two.trans (le_add_of_nonneg_right (seminorm_nonneg _))
  refine modulus_le _ (scale_pos j) ?_
  intro q v _
  have hM (p) : ‖F K Y p‖ ≤ M/l := force_sup hg hy hs hb hl hd p
  refine (diff_le_of_bounded hM q v).trans ?_
  calc
    _ ≤ 4 * ((M+1)/l) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hl.le) (by norm_num)
    _ = r*(C/l*1*r) := by unfold C; field_simp
    _ ≤ _ := by
      have h₁ := div_nonneg hc.le hl.le
      exact mul_le_mul hj (mul_le_mul (mul_le_mul_of_nonneg_left hnorm h₁) he hr.le
        (mul_nonneg h₁ (zero_le_one.trans hnorm))) (by rw [mul_one]; exact mul_nonneg h₁ hr.le)
          (scale_pos _).le

end ColdSheet.Three.Density
