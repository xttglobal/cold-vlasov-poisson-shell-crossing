/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Waves
import ColdSheet.Three.Before.Periodic

/-! # A trigonometric wave on the quotient

The integral vanishes by translation through half a period. The same
translation shows that a single nonzero mode is nonconstant. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Density

lemma mode_periodic (i : Fin 3) (δ : ℝ) (l : ℕ) : Periodic3 (mode i δ l) := by
  intro x y h
  have he : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
  rw [zsmul_eq_mul, mul_one] at hn
  have harg : freq l * x i = freq l * y i + (↑((l : ℤ) * n) : ℝ) * (2 * π) := by
    rw [freq, Int.cast_mul, Int.cast_natCast, hn]
    ring
  rw [mode, mode, harg, cos_add_int_mul_two_pi]

def halfShift (l : ℕ) : E := WithLp.toLp 2 fun _ => π / freq l

lemma mode_shift (i : Fin 3) (δ : ℝ) {l : ℕ} (hl : 0 < l) (q : E) :
    mode i δ l (q + halfShift l) = -mode i δ l q := by
  have hf : 0 < freq l := mul_pos (by exact_mod_cast hl) Real.two_pi_pos
  have he : freq l * (q + halfShift l) i = freq l * q i + π := by
    change freq l * (q i + π / freq l) = _
    rw [mul_add, mul_div_cancel₀ _ hf.ne']
  rw [mode, mode, he, cos_add_pi, mul_neg]

lemma mode_mean (i : Fin 3) (δ : ℝ) {l : ℕ} (hl : 0 < l) :
    (∫ q, mode i δ l q ∂dq) = 0 := by
  have he := integral_add_dq (mode_periodic i δ l) (mode_smooth i δ l).continuous (halfShift l)
  simp_rw [mode_shift i δ hl, integral_neg] at he
  linarith

lemma mode_datum (i : Fin 3) {δ : ℝ} (hd : 0 < δ) {l : ℕ} (hl : 0 < l) :
    Datum (mode i δ l) := by
  refine ⟨⟨mode_periodic i δ l, mode_smooth i δ l, mode_mean i δ hl⟩, 0, 0 + halfShift l, ?_⟩
  rw [mode_shift i δ hl]
  have h : mode i δ l 0 < 0 := by
    have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
    simpa only [mode, PiLp.zero_apply, mul_zero, cos_zero, mul_one] using
      neg_neg_of_pos (mul_pos hd (inv_pos.mpr (pow_pos hl' 2)))
  exact (h.trans (neg_pos.mpr h)).ne

lemma wave_mean {φ : Potential} (hφ : SmoothMeanZero φ) (i : Fin 3) (δ : ℝ)
    {l : ℕ} (hl : 0 < l) : SmoothMeanZero (wave φ i δ l) := by
  rw [wave_eq]
  refine ⟨fun x y h => congrArg₂ (· + ·) (hφ.1 x y h) (mode_periodic i δ l x y h),
    hφ.2.1.add (mode_smooth i δ l), ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_dq_cont hφ.2.1.continuous)
      (integrable_dq_cont (mode_smooth i δ l).continuous), hφ.2.2, mode_mean i δ hl, add_zero]

lemma mode_tendsto (i : Fin 3) (δ : ℝ) (q : E) :
    Tendsto (fun l : ℕ => mode i δ l q) atTop (𝓝 0) := by
  have h : Tendsto (fun l : ℕ => |δ| * ((l : ℝ)⁻¹)^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := |δ|)).mul
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
  refine squeeze_zero_norm (fun n => ?_) h
  simp only [mode, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_pow, Nat.abs_cast,
    inv_pow]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem eventually_datum {φ : Potential} (hφ : Datum φ) (i : Fin 3) (δ : ℝ) :
    ∀ᶠ l : ℕ in atTop, Datum (wave φ i δ l) := by
  obtain ⟨x,y,hxy⟩ := hφ.2
  have hh (q : E) : Tendsto (fun l : ℕ => wave φ i δ l q) atTop (𝓝 (φ q)) := by
    simp only [wave_eq, Pi.add_apply]
    simpa using (tendsto_const_nhds (x := φ q)).add (mode_tendsto i δ q)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    ((hh x).sub (hh y)).eventually_ne (sub_ne_zero.mpr hxy)] with l hl he
  exact ⟨wave_mean hφ.1 i δ hl, x, y, sub_ne_zero.mp he⟩

end ColdSheet.Three.Density
