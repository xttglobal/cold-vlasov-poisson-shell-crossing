/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.SmoothNorm
import ColdSheet.Three.Density.Envelope
import ColdSheet.Three.Density.ForceBound

/-! # The full estimate from the scale estimate in Section 12 -/
noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three.Density

theorem force_norm_of_scales {K Y : Field} {l C : ℝ} (hk : Periodic3 K)
    (hki : MeasureTheory.Integrable K dq) (hl : 0 < l) (hc : 0 ≤ C)
    (hy : Lift Y) (hs : ContDiff ℝ ∞ Y) (hi : Function.Injective Y)
    (hdet : ∀ q, l ≤ (fderiv ℝ Y q).det)
    (hscale : ∀ j, modulus (F K Y) (scale j) ≤ C / l * (2 + seminorm Y) * envelope Y (scale j)) :
    Summable (fun j => modulus (F K Y) (scale j)) ∧
    seminorm (F K Y) + (⨆ q, ‖fderiv ℝ (F K Y) q‖) ≤ 32 * C / l * (2 + seminorm Y)^2 := by
  have hm := summable_lift hy hs
  obtain ⟨M,hM⟩ := force_bounded hk hki hl hy hs hi hdet
  have henv := envelope_summable Y hm
  have hf := henv.mul_left (C / l * (2 + seminorm Y))
  have hnn (j : ℕ) := modulus_nonneg (F K Y) (scale_pos j).le
  have hsum := Summable.of_nonneg_of_le hnn hscale hf
  have hD : 0 ≤ 2 + seminorm Y := add_nonneg zero_le_two (seminorm_nonneg _)
  have hen := Real.tsum_le_of_sum_range_le (envelope_nonneg Y) (envelope_sum Y hm)
  have hb : seminorm (F K Y) ≤ C / l * (2 + seminorm Y) * (8 * (2 + seminorm Y)) := by
    refine (hsum.tsum_le_tsum hscale hf).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hen (mul_nonneg (div_nonneg hc hl.le) hD)
  have hg := derivative_le_seminorm (force_periodic hk hy) (fun q => (hM q).2) hsum
  refine ⟨hsum, (add_le_add le_rfl (ciSup_le hg)).trans ?_⟩
  calc
    _ = 4 * seminorm (F K Y) := by ring
    _ ≤ 4 * _ := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

/-- Hypothesis: the single-scale estimate, in particular the comparison with
flat slices and the summation of the inner and outer errors in Section 12.2. -/
theorem besov_of_scales {Γ : Potential} {K : Field} {X : Sheet} {τ η C : ℝ}
    (hg : IsGreen Γ K) (hC : 0 ≤ C)
    (hscale : ∀ t ∈ Icc 0 τ, ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
      (∀ q, ‖fderiv ℝ Y q - A X t q‖ ≤ η) → ∀ l ∈ Ioc (0 : ℝ) 1,
      (∀ q, l ≤ LinearMap.det (fderiv ℝ Y q).toLinearMap) →
      ∀ j, modulus (F K Y) (scale j) ≤ C / l * (2 + seminorm Y) * envelope Y (scale j)) :
    BesovEstimate K X τ η (32*C) := by
  intro t ht Y hy hs hi hnear l hl hdet
  have h := hscale t ht Y hy hs hi hnear l hl hdet
  have h' := force_norm_of_scales hg.2.1 hg.2.2.2.1 hl.1 hC hy hs hi.1 hdet h
  refine ⟨fun j => (h j).trans ?_,h'.2⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith : C ≤ 32*C) hl.1.le)
      (add_nonneg zero_le_two (seminorm_nonneg _))) (envelope_nonneg Y j)

end ColdSheet.Three.Density
