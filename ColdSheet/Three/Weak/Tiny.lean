/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Cut
import ColdSheet.Three.Weak.Moments

/-! # The tiny-distance term of §10.1

First truncate the competitor force as a whole. Its time primitive costs
exp(-4L) in the path L² norm, independently of the later partition. -/
noncomputable section
open MeasureTheory Set Function Filter Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def costPath (K : Field) (μ : Measure Trajectory) (T : ℝ) (γ : Trajectory) :=
  ∫ t in Icc 0 T, ‖pathField K μ t γ‖

private lemma path_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → E} (hf : Measurable f) :
    ‖∫ s, ‖f s‖ ∂ν‖ₑ ^ 2 ≤ ν univ * ∫⁻ s, ‖f s‖ₑ ^ 2 ∂ν := by
  have hi := enorm_integral_le_lintegral_enorm (μ := ν) (fun s => ‖f s‖)
  simp only [enorm_norm] at hi
  exact (ENNReal.pow_le_pow_left hi).trans (lintegral_sq_time hf.enorm)

private lemma root_square (a : ℝ≥0∞) : (a ^ ((2:ℝ)⁻¹)) ^ 2 = a :=
  (ENNReal.rpow_two _).symm.trans (ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0) _)

variable {K : Field} {Γ : Potential} {g : Curve} {T D : ℝ} {X : Sheet}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem measurable_costPath (hk : Measurable K) (T : ℝ) :
    Measurable (costPath K μ T) :=
  ((pathField_measurable hk).stronglyMeasurable.norm.integral_prod_left'
    (μ := volume.restrict (Icc 0 T))).measurable

theorem costPath_sq (hk : Measurable K) (T : ℝ) :
    (eLpNorm' (costPath K μ T) 2 μ)^2 ≤
      volume (Icc (0:ℝ) T) * ∫⁻ t in Icc 0 T, ∫⁻ γ, ‖pathField K μ t γ‖ₑ ^ 2 ∂μ := by
  have hm := pathField_measurable (μ := μ) hk
  let ν := volume.restrict (Icc (0:ℝ) T)
  have he : ν univ = volume (Icc (0:ℝ) T) := Measure.restrict_apply_univ _
  rw [eLpNorm', one_div, root_square]
  simp only [ENNReal.rpow_two]
  have hswap := lintegral_lintegral_swap (μ := ν) (ν := μ)
    (f := fun t γ => ‖pathField K μ t γ‖ₑ ^ 2) (hm.enorm.pow_const 2).aemeasurable
  rw [hswap, ← he, ← lintegral_const_mul' _ _ (measure_ne_top ν univ)]
  exact lintegral_mono fun γ => path_sq (ν := ν) (hm.of_uncurry_right (y := γ))

theorem tiny_bound (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T)) (hT : 0 < T)
    (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D)
    (hl : ∀ t ∈ Icc 0 T, μ.map (phase t) = g t)
    {c : ℝ≥0∞} (hcf : c ≠ ∞)
    (hdom : ∀ᵐ t ∂volume.restrict (Icc 0 T), spatial (g t) ≤ c • spatial (law X t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ m ∈ Icc (1:ℝ) 2,
      eLpNorm' (costPath (cut K (exp (-12*L))) μ T) m μ ≤
        ENNReal.ofReal (C * exp (-4*L)) := by
  obtain ⟨B,hB,h⟩ := cutoff_decay hg hr hT hD hc
  let S := volume (Icc (0:ℝ) T) * (c^3 * B)
  let R := S ^ ((2:ℝ)⁻¹)
  have hs : S ≠ ∞ := ENNReal.mul_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hcf) hB.ne)
  have hr' : R ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hs
  refine ⟨R.toReal, ENNReal.toReal_nonneg, fun L hL m hm => ?_⟩
  have hk := measurable_cut hg.measurable (exp (-12*L))
  refine (eLpNorm'_le_eLpNorm'_of_exponent_le (zero_lt_one.trans_le hm.1) hm.2 μ
    (measurable_costPath hk T).aestronglyMeasurable).trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr']
  apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,show R^2 = S from root_square S]
  have hp := (pathField_energy hk hl hcf hdom).trans (mul_le_mul_right (h L hL) (c^3))
  refine (costPath_sq hk T).trans ((mul_le_mul_right hp _).trans_eq ?_)
  unfold S
  simp only [mul_assoc]

end ColdSheet.Three.Weak
