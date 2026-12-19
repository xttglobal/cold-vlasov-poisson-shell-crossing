/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Maximal.Source
import ColdSheet.Three.Primitive.Overlap

noncomputable section
open MeasureTheory Filter Set Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {K : Field} {χ Γ : Potential} {X : Sheet} {g : Curve}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ] {T a t L D : ℝ}

lemma floor_small (hL : 1 ≤ L) : exp (-12*L) ≤ 1/8 := by
  rw [neg_mul,exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [add_one_le_exp (12*L), hL])

private theorem width_norm (X : Sheet) (μ : Measure Trajectory) (a t L : ℝ) :
    eLpNorm' (width X a t L) 2 μ ≤ eLpNorm' (radius X a t L) 2 μ := by
  refine eLpNorm'_mono_ae (by norm_num) (Eventually.of_forall fun γ => ?_)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (width_pos X a t L γ),
    abs_of_pos (radius_pos X a t L γ)]
  exact min_le_left _ _

theorem sample_estimate (hg : IsGreen Γ K) (hχ : Mollifier χ) (hr : Regularity X (Icc 0 T))
    (hT : 0 < T) (hD : 0 < D) (hb : BallCount X (Icc 0 T) D) (hl : μ.map label = dq) :
    ∃ A L₀ : ℝ, 0 < A ∧ ∀ L : ℝ, L₀ ≤ L → ∀ a t : ℝ, 0 ≤ a → a ≤ t → t ≤ T →
      Measurable (sampled K χ X μ T a t L) ∧
      eLpNorm' (sampled K χ X μ T a t L) 2 μ ≤
        2 * (ENNReal.ofReal A * ENNReal.ofReal (L*log L)) * eLpNorm' (radius X a t L) 2 μ := by
  obtain ⟨A,L₀,hA,ho⟩ := overlap_row hχ hr hT hD hb
  refine ⟨A,max L₀ 1,hA,?_⟩
  intro L hL a t ha hat ht
  have hκ := floor_small ((le_max_right _ _).trans hL)
  have hh := ho L ((le_max_left _ _).trans hL) μ inferInstance hl a t ha hat ht
  have hw := measurable_width hr ha hat ht L
  have hu := measurable_clipped hr ha hat ht L
  have h := width_range X a t hκ
  have hs := hh (width X a t L) hw h
  have hm := hh (fun _ => exp (-12*L)) measurable_const (fun _ => ⟨le_rfl,hκ⟩)
  refine ⟨(measurable_sampleDensity (μ := μ) hg hχ hr ha hat ht hκ).lintegral_prod_right',?_⟩
  have he := cloudSample_norm (μ := μ) (m := volume.restrict (Icc a t))
    (A := ENNReal.ofReal A * ENNReal.ofReal (L*log L))
    hg hχ hT.le hr hw hu (exp_pos (-12*L)) h (clipped_le X T a t L) hs hm
  exact he.trans (mul_le_mul_right (width_norm X μ a t L) _)

end ColdSheet.Three.Weak
