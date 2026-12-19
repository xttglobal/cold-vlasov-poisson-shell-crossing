/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Cost
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A one-sided difference inequality is preserved by positive mollification. -/
noncomputable section
open MeasureTheory Set Filter Function ContinuousLinearMap Metric
open scoped Topology ContDiff Convolution
namespace ColdSheet.Three.Weak.SP

variable (φ : ContDiffBump (0 : Z)) {g : Z → ℝ} {z v : Z} {C D : ℝ}

def avg (g : Z → ℝ) : Z → ℝ :=
  φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] g

lemma smooth_avg (hg : Continuous g) : ContDiff ℝ ∞ (avg φ g) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hg.locallyIntegrable

lemma avg_int (hg : Continuous g) (z : Z) :
    Integrable (fun y => φ.normed Measure.addHaar y * g (z-y)) Measure.addHaar :=
  φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) φ.continuous_normed.locallyIntegrable hg z

lemma avg_near (hg : Continuous g) (h : ∀ x : Z, dist x z < φ.rOut → dist (g x) (g z) ≤ C) :
    dist (avg φ g z) (g z) ≤ C :=
  φ.dist_normed_convolution_le (μ := Measure.addHaar) (x₀ := z) hg.aestronglyMeasurable h

lemma avg_far (h : ∀ z : Z, D < ‖z.2‖ → g z = 0) (hz : D + φ.rOut < ‖z.2‖) :
    avg φ g z = 0 := by
  have he : g z = 0 := h z ((lt_add_of_pos_right _ φ.rOut_pos).trans hz)
  refine Eq.trans (φ.normed_convolution_eq_right (g := g) (μ := Measure.addHaar) (x₀ := z) ?_) he
  intro x hx
  rw [he]
  apply h
  have hdist : ‖z.2-x.2‖ < φ.rOut := by
    have hh := mem_ball.mp hx
    rw [dist_comm,Prod.dist_eq] at hh
    rw [← dist_eq_norm]
    exact (max_lt_iff.mp hh).2
  linarith only [hz,hdist,norm_sub_norm_le z.2 x.2]

lemma avg_increment (hg : Continuous g) {h : ℝ}
    (hh : ∀ x : Z, dist x z < φ.rOut → g (x + v) ≤ g x + h) :
    avg φ g (z + v) ≤ avg φ g z + h := by
  let μ : Measure Z := Measure.addHaar
  have hi : Integrable (fun y => φ.normed μ y * h) μ := φ.integrable_normed.mul_const h
  have he : (∫ y, φ.normed μ y * h ∂μ) = h :=
    φ.integral_normed_smul Measure.addHaar h
  change (∫ y, φ.normed μ y * g (z+v-y) ∂μ) ≤ (∫ y, φ.normed μ y * g (z-y) ∂μ) + h
  rw [← he,← integral_add (avg_int φ hg z) hi]
  refine integral_mono (avg_int φ hg _) ((avg_int φ hg z).add hi) ?_
  intro y
  change φ.normed μ y * g (z+v-y) ≤ φ.normed μ y * g (z-y) + φ.normed μ y * h
  rw [← mul_add]
  by_cases hy : φ.normed μ y = 0
  · rw [hy,zero_mul,zero_mul]
  have hym : y ∈ support (φ.normed μ) := hy
  rw [φ.support_normed_eq] at hym
  have hdist : dist (z-y) z < φ.rOut := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    simpa only [mem_ball,dist_zero_right] using hym
  rw [add_sub_right_comm]
  exact mul_le_mul_of_nonneg_left (hh (z-y) hdist) (φ.nonneg_normed y)

lemma avg_direction (hg : Continuous g)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Z, dist x z < φ.rOut → g (x+s • v) ≤ g x+s*C) :
    fderiv ℝ (avg φ g) z v ≤ C := by
  have hv : HasDerivAt (fun s : ℝ => z+s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hh := ((smooth_avg φ hg).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hv
  simp only [Function.comp_def,zero_smul,add_zero] at hh
  apply le_of_tendsto hh.tendsto_slope_zero_right
  filter_upwards [h,self_mem_nhdsWithin] with s hs hs'
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,inv_mul_eq_div]
  exact (div_le_iff₀ (show 0 < s from hs')).mpr
    (by rw [mul_comm]; linarith only [avg_increment φ hg hs])

end ColdSheet.Three.Weak.SP
