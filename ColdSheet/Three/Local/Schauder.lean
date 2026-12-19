/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Second
import ColdSheet.Three.Local.Components
import ColdSheet.Three.Density.ConvolutionSecond
import ColdSheet.Three.Before.Spatial

/-! The Newtonian convolution gains one full Hölder derivative, even on
nonsmooth sources. A fixed linear map can select any output component. -/
noncomputable section
open Set MeasureTheory Filter ColdSheet.Three.Density
open scoped Topology
namespace ColdSheet.Three.Local

variable {Γ K} {α : ℝ}

theorem bound_second {f : Field} {A B : ℝ} (ha : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : Periodic3 f) (hc : Continuous f) (hv : ∀ x, ‖f x‖ ≤ B)
    (hh : ∀ x h, ‖secondDiff f x h‖ ≤ A * ‖h‖ * ‖h‖^α) :
    ∃ u : Jet α, val u = f ∧ ‖u‖ ≤ 2*B+(2+2*stepFactor α)*A := by
  have hs := stepFactor_pos ha
  have hd := second_differentiable hc ha hA hh
  have hba : B ≤ 2*B+(2+2*stepFactor α)*A := (le_mul_of_one_le_left hB one_le_two).trans
    (le_add_of_nonneg_right (by positivity))
  refine jet_mem ha (by positivity) hp hd (fun x => (hv x).trans hba) (fun x => ?_) (fun x y => ?_)
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm
    · positivity
    intro v h
    have he := step_error hd ha hA hh x v
    rw [h,Real.one_rpow,mul_one,mul_one] at he
    have h₁ := (norm_sub_le _ _).trans (add_le_add (hv (x+v)) (hv x))
    have h₂ := (norm_le_norm_sub_add (fderiv ℝ f x v) (f (x+v)-f x)).trans (add_le_add he h₁)
    exact h₂.trans (by linarith only [hA,mul_nonneg hA hs.le])
  · exact (holder_of_second hd hp ha hA hh x y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (Real.rpow_nonneg (td_nonneg _ _) _))

lemma conv_integrable (hg : IsGreen Γ K) (r : Scalar α) (x : E) :
    Integrable (fun z => read r (x-z) • K z) dq :=
  hg.2.2.2.1.bdd_smul ‖r‖ ((read_cont r).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable (Eventually.of_forall fun _ => read_norm _ _)

lemma conv_bound (hg : IsGreen Γ K) (r : Scalar α) (x z : E) :
    ‖read r (x-z) • K z‖ ≤ ‖r‖ * ‖K z‖ := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (read_norm _ _) (norm_nonneg _)

theorem conv_mem (hg : IsGreen Γ K) (ha : α ∈ Ioo (0:ℝ) 1) (T : Mat) :
    ∃ C : ℝ, ∀ r : Scalar α, ∃ u : Jet α, val u = T ∘ convolution K (read r) ∧ ‖u‖ ≤ C * ‖r‖ := by
  obtain ⟨A,hA,h⟩ := convolution_second hg ha
  let B := ∫ z, ‖K z‖ ∂dq
  have hB : 0 ≤ B := integral_nonneg (fun z => norm_nonneg _)
  refine ⟨2*‖T‖*B+(2+2*stepFactor α)*‖T‖*A,fun r => ?_⟩
  have hp : Periodic3 (T ∘ convolution K (read r)) := fun x y he =>
    congrArg T (convolution_periodic (K := K) (read_periodic r) x y he)
  have hi := hg.2.2.2.1.norm.const_mul ‖r‖
  have hc : Continuous (convolution K (read r)) :=
    continuous_of_dominated (fun x => (conv_integrable hg r x).aestronglyMeasurable)
      (fun x => Eventually.of_forall (conv_bound hg r x)) hi (Eventually.of_forall fun z =>
        ((read_cont r).comp (continuous_id.sub continuous_const)).smul continuous_const)
  have hv (x) : ‖T (convolution K (read r) x)‖ ≤ ‖T‖ * (‖r‖ * B) := by
    refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    unfold B
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le hi (Eventually.of_forall (conv_bound hg r x))
  have hh (x k) : ‖secondDiff (T ∘ convolution K (read r)) x k‖ ≤
      ‖T‖*(A*‖r‖)*‖k‖*‖k‖^α := by
    simp only [secondDiff,Function.comp_apply,← map_smul,← map_add,← map_sub]
    exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (h _ (read_periodic r) (read_cont r) _ (norm_nonneg _) (read_holder r) x k)
      (norm_nonneg _)).trans_eq (by ring))
  obtain ⟨u,he,hu⟩ := bound_second ha.1 (by positivity) (by positivity) hp (T.continuous.comp hc) hv hh
  exact ⟨u,he,hu.trans_eq (by ring)⟩

theorem conv_operator (hg : IsGreen Γ K) (ha : α ∈ Ioo (0:ℝ) 1) (T : Mat) :
    ∃ R : Scalar α →L[ℝ] Jet α, ∀ r, val (R r) = T ∘ convolution K (read r) := by
  obtain ⟨C,h⟩ := conv_mem hg ha T
  choose R hR hb using h
  refine ⟨LinearMap.mkContinuous { toFun := R, map_add' := ?_, map_smul' := ?_ } C hb,hR⟩
  · intro r s
    refine ext_val fun p => ?_
    change val (R (r+s)) p = val (R r) p + val (R s) p
    rw [hR,hR,hR]
    simp only [Function.comp_apply,← map_add,convolution,← integral_add
      (conv_integrable hg r p) (conv_integrable hg s p)]
    exact congrArg T (integral_congr_ae (Eventually.of_forall fun z => add_smul _ _ _))
  · intro c r
    refine ext_val fun p => ?_
    change val (R (c • r)) p = c • val (R r) p
    rw [hR,hR]
    simp only [Function.comp_apply,← map_smul,convolution,← integral_smul]
    exact congrArg T (integral_congr_ae (Eventually.of_forall fun z => mul_smul _ _ _))

end ColdSheet.Three.Local
