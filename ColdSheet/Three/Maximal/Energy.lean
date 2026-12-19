/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Budget
import Mathlib.MeasureTheory.Function.L2Space

/-! # Orthogonality is preserved by averaging labels. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace ENNReal
namespace ColdSheet.Three.Weak
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsFiniteMeasure ν]
    {F G : α → β → E} {A B : ℝ}

lemma bound_mean (μ : Measure α) [IsProbabilityMeasure μ] {f : α → E}
    (hf : ∀ i, ‖f i‖ ≤ A) : ‖∫ i, f i ∂μ‖ ≤ A := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (Eventually.of_forall hf)

private lemma mean_perp (μ : Measure α) [IsProbabilityMeasure μ]
    {g : β → E} (hg : Measurable g) (hb : ∀ z, ‖g z‖ ≤ B)
    (hF : Measurable (uncurry F)) (hf : ∀ i z, ‖F i z‖ ≤ A)
    (ho : ∀ i, (∫ z, ⟪g z,F i z⟫ ∂ν) = 0) :
    (∫ z, ⟪g z,∫ i, F i z ∂μ⟫ ∂ν) = 0 := by
  have hi (z) : Integrable (fun i => F i z) μ :=
    Integrable.of_bound (hF.of_uncurry_right (y := z)).aestronglyMeasurable A
      (Eventually.of_forall (fun i => hf i z))
  have hj : Integrable (uncurry (fun i z => ⟪g z,F i z⟫)) (μ.prod ν) := by
    refine Integrable.of_bound ((continuous_inner (𝕜 := ℝ)).measurable.comp ((hg.comp measurable_snd).prodMk hF)).aestronglyMeasurable
      (B*A) (Eventually.of_forall ?_)
    intro p
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hb p.2) (hf p.1 p.2)
      (norm_nonneg _) ((norm_nonneg _).trans (hb p.2)))
  simp_rw [← integral_inner (𝕜 := ℝ) (hi _)]
  rw [← integral_integral_swap hj]
  simp_rw [ho,integral_zero]

private lemma orthogonal_energy {f g : β → E} (hmf : Measurable f) (hmg : Measurable g)
    (hf : ∀ z, ‖f z‖ ≤ A) (hg : ∀ z, ‖g z‖ ≤ B)
    (ho : (∫ z, ⟪f z,f z+g z⟫ ∂ν) = 0) :
    (∫⁻ z, ‖f z‖ₑ^2 ∂ν) ≤ ∫⁻ z, ‖g z‖ₑ^2 ∂ν := by
  have hi {h : β → E} {C : ℝ} (hm : Measurable h) (hh : ∀ z, ‖h z‖ ≤ C) :
      Integrable (fun z => ‖h z‖^2) ν := by
    refine Integrable.of_bound (hm.norm.pow_const (2:ℕ)).aestronglyMeasurable (C^2)
      (Eventually.of_forall (fun z => ?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hh z) _
  have hj : Integrable (fun z => ⟪f z,f z+g z⟫) ν := by
    refine Integrable.of_bound ((continuous_inner (𝕜 := ℝ)).measurable.comp (hmf.prodMk (hmf.add hmg))).aestronglyMeasurable
      (A*(A+B)) (Eventually.of_forall (fun z => ?_))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hf z)
      ((norm_add_le _ _).trans (add_le_add (hf z) (hg z))) (norm_nonneg _)
        ((norm_nonneg _).trans (hf z)))
  have he {h : β → E} {C : ℝ} (hm : Measurable h) (hh : ∀ z, ‖h z‖ ≤ C) :
      (∫⁻ z, ‖h z‖ₑ^2 ∂ν) = ENNReal.ofReal (∫ z, ‖h z‖^2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi hm hh) (Eventually.of_forall (fun _ => sq_nonneg _))]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [he hmf hf, he hmg hg]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ z, ‖g z‖^2 + 2 * ⟪f z,f z+g z⟫ ∂ν := by
      refine integral_mono (hi hmf hf) ((hi hmg hg).add (hj.const_mul 2)) (fun z => ?_)
      change ‖f z‖^2 ≤ ‖g z‖^2 + 2 * ⟪f z,f z+g z⟫
      rw [inner_add_right,real_inner_self_eq_norm_sq]
      linarith only [sq_nonneg ‖f z+g z‖,norm_add_sq_real (f z) (g z)]
    _ = _ := by rw [integral_add (hi hmg hg) (hj.const_mul _),integral_const_mul,ho,mul_zero,add_zero]

theorem projection_energy (μ : Measure α) [IsProbabilityMeasure μ]
    (hF : Measurable (uncurry F)) (hG : Measurable (uncurry G))
    (hf : ∀ i z, ‖F i z‖ ≤ A) (hg : ∀ i z, ‖G i z‖ ≤ B)
    (ho : ∀ i j, (∫ z, ⟪F i z,F j z+G j z⟫ ∂ν) = 0) :
    (∫⁻ z, ‖∫ i, F i z ∂μ‖ₑ^2 ∂ν) ≤ ∫⁻ z, ‖∫ i, G i z ∂μ‖ₑ^2 ∂ν := by
  let H := fun i z => F i z + G i z
  have hH : Measurable (uncurry H) := hF.add hG
  have hh (i z) : ‖H i z‖ ≤ A+B := (norm_add_le _ _).trans (add_le_add (hf i z) (hg i z))
  refine orthogonal_energy (hF.stronglyMeasurable.integral_prod_left').measurable
    (hG.stronglyMeasurable.integral_prod_left').measurable
    (fun z => bound_mean μ (fun i => hf i z)) (fun z => bound_mean μ (fun i => hg i z)) ?_
  have he (z) : (∫ i, F i z ∂μ) + (∫ i, G i z ∂μ) = ∫ i, H i z ∂μ :=
    (integral_add (Integrable.of_bound (hF.of_uncurry_right (y := z)).aestronglyMeasurable A
      (Eventually.of_forall (fun i => hf i z)))
      (Integrable.of_bound (hG.of_uncurry_right (y := z)).aestronglyMeasurable B
        (Eventually.of_forall (fun i => hg i z)))).symm
  simp_rw [he, real_inner_comm (∫ i, H i _ ∂μ)]
  refine mean_perp μ (hH.stronglyMeasurable.integral_prod_left').measurable
    (fun z => bound_mean μ (fun i => hh i z)) hF hf ?_
  intro i
  simp_rw [real_inner_comm (F i _)]
  exact mean_perp μ (hF.of_uncurry_left (x := i)) (hf i) hH hh (ho i)

end ColdSheet.Three.Weak
