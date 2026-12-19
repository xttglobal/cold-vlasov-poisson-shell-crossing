/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.PairTime

/-! # Exchanging the source labels with a spatial average -/
noncomputable section
open MeasureTheory Filter Function
open scoped ENNReal
namespace ColdSheet.Three.Weak
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {F : α → E} {H : α → E → E} {b : E → ℝ} {A B C : ℝ}

theorem average_cost (hF : Measurable F) (hf : ∀ i, ‖F i‖ ≤ A)
    (hH : Measurable (uncurry H)) (hh : ∀ i z, ‖H i z‖ ≤ B)
    (hB : Measurable b) (hb : ∀ z, |b z| ≤ C) (hp : ∀ z, 0 ≤ b z)
    {e : α → ℝ≥0∞} (he : ∀ᵐ i ∂μ, ‖F i - ∫ z, b z • H i z ∂dq‖ₑ ≤ e i) :
    ‖∫ i, F i ∂μ‖ₑ ≤ (∫⁻ z, ENNReal.ofReal (b z) * ‖∫ i, H i z ∂μ‖ₑ ∂dq) +
      ∫⁻ i, e i ∂μ := by
  let G := fun i z => b z • H i z
  have hI : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable _ (Eventually.of_forall hf)
  have hJ : Integrable (uncurry G) (μ.prod dq) := by
    refine Integrable.of_bound ((hB.comp measurable_snd).smul hH).aestronglyMeasurable
      (C*B) (Eventually.of_forall ?_)
    intro p
    change ‖b p.2 • H p.1 p.2‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hb p.2) (hh p.1 p.2) (norm_nonneg _) ((abs_nonneg _).trans (hb p.2))
  let Y := ∫ i, ∫ z, G i z ∂dq ∂μ
  have hd : ‖(∫ i, F i ∂μ) - Y‖ₑ ≤ ∫⁻ i, e i ∂μ := by
    unfold Y
    erw [← integral_sub hI hJ.integral_prod_left]
    exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae he)
  have hy : ‖Y‖ₑ ≤ ∫⁻ z, ENNReal.ofReal (b z) * ‖∫ i, H i z ∂μ‖ₑ ∂dq := by
    unfold Y
    rw [integral_integral_swap hJ]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
    unfold G
    rw [integral_smul,← ofReal_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp z),
      ENNReal.ofReal_mul (hp z),ofReal_norm]
  refine le_trans ?_ (add_le_add hy hd)
  simpa only [add_sub_cancel] using enorm_add_le Y ((∫ i, F i ∂μ) - Y)

end ColdSheet.Three.Weak
