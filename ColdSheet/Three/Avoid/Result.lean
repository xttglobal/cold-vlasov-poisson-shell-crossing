/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Avoid.Equation
import ColdSheet.Three.Avoid.Modulus

/-! The Eulerian action inequality implies a probability law on solutions. -/
noncomputable section
open MeasureTheory Set Filter Function
namespace ColdSheet.Three.Weak.SP

theorem represent {T : ℝ} (hT : 0 < T) {μ : Measure Z} [IsFiniteMeasure μ] (hμ : μ.real univ = T)
    {b : Z → Ambient} (hbm : Measurable b) (hb : Integrable b μ) (hd : Dual hT μ b) :
    ∃ πp : Measure (ATPath T), IsProbabilityMeasure πp ∧
        (∀ f : Z → ℝ, Continuous f → HasCompactSupport f →
         (∫ η, (∫ t in Icc 0 T, f (t,read hT η t)) ∂πp) = ∫ z, f z ∂μ) ∧
        ∀ᵐ η ∂πp, Solves hT (Function.curry b) η := by
  obtain ⟨π,hπ,h⟩ := trial_law hT hb hd
  have hc := h.cauchy hμ hb
  haveI hm : IsProbabilityMeasure (π.map collapse) :=
    Measure.isProbabilityMeasure_map (collapse_measurable hc)
  have hp := h.push hc
  exact ⟨_,hm,hp.occupancy_test,hp.solve hbm hb⟩

end ColdSheet.Three.Weak.SP
