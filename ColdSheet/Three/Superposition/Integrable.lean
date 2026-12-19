/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Cost
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Integrability of the action and approximation of the drift. -/
noncomputable section
open MeasureTheory Set Filter Function
namespace ColdSheet.Three.Weak.SP

lemma bounded_compact {F : Type*} [NormedAddCommGroup F] {g : Z → F}
    (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖g z‖ ≤ M := by
  obtain ⟨M,hM⟩ := (hs.isCompact_range hg).exists_bound_of_continuousOn continuousOn_id
  exact ⟨M,(norm_nonneg (g 0)).trans (hM _ (mem_range_self 0)),
    fun z => hM _ (mem_range_self z)⟩

lemma compact_comp {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure α} [IsFiniteMeasure μ] {g : Z → F}
    (hg : Continuous g) (hs : HasCompactSupport g) {f : α → Z} (hf : Measurable f) :
    Integrable (fun z => g (f z)) μ := by
  obtain ⟨M,_,hb⟩ := bounded_compact hg hs
  exact Integrable.of_bound (hg.measurable.comp hf).aestronglyMeasurable M
    (Eventually.of_forall fun z => hb _)

theorem Nice.integrable {L : Cost} (hL : Nice L) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {b : α → Ambient} (hb : Integrable b μ)
    {f : α → Z} (hf : Measurable f) : Integrable (fun z => L (f z) (b z)) μ := by
  induction hL with
  | test g hg hs => exact compact_comp hg hs hf
  | error c hc hs => exact (hb.sub (compact_comp hc hs hf)).norm
  | add _ _ ih jh => exact ih.add jh
  | smul a _ _ ih => exact ih.const_mul a

theorem approx {μ : Measure Z} [IsFiniteMeasure μ] {b : Z → Ambient}
    (hb : Integrable b μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : Z → Ambient, Continuous c ∧ HasCompactSupport c ∧ (∫ z, ‖b z-c z‖ ∂μ) ≤ ε := by
  obtain ⟨c,hs,he,hc,_⟩ := hb.exists_hasCompactSupport_integral_sub_le hε
  exact ⟨c,hc,hs,he⟩

end ColdSheet.Three.Weak.SP
