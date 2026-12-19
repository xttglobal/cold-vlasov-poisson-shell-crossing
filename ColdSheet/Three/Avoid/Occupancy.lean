/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Avoid.Push
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The position and time marginal of the path law is the prescribed measure. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace ColdSheet.Three.Weak.SP

variable {T : ℝ} {hT : 0 < T} {μ : Measure Z} {b : Z → Ambient}
  {ρ : Measure (ATPath T)}

def observe (hT : 0 < T) : ATPath T × ℝ → Z := fun x => (x.2,read hT x.1 x.2)

lemma observe_cont (hT : 0 < T) : Continuous (observe hT) := by
  have hc := (continuous_clampTime T).subtype_mk (clamp_mem hT.le)
  exact continuous_snd.prodMk (continuous_eval.comp (continuous_fst.prodMk (hc.comp continuous_snd)))

lemma continuous_read_at (hT : 0 < T) (s : ℝ) : Continuous (fun γ => read hT γ s) :=
  continuous_eval_const _

lemma test_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hT : 0 < T) {f : Z → F} (hf : Continuous f) (hs : HasCompactSupport f) (t : ℝ) :
    Continuous (fun γ : ATPath T => ∫ s in Icc (0:ℝ) t, f (s,read hT γ s)) := by
  obtain ⟨M,_,hM⟩ := bounded_compact hf hs
  refine continuous_iff_continuousAt.mpr fun γ => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun η => (hf.comp (continuous_id.prodMk
      (continuous_read hT η))).aestronglyMeasurable)
    (Eventually.of_forall fun η => Eventually.of_forall fun s => hM (s,read hT η s))
    (integrable_const _) ?_
  exact Eventually.of_forall fun s =>
    (hf.comp (continuous_const.prodMk (continuous_read_at hT s))).tendsto γ

lemma PathBound.occupancy_le (hp : PathBound hT μ b ρ) (f : Z → ℝ)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ γ, (∫ s in Icc 0 T, f (s,read hT γ s)) ∂ρ) ≤ ∫ z, f z ∂μ := by
  obtain ⟨M,_,hM⟩ := bounded_compact hf hs
  refine hp _ (Nice.test _ hf hs) _ (test_continuous hT hf hs T)
    ⟨M * volume.real (Icc 0 T),fun γ => ?_⟩ (fun _ _ _ => le_rfl)
  exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun _ _ => hM _)

theorem PathBound.occupancy_test (hp : PathBound hT μ b ρ) (f : Z → ℝ)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ γ, (∫ s in Icc 0 T, f (s,read hT γ s)) ∂ρ) = ∫ z, f z ∂μ := by
  refine le_antisymm (hp.occupancy_le f hf hs) ?_
  simpa only [Pi.neg_apply,integral_neg,neg_le_neg_iff] using hp.occupancy_le (-f) hf.neg hs.neg

theorem PathBound.occupancy [IsFiniteMeasure μ] [IsProbabilityMeasure ρ]
    (hp : PathBound hT μ b ρ) :
    (ρ.prod (volume.restrict (Icc 0 T))).map (observe hT) = μ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have ho := (observe_cont hT).measurable
  erw [integral_map ho.aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod _ (compact_comp f.continuous f.hasCompactSupport ho)]
  exact hp.occupancy_test f f.continuous f.hasCompactSupport

end ColdSheet.Three.Weak.SP
