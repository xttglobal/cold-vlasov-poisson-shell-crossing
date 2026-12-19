/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Global
import ColdSheet.Three.Weak.Reference

/-! # Weak uniqueness reduced to the reference estimate, paths and comparison

Both remaining estimates are at the fixed time horizon from A(i). The
comparison interval can depend on the competitor and its domination factor.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ColdSheet.Three.Weak

def PathRepresentation (K : Field) (g : Curve) (T : ℝ) : Prop :=
  ∃ μ : Measure Trajectory, IsProbabilityMeasure μ ∧
    (∀ t ∈ Icc 0 T, μ.map (phase t) = g t) ∧
    ∀ᵐ γ ∂μ, IntegralCurve K g T γ

/-- The window estimate before absorption, with exactly the initial coupling. -/
def WindowEstimate (K : Field) (φ : Potential) (X : Sheet) (T : ℝ) : Prop :=
  ∀ g, WeakSolution K g T → g 0 = initialLaw φ →
  ∀ M : ℝ, 0 < M → (∀ᵐ t ∂volume.restrict (Icc 0 T),
    spatial (g t) ≤ ENNReal.ofReal M • spatial (law X t)) →
  ∀ μ : Measure Trajectory, IsProbabilityMeasure μ →
    (∀ t ∈ Icc 0 T, μ.map (phase t) = g t) →
    (∀ᵐ γ ∂μ, IntegralCurve K g T γ) → μ.map label = dq →
  ∃ δ : ℝ, 0 < δ ∧ ∀ a b, 0 ≤ a → a < b → b ≤ T → b-a ≤ δ →
    (∀ᵐ γ ∂μ, Agree X a γ) →
    ∃ A L₀ : ℝ, 0 < A ∧ RawEstimate (moment μ (running X a)) a b A L₀

theorem reduction {Γ K φ X T} (hg : IsGreen Γ K) (he : Extension K φ X T) (hT : 0 < T)
    -- Hypothesis: §9.1, finiteness of the small-scale inverse-square energy.
    (hsmall : (∫⁻ t in Icc 0 T, smallEnergy (1/2) (spatial (law X t))) < ∞)
    -- Hypothesis: §10.1, representation by random integral curves.
    (hsuper : ∀ g, WeakSolution K g T →
      (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (g t))) < ∞ → PathRepresentation K g T)
    -- Hypothesis: §§9–10.1, estimate before absorption.
    (hraw : WindowEstimate K φ X T) :
    WeakUnique K φ X T := by
  rintro g hw h0 ⟨M,hM,hd⟩
  have hr := he.2.1.2.1
  have hi := he.2.1.1
  have hen := reference_energy hg hr hsmall
  have hcomp : (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (g t))) < ∞ := by
    refine (lintegral_mono_ae (hd.mono fun _ ht =>
      fieldEnergy_mono (K := K) ht ENNReal.ofReal_ne_top)).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hen
  obtain ⟨μ,hμ,hl,hcurves⟩ := hsuper g hw hcomp
  have hl₀ : μ.map (phase 0) = law X 0 :=
    (hl 0 ⟨le_rfl,hT.le⟩).trans (h0.trans (law_initial hi).symm)
  have hq := (initial_coupling hr hT.le hi hl₀).1
  obtain ⟨δ,hδ,hwindows⟩ := hraw g hw h0 M hM hd μ hμ hl hcurves hq
  exact coupled_uniqueness hg.measurable hr hi hT.le h0 hl hcurves
    ENNReal.ofReal_ne_top hd hen hδ hwindows

end ColdSheet.Three.Weak
