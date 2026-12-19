/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Euclidean

/-! Running costs for the dual formulation of superposition. -/
noncomputable section
open MeasureTheory Set Filter Function
namespace ColdSheet.Three.Weak.SP

abbrev Z := ℝ × Ambient
abbrev Cost := Z → Ambient → ℝ

inductive Nice : Cost → Prop where
  | test (f : Z → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) : Nice (fun z _ => f z)
  | error (c : Z → Ambient) (hc : Continuous c) (hs : HasCompactSupport c) :
      Nice (fun z v => ‖v-c z‖)
  | add {L K} : Nice L → Nice K → Nice (L+K)
  | smul (a : ℝ) (ha : 0 ≤ a) {L} : Nice L → Nice (a • L)

def Action {T : ℝ} (hT : 0 < T) (L : Cost) (γ : ATPath T) (u : ℝ → Ambient) : ℝ :=
  ∫ t in Icc 0 T, L (t,read hT γ t) (u t)

def Driven {T : ℝ} (hT : 0 < T) (γ : ATPath T) (u : ℝ → Ambient) : Prop :=
  IntegrableOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, read hT γ t = read hT γ 0 + ∫ s in Icc 0 t, u s

def Dual {T : ℝ} (hT : 0 < T) (μ : Measure Z) (b : Z → Ambient) : Prop :=
  ∀ L : Cost, Nice L → ∀ a : ℝ, (∀ γ u, Driven hT γ u → a ≤ Action hT L γ u) →
    a ≤ ∫ z, L z (b z) ∂μ

end ColdSheet.Three.Weak.SP
