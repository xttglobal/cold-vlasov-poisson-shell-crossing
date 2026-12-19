/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Amplification

/-! # Amplitude convention for the rank-one oscillation in Section 11 -/
noncomputable section
open Set Filter Real
open scoped RealInnerProductSpace ContDiff
namespace ColdSheet.Three.Density

/-- The vector D here is 2πδ times the paper's D_k. The physical displacement
is D sin(2πlqᵢ)/(2πl). W is the vector in the initial frame. -/
def WaveAmplitude (K : Field) (φ : Potential) (i : Fin 3) (δ : ℝ) : Prop :=
  ∃ (X : Sheet) (T t₀ c : ℝ) (W D V B : ℝ → Field),
    Classical K φ X (Ico 0 T) ∧ t₀ ∈ Ico 0 T ∧ 0 < c ∧
    ContDiffOn ℝ ∞ (Function.uncurry W) (Ico 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry B) (Ico 0 T ×ˢ univ) ∧
    ContinuousOn (Function.uncurry V) (Ico 0 T ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T, Periodic3 (W t) ∧ Periodic3 (V t) ∧ Periodic3 (B t)) ∧
    (∀ q, D 0 q = 0 ∧ V 0 q = (δ*(2*π)^2) • axes i) ∧
    (∀ t ∈ Ioo 0 T, ∀ q, HasDerivAt (fun s => D s q) (V t q) t ∧
      HasDerivAt (fun s => V s q) (B t q) t) ∧
    (∀ t ∈ Ico 0 T, ∀ q, D t q = A X t q (W t q) ∧
      ∃ m : E, (∀ v : E, ⟪m, A X t q v⟫ = v i) ∧
      B t q = fderiv ℝ (F K (X.x t)) q (W t q) + (W t q i / (J X t q * ‖m‖^2)) • m) ∧
    ∀ᶠ l : ℕ in atTop, ∃ a ∈ Ioc (0:ℝ) t₀, (∃ q, W a q i = 1 - 1/(log l)^2) ∧
      ∀ s ∈ Icc 0 a, ∀ q, c * (1/(log l)^2 + (a-s)) ≤ 1 - |W s q i|

end ColdSheet.Three.Density
