/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Crossing
import ColdSheet.Three.Before.Agreement

/-! # First crossing and the moving area bound -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three
variable {K : Field} {Γ φ : Potential} {T : ℝ} {X : Sheet}

theorem boundedTimes (hg : IsGreen Γ K) (hφ : Datum φ) : BddAbove (times K φ) :=
  boundedTimes_of_tidal hg (tidalIdentity hg) hφ

/-- The rank hypothesis (2.4) entails linear decay as a lower bound for
the determinant on any classical interval, with no continuation hypothesis. -/
theorem jacobian_lower (hg : IsGreen Γ K) (hφ : InG K φ)
    (hX : Classical K φ X (Ico 0 T)) (hT : 0 < T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c * (T - t) ≤ J X t q :=
  jacobian_of_tidal (tidalIdentity hg) hφ hX hT

theorem jacobian_limit (hg : IsGreen Γ K) (hφ : Datum φ)
    (hX : Classical K φ X (Ico 0 T)) (hT : 0 < T)
    (hlow : ¬ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c ≤ J X t q) :
    Tendsto (fun t => ⨅ q, J X t q) (𝓝[<] T) (𝓝 0) :=
  jacobian_limit_of_tidal (tidalIdentity hg) hφ hX hT hlow

theorem firstCrossing (hg : IsGreen Γ K)
    -- Hypothesis: construct a smooth local solution of the pressureless Euler–Poisson system.
    (localExistence : ∀ φ, Datum φ → (times K φ).Nonempty)
    -- Hypothesis: energy estimates and smooth continuation when J has a positive lower bound.
    (continuation : ∀ φ, Datum φ → ∀ (T : ℝ) (X : Sheet), 0 < T →
      Classical K φ X (Ico 0 T) → (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c ≤ J X t q) →
      ∃ S ∈ times K φ, T < S) : FirstCrossing K :=
  firstCrossing_of_tidal hg (tidalIdentity hg) localExistence (fun _ _ => classicalAgreement hg) continuation

end ColdSheet.Three
