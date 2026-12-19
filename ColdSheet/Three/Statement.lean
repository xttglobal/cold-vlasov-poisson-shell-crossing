/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Defs

/-! # Cold matter on the unit three-torus, Section 2

All functions on the base are written on the Euclidean cover. The phase laws
live on the actual quotient. A sheet carries its position and velocity.
The quantifiers over kernels are external so the existence of the Green
function is a separate assertion. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three

def GreenExists : Prop := ∃ Γ K, IsGreen Γ K

/-- The maximal time is a genuine finite endpoint. -/
def FirstCrossing (K : Field) : Prop :=
  ∀ φ, Datum φ → BddAbove (times K φ) ∧ 0 < tStar K φ ∧
    ∃ X, Classical K φ X (Ico 0 (tStar K φ)) ∧
      Tendsto (fun t => ⨅ q, J X t q) (𝓝[<] (tStar K φ)) (𝓝 0)

/-- A(i). -/
def Extension (K : Field) (φ : Potential) (X : Sheet) (T : ℝ) : Prop :=
  Classical K φ X (Ico 0 (tStar K φ)) ∧ RegularSheet K φ X T ∧
  WeakSolution K (law X) T ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 T), spatial (law X t) ≪ torusVolume

/-- A(ii). -/
def SheetUnique (K : Field) (φ : Potential) (X : Sheet) (T η : ℝ) : Prop :=
  Oscillation X (tStar K φ) T η ∧
  ∀ (T' : ℝ), 0 ≤ T' → T' ≤ T → ∀ Y, RegularSheet K φ Y T' →
    Oscillation Y (tStar K φ) T' η → ∀ t ∈ Icc 0 T', Y.x t = X.x t

/-- A(iii). The bound M is quantified after T has been fixed. -/
def WeakUnique (K : Field) (φ : Potential) (X : Sheet) (T : ℝ) : Prop :=
  ∀ g, WeakSolution K g T → g 0 = initialLaw φ →
    (∃ M : ℝ, 0 < M ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T),
      spatial (g t) ≤ ENNReal.ofReal M • spatial (law X t)) →
    ∀ t ∈ Icc 0 T, g t = law X t

/-- A(iv), continuum part. Include existence for the regularised problem. -/
def SoftRate (K : Field) (χ : Potential) (φ : Potential) (X : Sheet) (T θ C : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ Y, SoftSheet K χ ε φ Y T) ∧
    ∀ Y, SoftSheet K χ ε φ Y T → ∀ t ∈ Icc 0 T, ∀ q,
      ‖Y.x t q - X.x t q‖ ≤ C * ε ^ θ ∧ ‖Y.v t q - X.v t q‖ ≤ C * ε ^ (θ / 2)

/-- A(iv), N = n³. -/
def LatticeRate (K : Field) (χ : Potential) (φ : Potential) (X : Sheet) (T c₀ c C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    let ε := rate c₀ n
    (∃ P : Particles n, Lattice K χ ε φ P T) ∧
      ∀ P : Particles n, Lattice K χ ε φ P T → ∀ t ∈ Icc 0 T,
        W₁ (empirical P t) (law X t) ≤ ENNReal.ofReal (C * rate c n)

def TheoremA (K : Field) : Prop :=
  ∀ χ, Mollifier χ → ∀ φ, InG K φ →
    ∃ (T η θ c₀ c C : ℝ) (X : Sheet), tStar K φ < T ∧
      0 < η ∧ 0 < θ ∧ 0 < c₀ ∧ 0 < c ∧ 0 < C ∧
      Extension K φ X T ∧ SheetUnique K φ X T η ∧ WeakUnique K φ X T ∧
      SoftRate K χ φ X T θ C ∧ LatticeRate K χ φ X T c₀ c C

def OpenG (K : Field) : Prop :=
  ∀ φ, InG K φ → ∃ r : ℝ, 0 < r ∧ ∀ ψ, SmoothMeanZero ψ → bNorm (ψ - φ) < r → InG K ψ

def DenseG (K : Field) : Prop :=
  ∀ φ, SmoothMeanZero φ → ∀ r : ℝ, 0 < r → ∃ ψ, InG K ψ ∧ bNorm (ψ - φ) < r

def ShortWave (K : Field) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ᶠ l : ℕ in atTop, InG K (wave φ i δ l) ∧ bNorm (wave φ i δ l - φ) ≤ C * δ

def TheoremB (K : Field) : Prop := OpenG K ∧ DenseG K ∧ ShortWave K

end ColdSheet.Three
