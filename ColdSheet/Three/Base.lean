/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Coordinates, kernel and classical time (Section 2) -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace ColdSheet.Three

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Mat := E →L[ℝ] E
abbrev Torus := UnitAddTorus (Fin 3)
abbrev Phase := Torus × E
abbrev Field := E → E
abbrev Potential := E → ℝ

def proj (q : E) : Torus := fun i => (q i : UnitAddCircle)
def rep (q : Torus) : E := WithLp.toLp 2 fun i => (AddCircle.equivIco 1 0 (q i)).val
def torusVolume : Measure Torus := volume
def dq : Measure E := torusVolume.map rep
/-- Use the Euclidean product distance, not the sup metric of the Pi type. -/
def torusDist (x y : Torus) : ℝ := Real.sqrt (∑ i, dist (x i) (y i) ^ 2)
def td (x y : E) : ℝ := torusDist (proj x) (proj y)
def Periodic3 {α : Type*} (f : E → α) : Prop := ∀ x y, proj x = proj y → f x = f y
def Lift (Y : Field) : Prop := Periodic3 (fun q => Y q - q)

def SmoothMeanZero (φ : Potential) : Prop :=
  Periodic3 φ ∧ ContDiff ℝ ∞ φ ∧ (∫ q, φ q ∂dq) = 0

def Datum (φ : Potential) : Prop := SmoothMeanZero φ ∧ ∃ x y, φ x ≠ φ y
def u₀ (φ : Potential) : Field := gradient φ

def K₀ (z : E) : E := (-(4 * Real.pi * ‖z‖ ^ 3)⁻¹) • z

def KernelBounds (K : Field) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z, proj z ≠ 0 →
    ‖iteratedFDeriv ℝ j K z‖ ≤ C / td z 0 ^ (2 + j)

/-- The two distribution identities are tested on smooth periodic functions.
The odd representative is fixed to zero at the singularity. -/
def IsGreen (Γ : Potential) (K : Field) : Prop :=
  Periodic3 Γ ∧ Periodic3 K ∧ Integrable Γ dq ∧ Integrable K dq ∧
  (∫ q, Γ q ∂dq) = 0 ∧
  (∀ ψ : Potential, Periodic3 ψ → ContDiff ℝ ∞ ψ →
    (∫ q, Γ q * Laplacian.laplacian ψ q ∂dq) = ψ 0 - ∫ q, ψ q ∂dq) ∧
  (∀ z, proj z ≠ 0 → ContDiffAt ℝ ∞ Γ z ∧ K z = -gradient Γ z) ∧
  (∀ z, K (-z) = -K z) ∧
  (∀ ψ : Potential, Periodic3 ψ → ContDiff ℝ ∞ ψ →
    (∫ q, inner ℝ (K q) (gradient ψ q) ∂dq) = ψ 0 - ∫ q, ψ q ∂dq) ∧
  (∃ K₁ : Field, ContDiffAt ℝ ∞ K₁ 0 ∧
    ∀ᶠ z in 𝓝[≠] (0 : E), K z = K₀ z + K₁ z) ∧ KernelBounds K

def Mollifier (χ : Potential) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x y, ‖x‖ = ‖y‖ → χ x = χ y) ∧
  (∀ x, 1 < ‖x‖ → χ x = 0) ∧ (∫ x, χ x) = 1

/-- Unfold the periodisation, then substitute y = εz. -/
def softened (K : Field) (χ : Potential) (ε : ℝ) : Field :=
  if ε = 0 then K else fun x => ∫ z, χ z • K (x - ε • z)

structure Sheet where
  x : ℝ → Field
  v : ℝ → Field

def A (X : Sheet) (t : ℝ) : E → Mat := fderiv ℝ (X.x t)
def DV (X : Sheet) (t : ℝ) : E → Mat := fderiv ℝ (X.v t)
def J (X : Sheet) (t : ℝ) (q : E) : ℝ := LinearMap.det (A X t q).toLinearMap
def σ₂ (L : Mat) : ℝ := L.toLinearMap.singularValues 1
def F (K : Field) (Y : Field) (q : E) : E := ∫ p, K (Y q - Y p) ∂dq
def Absolute (K : Field) (Y : Field) (q : E) : Prop := Integrable (fun p => K (Y q - Y p)) dq
def Initial (φ : Potential) (X : Sheet) : Prop := X.x 0 = id ∧ X.v 0 = u₀ φ
def Kinematic (X : Sheet) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, Lift (X.x t) ∧ Periodic3 (X.v t) ∧
    ∀ q, HasDerivWithinAt (fun s => X.x s q) (X.v t q) I t

def SmoothSheet (K : Field) (φ : Potential) (X : Sheet) (I : Set ℝ) : Prop :=
  Initial φ X ∧ Kinematic X I ∧
  ContDiffOn ℝ ∞ (Function.uncurry X.x) (I ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry X.v) (I ×ˢ univ) ∧
  ∀ t ∈ I, ∀ q, Absolute K (X.x t) q ∧
    HasDerivWithinAt (fun s => X.v s q) (F K (X.x t) q) I t

def Classical (K : Field) (φ : Potential) (X : Sheet) (I : Set ℝ) : Prop :=
  SmoothSheet K φ X I ∧ ∀ t ∈ I, ∀ q, 0 < J X t q

def times (K : Field) (φ : Potential) : Set ℝ :=
  {T | 0 < T ∧ ∃ X, Classical K φ X (Ico 0 T)}

def tStar (K : Field) (φ : Potential) : ℝ := sSup (times K φ)

/-- Quantify on every classical interval, so no classical solution choice is needed. -/
def InG (K : Field) (φ : Potential) : Prop :=
  Datum φ ∧ ∃ c₂ ε₂ : ℝ, 0 < c₂ ∧ 0 < ε₂ ∧
    ∀ (T : ℝ) (X : Sheet), Classical K φ X (Ico 0 T) →
      ∀ t ∈ Ico 0 T, ∀ q, J X t q ≤ ε₂ → c₂ ≤ σ₂ (A X t q)

end ColdSheet.Three
