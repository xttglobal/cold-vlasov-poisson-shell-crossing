/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Base
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Section 2. Sheets, weak solutions, regularisations, transport and norm. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace ColdSheet.Three

def HolderBound {G : Type*} [NormedAddCommGroup G] (f : E → G) (β B : ℝ) : Prop :=
  ∀ p q, ‖f p - f q‖ ≤ B * td p q ^ β

def LipVelocity (X : Sheet) (I : Set ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ I, ∀ t ∈ I, ∀ p q,
    ‖X.v s p - X.v t q‖ ≤ L * (|s - t| + td p q)

def Regularity (X : Sheet) (I : Set ℝ) : Prop :=
  Kinematic X I ∧ (∀ t ∈ I, Differentiable ℝ (X.x t)) ∧
  ContinuousOn (Function.uncurry (A X)) (I ×ˢ univ) ∧ LipVelocity X I

def SheetEq (K : Field) (X : Sheet) (I : Set ℝ) : Prop :=
  ∀ q, ∀ᵐ t ∂volume.restrict I, Absolute K (X.x t) q ∧
    HasDerivAt (fun s => X.v s q) (F K (X.x t) q) t

def RegularSheet (K : Field) (φ : Potential) (X : Sheet) (T : ℝ) : Prop :=
  Initial φ X ∧ Regularity X (Icc 0 T) ∧
  (∃ β B : ℝ, 0 < β ∧ 0 ≤ B ∧ ∀ t ∈ Icc 0 T, HolderBound (A X t) β B) ∧
  SheetEq K X (Icc 0 T)

/-- Epsilon form of the right limsup, with an essential bound at each pair of times. -/
def Oscillation (Y : Sheet) (τ T η : ℝ) : Prop :=
  ∀ s ∈ Ico τ T, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] s,
    ∀ᵐ q ∂dq, ‖DV Y t q - DV Y s q‖ ≤ η + δ

abbrev Curve := ℝ → Measure Phase
def law (X : Sheet) : Curve := fun t => dq.map fun q => (proj (X.x t q), X.v t q)
def initialLaw (φ : Potential) : Measure Phase := dq.map fun q => (proj q, u₀ φ q)
def spatial (μ : Measure Phase) : Measure Torus := μ.map Prod.fst
def fieldAt (K : Field) (μ : Measure Phase) (x : Torus) : E :=
  ∫ y, K (rep x - rep y) ∂spatial μ
def Narrow (g : Curve) (I : Set ℝ) : Prop :=
  ∀ f : Phase → ℝ, Continuous f → (∃ C : ℝ, ∀ z, |f z| ≤ C) →
    ContinuousOn (fun t => ∫ z, f z ∂g t) I

abbrev Test := ℝ × E × E → ℝ
def TestOn (ψ : Test) (T : ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ (∀ t v, Periodic3 fun x => ψ (t, x, v)) ∧
  ∃ a b R : ℝ, 0 < a ∧ b < T ∧ 0 < R ∧
    ∀ t x v, ψ (t, x, v) ≠ 0 → t ∈ Icc a b ∧ ‖v‖ ≤ R

def term (ψ : Test) (d : ℝ → Phase → ℝ × E × E) (t : ℝ) (z : Phase) : ℝ :=
  fderiv ℝ ψ (t, rep z.1, z.2) (d t z)

def IntTerm (g : Curve) (I : Set ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict I, Integrable (f t) (g t)) ∧
  IntegrableOn (fun t => ∫ z, |f t z| ∂g t) I

def WeakSolution (K : Field) (g : Curve) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, IsProbabilityMeasure (g t)) ∧ Narrow g (Icc 0 T) ∧
  IntTerm g (Icc 0 T) (fun _ z => ‖z.2‖) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z ∂g t,
    Integrable (fun y => K (rep z.1 - rep y)) (spatial (g t))) ∧
  ∀ ψ, TestOn ψ T →
    let a := term ψ fun _ _ => (1, 0, 0)
    let b := term ψ fun _ z => (0, z.2, 0)
    let c := term ψ fun t z => (0, 0, fieldAt K (g t) z.1)
    IntTerm g (Icc 0 T) a ∧ IntTerm g (Icc 0 T) b ∧ IntTerm g (Icc 0 T) c ∧
      (∫ t in Icc 0 T, ∫ z, (a t z + b t z + c t z) ∂g t) = 0

def SoftSheet (K : Field) (χ : Potential) (ε : ℝ) (φ : Potential) (Y : Sheet) (T : ℝ) : Prop :=
  SmoothSheet (softened K χ ε) φ Y (Icc 0 T)

abbrev Index (n : ℕ) := Fin 3 → Fin n
def grid {n : ℕ} (i : Index n) : E := WithLp.toLp 2 fun j => (i j : ℝ) / n
structure Particles (n : ℕ) where
  x : ℝ → Index n → E
  v : ℝ → Index n → E

def Lattice {n : ℕ} (K : Field) (χ : Potential) (ε : ℝ) (φ : Potential)
    (P : Particles n) (T : ℝ) : Prop :=
  ∀ i, P.x 0 i = grid i ∧ P.v 0 i = u₀ φ (grid i) ∧ ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun s => P.x s i) (P.v t i) (Icc 0 T) t ∧
    HasDerivWithinAt (fun s => P.v s i)
      (((n : ℝ) ^ 3)⁻¹ • ∑ j, softened K χ ε (P.x t i - P.x t j)) (Icc 0 T) t

def empirical {n : ℕ} (P : Particles n) (t : ℝ) : Measure Phase :=
  ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) • ∑ i, Measure.dirac (proj (P.x t i), P.v t i)

def cost (z w : Phase) : ℝ := torusDist z.1 w.1 + ‖z.2 - w.2‖
def Coupling (μ ν : Measure Phase) (π : Measure (Phase × Phase)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν
def W₁ (μ ν : Measure Phase) : ℝ≥0∞ :=
  ⨅ π : Measure (Phase × Phase), ⨅ _ : Coupling μ ν π,
    ∫⁻ z, ENNReal.ofReal (cost z.1 z.2) ∂π

def rate (c : ℝ) (n : ℕ) : ℝ := Real.exp (-c * Real.sqrt (Real.log ((n : ℝ) ^ 3)))

def scale (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j
def secondDiff (g : Field) (q h : E) : E := g (q + h) + g (q - h) - (2 : ℝ) • g q
def modulus (g : Field) (r : ℝ) : ℝ :=
  r⁻¹ * ⨆ (q : E) (h : {h : E // ‖h‖ ≤ r}), ‖secondDiff g q h‖
def seminorm (g : Field) : ℝ := ∑' j : ℕ, modulus g (scale j)
def bNorm (φ : Potential) : ℝ := (⨆ q, ‖u₀ φ q‖) + seminorm (u₀ φ)
def wave (φ : Potential) (i : Fin 3) (δ : ℝ) (l : ℕ) : Potential :=
  fun q => φ q - δ * ((l : ℝ) ^ 2)⁻¹ * Real.cos ((l : ℝ) * (2 * Real.pi) * q i)

end ColdSheet.Three
