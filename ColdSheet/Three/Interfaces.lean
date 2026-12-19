/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Statement

/-! # Intermediate statements from Sections 3, 5, 6, 9, 10 and 12

These are propositions to prove, not typeclass assumptions. All bounds use
real constants. A reference X in the crossing window includes endpoint values. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
namespace ColdSheet.Three

def SoftBounds (K : Field) (χ : Potential) : Prop :=
  (∀ ε : ℝ, 0 < ε → ContDiff ℝ ∞ (softened K χ ε)) ∧
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z,
    ‖iteratedFDeriv ℝ j (softened K χ ε) z‖ ≤ C / (ε + td z 0) ^ (2 + j)

def HolderLimit (M : ℝ → E → Mat) (τ β : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[<] τ,
    (∀ q, ‖M t q - M τ q‖ ≤ δ) ∧ HolderBound (M t - M τ) β δ

def Inputs (X : Sheet) (τ : ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 τ, ∀ q, c * (τ - t) ≤ J X t q) ∧
  (∀ q, Tendsto (fun t => X.x t q) (𝓝[<] τ) (𝓝 (X.x τ q)) ∧
    Tendsto (fun t => X.v t q) (𝓝[<] τ) (𝓝 (X.v τ q))) ∧
  Differentiable ℝ (X.x τ) ∧ Differentiable ℝ (X.v τ) ∧
  ∀ β ∈ Ioo (0 : ℝ) 1, HolderLimit (A X) τ β ∧ HolderLimit (DV X) τ β ∧
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 τ, HolderBound (A X t) β B ∧ HolderBound (DV X t) β B

def Before (K : Field) : Prop :=
  ∀ φ, InG K φ → ∃ X, Classical K φ X (Ico 0 (tStar K φ)) ∧ Inputs X (tStar K φ)

/-- Section 5.2. The constants are explicit parameters. -/
structure Window where
  τ : ℝ
  h : ℝ
  η : ℝ
  C₀ : ℝ
  cStar : ℝ
  BStar : ℝ
  BF : ℝ
  aMin : ℝ
  aMax : ℝ
  α : ℝ → ℝ

def Window.start (w : Window) := w.τ - w.h / 2
def Window.interval (w : Window) (t : ℝ) := Icc w.start t

def MapClass (X Y : Sheet) (w : Window) (t : ℝ) : Prop :=
  t ∈ Icc w.start (w.τ + w.h / 2) ∧ Regularity Y (w.interval t) ∧
  AntitoneOn w.α (w.interval t) ∧ 0 < w.aMin ∧ w.aMax < 1 / 2 ∧
  (∀ q, ‖A Y w.start q - A X w.start q‖ ≤ w.cStar * w.h) ∧
  ∀ s ∈ w.interval t, w.α s ∈ Icc w.aMin w.aMax ∧
    (⨆ q, ‖Y.x s q - X.x w.τ q‖) + (⨆ q, ‖A Y s q - A X w.τ q‖) ≤ w.C₀ * w.h ∧
    (∀ᵐ q ∂dq, ‖DV Y s q - DV X w.τ q‖ ≤ w.η) ∧
    HolderBound (A Y s) (w.α s) w.BStar ∧
    ∀ u ∈ w.interval t, ∀ q, ‖Y.v s q - Y.v u q‖ ≤ w.BF * |s-u|

def linearForce (K : Field) (Y : Sheet) (U : ℝ → Field) (w : Window)
    (t : ℝ) (f : ℝ → ℝ) (q : E) : E :=
  ∫ s in w.interval t, f s • ∫ p, fderiv ℝ K (Y.x s q - Y.x s p) (U s q - U s p) ∂dq

def weightSup (w : Window) (t : ℝ) (f : ℝ → ℝ) : ℝ := ⨆ s : w.interval t, |f s|
def Λ (w : Window) (t : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (⨆ s : w.interval t, |f s| * r ^ w.α s) * (1 - Real.log r)

def LinearData (K : Field) (χ : Potential) (X Y : Sheet) (U : ℝ → Field)
    (w : Window) (f : ℝ → ℝ) (t ε b B B' : ℝ) : Prop :=
  0 < ε ∧ b ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ B ∧ 0 ≤ B' ∧ MapClass X Y w t ∧
  (∃ (Z : Fin 2 → Sheet) (a : ℝ), a ∈ Icc (0 : ℝ) 1 ∧
    (∀ j, MapClass X (Z j) w t ∧ (∃ e ∈ Icc (0 : ℝ) ε,
      SheetEq (softened K χ e) (Z j) (w.interval t)) ∧
      ∀ s ∈ w.interval t, HolderBound ((Z j).x s - Y.x s) (w.α s) b) ∧
    ∀ s ∈ w.interval t, Y.x s = (1-a) • (Z 0).x s + a • (Z 1).x s ∧
      Y.v s = (1-a) • (Z 0).v s + a • (Z 1).v s) ∧
  ContinuousOn (Function.uncurry U) (w.interval t ×ˢ univ) ∧
  (∀ s ∈ w.interval t, HolderBound (U s) (w.α s) B ∧
    ∀ r ∈ Ico w.start s, ∀ p q, ‖(U s p - U r p) - (U s q - U r q)‖ ≤
      B' * Real.sqrt (s - r) * td p q ^ w.α s * (1 - Real.log (td p q))) ∧
  LipschitzOnWith 1 f (w.interval t) ∧ f t = 0 ∧ weightSup w t f ≤ w.h

/-- Proposition 6, for a given uniform C and admissible window and softening. -/
def LinearEstimate (K : Field) (χ : Potential) (X : Sheet) (w : Window) (ε C : ℝ) : Prop :=
  ∀ Y U f t b B B', LinearData K χ X Y U w f t ε b B B' →
    ∀ p q, let d := td p q
           let V := linearForce (softened K χ ε) Y U w t f
           0 < d → b ≤ d ^ (1 - w.α t) →
           ‖V p - V q‖ ≤ C * B * (weightSup w t f ^ (1 - w.aMax) * d ^ w.α t + Λ w t f d) +
             C * (B+B') * ∫ r in Icc (4*d) 1, Λ w t f r * Real.sqrt (d/r) / r

/-- Section 9, Aᴿ is the derivative of the cut-off kernel. -/
def maximal (AR : E → Mat) (X : Sheet) (a b : ℝ) (φ : Potential) (q : E) : ℝ :=
  ⨆ u : Icc a b, ⨆ v : Icc u.val b,
    ‖∫ s in Icc u.val v.val, ∫ p, φ p • AR (X.x s q - X.x s p) ∂dq‖

def SingularEstimate (AR : E → Mat) (X : Sheet) (a b R C : ℝ) : Prop :=
  (∀ m ∈ Ioc (1 : ℝ) 2, ∀ φ : Potential, MemLp φ (.ofReal m) dq →
    eLpNorm (maximal AR X a b φ) (.ofReal m) dq ≤
      ENNReal.ofReal (C * (1 - Real.log R) / (m-1)) * eLpNorm φ (.ofReal m) dq) ∧
  ∀ᵐ q ∂dq, maximal AR X a b (fun _ => 1) q ≤ C * (1 - Real.log R)

/-- Section 10. N m t denotes the m norm of the running velocity error.
D is its primitive starting at a. -/
def growthD (N : ℝ → ℝ → ℝ) (a m t : ℝ) := ∫ s in Icc a t, N m s
def GrowthEstimate (N : ℝ → ℝ → ℝ) (a b C L₀ : ℝ) : Prop :=
  ∀ L : ℝ, L₀ ≤ L → ∀ t ∈ Icc a b,
    let m := 1 + 1 / Real.log L
    Real.exp (-3*L) ≤ growthD N a m t →
      N m t ≤ C * L * Real.log L * growthD N a m t

def envelope (Y : Field) (s : ℝ) : ℝ := ⨆ j : ℕ,
  Real.sqrt (min (s / scale j) (scale j / s)) * (modulus Y (scale j) + scale j)

/-- Section 12. A smooth lift with positive determinant is a diffeomorphism
of the torus. State the global inverse explicitly. -/
def BesovEstimate (K : Field) (X : Sheet) (τ η C : ℝ) : Prop :=
  ∀ t ∈ Icc 0 τ, ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
    (∀ q, ‖fderiv ℝ Y q - A X t q‖ ≤ η) → ∀ l ∈ Ioc (0 : ℝ) 1,
    (∀ q, l ≤ LinearMap.det (fderiv ℝ Y q).toLinearMap) →
    (∀ j, modulus (F K Y) (scale j) ≤ C / l * (2 + seminorm Y) * envelope Y (scale j)) ∧
    seminorm (F K Y) + (⨆ q, ‖fderiv ℝ (F K Y) q‖) ≤ C / l * (2 + seminorm Y) ^ 2

end ColdSheet.Three
