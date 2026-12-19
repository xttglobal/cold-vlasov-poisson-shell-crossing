/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Shift

/-! # Costs for transporting two mollifier contacts -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

def speedCost (w : Window) (t : ℝ) (f : ℝ → ℝ) (d r : ℝ) : ℝ :=
  powerWeight w t f d +
    powerWeight w t f r * (d/r) ^ (1/3 : ℝ) * (1 - Real.log d)

def speedTerm (χ : Potential) (ε : ℝ) (Y : Sheet) (w : Window) (t : ℝ)
    (f : ℝ → ℝ) (p : E) (d : ℝ) (z : ℝ × E) :=
  {x : ℝ × E | d ≤ td x.2 p}.indicator (fun x =>
    |bumpValue χ ε Y p x| * speedCost w t f d (td x.2 p)) z

def speedWeightTerm (χ : Potential) (ε : ℝ) (Y : Sheet) (w : Window) (t : ℝ)
    (f : ℝ → ℝ) (p : E) (d : ℝ) (z : ℝ × E) :=
  {x : ℝ × E | d ≤ td x.2 p}.indicator (fun x =>
    |bumpValue χ ε Y p x| * (min (weightSup w t f) (d/td x.2 p) * td x.2 p ^ w.α t)) z

def SpeedBound (Y : Sheet) (w : Window) (t : ℝ) (p : E) (d ε M C : ℝ) : Prop :=
  ∀ u : E, let r := td u p
    d ≤ r → ε ≤ d^(2/3:ℝ) * r^(1/3:ℝ) →
    ∀ s ∈ w.interval t, ∀ s' ∈ w.interval t, |s-s'| ≤ M*d/r →
      td (Y.x s p) (Y.x s u) ≤ ε →
        ‖(Y.v s p - Y.v s u) - (Y.v s' p - Y.v s' u)‖ ≤
          C * r * (d/r) ^ (1/3:ℝ) * (1-Real.log d)

end ColdSheet.Three.Geometry
