/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Gate

/-! A smooth subsolution gives a compactly supported test of the continuity
equation, with an explicit error at each edge of the time interval. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff
namespace ColdSheet.Three.Weak.SP

def SmoothUpper (L : Cost) (T c ε d : ℝ) (g : Z → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ (∃ D : ℝ, 0 < D ∧ ∀ z : Z, D < ‖z.2‖ → g z = 0) ∧
  (∀ z : Z, z.1 ∈ Icc d (T-d) → ∀ v : Ambient, fderiv ℝ g z (1,v) ≤ L z v + ε) ∧
  (∀ z : Z, z.1 ∈ Icc 0 (2*d) → g z ≤ ε) ∧
  (∀ z : Z, z.1 ∈ Icc (T-2*d) T → c-ε ≤ g z)

variable {L : Cost} {T c ε d : ℝ} {g : Z → ℝ}

theorem SmoothUpper.probe_le (hg : SmoothUpper L T c ε d g) (he : 0 < ε) (hd : 0 < d)
    (hT : 4*d ≤ T) (z : Z) (v : Ambient) :
    fderiv ℝ (probe T d g) z (1,v) ≤ gate T d z.1 * L z v + ε +
      deriv (ramp d d) z.1 * ε - deriv (ramp (T-2*d) d) z.1 * (c-ε) := by
  have h₁ : gate T d z.1 * fderiv ℝ g z (1,v) ≤ gate T d z.1 * L z v + ε := by
    by_cases hz : gate T d z.1 = 0
    · simpa only [hz,zero_mul,zero_add] using he.le
    obtain ⟨hn,hb⟩ := gate_mem hd hT z.1
    refine (mul_le_mul_of_nonneg_left (hg.2.2.1 z (gate_support hd hT hz) v) hn).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left he.le hb)
  have h₂ : deriv (ramp d d) z.1 * g z ≤ deriv (ramp d d) z.1 * ε := by
    by_cases hz : deriv (ramp d d) z.1 = 0
    · simp only [hz,zero_mul,le_refl]
    obtain ⟨h,h'⟩ := deriv_ramp_support hd hz
    exact mul_le_mul_of_nonneg_left (hg.2.2.2.1 z ⟨hd.le.trans h,by linarith only [h']⟩)
      (deriv_ramp_nonneg _ _ hd)
  have h₃ : deriv (ramp (T-2*d) d) z.1 * (c-ε) ≤ deriv (ramp (T-2*d) d) z.1 * g z := by
    by_cases hz : deriv (ramp (T-2*d) d) z.1 = 0
    · simp only [hz,zero_mul,le_refl]
    obtain ⟨h,h'⟩ := deriv_ramp_support hd hz
    exact mul_le_mul_of_nonneg_left (hg.2.2.2.2 z ⟨h,by linarith only [hd,h']⟩)
      (deriv_ramp_nonneg _ _ hd)
  rw [probe_deriv T d hg.1]
  linarith only [h₁,h₂,h₃]

end ColdSheet.Three.Weak.SP
