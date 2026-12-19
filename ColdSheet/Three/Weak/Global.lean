/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Coupling
import ColdSheet.Three.Weak.Absorption

/-! # From a coupled path comparison to the weak solution, §§9–10

Use windows of length at most δ and restart at the left endpoint.
The width may be chosen after the reference sheet and before comparison
on the individual windows. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {K : Field} {X : Sheet} {φ : Potential} {g : Curve} {μ : Measure Trajectory}
  {T : ℝ}

/-- Restart a relation from the left endpoint of arbitrarily short windows. -/
theorem restart {P : ℝ → Prop} {δ : ℝ} (hd : 0 < δ) (h0 : P 0)
    (hstep : ∀ a b, 0 ≤ a → a < b → b ≤ T → b - a ≤ δ → P a → P b) :
    ∀ t ∈ Icc 0 T, P t := by
  have h (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ (n:ℝ) * δ → P t := by
    induction n with
    | zero =>
      intro t ht ht'
      rw [Nat.cast_zero, zero_mul] at ht'
      rwa [le_antisymm ht' ht.1]
    | succ n ih =>
      intro t ht ht'
      rw [Nat.cast_succ, add_mul, one_mul] at ht'
      by_cases hn : t ≤ (n:ℝ) * δ
      · exact ih t ht hn
      have hn' := lt_of_not_ge hn
      have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le
      exact hstep _ _ ha hn' ht.2 (by linarith only [ht'])
        (ih _ ⟨ha, hn'.le.trans ht.2⟩ le_rfl)
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  exact h n t ht ((div_lt_iff₀ hd).mp hn).le

/-- The exact inequality just before absorption in §10.1. -/
def RawEstimate (N : ℝ → ℝ → ℝ) (a b A L₀ : ℝ) : Prop :=
  ∀ L : ℝ, L₀ ≤ L → ∀ t ∈ Icc a b,
    let m := 1 + 1 / Real.log L
    N m t ≤ A * L * Real.log L * (growthD N a m t + Real.exp (-12 * L)) +
      A / L^2 * N m t + A * Real.exp (-4 * L)

theorem coupled_uniqueness [IsProbabilityMeasure μ] (hk : Measurable K)
    (hr : Regularity X (Icc 0 T)) (hi : Initial φ X) (hT : 0 ≤ T)
    (hg₀ : g 0 = initialLaw φ)
    (hl : ∀ t ∈ Icc 0 T, μ.map (phase t) = g t)
    (hcurves : ∀ᵐ γ ∂μ, IntegralCurve K g T γ)
    {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hdom : ∀ᵐ t ∂volume.restrict (Icc 0 T), spatial (g t) ≤ c • spatial (law X t))
    (he : (∫⁻ t in Icc 0 T, fieldEnergy K (spatial (law X t))) < ∞)
    {δ : ℝ} (hd : 0 < δ)
    (hraw : ∀ a b, 0 ≤ a → a < b → b ≤ T → b - a ≤ δ → (∀ᵐ γ ∂μ, Agree X a γ) →
      ∃ A L₀ : ℝ, 0 < A ∧ RawEstimate (moment μ (running X a)) a b A L₀) :
    ∀ t ∈ Icc 0 T, g t = law X t := by
  have hl₀ : μ.map (phase 0) = law X 0 :=
    (hl 0 ⟨le_rfl,hT⟩).trans (hg₀.trans (law_initial hi).symm)
  obtain ⟨hq,h0⟩ := initial_coupling hr hT hi hl₀
  have hs : ∀ t ∈ Icc 0 T, ∀ᵐ γ ∂μ, Agree X t γ := by
    apply restart (P := fun s => ∀ᵐ γ ∂μ, Agree X s γ) hd h0
    intro a b ha hab hb hδ hag
    obtain ⟨A,L₀,hA,hrw⟩ := hraw a b ha hab hb hδ hag
    have hgr := growth_of_remainder hA (moment_nonneg μ (running X a)) hrw
    have h2 := running_memLp hk hr ha hab.le hb hl h0 hcurves hc hdom he
    have hlocal := local_agreement ha hab hb hr (mul_pos (by norm_num) hA) h2 hgr hcurves hag
    exact hlocal.mono fun _ hγ => hγ b ⟨hab.le, le_rfl⟩
  exact fun t ht => law_of_agreement hr ht (hl t ht) hq (hs t ht)

end ColdSheet.Three.Weak
