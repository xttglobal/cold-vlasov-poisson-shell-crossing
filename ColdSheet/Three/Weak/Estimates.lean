/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.PairTime

/-! # Reduction to one scalar path estimate and one linear estimate

The absolute terms need only a uniform row bound at each *fixed* radius.
The signed term uses displacements and derivatives of the reference field.
Its hypothesis no longer involves a competitor density, force, or equation. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

/-- The positive row, before using the common initial labels and spatial domination. -/
def RowEstimate (K : Field) (X : Sheet) (T : ℝ) : Prop :=
  ∀ g : Curve, ∀ M : ℝ, 0 < M → (∀ᵐ s ∂volume.restrict (Icc 0 T),
    spatial (g s) ≤ ENNReal.ofReal M • spatial (law X s)) →
  ∀ μ : Measure Trajectory, IsProbabilityMeasure μ →
    (∀ s ∈ Icc 0 T, μ.map (phase s) = g s) →
    (∀ᵐ γ ∂μ, IntegralCurve K g T γ) → μ.map label = dq →
  ∃ δ : ℝ, 0 < δ ∧ ∀ a b, 0 ≤ a → a < b → b ≤ T → b-a ≤ δ →
    (∀ᵐ γ ∂μ, Agree X a γ) →
    ∃ A L₀ : ℝ, 0 < A ∧ ∀ L : ℝ, L₀ ≤ L → ∀ t ∈ Icc a b, RowBound X μ T a t L A

/-- The signed primitive. The two paths use their own cut-offs and the
derivative is evaluated at the reference separation in both terms. -/
def SignedEstimate (K : Field) (X : Sheet) (T : ℝ) : Prop :=
  ∃ δ A L₀ : ℝ, 0 < δ ∧ 0 < A ∧
  ∀ μ : Measure Trajectory, IsProbabilityMeasure μ → μ.map label = dq →
  ∀ a t, 0 ≤ a → a ≤ t → t ≤ T → t-a ≤ δ →
    (∀ᵐ γ ∂μ, Agree X a γ ∧ ∀ s ∈ Icc 0 T, HasDerivWithinAt (pos γ) (vel γ s) (Icc 0 T) s) →
    MemLp (running X a t) 2 μ →
    ∀ L : ℝ, L₀ ≤ L →
      eLpNorm' (signedPeak K X μ T a t L) (1 + 1 / log L) μ ≤
        ENNReal.ofReal A * ENNReal.ofReal (mainCost (moment μ (running X a)) a L t)

variable {K : Field} {Γ : Potential} {g : Curve} {X : Sheet} {T a t L A B C : ℝ}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

private theorem compare_norm (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (hL : exp 1 ≤ L)
    (h2 : MemLp (running X a t) 2 μ)
    (hrow : RowBound X μ T a t L A)
    (hpeak : ∀ᵐ γ ∂μ,
      farPeak K X μ (exp (-12*L)) a t γ ≤ signedPeak K X μ T a t L γ +
        ENNReal.ofReal B * pairTotal μ (budget X T a t L) (radius X a t L) γ)
    (hsigned : eLpNorm' (signedPeak K X μ T a t L) (1 + 1 / log L) μ ≤
        ENNReal.ofReal C * ENNReal.ofReal (mainCost (moment μ (running X a)) a L t)) :
    eLpNorm' (farPeak K X μ (exp (-12*L)) a t) (1 + 1 / log L) μ ≤
      (ENNReal.ofReal C + ENNReal.ofReal B * (transferCost * ENNReal.ofReal A)) *
        ENNReal.ofReal (mainCost (moment μ (running X a)) a L t) := by
  have hbudget := budget_norm (ha.trans (hat.trans ht)) hr ha hat ht hL h2 hrow
  have hf := measurable_farPeak (μ := μ) hg (exp_pos (-12*L)) hr.2.2.2 ha hat ht
  have hw := measurable_pairTotal (μ := μ) hr ha hat ht L
  have hm := (exponent_range hL).1
  have h := norm_split hm hf (hw.const_mul (ENNReal.ofReal B)) hpeak
  rw [norm_const_mul (zero_lt_one.trans_le hm) hw] at h
  rw [add_mul,mul_assoc (ENNReal.ofReal B)]
  exact h.trans (add_le_add hsigned (mul_le_mul_right hbudget _))

theorem far_of_estimates {φ D} (hg : IsGreen Γ K) (he : Extension K φ X T)
    (hT : 0 < T) (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D)
    (hrow : RowEstimate K X T) (hsigned : SignedEstimate K X T) :
    FarEstimate K φ X T := by
  intro g _hw h0 M hM hd μ hμ hl hcurves hq
  have hr := he.2.1.2.1
  have hen := reference_energy hg hr (smallForce_finite hr hT hD hc)
  have hl₀ := (hl 0 ⟨le_rfl,hT.le⟩).trans (h0.trans (law_initial he.2.1.1).symm)
  have hag0 := (initial_coupling hr hT.le he.2.1.1 hl₀).2
  obtain ⟨δ,hδ,ha₀⟩ := hrow g M hM hd μ hμ hl hcurves hq
  obtain ⟨ε,C,L₁,hε,hC,hs⟩ := hsigned
  obtain ⟨B,_,hp⟩ := peak_remainder hg hr he.2.1.2.2.2 hq hcurves
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro a b ha hab hb hlen hag
  obtain ⟨A,L₀,_,hh⟩ := ha₀ a b ha hab hb (hlen.trans (min_le_left _ _)) hag
  let E := ENNReal.ofReal C + ENNReal.ofReal B * (transferCost * ENNReal.ofReal A)
  have hE : E ≠ ∞ := by unfold E transferCost; finiteness
  have hE' : E ≤ ENNReal.ofReal (E.toReal+1) :=
    (ENNReal.ofReal_toReal hE).symm.le.trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right zero_le_one))
  refine ⟨E.toReal+1,max L₀ (max L₁ (exp 1)),by positivity,?_⟩
  intro L hL t ht
  have hle := (le_max_right _ _).trans hL
  have htT := ht.2.trans hb
  have h₂ := running_memLp hg.measurable hr ha ht.1 htT hl hag0 hcurves ENNReal.ofReal_ne_top hd hen
  have htε := (sub_le_sub ht.2 (le_refl a)).trans (hlen.trans (min_le_right _ _))
  have hs' := hs μ hμ hq a t ha ht.1 htT htε ((hag.and hcurves).mono
    (fun _ h => ⟨h.1, fun _ hu => (h.2.2 _ hu).1⟩)) h₂ L ((le_max_left _ _).trans hle)
  have h := compare_norm hg hr ha ht.1 htT ((le_max_right _ _).trans hle)
    h₂ (hh L ((le_max_left _ _).trans hL) t ht) (hp a t L ha ht.1 htT hag) hs'
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ E.toReal + 1)]
  exact h.trans (mul_le_mul_left hE' _)

end ColdSheet.Three.Weak
