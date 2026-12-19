/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Maximal.Comparison

noncomputable section
open MeasureTheory Filter Set Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def FarWindowTwo (K : Field) (X : Sheet) (T : ℝ) : Prop :=
  ∀ g : Curve, ∀ M : ℝ, 0 < M → (∀ᵐ s ∂volume.restrict (Icc 0 T),
    spatial (g s) ≤ ENNReal.ofReal M • spatial (law X s)) →
  ∀ μ : Measure Trajectory, IsProbabilityMeasure μ →
    (∀ s ∈ Icc 0 T, μ.map (phase s) = g s) →
    (∀ᵐ γ ∂μ, IntegralCurve K g T γ) → μ.map label = dq →
  ∃ δ : ℝ, 0 < δ ∧ ∀ a b, 0 ≤ a → a < b → b ≤ T → b-a ≤ δ →
    (∀ᵐ γ ∂μ, Agree X a γ) →
    ∃ A L₀ : ℝ, 0 < A ∧ ∀ L : ℝ, L₀ ≤ L → ∀ t ∈ Icc a b,
      MemLp (running X a t) 2 μ →
      eLpNorm' (farPeak K X μ (exp (-12*L)) a t) 2 μ ≤
        ENNReal.ofReal (A * mainCost (fun _ => moment μ (running X a) 2) a L t)

theorem far_window_two {Γ φ : Potential} {K : Field} {X : Sheet} {T D : ℝ}
    (hg : IsGreen Γ K) (he : Extension K φ X T) (hT : 0 < T) (hD : 0 < D)
    (hb : BallCount X (Icc 0 T) D) (hrow : RowEstimate K X T)
    (hobs : ∃ P L₁ : ℝ, 0 < P ∧ ∀ L : ℝ, L₁ ≤ L →
      ∀ r : ℝ, exp (-12*L) ≤ r → ∀ p : E,
      (∫ s in Icc 0 T, ‖∫ q, hard K r (X.x s p-X.x s q) ∂dq‖) ≤ P * (L*log L)) :
    FarWindowTwo K X T := by
  intro g M hM hd μ hμ hl hc hq
  have hr := he.2.1.2.1
  obtain ⟨χ,hχ⟩ := Kernel.mollifier_exists
  obtain ⟨P,L₁,hP,ho⟩ := hobs
  obtain ⟨δ,hδ,hw⟩ := hrow g M hM hd μ hμ hl hc hq
  obtain ⟨B,_,hp⟩ := peak_remainder hg hr he.2.1.2.2.2 hq hc
  obtain ⟨C,_,hu⟩ := source_total hg hχ hr hT hD hb hq hc
  obtain ⟨S,L₂,_,hs⟩ := sample_estimate hg hχ hr hT hD hb hq
  refine ⟨δ,hδ,?_⟩
  intro a b ha hab hb' hlen hag
  obtain ⟨A,L₀,_,hh⟩ := hw a b ha hab hb' hlen hag
  let F := farCoefficient (ENNReal.ofReal P) (ENNReal.ofReal A) (ENNReal.ofReal B)
    (ENNReal.ofReal C) (ENNReal.ofReal S)
  have hF : F ≠ ∞ := by unfold F farCoefficient; finiteness
  have hF' : F ≤ ENNReal.ofReal (F.toReal+1) :=
    (ENNReal.ofReal_toReal hF).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  refine ⟨F.toReal+1,max (max L₀ L₁) (max L₂ (exp 1)),by positivity,?_⟩
  intro L hL t ht h₂
  obtain ⟨⟨h₀,h₁⟩,h₂',h₃⟩ := (show (L₀ ≤ L ∧ L₁ ≤ L) ∧ L₂ ≤ L ∧ exp 1 ≤ L by
    simpa only [max_le_iff] using hL)
  have htT := ht.2.trans hb'
  have hκ := floor_small ((one_le_exp_iff.mpr zero_le_one).trans h₃)
  have h := far_two hr ha ht.1 htT h₃ h₂ (hh L h₀ t ht)
    (hp a t L ha ht.1 htT hag) (signed_split hg hr ha ht.1 htT hq hc hag hP.le (ho L h₁))
    (hu a t L ha ht.1 htT hκ hag) (hs L h₂' a t ha ht.1 htT)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ F.toReal+1)]
  exact h.trans (mul_le_mul_left hF' _)

end ColdSheet.Three.Weak
