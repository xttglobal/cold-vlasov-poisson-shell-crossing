/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Maximal.Sample
import ColdSheet.Three.Maximal.RadiusTwo

noncomputable section
open MeasureTheory Filter Set Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def farCoefficient (P A B C D : ℝ≥0∞) := P + (2*D + C*(2*A)) + B*(2*A)

private theorem bound_peak {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {v u w f : α → ℝ≥0∞} {P A B C D ℓ : ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (hb : eLpNorm' w 2 ν ≤ 2*(A*ℓ)*eLpNorm' u 2 ν)
    (hs : eLpNorm' v 2 ν ≤ 2*(D*ℓ)*eLpNorm' u 2 ν)
    (h : ∀ᵐ x ∂ν, f x ≤ P*ℓ*u x + (v x + C*w x) + B*w x) :
    eLpNorm' f 2 ν ≤ farCoefficient P A B C D * (ℓ * eLpNorm' u 2 ν) := by
  let p := fun x => P*ℓ*u x
  let c := fun x => C*w x
  let b := fun x => B*w x
  have hm : Measurable p := hu.const_mul _
  have hc : Measurable c := hw.const_mul _
  have hf : Measurable b := hw.const_mul _
  have hadd {r s : α → ℝ≥0∞} (hr : Measurable r) (hs : Measurable s) :
      eLpNorm' (r+s) 2 ν ≤ eLpNorm' r 2 ν + eLpNorm' s 2 ν :=
    eLpNorm'_add_le hr.aestronglyMeasurable hs.aestronglyMeasurable (by norm_num)
  have hp : (0:ℝ) < 2 := by norm_num
  have h₁ : eLpNorm' f 2 ν ≤ eLpNorm' (p+(v+c)+b) 2 ν :=
    eLpNorm'_mono_enorm_ae hp.le h
  have h₂ : eLpNorm' f 2 ν ≤ eLpNorm' p 2 ν +
      (eLpNorm' v 2 ν + eLpNorm' c 2 ν) + eLpNorm' b 2 ν :=
    h₁.trans ((hadd (hm.add (hv.add hc)) hf).trans
      (add_le_add ((hadd hm (hv.add hc)).trans (add_le_add le_rfl (hadd hv hc))) le_rfl))
  unfold p c b at h₂
  rw [norm_const_mul hp hu,norm_const_mul hp hw,norm_const_mul hp hw] at h₂
  refine (h₂.trans (add_le_add (add_le_add le_rfl (add_le_add hs
    (mul_le_mul_right hb C))) (mul_le_mul_right hb B))).trans_eq ?_
  simp only [farCoefficient,add_mul,mul_assoc]

variable {K : Field} {χ Γ : Potential} {X : Sheet} {g : Curve}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ] {T a t L A B C D P : ℝ}

theorem far_two (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ T) (hL : exp 1 ≤ L) (h₂ : MemLp (running X a t) 2 μ)
    (hrow : RowBound X μ T a t L A)
    (hpeak : ∀ᵐ γ ∂μ, farPeak K X μ (exp (-12*L)) a t γ ≤ signedPeak K X μ T a t L γ +
      ENNReal.ofReal B * pairTotal μ (budget X T a t L) (radius X a t L) γ)
    (hsigned : ∀ᵐ γ ∂μ, signedPeak K X μ T a t L γ ≤
      ENNReal.ofReal P * ENNReal.ofReal (L*log L) * ‖radius X a t L γ‖ₑ +
        ∫⁻ s in Icc a t, ‖sourceField K X μ T a t L s γ‖ₑ)
    (hsource : ∀ γ, (∫⁻ s in Icc a t, ‖sourceField K X μ T a t L s γ‖ₑ) ≤
       sampled K χ X μ T a t L γ +
         ENNReal.ofReal C * pairTotal μ (budget X T a t L) (radius X a t L) γ)
    (hsample : Measurable (sampled K χ X μ T a t L) ∧
      eLpNorm' (sampled K χ X μ T a t L) 2 μ ≤
        2 * (ENNReal.ofReal D * ENNReal.ofReal (L*log L)) * eLpNorm' (radius X a t L) 2 μ) :
    eLpNorm' (farPeak K X μ (exp (-12*L)) a t) 2 μ ≤
      farCoefficient (ENNReal.ofReal P) (ENNReal.ofReal A) (ENNReal.ofReal B)
        (ENNReal.ofReal C) (ENNReal.ofReal D) *
      ENNReal.ofReal (mainCost (fun _ => moment μ (running X a) 2) a L t) := by
  let u := fun γ => ‖radius X a t L γ‖ₑ
  have hu : Measurable u := (measurable_radius hr.2.2.2 ha hat ht L).enorm
  have he : eLpNorm' (radius X a t L) 2 μ = eLpNorm' u 2 μ :=
    eLpNorm'_congr_enorm_ae (Eventually.of_forall fun _ => rfl)
  have hw := measurable_pairTotal (μ := μ) hr ha hat ht L
  have hb := budget_norm_two (ha.trans (hat.trans ht)) hr ha hat ht hrow
  have hd := radius_norm_two hr.2.2.2 ha hat ht h₂ hL
  have hs := hsample.2
  rw [he] at hb hs hd
  refine le_trans ?_ (mul_le_mul_right hd _)
  refine bound_peak hu hsample.1 hw hb hs ?_
  filter_upwards [hpeak,hsigned] with γ hγ hγ'
  exact hγ.trans (add_le_add (hγ'.trans (add_le_add le_rfl (hsource γ))) le_rfl)

end ColdSheet.Three.Weak
