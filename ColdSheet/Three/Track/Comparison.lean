/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Barrier
import ColdSheet.Three.Track.Oscillation
import ColdSheet.Three.Before.Quadrature

/-! Time evolution of the errors in the two label derivatives. -/
noncomputable section
open Set Real
namespace ColdSheet.Three.Density.Track

variable {φ : Potential} {K : Field} {X Y : Sheet} {T S r δ : ℝ}
  {i : Fin 3} {l : ℕ} {D V B : ℝ → Field}

lemma continuous_model {L : ℝ → E → Mat} {I : Set ℝ}
    (hL : ContinuousOn (Function.uncurry L) (I ×ˢ univ))
    (hD : ContinuousOn (Function.uncurry D) (I ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun t => model i l (L t) (D t)) (I ×ˢ univ) := by
  have h : Continuous fun z : ℝ × E => waveCos i l z.2 :=
    Real.continuous_cos.comp (((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp continuous_snd).const_mul (freq l))
  exact hL.add (h.continuousOn.smul
    ((ContinuousLinearMap.smulRightL ℝ E E (EuclideanSpace.proj i)).continuous.comp_continuousOn hD))

lemma deriv_model {L : ℝ → E → Mat} {p y : E} {M : Mat} {v : E}
    (hL : HasDerivAt (fun t => L t p y) (M y) r)
    (hD : HasDerivAt (fun t => D t p) v r) (i : Fin 3) (l : ℕ) :
    HasDerivAt (fun t => model i l (L t) (D t) p y)
      (perturb i (waveCos i l p) M v y) r := by
  simp only [model,perturb_apply]
  exact hL.add (hD.const_smul (waveCos i l p * y i))

theorem compare_model (hφ : Datum φ) (hw : Datum (wave φ i δ l)) (hδ : 0 < δ) (hl : 0 < l)
    (hX : Classical K φ X (Ico 0 T)) (hY : Classical K (wave φ i δ l) Y (Ico 0 S))
    (hr : r ∈ Ico 0 S) (hrt : r < T)
    (hc : ContinuousOn (Function.uncurry D) (Ico 0 T ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry V) (Ico 0 T ×ˢ univ))
    (hp : ∀ s ∈ Ico 0 T, Periodic3 (D s))
    (hinit : ∀ q, D 0 q = 0 ∧ V 0 q = (δ*(2*π)^2) • axes i)
    (hd : ∀ t ∈ Ioo 0 T, ∀ q, HasDerivAt (fun s => D s q) (V t q) t ∧
      HasDerivAt (fun s => V s q) (B t q) t)
    {u z : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 r)) (hz : ContinuousOn z (Icc 0 r))
    (hu₀ : 0 < u 0) (hz₀ : 0 ≤ z 0) (hdu : ∀ s ∈ Ioo 0 r, HasDerivAt u (z s) s)
    (hf : ∀ t ∈ Icc 0 r,
      (∀ s ∈ Icc 0 t, ∀ p, ‖A Y s p - model i l (A X s) (D s) p‖ ≤ u s) →
      ∀ s ∈ Ioo 0 t, ∀ p, ∃ w, HasDerivAt z w s ∧
        ‖accelDeriv K Y s p - model i l (accelDeriv K X s) (B s) p‖ ≤ w) :
    ∀ p, ‖A Y r p - model i l (A X r) (D r) p‖ ≤ u r ∧
      ‖DV Y r p - model i l (DV X r) (V r) p‖ ≤ z r := by
  have hx : Icc 0 r ×ˢ (univ : Set E) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono_left (Icc_subset_Ico_right hrt)
  have hy : Icc 0 r ×ˢ (univ : Set E) ⊆ Ico 0 S ×ˢ univ :=
    prod_mono_left (Icc_subset_Ico_right hr.2)
  refine enclose (x := fun s p => A Y s p - model i l (A X s) (D s) p)
    (v := fun s p => DV Y s p - model i l (DV X s) (V s) p)
    (f := fun s p => accelDeriv K Y s p - model i l (accelDeriv K X s) (B s) p) hr.1
    ((hY.1.continuous_A.mono hy).sub ((continuous_model hX.1.continuous_A hc).mono hx))
    ((hY.1.continuous_DV.mono hy).sub ((continuous_model hX.1.continuous_DV hv).mono hx))
    ?_ ?_ ?_ hu hz hu₀ hz₀ hdu hf
  · intro s hs p q he
    have hs' : s ∈ Ico 0 T := Icc_subset_Ico_right hrt hs
    have hpy : Periodic3 (A Y s) := (hY.1.2.1 s (Icc_subset_Ico_right hr.2 hs)).1.periodic_deriv
    have hpx : Periodic3 (A X s) := (hX.1.2.1 s hs').1.periodic_deriv
    dsimp only
    rw [hpy p q he,model_periodic (i := i) (l := l) hpx (hp s hs') p q he]
  · intro p
    constructor
    · apply sub_eq_zero.mpr
      apply ContinuousLinearMap.ext
      intro y
      rw [model,perturb_apply,(hinit p).1,smul_zero,add_zero,A,A,hY.1.1.1,hX.1.1.1]
    · rw [DV,DV,hY.1.1.2,hX.1.1.2,model,(hinit p).2,initial_model hφ hw hδ hl,sub_self]
  intro s hs p y
  have h₁ : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans hrt⟩
  have h₂ : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans hr.2⟩
  exact ⟨(hY.1.deriv_A h₂ p y).sub
      (deriv_model (hX.1.deriv_A h₁ p y) (hd s h₁ p).1 i l),
    (hY.1.deriv_DV h₂ p y).sub
      (deriv_model (hX.1.deriv_DV h₁ p y) (hd s h₁ p).2 i l)⟩

end ColdSheet.Three.Density.Track
