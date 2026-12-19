/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Shell

/-! Both endpoints, including a contact entering at the initial time. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ φ : Potential} {X Y : Sheet} {w : Window}
  {U : ℝ → Field} {f : ℝ → ℝ} {t ε b B B' L d R τ M C β : ℝ} {p q : E}

theorem edge_shift (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β M : ℝ, 0 < β → 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ (w : Window) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (t ε b B B' : ℝ),
      w.τ = τ → 0 ≤ w.start → w.cStar ≤ δ → w.η ≤ δ → w.C₀*w.h ≤ δ →
      0 < w.h → w.h ≤ 1 → β ≤ w.aMin → ε ∈ Ioo (0:ℝ) (1/4) →
      LinearData K χ X Y U w f t ε b B B' → ∀ q : E, ∀ d ∈ Ioc (0:ℝ) 1,
      (∫ z, edgeTerm χ ε Y w t f q d M z ∂winMeasure w t) ≤
        C * (weightSup w t f ^ (1-w.aMax) * d ^ w.α t) := by
  obtain ⟨δ₁,hδ₁,hstart⟩ := edge_start_scale hτ hc hi
  obtain ⟨δ₂,hδ₂,hmass⟩ := edge_mass hτ hc hi
  obtain ⟨A,hA,hbump⟩ := bump_bound hχ
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro β M hβ hM
  obtain ⟨H,hH,hh⟩ := hstart M hM
  obtain ⟨D,hD,hm⟩ := hmass M hM
  obtain ⟨P,hP,hint⟩ := endpoint_integral (K := K) (χ := χ) (X := X) hβ
  let L := max H (max 1 (2*M))
  have hL : 0 < L := lt_max_of_lt_left hH
  refine ⟨2*L*D*A*P,by positivity,?_⟩
  intro w Y U f t ε b B B' hw hs hstar hη hsm hwpos hlen hb hε h q d hd
  have hy := h.2.2.2.2.1
  have ha := hβ.trans_le (hb.trans (hy.2.2.2.2.2.2 t (right_mem_Icc.mpr hy.1.1)).1.1)
  have hgi := edge_integrable hχ hε h q d M
  refine hint w Y U f t ε b B B' hlen hb h q d (2*L*D*A) _ hd.1 (by positivity) hgi ?_ ?_
  · intro z hz
    by_cases he : z ∈ edgeRegion w t q d M
    · rw [edgeTerm,indicator_of_mem he,hz,Real.zero_rpow ha.ne',mul_zero]
    exact indicator_of_notMem he _
  intro r hr S hS hdist
  obtain ⟨hη₁,hη₂⟩ := le_min_iff.mp hη
  have h₁ := hh w Y t hw hs (le_min_iff.mp hstar).1 hη₁ hwpos hy q r ε d hε.1 hd.1
  have h₂ := hm w Y t hw hη₂ (le_min_iff.mp hsm).2 hlen hy q r hr ε d hε.1 hd.1
  exact edge_shell h hr.1 hε.1 hd.1 hM (le_max_left _ _)
    ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    hD.le hA.le hgi (hbump ε hε.1) h₁ h₂ S hS hdist

end ColdSheet.Three.Geometry
