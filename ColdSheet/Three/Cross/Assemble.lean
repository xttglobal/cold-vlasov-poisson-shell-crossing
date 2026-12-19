/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Partition
import ColdSheet.Three.Cross.Direct
import ColdSheet.Three.Cross.Speed
import ColdSheet.Three.Cross.Sum
import ColdSheet.Three.Cross.Tail
import ColdSheet.Three.Edge.Result
import ColdSheet.Three.Edge.Speed
import ColdSheet.Three.Paired.Result
import ColdSheet.Three.Geometry.LinearEstimate

noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

lemma charge_tail {Z Q S J L W A D E P B B' : ℝ}
    (hB : 0 ≤ B) (hB' : 0 ≤ B') (hP : 0 ≤ P) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hJ : 0 ≤ J) (hQ : Q ≤ E*W) (hS : S ≤ D*L)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hA : 0 ≤ A) (h : L ≤ 256*J)
    (hz : Z ≤ P*B*Q + P*(B+B')*S) :
    Z ≤ (P*E+A+256*P*D)*B*W + (P*E+A+256*P*D)*(B+B')*J := by
  have hw := mul_le_mul_of_nonneg_left hQ (mul_nonneg hP hB)
  have hs := mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left h hD))
    (mul_nonneg hP (add_nonneg hB hB'))
  have hw' := mul_nonneg (mul_nonneg (show 0 ≤ A+256*P*D by positivity) hB) hW
  have hs' := mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hP hE) hA) (add_nonneg hB hB')) hJ
  linarith only [hz,hw,hs,hw',hs']

lemma charge_near {Z C A B B' W L J : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hC : A ≤ C) (hz : Z ≤ C*B*W + C*(B+B')*J + A*B*L) :
    Z ≤ C*B*(W+L) + C*(B+B')*J := by
  linarith only [hz,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hB) hL]

theorem shift_all {Γ χ φ : Potential} {K : Field} {X : Sheet} {τ : ℝ}
    (hg : IsGreen Γ K) (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) (hp : PairedEstimate K χ X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β H : ℝ, 0 < β → 0 < H → ∃ C : ℝ, 0 < C ∧
    ∀ (w : Window) (ε : ℝ), w.τ = τ → 0 ≤ w.start → w.cStar ≤ δ → w.η ≤ δ →
      w.C₀*w.h ≤ δ → 0 < w.h → w.h ≤ 1 → β ≤ w.aMin → w.aMax ≤ 1/4 →
      w.BStar ≤ H → ε ∈ Ioo (0:ℝ) (1/4) → ShiftEstimate K χ X w ε C := by
  obtain ⟨δ₁,L,M,h₁,hL,hM,hpair⟩ := hp
  obtain ⟨δ₂,A,h₂,hA,hcomp⟩ := complement_estimate hχ hτ hc hi (direct_shift hχ hτ hc hi) hL
  obtain ⟨δ₃,h₃,hvel⟩ := speed_bound hg hχ hτ hc hi
  obtain ⟨δ₄,D,h₄,hD,hsum⟩ := speed_sum hχ hτ hc hi
  obtain ⟨δ₅,h₅,hwt⟩ := speedWeight_bound hχ hτ hc hi
  obtain ⟨δ₆,h₆,hedge⟩ := edge_shift hχ hτ hc hi
  obtain ⟨V,hV,hv⟩ := hvel M hM
  let δ := min (min δ₁ δ₂) (min (min δ₃ δ₄) (min δ₅ δ₆))
  have parts {x : ℝ} (h : x ≤ δ) :
      x ≤ δ₁ ∧ x ≤ δ₂ ∧ x ≤ δ₃ ∧ x ≤ δ₄ ∧ x ≤ δ₅ ∧ x ≤ δ₆ := by
    simp only [δ,le_min_iff] at h
    exact ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2⟩
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro β H hβ hH
  obtain ⟨P,hP,hp⟩ := hpair H 4 V hH (by norm_num) hV
  obtain ⟨E₁,hE₁,he₁⟩ := hedge β M hβ hM
  obtain ⟨E₂,hE₂,he₂⟩ := hwt β hβ
  let C := P*(E₁+E₁+E₂)+A+256*P*D
  have hC : 0 < C := by unfold C; positivity
  have hAC : A ≤ C := by
    exact le_trans (le_add_of_nonneg_left (by positivity : 0 ≤ P*(E₁+E₁+E₂)))
      (le_add_of_nonneg_right (by positivity))
  refine ⟨C,hC,?_⟩
  intro w ε hw hstart hstar hη hsm hh hlen hb ha hH' he Y U f t b B B' h p q
  dsimp only
  intro hd hfar
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := parts hη
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆⟩ := parts hsm
  have hB := h.2.2.1
  have hB' := h.2.2.2.1
  let d := td p q
  have hd1 : d ∈ Ioc (0:ℝ) 1 := ⟨hd,td_le_one _ _⟩
  have hΛ := (powerWeight_nonneg w t f hd.le).trans (weight_le_Λ w t f hd.le hd1.2)
  have hW : 0 ≤ weightSup w t f := Real.iSup_nonneg fun _ => abs_nonneg _
  have hJ : 0 ≤ ∫ r in Icc (4*d) 1, Λ w t f r * Real.sqrt (d/r) / r := by
    refine setIntegral_nonneg measurableSet_Icc fun r hr => ?_
    have hr₀ := (mul_pos (by norm_num) hd).le.trans hr.1
    have hrΛ := (powerWeight_nonneg w t f hr₀).trans (weight_le_Λ w t f hr₀ hr.2)
    exact div_nonneg (mul_nonneg hrΛ (Real.sqrt_nonneg _)) hr₀
  refine charge_near hB hΛ hAC (hcomp w Y U f t ε b B B' hw a₂ s₂ hlen ha he h p q hd _
    (by positivity) ?_)
  intro hsmall
  have hs := hv w Y U f t ε b B B' hw a₃ s₃ hlen ha (by linarith only [he.2]) h p d hd hfar ε
  have hr := contactRadius_pos hd he.1 hL
  have hf := hp w Y U f t ε b B B' hw a₁ s₁ hlen hH' he h p q hd hfar hs
    (speed_integrable hχ he h ha p hd1) (speedWeight_integrable hχ he h p hd)
    (contactCut p (contactRadius d ε L)) (contactCut_periodic _ _) (contactCut_cont _ _)
    (contactCut_range _ _) (fun u hu => by
      obtain ⟨hx,hy,hz⟩ := contactCut_active hd he.1 hL hu
      exact ⟨hx,hy,(show ε ≤ 4*ε by linarith only [he.1]).trans hz⟩) (contactCut_lip p hr)
  have hbound := he₁ w Y U f t ε b B B' hw hstart (parts hstar).2.2.2.2.2 a₆ s₆
    hh hlen hb he h
  have hew := he₂ w Y U f t ε b B B' hw a₅ s₅ hlen hb he h p d hd1
  have hq := add_le_add (add_le_add (hbound p d hd1) (hbound q d hd1)) hew
  rw [← add_mul,← add_mul] at hq
  exact charge_tail hB hB' hP.le (by positivity) hΛ hJ hq
    (hsum w Y U f t ε b B B' hw a₄ s₄ hlen ha he h p d hd1) hD.le
    (by positivity) hA.le (lambda_le_tail h hd hsmall) hf

end ColdSheet.Three.Geometry
