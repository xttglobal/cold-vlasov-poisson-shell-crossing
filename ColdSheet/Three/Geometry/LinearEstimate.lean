/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Displaced

/-! # The outstanding estimate in Section 6
Only displacement of the mollifier in a signed integral over distant
labels is left. The contact coefficient and both velocity increments in
this integral are evaluated at the first observation and the source.
-/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {Γ χ φ : Potential} {X : Sheet} {τ : ℝ}

/-- Hypothesis: §6.3. Compare the two mollifier contacts in time, including
contacts entering the integration interval at its left endpoint. -/
def ShiftEstimate (K : Field) (χ : Potential) (X : Sheet) (w : Window) (ε C : ℝ) : Prop :=
  ∀ Y U f t b B B', LinearData K χ X Y U w f t ε b B B' →
    ∀ p q, let d := td p q
           0 < d → b ≤ d ^ (1 - w.α t) →
           ‖shiftForce χ ε Y U w t f p q‖ ≤
             C * B * (weightSup w t f ^ (1 - w.aMax) * d ^ w.α t + Λ w t f d) +
             C * (B+B') * ∫ r in Icc (4*d) 1, Λ w t f r * Real.sqrt (d/r) / r

lemma add_budget {z y : E} {C D B B' W L J : ℝ} (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hB' : 0 ≤ B') (hW : 0 ≤ W) (hJ : 0 ≤ J)
    (hz : ‖z+y‖ ≤ D * B * L)
    (hy : ‖y‖ ≤ C * B * (W+L) + C * (B+B') * J) :
    ‖z‖ ≤ (C+D) * B * (W+L) + (C+D) * (B+B') * J := by
  have hh := norm_sub_le (z+y) y
  rw [add_sub_cancel_right] at hh
  refine (hh.trans (add_le_add hz hy)).trans ?_
  have ha := mul_nonneg (mul_nonneg hD hB) hW
  have hb := mul_nonneg (mul_nonneg hD (add_nonneg hB hB')) hJ
  linarith only [ha,hb]

/-- Proposition 6 with its one remaining geometric estimate explicit. -/
theorem linearEstimate (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ Ioc (0:ℝ) 1, ∀ Q : ℝ, 0 ≤ Q → ∃ D : ℝ, 0 < D ∧
    ∀ (w : Window) (ε C : ℝ), w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 →
      β ≤ w.aMin → w.BStar ≤ Q → ε ∈ Ioo (0:ℝ) (1/4) →
      ShiftEstimate K χ X w ε C → LinearEstimate K χ X w ε (C+D) := by
  obtain ⟨δ,hδ,hest⟩ := displaced_estimate hg hχ hτ hc hi
  refine ⟨δ,hδ,?_⟩
  intro β hb Q hQ
  obtain ⟨D,hD,h⟩ := hest β hb Q hQ
  refine ⟨D,hD,?_⟩
  intro w ε C hw hη hsm hlen hmin hmax hε hshift Y U f t b B B' hdata p q
  dsimp only
  intro hd hfar
  have hw₀ : 0 ≤ weightSup w t f := Real.iSup_nonneg fun _ => abs_nonneg _
  refine add_budget hD.le hdata.2.2.1 hdata.2.2.2.1 (by positivity) ?_
    (h w ε hw hη hsm hlen hmin hmax hε Y U f t b B B' hdata p q hd)
    (hshift Y U f t b B B' hdata p q hd hfar)
  refine setIntegral_nonneg measurableSet_Icc ?_
  intro r hr
  have hr₀ := (mul_pos (by norm_num) hd).le.trans hr.1
  have hΛ := (powerWeight_nonneg w t f hr₀).trans (weight_le_Λ w t f hr₀ hr.2)
  exact div_nonneg (mul_nonneg hΛ (Real.sqrt_nonneg _)) hr₀

end ColdSheet.Three.Geometry
