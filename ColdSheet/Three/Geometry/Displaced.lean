/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Shift

/-! # Reduction to displacing a single contact

The residual uses only the value at the first observation, and only
sources more than twice the observation separation away. The estimate
for everything else requires neither the interpolating equations nor
the mixed modulus. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {Γ χ φ : Potential} {X Y : Sheet} {U : ℝ → Field} {w : Window}
  {f : ℝ → ℝ} {τ t ε b B B' R β C : ℝ} {p q : E}

lemma contact_difference (hg : IsGreen Γ K) (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B')
    (hR : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (hR0 : 0 ≤ R) (hr : ∀ s ∈ w.interval t, ∀ u, ‖recover (A Y s u)‖ ≤ R)
    (hb : 0 < β) (hmin : β ≤ w.aMin) (hd : 0 < td p q)
    (hpr : ∀ v, (∫ z, profile β (td p q) χ ε Y v z ∂winMeasure w t) ≤ C*(1-Real.log (td p q))) :
    ‖bumpForce χ ε Y U w t f p - bumpForce χ ε Y U w t f q -
      shiftForce χ ε Y U w t f p q‖ ≤ 6*R*C * B * Λ w t f (td p q) := by
  have hB := h.2.2.1
  have hP := powerWeight_nonneg w t f hd.le
  let A := 3*R*B*powerWeight w t f (td p q)
  have hA : 0 ≤ A := by unfold A; positivity
  let g (v : E) := profile β (td p q) χ ε Y v
  have hi (v) := (force_split hg hχ hε h hR v).1
  have hj (v) : Integrable (g v) (winMeasure w t) := profile_integrable hχ hε hb h.2.2.2.2.1 v _
  unfold bumpForce shiftForce
  rw [← integral_sub (hi p) (hi q),← integral_sub
    (f := fun z => bumpTerm χ ε Y U f p z - bumpTerm χ ε Y U f q z)
    ((hi p).sub (hi q)) (shift_integrable hχ hε h hR p q)]
  have hsum : Integrable (fun z => g p z + g q z) (winMeasure w t) := (hj p).add (hj q)
  refine (norm_integral_le_of_norm_le (hsum.const_mul A) ?_).trans ?_
  · exact (win_ae w t).mono fun z hz => shift_error h hR0 hr hb hmin hd hz
  · rw [integral_const_mul,integral_add (hj p) (hj q)]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hpr p) (hpr q)) hA).trans_eq ?_
    unfold A Λ powerWeight
    ring

lemma subtract_contact {x y a b c d e f g : E} {R S T : ℝ}
    (hx : x = a + c - e) (hy : y = b + d - f)
    (hu : ‖a-b‖ ≤ R) (hv : ‖c-d‖ ≤ S) (hw : ‖e-f-g‖ ≤ T) :
    ‖x - y + g‖ ≤ R + S + T := by
  rw [hx,hy,show a+c-e-(b+d-f)+g = (a-b)+(c-d)-(e-f-g) by abel]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hu hv)) hw)

theorem displaced_estimate (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ Ioc (0:ℝ) 1, ∀ Q : ℝ, 0 ≤ Q → ∃ C : ℝ, 0 < C ∧
    ∀ (w : Window) (ε : ℝ), w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 →
      β ≤ w.aMin → w.BStar ≤ Q → ε ∈ Ioo (0:ℝ) (1/4) →
      ∀ Y U f t b B B', LinearData K χ X Y U w f t ε b B B' →
      ∀ p q, 0 < td p q →
      let V := linearForce (softened K χ ε) Y U w t f
      ‖V p - V q + shiftForce χ ε Y U w t f p q‖ ≤ C * B * Λ w t f (td p q) := by
  obtain ⟨δ₁,hδ₁,htan⟩ := tangent_estimate hg hχ hτ hc hi
  obtain ⟨δ₂,hδ₂,hprof⟩ := profile_bound hχ hτ hc hi
  obtain ⟨δ₃,R,hδ₃,hR,hrec⟩ := recover_uniform hτ hc hi
  refine ⟨min δ₁ (min δ₂ δ₃),by positivity,?_⟩
  intro β hb Q hQ
  obtain ⟨T,hT,ht⟩ := htan β hb Q hQ
  obtain ⟨C,hC,hp⟩ := hprof β hb.1
  refine ⟨T+R+6*R*C,by positivity,?_⟩
  intro w ε hw hη hsm hlen hmin hmax hε Y U f t b B B' h p q hd
  obtain ⟨hη₁,hη'⟩ := le_min_iff.mp hη
  obtain ⟨hsm₁,hsm'⟩ := le_min_iff.mp hsm
  obtain ⟨hsm₂,hsm₃⟩ := le_min_iff.mp hsm'
  have hy := h.2.2.2.2.1
  have hr := hrec w Y t hw hsm₃ hy
  have hj (s) (hs : s ∈ w.interval t) (u) := ((hr s hs).1 u).1
  have hr' (s) (hs : s ∈ w.interval t) (u) := ((hr s hs).1 u).2
  have hf (v) := (force_split hg hχ hε h hj v).2
  have hε' : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.le.trans (by norm_num)⟩
  have ht' := ht w ε hw hη₁ hsm₁ hlen hmin hmax hε' Y U f t b B B' h p q hd
  have hm := mean_estimate h hj hR.le hr' hlen p q
  have hp' := hp w Y t hw (le_min_iff.mp hη').1 hsm₂ hlen hy ε hε (td p q) ⟨hd,td_le_one _ _⟩
  have hb' := contact_difference hg hχ hε h hj hR.le hr' hb.1 hmin hd hp'
  exact (subtract_contact (hf p) (hf q) ht' hm hb').trans_eq (by ring)

end ColdSheet.Three.Geometry
