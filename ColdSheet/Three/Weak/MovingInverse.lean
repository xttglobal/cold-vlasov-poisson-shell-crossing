/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.CellInverse
import ColdSheet.Three.Geometry.LinearBound

/-! # The strip inverse with a moving observation point

The fixed observation inverse in Geometry.CellInverse chooses the axis
from one occupied point. Keep the same axis but measure the gap at the
two moving positions before applying the linear inverse. -/
noncomputable section
open Set
namespace ColdSheet.Three.Weak
open Geometry
variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

theorem moving_inverse (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ γ B D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ 0 < B ∧ 0 < D ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      MapClass X Y w t → ∀ q ∈ cube, ∀ r ∈ Ioc (0:ℝ) 1, ∀ ρ, ρ ≤ δ*r →
      ∀ s₀ ∈ w.interval t, ∀ p₀, td (Y.x s₀ p₀) (Y.x s₀ q) ≤ ρ →
      r/2 ≤ td p₀ q → ‖p₀-q‖ ≤ r →
      ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ B ∧ ∀ s ∈ w.interval t, ∀ u ∈ w.interval t, ∀ p p',
        ‖p-p₀‖ ≤ γ*r → ‖p'-p₀‖ ≤ γ*r → ‖p-q‖ ≤ r → ‖p'-q‖ ≤ r →
        td (Y.x s p) (Y.x s q) ≤ ρ → td (Y.x u p') (Y.x u q) ≤ ρ →
        ∀ (Q Q' : E) (b : ℝ), td (Y.x s p) Q ≤ b → td (Y.x u p') Q' ≤ b →
        |ℓ (p-p')| ≤ b → ‖p-p'‖ + |(s-u)*r| ≤
          D*(b + ‖(Q-Y.x s q)-(Q'-Y.x u q)‖) := by
  obtain ⟨c,hc0,htest⟩ := uniform_test hτ hc hi
  obtain ⟨M,hM,hx,hv⟩ := endpoint_lipschitz hτ hc hi
  obtain ⟨α,hα,hA⟩ := uniform_cont_A hτ hi (by positivity : 0 < c/4)
  obtain ⟨B,hB,haxis⟩ := axis_bound hτ hi
  let δ := min (c/4) (1/8)
  let γ := min α (δ/M)
  have hδ₀ : 0 < δ := by unfold δ; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  have hδ : δ ≤ c/4 := min_le_left _ _
  have hδ' : δ ≤ 1/8 := min_le_right _ _
  have hMγ : M * γ ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_right _ _)
  refine ⟨δ,γ,B,6/c,hδ₀,hδ'.trans (by norm_num),hγ,hB,by positivity,?_⟩
  intro w Y t hw hη hsm hy q hq r hr ρ hρ s₀ hs₀ p₀ h₀ hd hp₀
  obtain ⟨z,hz,ht,hzq,hzr,hm⟩ :=
    initial_chord hτ hc hi hw hy hsm hδ₀ hδ hc0 hq hr.1 hr.2 hρ hs₀ h₀ hd hp₀
  let W := chord (X.v τ) z
  have hW : r • W = X.v τ p₀ - X.v τ q := by
    have hh := chord_mul hi.2.2.2.1 (endpoint_continuous hτ hi).2 z
    rwa [ht,hzq,hzr] at hh
  have hb := haxis z hz
  have hl := htest z hz hm
  rw [ht] at hb hl
  refine ⟨axis (A X τ p₀) W,hb,?_⟩
  intro s hs u hu p p' hp hp' hpq hpq' he he' Q Q' b hQ hQ' hℓ
  have hdist := gap_difference hτ hc hi hw hy hsm hs hu hδ₀ hδ' hM (hMγ.trans hδ') hγ hr.2
    hx hp hp' hpq hpq' he he'
  have hr' := hρ.trans (mul_le_of_le_one_right hδ₀.le hr.2)
  have hsmall := hdist.trans (by linarith only [hr',hδ'] : 2*ρ ≤ 1/2)
  have hdiff : ‖Geometry.gap Y s p q - Geometry.gap Y u p' q‖ ≤
      2*(b + ‖(Q-Y.x s q)-(Q'-Y.x u q)‖) := by
    rw [← td_norm_sub _ _ hsmall]
    refine (td_triangle _ (Q-Y.x s q) _).trans ?_
    have hh := td_triangle (Q-Y.x s q) (Q'-Y.x u q) (Geometry.gap Y u p' q)
    refine (add_le_add le_rfl hh).trans ?_
    rw [Geometry.gap,Geometry.gap,td_sub_right,td_comm (Q'-Y.x u q),td_sub_right]
    have hu' := td_le_norm_sub (Q-Y.x s q) (Q'-Y.x u q)
    linarith only [hQ,hQ',hu',norm_nonneg ((Q-Y.x s q)-(Q'-Y.x u q))]
  exact combine_errors hc0 (hl (p-p') ((s-u)*r))
    (spatial_error hτ hc hi hw hy hsm hs hδ hγ hr.2
      (fun x y hxy => hA x y (hxy.trans (min_le_left _ _))) hp hp')
    (temporal_error hτ hc hi hw hy hη hs hu hδ₀ hδ hM (hMγ.trans hδ) hr.1 hv hW hp' hpq')
    hdiff (hℓ.trans (le_add_of_nonneg_right (norm_nonneg _)))

end ColdSheet.Three.Weak
