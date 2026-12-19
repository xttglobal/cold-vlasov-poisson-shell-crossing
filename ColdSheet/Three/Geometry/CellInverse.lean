/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Cell

/-! # Uniform strip estimate for the actual family of maps -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window}
  {τ t s u δ γ r ρ M c : ℝ} {p p' p₀ q : E}

lemma combine_errors {L : Mat} {W a₁ a₂ a₃ v : E} {a : ℝ} (hc : 0 < c)
    (htest : c * (‖v‖ + |a|) ≤ test L W v a)
    (h₁ : ‖a₁ - a₂ - L v‖ ≤ c/2 * ‖v‖)
    (h₂ : ‖a₂ - a₃ - a • W‖ ≤ c/2 * |a|)
    (h₃ : ‖a₁ - a₃‖ ≤ 2*ρ) (h₄ : |axis L W v| ≤ ρ) :
    ‖v‖ + |a| ≤ 6/c * ρ := by
  have h₅ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [show a₁ - a₂ - L v + (a₂ - a₃ - a • W) =
    (a₁-a₃) - (L v + a • W) by abel, norm_sub_rev] at h₅
  have hh := norm_sub_norm_le (L v + a • W) (a₁-a₃)
  unfold test at htest
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [hh,h₅,htest,h₃,h₄]

lemma initial_chord (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hw : w.τ = τ) (hy : MapClass X Y w t) (hsm : w.C₀ * w.h ≤ δ)
    (hδ₀ : 0 < δ) (hδ : δ ≤ c/4) (hc0 : 0 < c)
    (hq : q ∈ cube) (hr : 0 < r) (hr1 : r ≤ 1) (hρ : ρ ≤ δ*r)
    (hs : s ∈ w.interval t) (h₀ : td (Y.x s p₀) (Y.x s q) ≤ ρ)
    (hd : r/2 ≤ td p₀ q) (hp₀ : ‖p₀-q‖ ≤ r) :
    ∃ z ∈ chords, tip z = p₀ ∧ z.1 = q ∧ z.2.1 = r ∧ miss (X.x τ) z ≤ c := by
  obtain ⟨v,hz,ht⟩ := chord_at hq hr hr1 hd hp₀
  have hh := (gap_close hτ hc hi hw hy hsm hs p₀ q).trans (mul_le_mul_of_nonneg_left hp₀ hδ₀.le)
  have hm := td_gap_change hh
  refine ⟨(q,r,v),hz,ht,rfl,rfl,
    miss_le hi.2.2.1 (endpoint_continuous hτ hi).1 hc0.le hr hr1 ?_⟩
  rw [ht]
  exact hm.trans ((add_le_add (h₀.trans hρ) le_rfl).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hδ,hc0]) hr.le))

/-- The cell bound uses a single scalar coordinate for every pair of observations. -/
theorem cell_inverse (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ γ B D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < γ ∧ 0 < B ∧ 0 < D ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      MapClass X Y w t → ∀ q ∈ cube, ∀ r ∈ Ioc (0:ℝ) 1, ∀ ρ, ρ ≤ δ*r →
      ∀ s₀ ∈ w.interval t, ∀ p₀, td (Y.x s₀ p₀) (Y.x s₀ q) ≤ ρ →
      r/2 ≤ td p₀ q → ‖p₀-q‖ ≤ r →
      ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ B ∧ ∀ s ∈ w.interval t, ∀ u ∈ w.interval t, ∀ p p',
        ‖p-p₀‖ ≤ γ*r → ‖p'-p₀‖ ≤ γ*r → ‖p-q‖ ≤ r → ‖p'-q‖ ≤ r →
        td (Y.x s p) (Y.x s q) ≤ ρ → td (Y.x u p') (Y.x u q) ≤ ρ →
        |ℓ (p-p')| ≤ ρ → ‖p-p'‖ + |(s-u)*r| ≤ D*ρ := by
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
  intro s hs u hu p p' hp hp' hpq hpq' he he' hℓ
  exact combine_errors hc0 (hl (p-p') ((s-u)*r))
    (spatial_error hτ hc hi hw hy hsm hs hδ hγ hr.2
      (fun x y hxy => hA x y (hxy.trans (min_le_left _ _))) hp hp')
    (temporal_error hτ hc hi hw hy hη hs hu hδ₀ hδ hM (hMγ.trans hδ) hr.1 hv hW hp' hpq')
    (gap_difference hτ hc hi hw hy hsm hs hu hδ₀ hδ' hM (hMγ.trans hδ') hγ hr.2
      hx hp hp' hpq hpq' he he') hℓ

end ColdSheet.Three.Geometry
