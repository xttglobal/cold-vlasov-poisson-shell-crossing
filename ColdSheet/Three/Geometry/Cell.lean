/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Local

/-! # The diameter of a strip in a cell of one label annulus

A cell of diameter γ r picks a single derivative and velocity chord at
one occupied point. Each other point in the cell is compared with this
same linear model. Only the projected label coordinate is lost.
-/
noncomputable section
open Metric Set
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window}
  {τ t s u δ γ r ρ M c : ℝ} {p p' p₀ q : E}

lemma chord_at (hq : q ∈ cube) (hr : 0 < r) (hr1 : r ≤ 1)
    (hd : r/2 ≤ td p q) (hp : ‖p-q‖ ≤ r) :
    ∃ v, (q,r,v) ∈ chords ∧ tip (q,r,v) = p := by
  let v := r⁻¹ • (p-q)
  have ht : tip (q,r,v) = p := by
    change q + r • (r⁻¹ • (p-q)) = p
    rw [smul_inv_smul₀ hr.ne', add_comm,sub_add_cancel]
  have hn : ‖v‖ = r⁻¹ * ‖p-q‖ := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  refine ⟨v,⟨hq,⟨hr.le,hr1⟩,?_,?_,?_⟩,ht⟩
  · change v ∈ closedBall (0:E) 1
    rwa [mem_closedBall,dist_zero_right,hn,inv_mul_le_iff₀ hr,mul_one]
  · rw [ht]
    exact hd
  · change 1/2 ≤ ‖v‖
    rw [hn,le_inv_mul_iff₀ hr,← div_eq_mul_one_div]
    exact hd.trans (td_le_norm_sub _ _)

lemma axis_bound (hτ : 0 < τ) (hi : Inputs X τ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ chords, ‖axis (A X τ (tip z)) (chord (X.v τ) z)‖ ≤ M := by
  have ⟨hA,hV⟩ := endpoint_continuous hτ hi
  have h := continuous_axis.comp ((hA.comp continuous_tip).prodMk (continuous_chord hV))
  obtain ⟨M,hM⟩ := compact_chords.exists_bound_of_continuousOn h.continuousOn
  exact ⟨max M 1,lt_max_of_lt_right one_pos,fun z hz => (hM z hz).trans (le_max_left _ _)⟩

lemma spatial_error (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hw : w.τ = τ) (hy : MapClass X Y w t) (hsm : w.C₀ * w.h ≤ δ) (hs : s ∈ w.interval t)
    (hδ : δ ≤ c/4) (hγ : 0 < γ) (hr1 : r ≤ 1)
    (hA : ∀ x y : E, ‖x-y‖ ≤ γ → ‖A X τ x - A X τ y‖ ≤ c/4)
    (hp : ‖p-p₀‖ ≤ γ*r) (hp' : ‖p'-p₀‖ ≤ γ*r) :
    ‖gap Y s p q - gap Y s p' q - A X τ p₀ (p-p')‖ ≤ c/2 * ‖p-p'‖ := by
  refine gap_space hy hs hp hp' fun x hx => ?_
  have h₁ := (class_close hτ hc hi hw hy hs x).trans (hsm.trans hδ)
  have h₂ := hA x p₀ (hx.trans (mul_le_of_le_one_right hγ.le hr1))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A X τ x) _).trans ?_
  linarith only [h₁,h₂,norm_nonneg (Y.x s x - X.x τ x)]

lemma temporal_error (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hw : w.τ = τ) (hy : MapClass X Y w t) (hη : w.η ≤ δ)
    (hs : s ∈ w.interval t) (hu : u ∈ w.interval t)
    (hδ₀ : 0 < δ) (hδ : δ ≤ c/4) (hM : 0 < M) (hMγ : M*γ ≤ c/4)
    (hr : 0 < r) (hv : ∀ x y, ‖X.v τ x - X.v τ y‖ ≤ M * ‖x-y‖)
    {W : E} (hW : r • W = X.v τ p₀ - X.v τ q)
    (hp : ‖p-p₀‖ ≤ γ*r) (hpq : ‖p-q‖ ≤ r) :
    ‖gap Y s p q - gap Y u p q - ((s-u)*r) • W‖ ≤ c/2 * |(s-u)*r| := by
  refine gap_time hy hs hu hr fun a ha => ?_
  have h₁ := (class_velocity hτ hc hi hw hy ha p q).trans
    (mul_le_mul hη hpq (norm_nonneg _) hδ₀.le)
  have h₂ := (hv p p₀).trans (mul_le_mul_of_nonneg_left hp hM.le)
  rw [← mul_assoc] at h₂
  have he : Y.v a p - Y.v a q - r • W =
      ((Y.v a - X.v τ) p - (Y.v a - X.v τ) q) + (X.v τ p - X.v τ p₀) := by
    rw [hW,Pi.sub_apply,Pi.sub_apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hδ,hMγ]) hr.le

lemma gap_difference (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hw : w.τ = τ) (hy : MapClass X Y w t) (hsm : w.C₀ * w.h ≤ δ)
    (hs : s ∈ w.interval t) (hu : u ∈ w.interval t)
    (hδ₀ : 0 < δ) (hδ : δ ≤ 1/8) (hM : 0 < M) (hMγ : M*γ ≤ 1/8) (hγ : 0 < γ) (hr1 : r ≤ 1)
    (hx : ∀ x y, ‖X.x τ x - X.x τ y‖ ≤ M * ‖x-y‖)
    (hp : ‖p-p₀‖ ≤ γ*r) (hp' : ‖p'-p₀‖ ≤ γ*r)
    (hpq : ‖p-q‖ ≤ r) (hpq' : ‖p'-q‖ ≤ r)
    (he : td (Y.x s p) (Y.x s q) ≤ ρ) (he' : td (Y.x u p') (Y.x u q) ≤ ρ) :
    ‖gap Y s p q - gap Y u p' q‖ ≤ 2 * ρ := by
  have h₁ := (gap_close hτ hc hi hw hy hsm hs p q).trans
    (mul_le_of_le_one_right hδ₀.le (hpq.trans hr1))
  have h₂ := (gap_close hτ hc hi hw hy hsm hu p' q).trans
    (mul_le_of_le_one_right hδ₀.le (hpq'.trans hr1))
  rw [norm_sub_rev] at h₂
  have h₃ : ‖gap X τ p q - gap X τ p' q‖ ≤ 1/4 := by
    rw [gap,gap,sub_sub_sub_cancel_right]
    refine (hx p p').trans ?_
    have hd := norm_sub_le_norm_sub_add_norm_sub p p₀ p'
    rw [norm_sub_rev p₀] at hd
    refine (mul_le_mul_of_nonneg_left (hd.trans (add_le_add hp hp')) hM.le).trans ?_
    rw [mul_add,← mul_assoc]
    have hm := mul_le_of_le_one_right (mul_nonneg hM.le hγ.le) hr1
    linarith only [hm,hMγ]
  have hh : ‖gap Y s p q - gap Y u p' q‖ ≤ 1/2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (gap X τ p q) _).trans ?_
    have ha := norm_sub_le_norm_sub_add_norm_sub (gap X τ p q) (gap X τ p' q) (gap Y u p' q)
    linarith only [ha,h₁,h₂,h₃,hδ]
  rw [← td_norm_sub _ _ hh,two_mul]
  refine (td_triangle _ 0 _).trans ?_
  rw [td_comm 0,td_gap,td_gap]
  exact add_le_add he he'

end ColdSheet.Three.Geometry
