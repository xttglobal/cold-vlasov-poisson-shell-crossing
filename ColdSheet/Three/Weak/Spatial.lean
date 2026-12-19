/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.BallCount
import ColdSheet.Three.Limit.Annuli

/-! # Spatial localization to a ball of labels

For a fixed time we can recenter a ball on any occupied label. The
space-time cell inverse, used with equal times, then gives a spatial
estimate on each annulus. Summing costs a geometric series. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Weak
open Geometry Limit

def SpatialCount (Y : Sheet) (I : Set ℝ) (C : ℝ) : Prop :=
  ∀ s ∈ I, ∀ q y : E, ∀ R b : ℝ, 0 < R → 0 < b →
    dq.real {p | td p q ≤ R ∧ td (Y.x s p) y ≤ b} ≤ C*R*b^2

def spatialAnn (Y : Sheet) (s : ℝ) (q : E) (R b : ℝ) :=
  {p | td p q ∈ Icc (R/2) R ∧ td (Y.x s p) (Y.x s q) ≤ b}

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window}
  {τ s t R b γ B D : ℝ} {p q : E}

theorem spatial_diameter {S : Set E} (hR : 0 < R)
    (hd : ∀ p ∈ S, ∀ q ∈ S, td p q ≤ R) : dq.real S ≤ (2*R)^3 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨q,hq⟩
  · rw [measureReal_empty]; positivity
  refine (measureReal_mono ?_).trans (box_bound q hR)
  intro p hp i _
  exact Metric.mem_closedBall.mpr ((circle_le_td p q i).trans (hd _ hp _ hq))

theorem spatial_cell {S : Set E} {g : E → ℝ} (hB : 0 < B) (hD : 0 < D)
    (hb : 0 < b) (hR : b ≤ R) (hg : ∀ p ∈ S, |g p| ≤ B*R)
    (hc : ∀ p ∈ S, ∀ q ∈ S, |g p-g q| ≤ b → td p q ≤ D*b) :
    dq.real S ≤ ((2*B+1)*(2*D)^3)*R*b^2 := by
  refine (strip_count hb hR hB (by positivity : 0 ≤ (2*(D*b))^3) g hg ?_).trans_eq ?_
  · intro T hT ht
    exact spatial_diameter (mul_pos hD hb) (fun x hx y hy => hc x (hT hx) y (hT hy) (ht x hx y hy))
  · field_simp

theorem spatial_annulus (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      MapClass X Y w t → ∀ s ∈ w.interval t, ∀ q ∈ cube, ∀ R ∈ Ioc (0:ℝ) 1,
      ∀ b ∈ Ioc 0 (δ*R), dq.real (spatialAnn Y s q R b) ≤ C * R * b^2 := by
  obtain ⟨δ,γ,B,D,hδ,hδ1,hγ,hB,hD,hinv⟩ := cell_inverse hτ hc hi
  obtain ⟨F,hF⟩ := finite_directions hγ
  let K := (2*B+1)*(2*D)^3
  have hK : 0 < K := by unfold K; positivity
  refine ⟨δ,F.card*K+1,hδ,hδ1,by positivity,?_⟩
  intro w Y t hw hη hsm hy s hs q hq R hR b hb
  let T := fun a => {p | p ∈ spatialAnn Y s q R b ∧ ‖(nearLift q p - q) - R • a‖ ≤ γ*R/2}
  have hl (p : E) (hp : p ∈ spatialAnn Y s q R b) :
      td (Y.x s (nearLift q p)) (Y.x s q) ≤ b ∧
      R/2 ≤ td (nearLift q p) q ∧ ‖nearLift q p-q‖ ≤ R :=
    shell_lift (z := (s,p)) hy ⟨⟨hs,hp.2⟩,hp.1⟩
  have hsub (p : E) (hp : p ∈ spatialAnn Y s q R b) : ∃ a ∈ F, p ∈ T a := by
    obtain ⟨a,ha,h⟩ := hF R hR.1 _ (hl p hp).2.2
    exact ⟨a,ha,hp,h⟩
  have hbr := hb.2.trans (mul_le_of_le_one_left hR.1.le hδ1)
  have ht (a) (_ : a ∈ F) : dq.real (T a) ≤ K * R * b^2 := by
    rcases (T a).eq_empty_or_nonempty with he|⟨z,hz⟩
    · rw [he,measureReal_empty]
      exact mul_nonneg (mul_nonneg hK.le hR.1.le) (sq_nonneg _)
    obtain ⟨hz₀,hz₁,hz₂⟩ := hl z hz.1
    obtain ⟨ℓ,hℓ,hi'⟩ := hinv w Y t hw hη hsm hy q hq R hR b hb.2 s hs _ hz₀ hz₁ hz₂
    have hnear (x) (hx : x ∈ T a) : ‖nearLift q x - nearLift q z‖ ≤ γ*R := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (nearLift q x - q)
        (R • a) (nearLift q z - q)
      rw [sub_sub_sub_cancel_right,norm_sub_rev (R • a)] at hh
      exact hh.trans ((add_le_add hx.2 hz.2).trans_eq (add_halves _))
    refine spatial_cell (g := fun x => ℓ (nearLift q x - q)) hB hD hb.1 hbr
      (fun x hx => axis_measure hB hℓ (hl x hx.1).2.2) ?_
    intro x hx y hy' hxy
    rw [← map_sub,sub_sub_sub_cancel_right] at hxy
    have h₁ := hl x hx.1
    have h₂ := hl y hy'.1
    have h := hi' s hs s hs _ _ (hnear x hx) (hnear y hy') h₁.2.2 h₂.2.2 h₁.1 h₂.1 hxy
    have hd := td_le_norm_sub (nearLift q x) (nearLift q y)
    unfold td at hd
    rw [proj_nearLift,proj_nearLift] at hd
    exact hd.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans h)
  refine (finite_cover_count F T hsub ht).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hR.1.le) (sq_nonneg _)

end ColdSheet.Three.Weak
